-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapePortModel
import SolanaLift.Vault.CheckTake

/-!
# Consent items in a native port run

Each successful execution of `Consent.items` extends the run with the
values and path encoded in the original instruction. When the run is
finished at the last key, the accumulated values pass the existing
opening check. The caller supplies the initial run state and continuity
of that state between calls. The dispatcher result concerns opcode 43 only.
Account creation and transfers are separate.

The entry in the escape table for 63 is `EscapeItem.consent`. Its run is
account 1, as it is for `Consent.items`. The separate vault opener uses
account 2. The signature salt is the word at 105, distinct from the seed
at 1 that names the run. The run itself moves to position 7, 8 or 9 at 39.
-/

namespace SolanaLift.Shown.EscapeItem.PortOut.History
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Consent (rDigits rSoFar rWhich rKey rMessage rSum rLeft rVault
  cZero cLeft cN cSteps cTag cValue cMessage cBlock)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared hiding put
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm

set_option autoImplicit false
set_option maxRecDepth 4000

variable {S : Runtime} {g m u v : GuestMem} {r p q n d D l : Nat}

-- The two-register shift performed by each of the first three stores.
private theorem joined (x y : Word) :
    (x >>> 2 ||| y <<< 62).toNat = x.toNat / 4 + y.toNat % 4 * 2^62 := by
  have := x.isLt
  have e : (y <<< 62).toNat = (y.toNat % 4) <<< 62 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, e, shr_toNat, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_eq]
  omega

private def shift (x : Dg) : Dg :=
  ⟨x.a >>> 2 ||| x.b <<< 62, x.b >>> 2 ||| x.c <<< 62,
    x.c >>> 2 ||| x.d <<< 62, x.d >>> 2⟩

private theorem shift_nat (x : Dg) : (shift x).nat = x.nat / 4 := by
  simp only [shift, Dg.nat, joined, shr_toNat]
  omega

def wordAt (g : GuestMem) (p : Nat) := (wd g p).getD 0
private theorem words (g : GuestMem) (p : Nat) :
    block g p = ⟨(wordAt g p).toBitVec, (wordAt g (p + 8)).toBitVec,
      (wordAt g (p + 16)).toBitVec, (wordAt g (p + 24)).toBitVec⟩ := dgAt4_wd g p

/-- Read just the fields carried between calls. The account can move to
another address in guest memory when the next transaction is serialized. -/
structure Row where
  key : Dg
  msg : Dg
  index : UInt64
  left : UInt64
  sum : UInt64
  digits : Nat
  acc : Dg

def row (g : GuestMem) (r : Nat) : Row :=
  ⟨block g (r + (aData + rKey)), block g (r + (aData + rMessage)),
    wordAt g (r + (aData + rWhich)), wordAt g (r + (aData + rLeft)),
    wordAt g (r + (aData + rSum)), (block g (r + (aData + rDigits))).nat,
    block g (r + (aData + rSoFar))⟩

def feed (a : Row) (x : Dg) : Row :=
  { a with sum := a.sum + .ofNat (a.digits % 4), digits := a.digits / 4, acc := turbo a.acc (Book.walk turbo (3 - a.digits % 4) x) }

def start (a : Row) (salt : Word) : Prop :=
  a.left = 129 ∧ a.sum = 0 ∧ a.digits = salted turbo a.msg salt ∧ a.acc = genOf a.index.toNat

/-- The required initial values for any key, signed word, index and salt. -/
def initial (key msg : Dg) (index : UInt64) (salt : Word) : Row :=
  ⟨key, msg, index, 129, 0, salted turbo msg salt, genOf index.toNat⟩

theorem initial_start (key msg : Dg) (index : UInt64) (salt : Word) :
    start (initial key msg index salt) salt :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem feed_all (xs : List Dg) (a : Row) :
    let b := xs.foldl feed a
    b.key = a.key ∧ b.msg = a.msg ∧ b.index = a.index ∧ b.left = a.left ∧
    b.sum = a.sum + .ofNat (digitSum xs.length a.digits) ∧
    b.acc = chainFrom turbo a.acc (Book.ends turbo xs a.digits) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl, rfl, rfl, rfl, (UInt64.add_zero _).symm, rfl⟩
  | cons x xs ih =>
    obtain ⟨k, y, i, l, s, h⟩ := ih (feed a x)
    refine ⟨k, y, i, l, ?_, h⟩
    dsimp only [List.foldl_cons]
    rw [s, List.length_cons, digitSum]
    simp only [feed, UInt64.add_assoc, ofNat_add]

/-! ## Reading and framing one write of a handler -/

private def env (r D : Nat) := input ≤ r ∧ r + 1024 ≤ D ∧ D < 2^40

private theorem at_read {e : E} {j : Nat} (a : e.val g = some (.ofNat p)) (hj : j < 32768) :
    (w8 e j).val g = wd g (p + j) := by
  change (e.val g).bind _ = _
  rw [a, Option.bind_some, ofNat_off _ hj]
  rfl

private theorem stored {e x : E} {j : Nat} (F : Flat g) (a : e.val g = some (.ofNat p))
    (hj : j < 32768) (hp : p + j < 2^64)
    (h : (Stm.st .b8 e j x).eval S functions (n+1) d g = .ok m) :
    Keeps [(p + j, 8)] g m ∧ x.val g = some (wordAt m (p + j)) := by
  have s := Res.of_ok h
  simp only [a, Option.bind_some, Option.bind_eq_some_iff] at s
  obtain ⟨v, hx, store⟩ := s
  rw [ofNat_off _ hj] at store
  have K := store_keeps F store
  rw [lit_toNat hp] at K
  have w : wd m (p + j) = some v := store_load F store
  exact ⟨K, by rw [wordAt, w]; exact hx⟩

private theorem copy_block {a b : E} {i j : Nat}
    (F : Flat g) (hp : p + i + 32 < 2^42) (hq : q + j + 32 < 2^42)
    (hi : i < 32000) (hj : j < 32000)
    (disjoint : q + j + 32 ≤ p + i ∨ p + i + 32 ≤ q + j)
    (addr : ∀ w, Keeps [(p + i, 32)] g w →
      a.val w = some (.ofNat p) ∧ b.val w = some (.ofNat q))
    (h : (copy 32 a b i j).eval S functions (n+1) d g = .ok m) :
    Keeps [(p + i, 32)] g m ∧ block m (p + i) = block g (q + j) := by
  obtain ⟨K, w⟩ := Settle.copy8_words (ea := a) (eb := b) (oa := i) (ob := j)
    (dst := p) (src := q) (S := S) (fs := functions) (n := n) (d := d)
    4 F hp hq (by omega) (by omega) disjoint addr h
  exact ⟨K, (Crossing.dgAt4_same w).symm⟩

private def room (p : Nat) := lanes + 448 ≤ p ∧ p + 32 < 2^42
private instance (p : Nat) : Decidable (room p) := by unfold room; infer_instance

private theorem hash_block {out a b : E} {i j z : Nat} (F : Flat g)
    (hz : room z) (hp : room (p+i)) (hq : room (q+j)) (hi : i < 32000) (hj : j < 32000)
    (dst : ∀ w, Keeps [(z,32),(lanes,448)] g w → out.val w = some (.ofNat z))
    (src : ∀ w, Keeps [(lanes,448)] g w → a.val w = some (.ofNat p) ∧ b.val w = some (.ofNat q))
    (h : (compress fPermute out a b 0 i j).eval S functions (n+1) d g = .ok m) :
    Keeps [(lanes,448),(z,32)] g m ∧ block m z = turbo (block g (p+i)) (block g (q+j)) := by
  unfold room at hz hp hq
  have Z : UInt64.ofNat z + off (.ofNat 0) = .ofNat z := by rw [off_zero, UInt64.add_zero]
  have A := ofNat_off p (o := i) (by omega)
  have B := ofNat_off q (o := j) (by omega)
  have zz := lit_toNat (n := z) (by omega)
  have aa := lit_toNat (n := p+i) (by omega)
  have bb := lit_toNat (n := q+j) (by omega)
  obtain ⟨res, K⟩ := compress_ok (O := .ofNat z) (A := .ofNat p) (B := .ofNat q)
    fn_round fn_permute F (by rw [Z, zz]; exact dst) (fun w k => (src w k).1)
    (fun w k => (src w k).2) (by decide) (by omega) (by omega)
    (by rw [Z, zz]; omega) (by rw [A, aa]; omega) (by rw [B, bb]; omega)
    (by rw [Z, zz]; intro x hx; cases List.mem_singleton.mp hx; exact Or.inr hz.1)
    (by rw [A, aa]; intro x hx; cases List.mem_singleton.mp hx; exact Or.inr hp.1)
    (by rw [B, bb]; intro x hx; cases List.mem_singleton.mp hx; exact Or.inr hq.1) h
  rw [Z, A, B] at res
  rw [Z, zz] at K
  exact ⟨K, res⟩

private theorem keepW {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g)
    (hp : p < 2^64) (ho : Off W p 8) : wordAt m p = wordAt g p := by
  rw [wordAt, K.wd F hp ho]; rfl

private theorem keepB {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g)
    (hp : p + 32 ≤ 2^64) (ho : Off W p 32) : block m p = block g p :=
  K.dg4At F hp ho

private def ptr := table + 8 * 1
private abbrev R := Consent.run 1
private abbrev di := aData + rDigits
private abbrev ac := aData + rSoFar
private abbrev su := aData + rSum
private abbrev le_ := aData + rLeft
private abbrev ix := aData + rWhich

private theorem readR (a : wd g ptr = some (.ofNat r)) : R.val g = some (.ofNat r) :=
  (at_val g ptr).trans a

-- In the following frames the only movable base is the run account.
local macro "frames_ok" : tactic => `(tactic|
  (first | (simp only [Off, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true,
    show di = 416 from rfl, show ac = 448 from rfl, show su = 600 from rfl,
    show le_ = 592 from rfl, show ix = 584 from rfl, show aData = 88 from rfl,
    show rKey = 392 from rfl, show rMessage = 232 from rfl, show rLeft = 504 from rfl,
    show rSum = 512 from rfl, show rWhich = 496 from rfl, show rSoFar = 360 from rfl,
    show rDigits = 328 from rfl, show cZero = 12884904288 from rfl, show cN = 12884904336 from rfl,
    show cLeft = 12884904328 from rfl, show cTag = 12884904352 from rfl, show cValue = 12884904360 from rfl,
    show cSteps = 12884904344 from rfl, show cMessage = 12884904224 from rfl, show cBlock = 12884904256 from rfl,
    show lanes = 12884903088 from rfl, show ptr = 12884901928 from rfl, show dataAt = 12884901896 from rfl,
    show lenAt = 12884901904 from rfl, show tagAt = 12884903064 from rfl, show Consent.cAt = 12884904320 from rfl] <;> omega) | fail "overlap"))

private theorem keepRow {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g)
    (hr : r < 2^40) (off : Off W r 1024) : row m r = row g r := by
  have b : ∀ i, i ≤ 992 → block m (r+i) = block g (r+i) :=
    fun i hi => keepB K F (by omega) fun w hw => by have := off w hw; omega
  have a : ∀ i, i ≤ 992 → wordAt m (r+i) = wordAt g (r+i) :=
    fun i hi => keepW K F (by omega) fun w hw => by have := off w hw; omega
  unfold row
  rw [b _ (by decide), b _ (by decide), a _ (by decide), a _ (by decide),
    a _ (by decide), b _ (by decide), b _ (by decide)]

private theorem setLeft (F : Flat g) (h : r < 2^40) (K : Keeps [(r+le_,8)] g m) :
    row m r = { row g r with left := wordAt m (r+le_) } := by
  unfold row
  rw [keepB K F (p := r+(aData+rKey)) (by frames_ok) (by frames_ok),
    keepB K F (p := r+(aData+rMessage)) (by frames_ok) (by frames_ok),
    keepW K F (p := r+ix) (by frames_ok) (by frames_ok), keepW K F (p := r+su) (by frames_ok) (by frames_ok),
    keepB K F (p := r+di) (by frames_ok) (by frames_ok), keepB K F (p := r+ac) (by frames_ok) (by frames_ok)]

private theorem asNat {x y : UInt64} {a b : Nat} (hx : x = .ofNat a) (hy : y = .ofNat b)
    (le : b ≤ a) : x - y = .ofNat (a-b) := by
  rw [hx, hy]
  have h := ofNat_add (a-b) b
  rw [Nat.sub_add_cancel le] at h
  rw [← h, UInt64.add_sub_cancel]

private theorem decr {j k : Nat} (F : Flat g) (hj : j < 2^64) (h : wd g j = some (.ofNat (k+1)))
    (e : (put j (at_ j - 1)).eval S functions (n+1) d g = .ok m) :
    Keeps [(j,8)] g m ∧ wd m j = some (.ofNat k) := by
  obtain ⟨v, y, w, K⟩ := put_word hj F e
  change ((at_ j).val g).bind (fun x => some (x - 1)) = _ at y
  rw [at_val, h, Option.bind_some] at y
  cases y
  exact ⟨K, w.trans (congrArg some (asNat (a := k+1) (b := 1) rfl rfl (by omega)))⟩

private theorem incr {j b k : Nat} (F : Flat g) (hj : j < 2^64) (h : wd g j = some (.ofNat b))
    (e : (put j (at_ j + lit k)).eval S functions (n+1) d g = .ok m) :
    Keeps [(j,8)] g m ∧ wd m j = some (.ofNat (b+k)) := by
  obtain ⟨v, y, w, K⟩ := put_word hj F e
  change ((at_ j).val g).bind (fun x => some (x + .ofNat k)) = _ at y
  rw [at_val, h, Option.bind_some, ofNat_add] at y
  cases y
  exact ⟨K, w⟩

private theorem loopSplit {b : Stm} {t : Test}
    (h : (Stm.loop b t).eval S functions (n+1) d g = .ok m) :
    ∃ u, b.eval S functions (n+1) d g = .ok u ∧
      ((t.val u = some true ∧ (Stm.loop b t).eval S functions n d u = .ok m) ∨
       (t.val u = some false ∧ m = u)) := by
  obtain ⟨v, w, f⟩ := Res.bind_ok h
  refine ⟨v, w, ?_⟩
  split at f
  · cases f
  · exact Or.inl ⟨by assumption, f⟩
  · cases f; exact Or.inr ⟨by assumption, rfl⟩

private theorem countTest {j k : Nat} (small : k < 2^64) (w : wd g j = some (.ofNat k)) :
    (Kit.ne (at_ j) 0).val g = some (decide (k ≠ 0)) := by
  have eq : UInt64.ofNat k = 0 ↔ k = 0 := by
    rw [← UInt64.toNat_inj, lit_toNat small]; rfl
  simp only [Test.val, Kit.ne, at_val, w, evalJcc64, show E.val g 0 = some 0 from rfl, Option.bind_some, Option.map_some, Option.some.injEq]
  apply Bool.eq_iff_iff.mpr
  simp [eq]

/-! ## A chain value, then the running one-time key -/

private def stepBody : Stm := .all [
  compress fPermute (lit cValue) (lit cValue) (lit cZero), put cSteps (at_ cSteps - 1)]
private def steps : Stm := .loop stepBody (Kit.ne (at_ cSteps) 0)
private def stepW := [(lanes,448),(cValue,32),(cSteps,8)]

private theorem step_loop {k : Nat} (F : Flat g) (zero : block g cZero = Dg.zero)
    (small : k < 4) (start_ : wd g cSteps = some (.ofNat k)) (pos : k ≠ 0)
    (h : steps.eval S functions n d g = .ok m) :
    Keeps stepW g m ∧ block m cValue = Book.walk turbo k (block g cValue) := by
  induction n generalizing g k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨v, body, tail⟩ := loopSplit h
      obtain ⟨u, hash, dec⟩ := all_ok body
      obtain ⟨K, digest⟩ := hash_block (p := cValue) (q := cZero) (z := cValue)
        F (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ _ => rfl) (fun _ _ => ⟨rfl,rfl⟩) hash
      obtain ⟨J, next⟩ := decr K.flat (by decide) ((K.wd F (by decide) (by decide)).trans start_) dec
      have W : Keeps stepW g v := (K.widen (by decide)).trans (J.widen (by decide))
      have Z : block v cZero = Dg.zero := (keepB W F (by decide) (by decide)).trans zero
      have B : block v cValue = turbo (block g cValue) Dg.zero := by
        rw [keepB J K.flat (by decide) (by decide), digest, Nat.add_zero, Nat.add_zero, zero]
      have test := countTest (by omega) next
      rcases tail with ⟨t, loop⟩ | ⟨t, rfl⟩
      · rw [test, Option.some.injEq, decide_eq_true_eq] at t
        obtain ⟨L, end_⟩ := ih W.flat Z (by omega) next t loop
        rw [B] at end_
        exact ⟨W.trans L, end_⟩
      · rw [test] at t
        have e : k = 0 := by simpa using t
        subst k
        exact ⟨W, B⟩

private def dig (j : Nat) := w8 R (di + j)
private def pair (j : Nat) := Stm.st .b8 R (di + j)
  (.bin .or (.bin .rsh (dig j) 2) (.bin .lsh (dig (j + 8)) 62))
private def endShift := Stm.st .b8 R (di + 24) (.bin .rsh (dig 24) 2)
private def slide := Stm.all [pair 0, pair 8, pair 16, endShift]

private theorem pair_ok {j : Nat} (F : Flat g) (hr : r < 2^40) (hj : j ≤ 16)
    (a : wd g ptr = some (.ofNat r))
    (h : (pair j).eval S functions (n+1) d g = .ok m) :
    Keeps [(r+di+j,8)] g m ∧ (wordAt m (r+di+j)).toBitVec =
      (wordAt g (r+di+j)).toBitVec >>> 2 ||| (wordAt g (r+di+j+8)).toBitVec <<< 62 := by
  obtain ⟨K, y⟩ := stored F (readR a) (by frames_ok) (by frames_ok) h
  obtain ⟨_, _, x, z, e⟩ := E.bin_some y
  obtain ⟨u, _, hu, h₂, rfl⟩ := E.bin_some x
  obtain ⟨v, _, hv, h₆, rfl⟩ := E.bin_some z
  cases h₂; cases h₆
  unfold dig at hu hv
  rw [at_read (readR a) (by frames_ok), ← Nat.add_assoc] at hu
  rw [at_read (readR a) (by frames_ok), ← Nat.add_assoc, ← Nat.add_assoc] at hv
  rw [← Nat.add_assoc] at K e
  refine ⟨K, ?_⟩
  rw [e, wordAt, wordAt, hu, hv]
  rfl

private theorem slide_ok (F : Flat g) (lo : 17179869184 ≤ r) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r))
    (h : slide.eval S functions (n+1) d g = .ok m) :
    Keeps [(r+di,32)] g m ∧ (block m (r+di)).nat = (block g (r+di)).nat / 4 := by
  obtain ⟨m₁,h₁,h⟩ := all_ok h
  obtain ⟨m₂,h₂,h⟩ := all_ok h
  obtain ⟨m₃,h₃,h₄⟩ := all_ok h
  obtain ⟨K₀,x₀⟩ := pair_ok F hr (by decide) a h₁
  rw [Nat.add_zero] at x₀
  have a₁ := (K₀.wd F (by decide) (by frames_ok)).trans a
  obtain ⟨K₁,x₁⟩ := pair_ok K₀.flat hr (by decide) a₁ h₂
  have a₂ := (K₁.wd K₀.flat (by decide) (by frames_ok)).trans a₁
  obtain ⟨K₂,x₂⟩ := pair_ok K₁.flat hr (by decide) a₂ h₃
  have a₃ := (K₂.wd K₁.flat (by decide) (by frames_ok)).trans a₂
  obtain ⟨K₃,y⟩ := stored K₂.flat (readR a₃) (by decide) (by frames_ok) h₄
  obtain ⟨v, _, hv, h₂, e⟩ := E.bin_some y
  cases h₂
  unfold dig at hv
  rw [at_read (readR a₃) (by decide), ← Nat.add_assoc] at hv
  rw [← Nat.add_assoc] at K₃ e
  have x₃ : (wordAt m (r+di+24)).toBitVec = (wordAt m₃ (r+di+24)).toBitVec >>> 2 := by
    rw [e, wordAt, hv]; rfl
  have K : Keeps [(r+di,32)] g m := by
    refine ((K₀.widen ?_).trans (K₁.widen ?_)).trans ((K₂.widen ?_).trans (K₃.widen ?_))
    all_goals intro z hz; cases List.mem_singleton.mp hz
              exact ⟨_, List.mem_singleton_self _, by dsimp only; omega⟩
  refine ⟨K, ?_⟩
  rw [← shift_nat, words, words]
  congr 1
  simp only [shift]
  simp (disch := frames_ok) only [x₃, keepW K₃ K₂.flat, x₂, keepW K₂ K₁.flat, x₁,
    keepW K₁ K₀.flat, x₀, keepW K₀ F]

private def walkValue := Stm.unless (Kit.eq (at_ cSteps) 0) steps

private theorem walk_ok {k : Nat} (F : Flat g) (zero : block g cZero = Dg.zero)
    (small : k < 4) (st : wd g cSteps = some (.ofNat k))
    (h : walkValue.eval S functions (n+1) d g = .ok m) :
    Keeps stepW g m ∧ block m cValue = Book.walk turbo k (block g cValue) := by
  rcases unless_ok h with ⟨yes, rfl⟩ | ⟨no, loop⟩
  · obtain ⟨_, x, y⟩ := eq_held yes
    cases y
    rw [at_val, st, Option.some.injEq, ← UInt64.toNat_inj, lit_toNat (by omega)] at x
    have : k = 0 := x
    subst k
    exact ⟨.refl F, rfl⟩
  · obtain ⟨_, _, x, y, ne⟩ := eq_false no
    cases y
    rw [at_val, st] at x
    cases x
    exact step_loop F zero small st (by intro e; subst k; exact ne rfl) loop

private def firstDigit := Stm.all [
  put cSteps (.bin .and (dig 0) 3), .st .b8 R su (w8 R su + at_ cSteps), put cSteps (3 - at_ cSteps)]

private theorem digit_ok (F : Flat g) (lo : 17179869184 ≤ r) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r))
    (h : firstDigit.eval S functions (n+1) d g = .ok m) :
    Keeps [(cSteps,8),(r+su,8)] g m ∧
    wd m cSteps = some (.ofNat (3 - (row g r).digits % 4)) ∧
    row m r = { row g r with sum := (row g r).sum + .ofNat ((row g r).digits % 4) } := by
  obtain ⟨m₁,h₁,h⟩ := all_ok h
  obtain ⟨m₂,h₂,h₃⟩ := all_ok h
  obtain ⟨x, hx, w, K⟩ := put_word (by decide) F h₁
  obtain ⟨y, _, hy, hy', rfl⟩ := E.bin_some hx
  cases hy'
  unfold dig at hy
  rw [at_read (readR a) (by decide), Nat.add_zero] at hy
  have digit : Bop.val .and y (.ofNat 3) = .ofNat ((row g r).digits % 4) := by
    change y &&& 3 = .ofNat ((block g (r+di)).nat % 4)
    apply UInt64.toNat_inj.mp
    rw [lit_toNat (by omega), ← digit0, words, wordAt, hy]
    rfl
  rw [digit] at w
  have a₁ := (K.wd F (by decide) (by decide)).trans a
  obtain ⟨J, e⟩ := stored K.flat (readR a₁) (by decide) (by frames_ok) h₂
  obtain ⟨_, _, e₁, e₂, add⟩ := E.bin_some e
  rw [at_read (readR a₁) (by decide), K.wd F (by frames_ok) (by frames_ok)] at e₁
  rw [at_val, w] at e₂
  cases e₂
  have x' := (J.wd K.flat (by decide) (by frames_ok)).trans w
  obtain ⟨z, hz, w', L⟩ := put_word (by decide) J.flat h₃
  obtain ⟨_, _, hi, hj, rfl⟩ := E.bin_some hz
  cases hi
  rw [at_val, x'] at hj
  cases hj
  have M : Keeps [(cSteps,8),(r+su,8)] g m :=
    ((K.mono (by simp)).trans (J.mono (by simp))).trans (L.mono (by simp))
  refine ⟨M, w'.trans (congrArg some (asNat (a := 3) rfl rfl (by omega))), ?_⟩
  unfold row
  have sum : wordAt m (r+(aData+rSum)) = _ := (keepW L J.flat (p := r+su) (by frames_ok) (by frames_ok)).trans add
  simp (disch := frames_ok) only [keepB M F, keepW M F, sum]
  rw [show wordAt g (r+(aData+rSum)) = _ from congrArg (fun o => Option.getD o 0) e₁]
  rfl

private def hashEnd := compress fPermute (R + lit ac) R (lit cValue) 0 ac 0
private theorem hash_end (F : Flat g) (lo : 17179869184 ≤ r) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r))
    (h : hashEnd.eval S functions (n+1) d g = .ok m) :
    Keeps [(lanes,448),(r+ac,32)] g m ∧
    row m r = { row g r with acc := turbo (row g r).acc (block g cValue) } := by
  have dst : ∀ w, Keeps [(r+ac,32),(lanes,448)] g w →
      (R + lit ac).val w = some (.ofNat (r+ac)) := by
    intro w k
    change (E.val w R).bind (fun x => some (x + .ofNat ac)) = _
    rw [readR ((k.wd F (by decide) (by frames_ok)).trans a), Option.bind_some, ofNat_add]
  have good : room (r+ac) := by unfold room; frames_ok
  obtain ⟨K, result⟩ := hash_block (p := r) (q := cValue) F good good (by decide) (by decide)
    (by decide) dst (fun w k => ⟨readR ((k.wd F (by decide) (by decide)).trans a),rfl⟩) h
  refine ⟨K, ?_⟩
  change block m (r+ac) = turbo (block g (r+ac)) (block g cValue) at result
  unfold row
  simp (disch := frames_ok) only [keepB K F, keepW K F]
  rw [show block m (r+(aData+rSoFar)) = _ from result]

private def valueW (r : Nat) := [(lanes,448), (Consent.cAt,8), (cN,16), (cValue,32), (r+di,64), (r+su,8)]

private theorem get_value {k : Nat} (F : Flat g) (lo : 17179869184 ≤ p) (hi : p < 2^41)
    (zero : block g cZero = Dg.zero) (small : k < 4)
    (st : wd g cSteps = some (.ofNat k)) (atP : wd g Consent.cAt = some (.ofNat p))
    (h : (copy 32 (lit cValue) (at_ Consent.cAt)).eval S functions (n+1) d g = .ok u)
    (tail : walkValue.eval S functions (n+1) d u = .ok m) :
    Keeps stepW g m ∧ block m cValue = Book.walk turbo k (block g p) := by
  obtain ⟨K, e⟩ := copy_block (p := cValue) (q := p) F (by decide) (by omega)
    (by decide) (by decide) (by frames_ok)
    (fun w k => ⟨rfl, (at_val _ _).trans ((k.wd F (by decide) (by decide)).trans atP)⟩) h
  obtain ⟨J, x⟩ := walk_ok K.flat ((keepB K F (by decide) (by decide)).trans zero)
    small ((K.wd F (by decide) (by decide)).trans st) tail
  change block u cValue = block g p at e
  rw [e] at x
  exact ⟨(K.widen (by decide)).trans J, x⟩

private def afterDigit : List Stm := [
  copy 32 (lit cValue) (at_ Consent.cAt), walkValue, hashEnd, slide, put Consent.cAt (at_ Consent.cAt + 32), put cN (at_ cN - 1)]


set_option maxHeartbeats 900000 in
private theorem value_ok {k : Nat} (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r + 1024 ≤ p) (hi : p < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (cnt : wd g cN = some (.ofNat (k+1)))
    (h : Consent.value.eval S functions (n+1) d g = .ok m) :
    Keeps (valueW r) g m ∧ wd m Consent.cAt = some (.ofNat (p+32)) ∧ wd m cN = some (.ofNat k) ∧
    row m r = feed (row g r) (block g p) := by
  have text : Consent.value = Stm.all (firstDigit.list ++ afterDigit) := rfl
  rw [text] at h
  obtain ⟨m₁,h₁,h⟩ := all_split (a := firstDigit.list) (b := afterDigit) rfl rfl h
  obtain ⟨m₂,h₂,h⟩ := all_ok h
  obtain ⟨m₃,h₃,h⟩ := all_ok h
  obtain ⟨m₄,h₄,h⟩ := all_ok h
  obtain ⟨m₅,h₅,h⟩ := all_ok h
  obtain ⟨m₆,h₆,h₇⟩ := all_ok h
  obtain ⟨K, st, x₁⟩ := digit_ok F lo hr a h₁
  obtain ⟨J,x₂⟩ := get_value K.flat (by omega) hi ((keepB K F (by decide) (by frames_ok)).trans zero)
    (by omega) st ((K.wd F (by decide) (by frames_ok)).trans atP) h₂ h₃
  have a₃ := (J.wd K.flat (by decide) (by decide)).trans ((K.wd F (by decide) (by frames_ok)).trans a)
  obtain ⟨L,x₃⟩ := hash_end J.flat lo hr a₃ h₄
  obtain ⟨M,x₄⟩ := slide_ok L.flat lo hr ((L.wd J.flat (by decide) (by frames_ok)).trans a₃) h₅
  have K₅ : Keeps [(lanes,448),(cSteps,8),(cValue,32),(r+di,64),(r+su,8)] g m₅ := by
    refine ((K.widen ?_).trans (J.widen ?_)).trans ((L.widen ?_).trans (M.widen ?_))
    all_goals simp [stepW, show di = 416 from rfl, show ac = 448 from rfl] <;> omega
  obtain ⟨N, p'⟩ := incr (k := 32) M.flat (by decide)
    ((K₅.wd F (by decide) (by frames_ok)).trans atP) h₆
  obtain ⟨O, k'⟩ := decr N.flat (by decide)
    ((N.wd M.flat (by decide) (by decide)).trans ((K₅.wd F (by decide) (by frames_ok)).trans cnt)) h₇
  have K₇ : Keeps [(Consent.cAt,8),(cN,8)] m₅ m := (N.widen (by decide)).trans (O.widen (by decide))
  refine ⟨?_, (O.wd N.flat (by decide) (by decide)).trans p', k', ?_⟩
  · refine (K₅.widen ?_).trans (K₇.widen ?_)
    all_goals simp [valueW, show cSteps = cN + 8 from rfl] <;> omega
  · have digit : row m₅ r = { row m₄ r with digits := (row m₄ r).digits / 4 } := by
      unfold row
      simp (disch := frames_ok) only [keepB M L.flat, keepW M L.flat]
      change (block m₅ (r+(aData+rDigits))).nat = (block m₄ (r+(aData+rDigits))).nat / 4 at x₄
      rw [x₄]
    have row₃ := keepRow J K.flat hr (by unfold stepW; frames_ok)
    rw [keepRow K₇ M.flat hr (by frames_ok), digit, x₃, row₃, x₁, x₂, keepB K F (by omega) (by frames_ok)]
    rfl

/-- Consecutive 32-byte values in instruction order, starting at byte p. -/
def blocks (g : GuestMem) (p : Nat) : Nat → List Dg
  | 0 => []
  | k+1 => block g p :: blocks g (p+32) k

theorem blocks_length (g : GuestMem) (p k : Nat) : (blocks g p k).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [blocks, List.length_cons, ih]

private theorem blocks_eq {k : Nat} (h : ∀ i, i < k → block m (p+32*i) = block g (p+32*i)) :
    blocks m p k = blocks g p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [blocks, blocks, show block m p = block g p from h 0 (by omega)]
    refine congrArg _ (ih (p := p+32) ?_)
    intro i hi
    rw [show p+32+32*i = p+32*(i+1) by omega]
    exact h _ (by omega)

private def values := Stm.loop Consent.value (Kit.ne (at_ cN) 0)

set_option maxHeartbeats 500000 in
private theorem values_ok {k : Nat} (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r + 1024 ≤ p) (hi : p + 32*k < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (cnt : wd g cN = some (.ofNat k)) (pos : k ≠ 0)
    (h : values.eval S functions n d g = .ok m) :
    Keeps (valueW r) g m ∧ wd m Consent.cAt = some (.ofNat (p+32*k)) ∧
    row m r = (blocks g p k).foldl feed (row g r) := by
  induction n generalizing g p k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨v, body, tail⟩ := loopSplit h
      obtain ⟨K, ptr', cnt', head⟩ := value_ok F lo near (by omega) hr a zero atP cnt body
      have test := countTest (by omega) cnt'
      rw [blocks, List.foldl_cons, ← head]
      rcases tail with ⟨t, loop⟩ | ⟨t, rfl⟩
      · rw [test, Option.some.injEq, decide_eq_true_eq] at t
        have a' := (K.wd F (by decide) (by unfold valueW; frames_ok)).trans a
        have z' := (keepB K F (by decide) (by unfold valueW; frames_ok)).trans zero
        obtain ⟨L, end_, result⟩ := ih K.flat (by omega) (by omega) a' z' ptr' cnt' t loop
        have still : blocks v (p+32) k = blocks g (p+32) k := by
          apply blocks_eq
          intro i hi'
          exact keepB K F (by omega) (by unfold valueW; frames_ok)
        rw [still] at result
        rw [show p+32+32*k = p+32*(k+1) by omega] at end_
        exact ⟨K.trans L, end_, result⟩
      · rw [test] at t
        have eq : k = 0 := by simpa using t
        subst k
        exact ⟨K, ptr', rfl⟩

/-! ## The ten siblings, from the lowest up -/

private def level (j : Nat) :=
  compress fPermute (lit cValue) (at_ Consent.cAt) (lit cValue) 0 (32*j) 0
private def pathW := [(lanes,448),(cValue,32)]

private theorem levels_ok (F : Flat g) (lo : 17179869184 ≤ p) (hi : p < 2^41)
    (atP : wd g Consent.cAt = some (.ofNat p)) (js : List Nat)
    (range : ∀ j ∈ js, j < 10)
    (h : (Stm.all (js.map level)).eval S functions (n+1) d g = .ok m) :
    Keeps pathW g m ∧
    block m cValue = (js.map fun j => block g (p+32*j)).foldl (fun x s => turbo s x) (block g cValue) := by
  induction js generalizing g with
  | nil => cases h; exact ⟨.refl F, rfl⟩
  | cons j js ih =>
    have j₀ := range j List.mem_cons_self
    have addr : ∀ w, Keeps [(lanes,448)] g w →
        (at_ Consent.cAt).val w = some (.ofNat p) ∧ (lit cValue).val w = some (.ofNat cValue) :=
      fun w k => ⟨(at_val _ _).trans ((k.wd F (by decide) (by decide)).trans atP), rfl⟩
    have roomP : room (p+32*j) := by unfold room; frames_ok
    have one := fun {u} (e : (level j).eval S functions (n+1) d g = .ok u) =>
      hash_block (p := p) (q := cValue) (z := cValue) F (i := 32*j) (j := 0)
        (by decide) roomP (by decide) (by omega) (by decide) (fun _ _ => rfl) addr e
    cases js with
    | nil => exact one h
    | cons i js =>
      obtain ⟨u, fst, tl⟩ := all_cut (a := level j) (l := (i::js).map level) (by simp) h
      obtain ⟨K,x⟩ := one fst
      have bound := fun j (hj : j ∈ i::js) => range j (List.mem_cons_of_mem _ hj)
      obtain ⟨L,y⟩ := ih K.flat ((K.wd F (by decide) (by decide)).trans atP) bound tl
      have same : ((i::js).map fun j => block u (p+32*j)) = ((i::js).map fun j => block g (p+32*j)) := by
        refine List.map_congr_left fun j hj => ?_
        have := bound j hj
        exact keepB K F (by omega) (by frames_ok)
      rw [same, x] at y
      rw [List.map_cons, List.foldl_cons]
      exact ⟨K.trans L, y⟩

private theorem right_path (ss : List Dg) (x : Dg) (len : ss.length = 10) :
    ss.foldl (fun v s => turbo s v) x = Book.climb turbo ss 1023 x := by
  have go : ∀ (ys : List Dg) (y : Dg), ys.foldl (fun v s => turbo s v) y =
      Book.climb turbo ys (2^ys.length-1) y := by
    intro ys
    induction ys with
    | nil => intro y; rfl
    | cons z zs ih =>
      intro y
      have pos := Nat.two_pow_pos zs.length
      rw [List.foldl_cons, ih, Book.climb, List.length_cons, Nat.pow_succ,
        ite_eq_left (by omega), show (2^zs.length * 2 - 1) / 2 = 2^zs.length-1 by omega]
  rw [go, len]

private theorem same_key {k : Nat} (a : wd g ptr = some (.ofNat r))
    (h : (same k 32 (lit cValue) R 0 (aData+rKey)).eval S functions (n+1) d g = .ok m) :
    m = g ∧ block g cValue = (row g r).key := by
  obtain ⟨rfl, w⟩ := Equal32.of_same h
  refine ⟨rfl, Crossing.dgAt4_same (p := cValue) (q := r+(aData+rKey)) ?_⟩
  intro i hi
  obtain ⟨x, y, z⟩ := w i hi
  rw [at_read (p := cValue) (e := lit cValue) rfl (by omega), Nat.zero_add] at y
  rw [at_read (readR a) (by frames_ok), ← Nat.add_assoc] at z
  exact ⟨x, y, z⟩

private theorem field {k i : Nat} {x : UInt64}
    (a : wd g ptr = some (.ofNat r)) (hi : i < 32000)
    (h : (must k (Kit.eq (w8 R i) (.lit x))).eval S functions (n+1) d g = .ok m) :
    m = g ∧ wordAt g (r+i) = x := by
  obtain ⟨ok, rfl⟩ := must_ok h
  obtain ⟨_, v, w⟩ := eq_held ok
  cases w
  rw [at_read (readR a) (by omega)] at v
  exact ⟨rfl, by rw [wordAt, v]; rfl⟩

private theorem subAt {i k j : Nat} {e : E} (F : Flat g) (hi : i < 2^64)
    (a : wd g i = some (.ofNat j)) (b : e.val g = some (.ofNat k)) (le : k ≤ j)
    (h : (put i (at_ i - e)).eval S functions (n+1) d g = .ok m) :
    Keeps [(i,8)] g m ∧ wd m i = some (.ofNat (j-k)) := by
  obtain ⟨v,y,w,K⟩ := put_word hi F h
  obtain ⟨_,_,x,z,rfl⟩ := E.bin_some y
  rw [at_val, a] at x
  rw [b] at z
  cases x; cases z
  exact ⟨K, w.trans (congrArg some (asNat rfl rfl le))⟩

private def writes (r : Nat) := [(lanes,448), (Consent.cAt,32), (cValue,32),
  (r+di,64), (r+le_,16)]

-- All 10 branches are on the right for the index required by opcode 39.
set_option maxHeartbeats 600000 in
private theorem path_ok (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r+1024 ≤ p) (hi : p+l < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r))
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat l))
    (h : Consent.path.eval S functions (n+1) d g = .ok m) :
    Keeps (writes r) g m ∧ wd m Consent.cAt = some (.ofNat (p+320)) ∧
    wd m cLeft = some (.ofNat (l-320)) ∧ 320 ≤ l ∧
    (row g r).left = 1 ∧ (row g r).sum = 234 ∧
    Book.climb turbo (blocks g p 10) 1023 (row g r).acc = (row g r).key ∧
    row m r = { row g r with left := 0 } := by
  obtain ⟨mid0,u₁,t₁⟩ := all_ok h
  obtain ⟨eq0,left⟩ := field a (by decide) u₁; subst mid0
  obtain ⟨mid1,u₂,t₂⟩ := all_ok t₁
  obtain ⟨_,eq1⟩ := must_ok u₂; subst mid1
  obtain ⟨mid2,u₃,t₃⟩ := all_ok t₂
  obtain ⟨eq2,total⟩ := field a (by decide) u₃; subst mid2
  obtain ⟨mid3,u₄,t₄⟩ := all_ok t₃
  obtain ⟨test,eq3⟩ := must_ok u₄; subst mid3
  obtain ⟨_, _, b, c, enough⟩ := le_held test
  cases b
  rw [at_val, bytes] at c
  cases c
  have enough' : 320 ≤ l := by rw [lit_toNat (n := l) (by omega)] at enough; exact enough
  obtain ⟨u,cp,t₅⟩ := all_ok t₄
  obtain ⟨v,levels,t₆⟩ := all_ok t₅
  obtain ⟨mid4,check,t₇⟩ := all_ok t₆
  obtain ⟨K, init⟩ := copy_block (p := cValue) (q := r) F (by decide) (by frames_ok)
    (by decide) (by decide) (by frames_ok)
    (fun w k => ⟨rfl, readR ((k.wd F (by decide) (by decide)).trans a)⟩) cp
  obtain ⟨J, root⟩ := levels_ok K.flat (by omega) (by omega)
    ((K.wd F (by decide) (by decide)).trans atP) (List.range 10)
    (fun j hj => List.mem_range.mp hj) levels
  have W : Keeps pathW g v := (K.widen (by decide)).trans J
  have ptr' := (W.wd F (by decide) (by decide)).trans a
  obtain ⟨eq4,key⟩ := same_key ptr' check; subst mid4
  have climb : Book.climb turbo (blocks g p 10) 1023 (row g r).acc = (row g r).key := by
    have arr : ((List.range 10).map fun j => block u (p+32*j)) = blocks g p 10 := by
      have eq : ((List.range 10).map fun j => block u (p+32*j)) = blocks u p 10 := rfl
      rw [eq]
      apply blocks_eq
      intro i hi'
      exact keepB K F (by omega) (by frames_ok)
    change block u cValue = (row g r).acc at init
    rw [arr, init, right_path _ _ (blocks_length _ _ _)] at root
    rw [← root, key, keepRow W F hr (by unfold pathW; frames_ok)]
  obtain ⟨w,inc,t₈⟩ := all_ok t₇
  obtain ⟨y,sub,finish⟩ := all_ok t₈
  obtain ⟨L,at'⟩ := incr (k := 320) W.flat (by decide)
    ((W.wd F (by decide) (by decide)).trans atP) inc
  obtain ⟨M,rest⟩ := subAt (e := lit (32*Consent.keyDepth)) L.flat (by decide) ((L.wd W.flat (by decide) (by decide)).trans
    ((W.wd F (by decide) (by decide)).trans bytes)) rfl enough' sub
  have U : Keeps [(lanes,448),(Consent.cAt,16),(cValue,32)] g y :=
    ((W.widen (by decide)).trans (L.widen (by decide))).trans (M.widen (by decide))
  obtain ⟨N, e⟩ := stored U.flat (readR ((U.wd F (by decide) (by decide)).trans a))
    (by decide) (by frames_ok) finish
  have end_ : wordAt m (r+le_) = 0 := (Option.some.inj e).symm
  refine ⟨(U.widen ?_).trans (N.widen ?_), (N.wd U.flat (by decide) (by frames_ok)).trans
    ((M.wd L.flat (by decide) (by decide)).trans at'), (N.wd U.flat (by decide) (by frames_ok)).trans rest,
    enough', left, total, climb, ?_⟩
  · simp [writes] <;> omega
  · simp [writes, show aData + rLeft = le_ from rfl] <;> omega
  · rw [setLeft U.flat hr N, end_, keepRow U F hr (by frames_ok)]

/-! ## Counted values and the item cursor -/

private def popByte (j : Nat) := Stm.all [
  put j (w1 (at_ Consent.cAt)), put Consent.cAt (at_ Consent.cAt + 1), put cLeft (at_ cLeft - 1)]

private theorem pop_ok {j : Nat} (F : Flat g) (which : j = cN ∨ j = cTag)
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat (l+1)))
    (h : (popByte j).eval S functions (n+1) d g = .ok m) :
    Keeps [(Consent.cAt,16),(j,8)] g m ∧ wd m Consent.cAt = some (.ofNat (p+1)) ∧
    wd m cLeft = some (.ofNat l) ∧ ∃ k : Nat, k < 256 ∧
    wd m j = some (.ofNat k) ∧ g.load .b1 (.ofNat p) = some (.ofNat k) := by
  obtain ⟨u,rd,t⟩ := all_ok h
  obtain ⟨v,inc,dec⟩ := all_ok t
  obtain ⟨x,x₀,x₁,K⟩ := put_word (by rcases which with rfl|rfl <;> decide) F rd
  rw [w1, ld_at atP, off_zero, UInt64.add_zero] at x₀
  have small : x.toNat < 256 := by
    rw [(load_some F x₀).2, wordOf, UInt8.toNat_toUInt64]
    exact UInt8.toNat_lt _
  obtain ⟨J, at'⟩ := incr (k := 1) K.flat (by decide)
    ((K.wd F (by decide) (by rcases which with rfl|rfl <;> decide)).trans atP) inc
  obtain ⟨L, left⟩ := decr J.flat (by decide) ((J.wd K.flat (by decide) (by decide)).trans
    ((K.wd F (by decide) (by rcases which with rfl|rfl <;> decide)).trans bytes)) dec
  have W : Keeps [(Consent.cAt,16)] u m := (J.widen (by decide)).trans (L.widen (by decide))
  refine ⟨(K.mono (by simp)).trans (W.mono (by simp)), (L.wd J.flat (by decide) (by decide)).trans at',
    left, x.toNat, small, ?_, ?_⟩
  · rw [W.wd K.flat (by rcases which with rfl|rfl <;> decide)
      (by rcases which with rfl|rfl <;> decide), x₁, UInt64.ofNat_toNat]
  · rw [UInt64.ofNat_toNat]; exact x₀

private def scaled := E.bin .lsh (at_ cN) 5
private theorem scale {k : Nat} (small : k < 256) (count : wd g cN = some (.ofNat k)) :
    scaled.val g = some (.ofNat (32*k)) := by
  change ((at_ cN).val g).bind (fun x => some (x <<< ((5 : UInt64) &&& 63))) = _
  rw [at_val, count, Option.bind_some, Option.some.injEq, ← UInt64.toNat_inj, UInt64.toNat_shiftLeft,
    show ((5 : UInt64) &&& 63).toNat % 64 = 5 from rfl, lit_toNat (by omega), lit_toNat (by omega),
    Nat.shiftLeft_eq]
  omega

private theorem spend_left {k : Nat} (F : Flat g) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (count : wd g cN = some (.ofNat k))
    (le : k ≤ (row g r).left.toNat)
    (h : (Stm.st .b8 R le_ (w8 R le_ - at_ cN)).eval S functions (n+1) d g = .ok m) :
    Keeps [(r+le_,8)] g m ∧ row m r = { row g r with left := .ofNat ((row g r).left.toNat-k) } := by
  obtain ⟨K,res⟩ := stored F (readR a) (by decide) (by frames_ok) h
  obtain ⟨_, _, x, y, e⟩ := E.bin_some res
  rw [at_read (readR a) (by decide)] at x
  rw [at_val, count] at y
  cases y
  have val : wordAt m (r+le_) = .ofNat ((row g r).left.toNat-k) := by
    rw [e]
    apply asNat _ rfl le
    change _ = UInt64.ofNat (wordAt g (r+le_)).toNat
    rw [UInt64.ofNat_toNat, wordAt, x]
    rfl
  exact ⟨K, by rw [setLeft F hr K, val]⟩

private def pushed (a : Row) (xs : List Dg) : Row :=
  xs.foldl feed {a with left := .ofNat (a.left.toNat-xs.length)}

private def shownTail : List Stm := [
  must 891 (Kit.ne (at_ cN) 0), must 891 (Kit.lt (at_ cN) (w8 R le_)),
  must 892 (Kit.le scaled (at_ cLeft)), put cLeft (at_ cLeft - scaled),
  .st .b8 R le_ (w8 R le_ - at_ cN), values]

set_option maxHeartbeats 600000 in
private theorem shown_ok (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r+1024 ≤ p) (hi : p+l < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat l))
    (h : Consent.shown.eval S functions (n+1) d g = .ok m) :
    ∃ k, 0 < k ∧ k < (row g r).left.toNat ∧ 1+32*k ≤ l ∧
    g.load .b1 (.ofNat p) = some (.ofNat k) ∧
    Keeps (writes r) g m ∧ wd m Consent.cAt = some (.ofNat (p+1+32*k)) ∧
    wd m cLeft = some (.ofNat (l-(1+32*k))) ∧ row m r = pushed (row g r) (blocks g (p+1) k) := by
  obtain ⟨mid5,first_,rest⟩ := all_ok h
  obtain ⟨pos,eq5⟩ := must_ok first_; subst mid5
  cases l with
  | zero => rw [countTest (by decide) bytes] at pos; contradiction
  | succ l =>
    obtain ⟨u,pop,t⟩ := all_split (a := (popByte cN).list) (b := shownTail) rfl rfl rest
    obtain ⟨K,at',left,k,small,num,read⟩ := pop_ok F (.inl rfl) atP bytes pop
    obtain ⟨mid6,test₁,t₁⟩ := all_ok t
    obtain ⟨ok₁,eq6⟩ := must_ok test₁; subst mid6
    rw [countTest (by omega) num, Option.some.injEq, decide_eq_true_eq] at ok₁
    obtain ⟨mid7,test₂,t₂⟩ := all_ok t₁
    obtain ⟨ok₂,eq7⟩ := must_ok test₂; subst mid7
    obtain ⟨_, y, x₁,x₂,lt⟩ := lt_held ok₂
    have a' := (K.wd F (by decide) (by decide)).trans a
    rw [at_val, num] at x₁
    cases x₁
    rw [at_read (readR a') (by decide)] at x₂
    have limit : k < (row u r).left.toNat := by
      rw [lit_toNat (by omega)] at lt
      change k < (wordAt u (r+le_)).toNat
      rw [wordAt, x₂]; exact lt
    obtain ⟨mid8,test₃,t₃⟩ := all_ok t₂
    obtain ⟨ok₃,eq8⟩ := must_ok test₃; subst mid8
    obtain ⟨_,_,y₁,y₂,le⟩ := le_held ok₃
    rw [scale small num] at y₁
    rw [at_val,left] at y₂
    cases y₁; cases y₂
    rw [lit_toNat (by omega), lit_toNat (by omega)] at le
    obtain ⟨v,sub,t₄⟩ := all_ok t₃
    obtain ⟨w,st,loop⟩ := all_ok t₄
    obtain ⟨J,left'⟩ := subAt K.flat (by decide) left (scale small num) le sub
    have a'' := (J.wd K.flat (by decide) (by decide)).trans a'
    have num' := (J.wd K.flat (by decide) (by decide)).trans num
    have sameU := keepRow K F hr (by frames_ok)
    have sameV := keepRow J K.flat hr (by frames_ok)
    obtain ⟨L,step⟩ := spend_left J.flat hr a'' num' (by rw [sameV]; exact Nat.le_of_lt limit) st
    have W : Keeps [(Consent.cAt,24),(r+le_,8)] g w :=
      ((K.widen (by simp [show cN = Consent.cAt + 16 from rfl] <;> omega)).trans
        (J.widen (by simp [show cLeft = Consent.cAt + 8 from rfl] <;> omega))).trans (L.mono (by simp))
    obtain ⟨M,end_,finish⟩ := values_ok L.flat lo (by omega) (by omega) hr
      ((W.wd F (by decide) (by frames_ok)).trans a)
      ((keepB W F (by decide) (by frames_ok)).trans zero)
      ((L.wd J.flat (by decide) (by frames_ok)).trans ((J.wd K.flat (by decide) (by decide)).trans at'))
      ((L.wd J.flat (by decide) (by frames_ok)).trans num') ok₁ loop
    have still : blocks w (p+1) k = blocks g (p+1) k := by
      apply blocks_eq
      intro i hi'
      exact keepB W F (by omega) (by frames_ok)
    rw [step, sameV, sameU, still] at finish
    rw [sameU] at limit
    refine ⟨k, Nat.pos_of_ne_zero ok₁, limit, by omega, read, (W.widen ?_).trans (M.widen ?_), end_, ?_, ?_⟩
    · simp [writes] <;> omega
    · simp [writes, valueW, show su = le_ + 8 from rfl, show cN = Consent.cAt + 16 from rfl] <;> omega
    · rw [M.wd L.flat (by decide) (by unfold valueW; frames_ok), L.wd J.flat (by decide) (by frames_ok),
        left', show l+1-(1+32*k) = l-32*k by omega]
    · rw [pushed, blocks_length]; exact finish

/-! ## The relation between the stream and the Step checker -/

def Partial (a : Row) (salt : Word) (xs ss : List Dg) : Prop :=
  (∃ b, start b salt ∧ a = {xs.foldl feed b with left := a.left}) ∧
  ((ss = [] ∧ a.left.toNat + xs.length = 129 ∧ a.left ≠ 0) ∨
   (a.left = 0 ∧ xs.length = 128 ∧ ss.length = 10 ∧ a.sum = 234 ∧
      Book.climb turbo ss 1023 a.acc = a.key))

private theorem change_left (xs : List Dg) (a : Row) (k : UInt64) :
    xs.foldl feed {a with left := k} = {xs.foldl feed a with left := k} := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (feed a x)

variable {salt : Word} {xs ss : List Dg} {a : Row}

theorem beginPartial (h : start a salt) : Partial a salt [] [] := by
  exact ⟨⟨a, h, rfl⟩, Or.inl ⟨rfl, by rw [h.1]; decide, by rw [h.1]; decide⟩⟩

private theorem Partial.push (h : Partial a salt xs ss) (ys : List Dg) (bound : ys.length < a.left.toNat) :
    Partial (pushed a ys) salt (xs ++ ys) ss := by
  obtain ⟨⟨b,init,prior⟩, pending | done⟩ := h
  · obtain ⟨rfl,len,_⟩ := pending
    have left : (pushed a ys).left = .ofNat (a.left.toNat-ys.length) :=
      (feed_all ys {a with left := .ofNat (a.left.toNat-ys.length)}).2.2.2.1
    refine ⟨⟨b, init, ?_⟩, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · rw [left, pushed, List.foldl_append, prior]
      exact change_left ys (xs.foldl feed b) _
    · rw [left, lit_toNat (by omega), List.length_append]; omega
    · rw [left, ne_eq, ← UInt64.toNat_inj, lit_toNat (by omega)]
      change a.left.toNat-ys.length ≠ 0
      omega
  · rw [done.1] at bound
    exact absurd bound (Nat.not_lt_zero _)

private theorem Partial.close (h : Partial a salt xs ss)
    (siblings : List Dg) (len : siblings.length = 10)
    (left : a.left = 1) (total : a.sum = 234)
    (root : Book.climb turbo siblings 1023 a.acc = a.key) :
    ss = [] ∧ Partial {a with left := 0} salt xs siblings := by
  obtain ⟨⟨b,init,prior⟩, pending | done⟩ := h
  · obtain ⟨nil,count,_⟩ := pending
    rw [left] at count
    change 1 + xs.length = 129 at count
    exact ⟨nil, ⟨b,init,congrArg (fun x => { x with left := (0 : UInt64) }) prior⟩,
      Or.inr ⟨rfl, by omega, len, total, root⟩⟩
  · exact absurd (left.symm.trans done.1) (by decide)

theorem Partial.check (h : Partial a salt xs ss) (finished : a.left = 0)
    (index : a.index = .ofNat Consent.lastKey) :
    CrossRoot.checkOpening turbo a.key a.index.toBitVec a.msg ⟨salt,xs⟩ ss = true := by
  obtain ⟨⟨b,init,prior⟩, pending | done⟩ := h
  · exact absurd finished pending.2.2
  obtain ⟨_,len,depth,sum,root⟩ := done
  obtain ⟨_,y,i,_,s,t⟩ := feed_all xs b
  have msg : a.msg = b.msg := (congrArg Row.msg prior).trans y
  have leaf : a.index = b.index := (congrArg Row.index prior).trans i
  have S : a.sum = b.sum + .ofNat (digitSum xs.length b.digits) := (congrArg Row.sum prior).trans s
  have T : a.acc = chainFrom turbo b.acc (Book.ends turbo xs b.digits) := (congrArg Row.acc prior).trans t
  rw [init.2.1, UInt64.zero_add, init.2.2.1, ← msg, sum] at S
  rw [init.2.2.2, ← leaf, init.2.2.1, ← msg] at T
  have limit := digitSum_le xs.length (salted turbo a.msg salt)
  have target := congrArg UInt64.toNat S
  rw [lit_toNat (by omega), len] at target
  simp only [CrossRoot.checkOpening, decide_eq_true_eq]
  refine ⟨len, depth, target.symm, ?_⟩
  rw [T] at root
  have atLast : a.index.toBitVec.toNat % 2^keyDepth = 1023 := by rw [index]; decide
  rw [atLast]
  exact root

/-- A parse of the original op43 data, after the opcode. Every item has a
byte position and a size. Zero or more groups can precede the path. -/
inductive Stream (g : GuestMem) : Nat → Nat → List Dg → List Dg → Prop
  | empty (p : Nat) : Stream g p 0 [] []
  | shown {p l k : Nat} {xs ss : List Dg}
      (tag : g.load .b1 (.ofNat p) = some (.ofNat Consent.iShown))
      (count : g.load .b1 (.ofNat (p+1)) = some (.ofNat k)) (pos : 0 < k)
      (tail : Stream g (p+2+32*k) l xs ss) :
      Stream g p (2+32*k+l) (blocks g (p+2) k ++ xs) ss
  | path {p : Nat} (tag : g.load .b1 (.ofNat p) = some (.ofNat Consent.iPath)) :
      Stream g p 321 [] (blocks g (p+1) 10)

private def checks := need 899 [Kit.eq (at_ cTag) (lit Consent.iShown), Kit.eq (at_ cTag) (lit Consent.iPath)]
private def ifShown := Stm.unless (Kit.ne (at_ cTag) (lit Consent.iShown)) Consent.shown
private def ifPath := Stm.unless (Kit.ne (at_ cTag) (lit Consent.iPath)) Consent.path
private def item := Stm.all ((popByte cTag).list ++ [checks, ifShown, ifPath])
private def itemsLoop := Stm.loop item (Kit.ne (at_ cLeft) 0)

private theorem tag_ok {x : UInt64} (tag : wd g cTag = some x)
    (h : checks.eval S functions (n+1) d g = .ok m) :
    m = g ∧ (x = .ofNat Consent.iShown ∨ x = .ofNat Consent.iPath) := by
  rcases unless_ok h with ⟨t,rfl⟩ | ⟨_,tail⟩
  · obtain ⟨_,ha,hb⟩ := eq_held t
    cases hb; rw [at_val,tag] at ha
    exact ⟨rfl,Or.inl (Option.some.inj ha)⟩
  · obtain ⟨t,rfl⟩ := must_ok tail
    obtain ⟨_,ha,hb⟩ := eq_held t
    cases hb; rw [at_val,tag] at ha
    exact ⟨rfl,Or.inr (Option.some.inj ha)⟩

private theorem hit {x : UInt64} {b : Stm} (tag : wd g cTag = some x)
    (h : (Stm.unless (Kit.ne (at_ cTag) (.lit x)) b).eval S functions (n+1) d g = .ok m) :
    b.eval S functions (n+1) d g = .ok m := by
  rcases unless_ok h with ⟨t,_⟩ | ⟨_,e⟩
  · obtain ⟨_,_,v,w,ne⟩ := ne_held t
    cases w; rw [at_val,tag] at v
    exact absurd (Option.some.inj v).symm ne
  · exact e

private theorem miss {x y : UInt64} {b : Stm} (tag : wd g cTag = some x) (no : x ≠ y)
    (h : (Stm.unless (Kit.ne (at_ cTag) (.lit y)) b).eval S functions (n+1) d g = .ok m) :
    m = g := by
  rcases unless_ok h with ⟨_,e⟩ | ⟨t,_⟩
  · exact e
  · obtain ⟨_,v,w⟩ := ne_false t
    cases w; rw [at_val,tag] at v
    exact absurd (Option.some.inj v) no

private def batchW (r : Nat) := (cTag,8) :: writes r

private theorem one_item (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r+1024 ≤ p) (hi : p+(l+1) < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat (l+1)))
    (h : item.eval S functions (n+1) d g = .ok m) :
    Keeps (batchW r) g m ∧
    ((∃ k, 0 < k ∧ k < (row g r).left.toNat ∧ 1+32*k ≤ l ∧
      g.load .b1 (.ofNat p) = some (.ofNat Consent.iShown) ∧
      g.load .b1 (.ofNat (p+1)) = some (.ofNat k) ∧
      wd m Consent.cAt = some (.ofNat (p+2+32*k)) ∧
      wd m cLeft = some (.ofNat (l-(1+32*k))) ∧
      row m r = pushed (row g r) (blocks g (p+2) k)) ∨
     (g.load .b1 (.ofNat p) = some (.ofNat Consent.iPath) ∧
      wd m cLeft = some (.ofNat (l-320)) ∧ 320 ≤ l ∧ wd m Consent.cAt = some (.ofNat (p+321)) ∧
      (row g r).left = 1 ∧ (row g r).sum = 234 ∧
      Book.climb turbo (blocks g (p+1) 10) 1023 (row g r).acc = (row g r).key ∧
      row m r = { row g r with left := 0 })) := by
  obtain ⟨u,pop,t⟩ := all_split (a := (popByte cTag).list) (b := [checks, ifShown, ifPath]) rfl rfl h
  obtain ⟨K,at',left,k,_,tag,read⟩ := pop_ok F (.inr rfl) atP bytes pop
  obtain ⟨w,ck,rest⟩ := all_ok t
  obtain ⟨eq,dir⟩ := tag_ok tag ck; subst w
  obtain ⟨v,sh,ph⟩ := all_ok rest
  have P : Keeps (batchW r) g u := K.widen (by simp [batchW,writes] <;> omega)
  have a' := (K.wd F (by decide) (by decide)).trans a
  have same := keepRow K F hr (by frames_ok)
  have bs : ∀ b i, p ≤ b → b+32*i < 2^42 → blocks u b i = blocks g b i := by
    intro b i hb hi'
    apply blocks_eq
    intro j hj
    exact keepB K F (by omega) (by frames_ok)
  rcases dir with dir | dir
  · rw [dir] at read tag
    obtain ⟨k, pos, len, space, count, W, ptr', left', result⟩ :=
      shown_ok K.flat lo (by omega) (by omega) hr a'
        ((keepB K F (by decide) (by decide)).trans zero) at' left (hit tag sh)
    have tag' := (W.wd K.flat (by decide) (by unfold writes; frames_ok)).trans tag
    have eq := miss (y := .ofNat Consent.iPath) tag' (by decide) ph; subst m
    rw [K.load F (by rw [lit_toNat (by omega)]; simp only [Vault.size]; frames_ok)] at count
    rw [same, bs _ _ (by omega) (by omega)] at result
    rw [same] at len
    exact ⟨P.trans (W.mono fun _ => List.mem_cons_of_mem _),
      Or.inl ⟨k,pos,len,space,read,count,ptr',left',result⟩⟩
  · rw [dir] at read tag
    have eq := miss (y := .ofNat Consent.iShown) tag (by decide) sh; subst v
    obtain ⟨W, ptr',left',size,exactly,total,root,result⟩ :=
      path_ok K.flat lo (by omega) (by omega) hr a' at' left (hit tag ph)
    rw [same] at exactly total result
    rw [same, bs _ _ (by omega) (by omega)] at root
    exact ⟨P.trans (W.mono fun _ => List.mem_cons_of_mem _),
      Or.inr ⟨read,left',size,ptr',exactly,total,root,result⟩⟩

private theorem not_done (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r+1024 ≤ p) (hi : p+l < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat l))
    (pos : l ≠ 0) (h : itemsLoop.eval S functions n d g = .ok m) : (row g r).left ≠ 0 := by
  intro done
  cases n with
  | zero => cases h
  | succ n =>
    cases l with
    | zero => contradiction
    | succ l =>
      obtain ⟨_,body,_⟩ := loopSplit h
      obtain ⟨_,⟨_,_,less,_⟩ | ⟨_,_,_,_,one,_⟩⟩ := one_item F lo near hi hr a zero atP bytes body
      · rw [done] at less; exact absurd less (Nat.not_lt_zero _)
      · exact absurd (done.symm.trans one) (by decide)

private theorem from_entry {W : List (Nat × Nat)} (F : Flat g) (K : Keeps W g m)
    (disj : ∀ y ∈ W, y.1+y.2 ≤ p) (hi : p+l < 2^41)
    (h : Stream m p l xs ss) : Stream g p l xs ss := by
  have byte : ∀ q, p ≤ q → q < 2^41 → m.load .b1 (.ofNat q) = g.load .b1 (.ofNat q) :=
    fun q low high => K.load F (by rw [lit_toNat (by omega)]; exact fun y hy => .inr (Nat.le_trans (disj y hy) low))
  have same : ∀ q k, p ≤ q → q+32*k < 2^41 → blocks m q k = blocks g q k := by
    intro q k low high
    apply blocks_eq
    intro i le
    exact keepB K F (by omega) (fun y hy => .inr (Nat.le_trans (disj y hy) (by omega)))
  clear disj
  induction h with
  | empty => exact .empty _
  | @shown q l k ys path tag count pos tail ih =>
    rw [byte q (by omega) (by omega)] at tag
    rw [byte (q+1) (by omega) (by omega)] at count
    rw [same (q+2) k (by omega) (by omega)]
    exact .shown tag count pos (ih (by omega) (fun p hp => byte p (by omega))
      (fun p k hp => same p k (by omega)))
  | @path q tag =>
    rw [byte q (by omega) (by omega)] at tag
    rw [same (q+1) 10 (by omega) (by omega)]
    exact .path tag

set_option maxHeartbeats 750000 in
private theorem loop_ok (F : Flat g) (lo : 17179869184 ≤ r)
    (near : r+1024 ≤ p) (hi : p+l < 2^41) (hr : r < 2^40)
    (a : wd g ptr = some (.ofNat r)) (zero : block g cZero = Dg.zero)
    (atP : wd g Consent.cAt = some (.ofNat p)) (bytes : wd g cLeft = some (.ofNat l))
    (pos : l ≠ 0) (state : Partial (row g r) salt xs ss)
    (h : itemsLoop.eval S functions n d g = .ok m) :
    Keeps (batchW r) g m ∧ ∃ ys ts, Stream g p l ys ts ∧ Partial (row m r) salt (xs++ys) (ss++ts) := by
  induction n generalizing g p l xs ss with
  | zero => cases h
  | succ n ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      obtain ⟨v,body,tail⟩ := loopSplit h
      obtain ⟨W,step⟩ := one_item F lo near hi hr a zero atP bytes body
      have a' := (W.wd F (by decide) (by unfold batchW writes; frames_ok)).trans a
      have z' := (keepB W F (by decide) (by unfold batchW writes; frames_ok)).trans zero
      rcases step with ⟨k, positive, bound, space, tag, count, at', left, result⟩ |
          ⟨tag, left, space, at', one, total, root, result⟩
      · let zs := blocks g (p+2) k
        have st : Partial (row v r) salt (xs++zs) ss := by
          rw [result]; exact state.push zs (by unfold zs; rw [blocks_length]; exact bound)
        have test := countTest (by omega) left
        rcases tail with ⟨t,loop⟩ | ⟨t,eq⟩
        · rw [test, Option.some.injEq, decide_eq_true_eq] at t
          obtain ⟨K,ys,ts,stream,valid⟩ := ih W.flat (by omega) (by omega) a' z' at' left t st loop
          have read := from_entry F W (by
            simp [batchW, writes, show cTag = 12884904352 from rfl, show cValue = 12884904360 from rfl,
              show Consent.cAt = 12884904320 from rfl, show lanes = 12884903088 from rfl,
              show di = 416 from rfl, show le_ = 592 from rfl] <;> omega) (by omega) stream
          refine ⟨W.trans K, zs++ys, ts, ?_, by rw [← List.append_assoc]; exact valid⟩
          have parsed := Stream.shown tag count positive read
          rw [show 2+32*k+(l-(1+32*k)) = l+1 by omega] at parsed
          exact parsed
        · subst m
          rw [test] at t
          have e : l-(1+32*k) = 0 := by simpa using t
          refine ⟨W, zs, [], ?_, by rw [List.append_nil]; exact st⟩
          have parsed := Stream.shown tag count positive (.empty _)
          rw [List.append_nil, show 2+32*k+0 = l+1 by omega] at parsed
          exact parsed
      · have test := countTest (by omega) left
        rcases tail with ⟨t,loop⟩ | ⟨t,eq⟩
        · rw [test, Option.some.injEq, decide_eq_true_eq] at t
          have nz := not_done W.flat lo (by omega) (by omega) hr a' z' at' left t loop
          rw [result] at nz
          exact absurd rfl nz
        · subst m
          rw [test] at t
          have e : l-320 = 0 := by simpa using t
          obtain ⟨nil,st⟩ := state.close _ (blocks_length _ _ _) one total root
          refine ⟨W, [], blocks g (p+1) 10, ?_, ?_⟩
          · rw [show l+1 = 321 by omega]; exact .path tag
          · rw [result, nil, List.nil_append,List.append_nil]; exact st

private theorem clear_ok (F : Flat g) (hp : p+32 < 2^42)
    (h : (zero 32 (lit p)).eval S functions (n+1) d g = .ok m) :
    Keeps [(p,32)] g m ∧ block m p = Dg.zero := by
  have sh : Shares (fun _ => false) functions statements := by intro _ hi; cases hi
  have ok := inl_ok sh (n+1) 0 (zero 32 (lit p)) (s' := zero 32 (lit p)) rfl (Nat.le_refl d) h
  obtain ⟨z,K⟩ := zeros_ok hp F ok
  exact ⟨K,dgAt4_of (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))⟩

private theorem payer_ok (h : Consent.ofPayer.eval S functions (n+1) d g = .ok m) : m = g := by
  obtain ⟨u,test,t₁⟩ := all_ok h
  obtain ⟨_,eq⟩ := must_ok test; subst u
  obtain ⟨v,sig_,t₂⟩ := all_ok t₁
  obtain ⟨_,eq⟩ := must_ok sig_; subst v
  obtain ⟨w,run,s⟩ := all_ok t₂
  obtain ⟨u,own,t⟩ := all_ok run
  obtain ⟨eq,_⟩ := Equal32.of_same own; subst u
  obtain ⟨v,len,magic⟩ := all_ok t
  obtain ⟨_,eq⟩ := must_ok len; subst v
  obtain ⟨_,eq⟩ := must_ok magic; subst w
  exact (Equal32.of_same s).1

variable {A L : Nat → Nat} {g₀ : GuestMem} {c : Nat}

private def itemStart := [(cZero,32),(Consent.cAt,16)]

private theorem item_start (F : Flat g) (data : wd g dataAt = some (.ofNat D))
    (len : wd g lenAt = some (.ofNat (l+1)))
    (h : (Stm.all (Consent.items.list.take 5)).eval S functions (n+1) d g = .ok m) :
    Keeps itemStart g m ∧ block m cZero = Dg.zero ∧
    wd m Consent.cAt = some (.ofNat (D+1)) ∧ wd m cLeft = some (.ofNat l) := by
  obtain ⟨u,payer,t₁⟩ := all_ok h
  have eq := payer_ok payer; subst u
  obtain ⟨v,kind,t₂⟩ := all_ok t₁
  obtain ⟨_,eq⟩ := must_ok kind; subst v
  obtain ⟨x,clear,t₃⟩ := all_ok t₂
  obtain ⟨y,inc,dec⟩ := all_ok t₃
  obtain ⟨K,z⟩ := clear_ok F (by decide) clear
  obtain ⟨_,e₁,w₁,J⟩ := put_word (by decide) K.flat inc
  change ((at_ dataAt).val x).bind (fun a => some (a + .ofNat 1)) = _ at e₁
  rw [at_val, K.wd F (by decide) (by decide), data, Option.bind_some, ofNat_add] at e₁
  cases e₁
  obtain ⟨_,e₂,w₂,M⟩ := put_word (by decide) J.flat dec
  change ((at_ lenAt).val y).bind (fun a => some (a - 1)) = _ at e₂
  rw [at_val, J.wd K.flat (by decide) (by decide), K.wd F (by decide) (by decide),
    len, Option.bind_some] at e₂
  cases e₂
  have W : Keeps [(Consent.cAt,16)] x m := (J.widen (by decide)).trans (M.widen (by decide))
  exact ⟨(K.widen (by decide)).trans (W.widen (by decide)),
    (keepB W K.flat (by decide) (by decide)).trans z,
    (M.wd J.flat (by decide) (by decide)).trans w₁,
    w₂.trans (congrArg some (asNat (a := l+1) (b := 1) rfl rfl (by omega)))⟩

private theorem input_bounds {D l : Nat} (lo : input + 16 ≤ D) (hi : D + (l+1) < 2^40) :
    (∀ y ∈ [(heap,32768)], y.1+y.2 ≤ D+1) ∧ D+1+l < 2^41 := by
  constructor
  · intro y hy
    cases List.mem_singleton.mp hy
    exact Nat.le_trans (show heap + 32768 ≤ input by decide)
      (Nat.le_trans (Nat.le_add_right input 16) (Nat.le_trans lo (Nat.le_succ D)))
  · omega

/-- Read the packet from entry memory, including the terminal path when
present. The prior values and the new ones advance one shared run. -/
theorem items_ok (F : Flat g₀) (B : Began g₀ g 2 A L D (l+1))
    (state : Partial (row g₀ (A 1)) salt xs ss)
    (h : Consent.items.eval S functions (n+1) d g = .ok m) :
    wd m tagAt = wd g tagAt ∧
    ∃ ys ts, Stream g₀ (D+1) l ys ts ∧ Partial (row m (A 1)) salt (xs++ys) (ss++ts) := by
  obtain ⟨u,init,tail⟩ := all_split (a := Consent.items.list.take 5) (b := Consent.items.list.drop 5)
    rfl rfl h
  obtain ⟨K,z,ptr',bytes⟩ := item_start B.flat B.walked.data B.walked.long init
  have W : Keeps [(heap,32768)] g₀ u := (B.kept.widen (by decide)).trans (K.widen (by decide))
  obtain ⟨lo,near,hi⟩ := Crossing.acct_in B.walked (i := 1) (by decide)
  have lo' : 17179869184 ≤ A 1 := lo
  have hr : A 1 < 2^40 := by omega
  have eq := keepRow W F hr (off_heap lo)
  have tag := K.wd B.flat (p := tagAt) (by decide) (by decide)
  have active : Partial (row u (A 1)) salt xs ss := eq.symm ▸ state
  rcases unless_ok tail with ⟨t,e⟩ | ⟨t,loop⟩
  · subst m
    obtain ⟨_, y, v⟩ := eq_held t
    cases v
    rw [at_val, bytes, Option.some.injEq, ← UInt64.toNat_inj, lit_toNat (by omega)] at y
    have e : l = 0 := y
    subst l
    exact ⟨tag, [], [], .empty _, by simpa using active⟩
  · obtain ⟨_,_,y,v,ne⟩ := eq_false t
    cases v
    rw [at_val,bytes] at y
    cases y
    have nz : l ≠ 0 := by intro h; subst l; exact ne rfl
    have a := (K.wd B.flat (by decide) (by decide)).trans (B.walked.walk.table 1 (by decide))
    obtain ⟨J,ys,ts,stream,result⟩ := loop_ok K.flat lo' (by omega) (by omega) hr a z ptr' bytes nz active loop
    obtain ⟨disjoint, high⟩ := input_bounds B.walked.low B.walked.high
    exact ⟨(J.wd K.flat (by decide) (by unfold batchW writes; frames_ok)).trans tag, ys, ts,
      from_entry F W disjoint high stream, result⟩

private theorem Stream.has_bytes (packet : Stream g p l xs ss)
    (path : ss.length = 10) : 0 < l := by
  cases packet with
  | empty => simp at path
  | shown => omega
  | path => decide

/-- This call finishes an unfinished run. It reads the ten path words
from this packet. An empty packet or an already finished run cannot
supply this transition. -/
theorem items_complete (F : Flat g₀) (B : Began g₀ g 2 A L D (l+1))
    (state : Partial (row g₀ (A 1)) salt xs ss)
    (active : (row g₀ (A 1)).left ≠ 0)
    (h : Consent.items.eval S functions (n+1) d g = .ok m)
    (finished : (row m (A 1)).left = 0)
    (index : (row m (A 1)).index = .ofNat Consent.lastKey) :
    0 < l ∧ ∃ ys ts, Stream g₀ (D+1) l ys ts ∧ ts.length = 10 ∧
      CrossRoot.checkOpening turbo (row m (A 1)).key (row m (A 1)).index.toBitVec
        (row m (A 1)).msg ⟨salt, xs++ys⟩ ts = true := by
  obtain ⟨_,ys,ts,packet,next⟩ := items_ok F B state h
  have nil : ss = [] := (state.2.resolve_right fun done => active done.1).1
  rw [nil,List.nil_append] at next
  have len : ts.length = 10 := (next.2.resolve_left fun pending => pending.2.2 finished).2.2.1
  exact ⟨packet.has_bytes len, ys,ts,packet,len,next.check finished index⟩

/-- An accepted instruction with byte 43 at the walked data address
executes the items handler on the original account layout. -/
theorem accepted_items {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v)
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m c A L D l) (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat Consent.opItems)) :
    ∃ g n u, Began vm.mem g c A L D l ∧ Consent.items.eval S functions (n + 1) 1 g = .ok u := by
  have run := accepted_means b hS entry e
  cases k with
  | zero => cases run
  | succ k =>
    have nd : (handlers.map (·.1)).Nodup := by decide
    have sm : ∀ x ∈ handlers, x.1 < 256 := fun x hx => of_decide_eq_true (List.all_eq_true.mp
      (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)
    obtain ⟨m₀, g, tag, F, h₀, read, K, -, x, hx, rfl, u, r, -⟩ :=
      table_runs (fs := functions) (hs := handlers) (first := fHandlers)
        (fun j x hx => by rw [Nat.zero_add]; exact fn_handler hx) nd sm flat run
    obtain rfl := Stm.eval_one h₀ walk
    obtain ⟨_, _, _, _, _, K₀, -⟩ := walked flat h₀
    have := layout.low
    have := layout.high
    rw [w1, ixd, ld_at layout.data, off_zero, UInt64.add_zero,
      input_same flat K₀ (by omega) (by omega), opcode] at read
    obtain rfl : x = (Consent.opItems, Consent.items) := handler_unique nd sm hx (by simp [handlers]) (Option.some.inj read.symm)
    have t : tagAt = heap + 1176 := rfl
    have start : Began vm.mem g c A L D l :=
      ⟨F, layout.keeps K₀.flat K (by intro y hy; cases List.mem_singleton.1 hy; simp only [t, heap, input]; omega),
        K₀.trans (K.widen fun y hy => by cases List.mem_singleton.1 hy; exact ⟨_, List.mem_singleton_self _, by simp only [t]; omega⟩)⟩
    cases k with
    | zero => cases r
    | succ n => exact ⟨g, n, u, start, r⟩

/-- Every accepted consent item call extends the history by a stream
decoded from the original data at the account walk's data pointer. -/
theorem accepted_packet {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v)
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m 2 A L D (l+1))
    (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat Consent.opItems))
    (state : Partial (row vm.mem (A 1)) salt xs ss) :
    ∃ g n u ys ts, Began vm.mem g 2 A L D (l+1) ∧
      Consent.items.eval S functions (n+1) 1 g = .ok u ∧
      Stream vm.mem (D+1) l ys ts ∧ Partial (row u (A 1)) salt (xs++ys) (ss++ts) := by
  obtain ⟨g,n,u,B,h⟩ := accepted_items b hS entry flat e walk layout opcode
  obtain ⟨_,ys,ts,packet,next⟩ := items_ok flat B state h
  exact ⟨g,n,u,ys,ts,B,h,packet,next⟩

#assert_std_axioms initial_start beginPartial Partial.check items_ok items_complete accepted_items accepted_packet

end SolanaLift.Shown.EscapeItem.PortOut.History
