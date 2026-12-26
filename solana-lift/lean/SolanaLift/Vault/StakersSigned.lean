-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersRule

/-!
# Who signed a certificate, one after another

The loop of `certify` over the signatures of an instruction (`signer_`). After `i` of them (`Counted`): each is all in that instruction, over the statement in the data, by the key of the next account, which is a staker of the
vault; the keys ascend; and `kSigned` is the sum of what those stakers weighed when the epoch of the table began, those that are convicted counting for nothing (`counts`).

Everything is said of the accounts as they were when the loop began: it writes the heap alone.
-/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit SealedQueue PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault.Crossing (sf)

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g m m' : GuestMem}

/-! ## The input is what it was -/

/-- Writes to the heap alone. -/
def Low (W : List (Nat × Nat)) : Prop := ∀ x ∈ W, x.1 + x.2 ≤ input
instance (W : List (Nat × Nat)) : Decidable (Low W) := inferInstanceAs (Decidable (∀ x ∈ W, _))

theorem Low.off {W : List (Nat × Nat)} (h : Low W) {q k : Nat} (hq : input ≤ q) : Off W q k := fun x hx => by have := h x hx; omega

theorem in_load {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {q : Nat} (hq : input ≤ q ∧ q < 2 ^ 42) (w : MemWidth) : m.load w (.ofNat q) = g.load w (.ofNat q) :=
  K.load F (by rw [lit_toNat (by omega)]; exact h.off hq.1)

theorem in_word {W : List (Nat × Nat)} (K : Keeps W g m) (h : Low W) {q : UInt64} (hq : input ≤ q.toNat ∧ q.toNat < 2 ^ 43) : wAt m q = wAt g q := by
  have := K.bytes (a := q) (n := 8) (h.off hq.1) (by omega)
  rw [bytes_word, bytes_word] at this; exact leB_inj this

theorem in_dg {W : List (Nat × Nat)} (K : Keeps W g m) (h : Low W) {q : Nat} (hq : input ≤ q ∧ q < 2 ^ 42) : dgOf m (.ofNat q) = dgOf g (.ofNat q) :=
  K.dg (by rw [lit_toNat (by omega)]; exact h.off hq.1) (by rw [lit_toNat (by omega)]; omega)

theorem in_key {W : List (Nat × Nat)} (K : Keeps W g m) (h : Low W) {q : Nat} (hq : input ≤ q ∧ q < 2 ^ 42) : keyAt m q = keyAt g q := by
  have w : ∀ o, o < 64 → wAt m (.ofNat (q + o)) = wAt g (.ofNat (q + o)) := fun o ho => in_word K h (by rw [lit_toNat (by omega)]; omega)
  have w0 := w 0 (by decide)
  rw [Nat.add_zero] at w0
  unfold keyAt; rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

theorem in_staker {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {v p a : Nat} (hv : input ≤ v ∧ v < 2 ^ 41) (hp : input ≤ p ∧ p < 2 ^ 41) (ha : input ≤ a ∧ a < 2 ^ 41) (is : IsStaker S m v p a) : IsStaker S g v p a := by
  have ak : aKey = 8 := rfl
  have ao : aOwner = 40 := rfl
  have al : aLen = 80 := rfl
  have sk : sf sKey = 96 := rfl
  have s0 : sf 0 = 88 := rfl
  have w : ∀ {q : Nat}, input ≤ q → q < 2 ^ 42 → wd m q = wd g q := fun a b => in_load K F h ⟨a, b⟩ .b8
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := is.own j hj
    exact ⟨x, by rw [← w (by omega) (by omega)]; exact h1, by rw [← w (by omega) (by omega)]; exact h2⟩
  · rw [← w (by omega) (by omega)]; exact is.len
  · rw [← w (by omega) (by omega)]; exact is.tag
  · have := is.place
    rwa [in_dg K h (by omega), in_dg K h (by omega), in_dg K h (by omega), in_dg K h (by omega)] at this

/-- What the signature of the staker with the account at `a` counts for by the table of epoch `e`. -/
noncomputable def counts (g : GuestMem) (e : UInt64) (a : Nat) : Nat := open Classical in if isConvicted g a then 0 else (weightAt g a e).toNat

theorem in_convicted {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {a : Nat} (ha : input ≤ a ∧ a < 2 ^ 41) : isConvicted m a ↔ isConvicted g a := by
  have : sf sConvicted = 220 := rfl
  unfold isConvicted; rw [in_load K F h (by omega)]

theorem in_weight {W : List (Nat × Nat)} (K : Keeps W g m) (h : Low W) {a : Nat} (ha : input ≤ a ∧ a < 2 ^ 41) (e : UInt64) : weightAt m a e = weightAt g a e := by
  have c1 : sf sBegun = 277 := rfl
  have c2 : sf sBehind = 269 := rfl
  have c3 : sf sBonded = 192 := rfl
  have c4 : sf sWeights = 285 := rfl
  have w : ∀ {o : Nat}, o < 1024 → fw m a o = fw g a o := fun {o} ho => in_word K h (by rw [lit_toNat (by have : sf o = 88 + o := rfl; omega)]; have : sf o = 88 + o := rfl; omega)
  have low : (e &&& 3).toNat ≤ 3 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
  have sh : ((e &&& 3) <<< 3).toNat = 8 * (e &&& 3).toNat := by rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  have ad : (UInt64.ofNat (a + sf sWeights) + ((e &&& 3) <<< 3)).toNat = a + 285 + 8 * (e &&& 3).toNat := by rw [UInt64.toNat_add, lit_toNat (by omega), sh]; omega
  unfold weightAt weightNow
  rw [w (by decide), w (by decide), w (by decide), in_word K h (by rw [ad]; omega)]

theorem in_counts {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) (h : Low W) {a : Nat} (ha : input ≤ a ∧ a < 2 ^ 41) (e : UInt64) : counts m e a = counts g e a := by
  unfold counts; rw [in_weight K h ha e]
  by_cases c : isConvicted g a
  · rw [ite_eq_left c, ite_eq_left ((in_convicted K F h ha).2 c)]
  · rw [ite_eq_right c, ite_eq_right fun x => c ((in_convicted K F h ha).1 x)]

/-! ## One signature of an instruction -/

/-- A field of the entry at `e` of the list of signatures: which instruction, or where in it. -/
def entryWord (g : GuestMem) (e k : Nat) : Nat := ((g.load .b2 (.ofNat (e + 2 * k))).getD 0).toNat

/-- **The signature whose entry is at `e`** of the instruction with its data at `w`, is all in that instruction, by the key in the account at `a` and over the bytes at `f`. That it is a signature of those the runtime has
checked: a transaction with one that is none is not carried out. -/
structure SignedBy (g : GuestMem) (w len e a f : Nat) : Prop where
  here : entryWord g e 1 = 0xffff ∧ entryWord g e 3 = 0xffff ∧ entryWord g e 6 = 0xffff
  bounds : entryWord g e 2 + 32 ≤ len ∧ entryWord g e 4 + entryWord g e 5 ≤ len
  key : dgOf g (.ofNat (w + entryWord g e 2)) = dgOf g (.ofNat (a + sf sKey))
  long : entryWord g e 5 = finalLen
  said : bytesAt g (.ofNat (w + entryWord g e 4)) finalLen = bytesAt g (.ofNat f) finalLen

theorem b2_small (F : Flat g) {a x : UInt64} (h : g.load .b2 a = some x) : x.toNat < 65536 := by
  rw [(load_some F h).2]
  show (UInt16.toUInt64 _).toNat < _
  rw [UInt16.toNat_toUInt64]
  exact UInt16.toNat_lt _

/-! ## The loop -/

/-- All that the loop writes. -/
def signW : List (Nat × Nat) := [(slices, 192), (names, 8), (pdaAt, 32), (bumpAt, 1), (kRecord, 8), (kAcc, 8), (kLess, 8), (kPrev, 8), (kWeight, 8), (kSigned, 8), (wEntry, 8), (wI, 8)]
theorem signW_low : Low signW := by decide

/-- What the loop reads and does not write: the vault, the program's address, the data, the table of accounts, the signatures' instruction and the epoch. -/
structure Laid (g : GuestMem) (c : Nat) (A : Nat → Nat) (v p D w len : Nat) (e : UInt64) : Prop where
  flat : Flat g
  few : c ≤ 32
  count : wd g countAt = some (.ofNat c)
  table : ∀ i, i < c → wd g (table + 8 * i) = some (.ofNat (A i))
  accounts : ∀ i, i < c → input ≤ A i ∧ A i < 2 ^ 40
  vault : wd g kVault = some (.ofNat v) ∧ input ≤ v ∧ v < 2 ^ 41
  program : wd g idAt = some (.ofNat p) ∧ input ≤ p ∧ p < 2 ^ 41
  data : wd g dataAt = some (.ofNat D) ∧ input ≤ D ∧ D < 2 ^ 41
  sigs : wd g wData = some (.ofNat w) ∧ wd g wLen = some (.ofNat len) ∧ len < 65536 ∧ input ≤ w ∧ w < 2 ^ 41
  epoch : wd g kTable = some e

/-- After `i` signatures. -/
structure Counted (S : Runtime) (g m : GuestMem) (c : Nat) (A : Nat → Nat) (v p D w len : Nat) (e : UInt64) (i : Nat) : Prop where
  keeps : Keeps signW g m
  num : wd m wI = some (.ofNat i)
  entry : wd m wEntry = some (.ofNat (w + 2 + 14 * i))
  room : i = 0 ∨ i + 1 < c
  signed : ∃ s, wd m kSigned = some s ∧ s.toNat = ((List.range i).map fun j => counts g e (A (j + 2))).sum
  prev : wd m kPrev = some (if i = 0 then 0 else .ofNat (A (i + 1) + sf sKey))
  each : ∀ j, j < i → IsStaker S g v p (A (j + 2)) ∧ SignedBy g w len (w + 2 + 14 * j) (A (j + 2)) (D + 2)
  ascend : ∀ j, j + 1 < i → keyAt g (A (j + 2) + sf sKey) < keyAt g (A (j + 3) + sf sKey)

/-- What is read at a sum of a pointer and a word. -/
theorem sum_ld {a b : E} {u : GuestMem} {w o : Nat} {x : UInt64} (h1 : a.val u = some (.ofNat w)) (h2 : b.val u = some x) (ho : o < 32768) (wi : MemWidth) : (E.ld wi (a + b) o).val u = u.load wi (.ofNat (w + x.toNat + o)) := by
  have e : (a + b).val u = some (.ofNat (w + x.toNat)) := by
    have := val2 (op := .add) h1 h2
    rw [← ofNat_add, UInt64.ofNat_toNat]; exact this
  show ((a + b).val u).bind (fun y => u.load wi (y + off (.ofNat o))) = _
  rw [e, Option.bind_some, ofNat_off _ ho]

/-- Bytes are the same where words are. -/
theorem bytes_same {a b : Nat} : ∀ k, (∀ i, i < k → wAt g (.ofNat (a + 8 * i)) = wAt g (.ofNat (b + 8 * i))) → bytesAt g (.ofNat a) (8 * k) = bytesAt g (.ofNat b) (8 * k)
  | 0, _ => rfl
  | k + 1, h => by
    rw [Nat.mul_succ, bytes_add, bytes_add, bytes_same k fun i hi => h i (by omega), bytes_word, bytes_word, ofNat_add, ofNat_add, h k (by omega)]

theorem dg_same {a b : Nat} (h : ∀ i, i < 4 → wAt g (.ofNat (a + 8 * i)) = wAt g (.ofNat (b + 8 * i))) : dgOf g (.ofNat a) = dgOf g (.ofNat b) :=
  Life.dg4_congr fun i hi => by rw [ofNat_add, ofNat_add]; exact h i hi

theorem signer_text : signer_ = .all [
    must 127 (Kit.eq (sigWord 1) 0xffff), must 127 (Kit.eq (sigWord 3) 0xffff), must 127 (Kit.eq (sigWord 6) 0xffff),
    must 128 (Kit.le (sigWord 2 + 32) (at_ wLen)), must 128 (Kit.le (sigWord 4 + sigWord 5) (at_ wLen)),
    must 764 (Kit.eq (sigWord 5) (lit finalLen)), same 765 finalLen (at_ wData + sigWord 4) ixd 0 2,
    must 766 (Kit.lt (at_ wI + 2) (at_ countAt)), put kRecord (w8 (lit table + .bin .lsh (at_ wI + 2) 3)), put kAcc rec_ ++ .call fStaker, same 767 32 (at_ wData + sigWord 2) rec_ 0 (sf sKey),
    .unless (Kit.eq (at_ kPrev) 0) ascends, put kPrev (rec_ + lit (sf sKey)),
    weightThen, must 768 (Kit.le (at_ kWeight) (.lit 0xffffffffffffffff - at_ kSigned)), put kSigned (at_ kSigned + at_ kWeight), put wEntry (at_ wEntry + 14), put wI (at_ wI + 1)] := rfl

variable {c v p D w len i : Nat} {A : Nat → Nat} {e : UInt64}

set_option maxHeartbeats 1000000 in
/-- **One signature more.** -/
theorem signed_one (T : Tidy S) (hf : fs[fStaker]? = some stakerF) (L : Laid g c A v p D w len e) (I : Counted S g m c A v p D w len e i) (h : signer_.eval S fs (n + 1) d m = .ok m') :
    i + 2 < c ∧ Counted S g m' c A v p D w len e (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have sk : sf sKey = 96 := rfl
  have F := I.keeps.flat
  have few := L.few
  have low := signW_low
  have lenb := L.sigs.2.2.1
  have hiw := L.sigs.2.2.2; have hiD := L.data.2
  have small : i ≤ 32 := by rcases I.room with r | r <;> omega
  -- Words that no step so far has written.
  have at_m : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → Off signW q 8 → wd g q = some x → wd m q = some x := fun hq o e => (I.keeps.wd L.flat (by omega) o).trans e
  have mw := at_m (q := wData) (by decide) (by decide) L.sigs.1
  have ml := at_m (q := wLen) (by decide) (by decide) L.sigs.2.1
  have mD := at_m (q := dataAt) (by decide) (by decide) L.data.1
  have mc := at_m (q := countAt) (by decide) (by decide) L.count
  have mv := at_m (q := kVault) (by decide) (by decide) L.vault.1
  have mp := at_m (q := idAt) (by decide) (by decide) L.program.1
  have me := at_m (q := kTable) (by decide) (by decide) L.epoch
  -- A field of the entry, in any memory with the same entry pointer.
  have sig : ∀ {u : GuestMem} {W : List (Nat × Nat)}, Keeps W m u → Low W → wd u wEntry = some (.ofNat (w + 2 + 14 * i)) → ∀ {k : Nat} {x : UInt64}, k < 7 → (sigWord k).val u = some x → x.toNat = entryWord g (w + 2 + 14 * i) k ∧ x.toNat < 65536 :=
    fun {u W} K lw en {k x} hk hx => by
      have hx : (E.ld .b2 (at_ wEntry) (2 * k)).val u = some x := hx
      rw [ld_at en, ofNat_off _ (by omega), in_load K F lw (by omega), in_load I.keeps L.flat low (by omega)] at hx
      exact ⟨by unfold entryWord; rw [hx]; rfl, b2_small L.flat hx⟩
  rw [signer_text] at h
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t1, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t3, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t6, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tb2, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tb4, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t5, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, text⟩ := same_held (pieces finalLen) h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨tc, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have word_is : ∀ {k : Nat} {q : UInt64}, k < 7 → (Kit.eq (sigWord k) (.lit q)).val m = some true → entryWord g (w + 2 + 14 * i) k = q.toNat := fun hk t => by
    obtain ⟨x, a1, a2⟩ := eq_held t
    cases a2
    exact (sig (.refl (W := []) F) (by decide) I.entry hk a1).1.symm
  have e1 := word_is (k := 1) (by decide) t1
  have e3 := word_is (k := 3) (by decide) t3
  have e6 := word_is (k := 6) (by decide) t6
  have e5 := word_is (k := 5) (by decide) t5
  have bnd2 : entryWord g (w + 2 + 14 * i) 2 + 32 ≤ len := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held tb2
    rw [at_val, ml] at a2; cases a2
    obtain ⟨y2, z2, hy2, hz2, rfl⟩ := E.bin_some a1; cases hz2
    obtain ⟨n2, l2⟩ := sig (.refl (W := []) F) (by decide) I.entry (k := 2) (by decide) hy2
    have le : (y2 + (32 : UInt64)).toNat ≤ (UInt64.ofNat len).toNat := le
    rw [UInt64.toNat_add, n2, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega), lit_toNat (by omega)] at le
    exact le
  have bnd4 : entryWord g (w + 2 + 14 * i) 4 + entryWord g (w + 2 + 14 * i) 5 ≤ len := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held tb4
    rw [at_val, ml] at a2; cases a2
    obtain ⟨y4, y5, hy4, hy5, rfl⟩ := E.bin_some a1
    obtain ⟨n4, l4⟩ := sig (.refl (W := []) F) (by decide) I.entry (k := 4) (by decide) hy4
    obtain ⟨n5, l5⟩ := sig (.refl (W := []) F) (by decide) I.entry (k := 5) (by decide) hy5
    have le : (y4 + y5).toNat ≤ (UInt64.ofNat len).toNat := le
    rw [UInt64.toNat_add, n4, n5, Nat.mod_eq_of_lt (by omega), lit_toNat (by omega)] at le
    exact le
  -- The text that is signed.
  have said : bytesAt g (.ofNat (w + entryWord g (w + 2 + 14 * i) 4)) finalLen = bytesAt g (.ofNat (D + 2)) finalLen := by
    refine bytes_same 15 fun j hj => ?_
    obtain ⟨x, a1, a2⟩ := text .b8 (8 * j) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    have a1' := a1
    simp only [E.val, Option.bind_eq_some_iff] at a1'
    obtain ⟨y, hy, -⟩ := a1'
    obtain ⟨y1, -, hy⟩ := hy
    obtain ⟨y2, hy2, -⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨n4, l4⟩ := sig (.refl (W := []) F) (by decide) I.entry (k := 4) (by decide) hy2
    rw [sum_ld ((at_val m wData).trans mw) hy2 (by omega), n4, in_load I.keeps L.flat low (by omega), Nat.zero_add] at a1
    rw [show ixd = at_ dataAt from rfl, ld_at mD, ofNat_off _ (by omega), in_load I.keeps L.flat low (by omega), ← Nat.add_assoc] at a2
    rw [wAt_load L.flat a1, wAt_load L.flat a2]
  -- There is an account for it.
  have ic : i + 2 < c := by
    obtain ⟨x, y, a1, a2, lt⟩ := lt_held tc
    have := (val2 (op := .add) (b := 2) ((at_val m wI).trans I.num) rfl).symm.trans a1
    rw [at_val, mc] at a2; cases a2
    rw [← Option.some.inj this] at lt
    have q : (Bop.val .add (UInt64.ofNat i) (UInt64.ofNat 2)).toNat = i + 2 := by show (UInt64.ofNat i + UInt64.ofNat 2).toNat = _; rw [ofNat_add, lit_toNat (by omega)]
    rw [q, lit_toNat (by omega)] at lt; exact lt
  refine ⟨ic, ?_⟩
  have ra := L.accounts (i + 2) ic
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨x1, v1, w1, K1⟩ := put_word (by decide) F h1
  obtain rfl : x1 = .ofNat (A (i + 2)) := by
    have two : (at_ wI + 2 : E).val m = some (.ofNat (i + 2)) := by rw [← ofNat_add]; exact val2 (op := .add) (b := 2) ((at_val m wI).trans I.num) rfl
    have pl : (lit table + E.bin .lsh (at_ wI + 2) 3).val m = some (.ofNat (table + 8 * (i + 2))) := by
      rw [← place_at (i + 2) (by omega)]; exact val2 (op := .add) rfl (val2 (op := .lsh) (b := 3) two rfl)
    have v1 : ((lit table + E.bin .lsh (at_ wI + 2) 3).val m).bind (fun y => m.load .b8 (y + off (.ofNat 0))) = some x1 := v1
    rw [pl, Option.bind_some, ofNat_off _ (by decide), Nat.add_zero] at v1
    have t0 : table = 12884901920 := rfl
    have tb := at_m (q := table + 8 * (i + 2)) (by omega) (fun x hx => by
      have : 12884902176 ≤ x.1 := (by decide : ∀ x ∈ signW, 12884902176 ≤ x.1) x hx
      omega) (L.table (i + 2) ic)
    exact (Option.some.inj (tb.symm.trans v1)).symm
  obtain ⟨m3, h2, h⟩ := Res.bind_ok h
  obtain ⟨m2, h2, h3⟩ := Res.bind_ok h2
  obtain ⟨x2, v2, w2, K2⟩ := put_word (by decide) K1.flat h2
  obtain rfl : x2 = .ofNat (A (i + 2)) := by rw [show rec_ = at_ kRecord from rfl, at_val, w1] at v2; exact (Option.some.inj v2).symm
  have K12 : Keeps signW m m2 := (K1.mono (W' := signW) (by decide)).trans (K2.mono (by decide))
  have m2w : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → Off signW q 8 → wd m q = some x → wd m2 q = some x := fun hq o e => (K12.wd F (by omega) o).trans e
  -- It is a staker's.
  obtain ⟨is, K3⟩ : IsStaker S m2 v p (A (i + 2)) ∧ Keeps stakerOuts m2 m3 := by
    change (if d < 63 then match fs[fStaker]? with | some b => b.eval S fs n (d + 1) m2 | none => Res.no else .no) = _ at h3
    rw [hf] at h3
    split at h3
    · cases n with
      | zero => cases h3
      | succ n => exact staker_ok T K2.flat w2 (m2w (by decide) (by decide) mv) (m2w (by decide) (by decide) mp) ⟨ra.1, by omega⟩ L.vault.2 L.program.2 h3
    · cases h3
  have Km3 : Keeps signW m m3 := K12.trans (K3.mono (by decide))
  have K03 : Keeps signW g m3 := I.keeps.trans Km3
  have F3 := K3.flat
  have r3 : wd m3 kRecord = some (.ofNat (A (i + 2))) := (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans w1)
  have w3 : wd m3 wData = some (.ofNat w) := (Km3.wd F (by decide) (by decide)).trans mw
  have en3 : wd m3 wEntry = some (.ofNat (w + 2 + 14 * i)) := (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans I.entry))
  have nu3 : wd m3 wI = some (.ofNat i) := (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans I.num))
  have pr3 : wd m3 kPrev = some (if i = 0 then 0 else .ofNat (A (i + 1) + sf sKey)) := (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans I.prev))
  obtain ⟨s, hs, sum⟩ := I.signed
  have sg3 : wd m3 kSigned = some s := (K3.wd K2.flat (by decide) (by decide)).trans ((K2.wd K1.flat (by decide) (by decide)).trans ((K1.wd F (by decide) (by decide)).trans hs))
  have tb3 : wd m3 kTable = some e := (Km3.wd F (by decide) (by decide)).trans me
  -- Whose key it is by.
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, key⟩ := same_words h1; rw [eu] at h; clear h1 eu
  have key : dgOf g (.ofNat (w + entryWord g (w + 2 + 14 * i) 2)) = dgOf g (.ofNat (A (i + 2) + sf sKey)) := by
    refine dg_same fun j hj => ?_
    obtain ⟨x, a1, a2⟩ := key j hj
    have a1' := a1
    simp only [w8, E.val, Option.bind_eq_some_iff] at a1'
    obtain ⟨y, hy, -⟩ := a1'
    obtain ⟨y1, -, hy⟩ := hy
    obtain ⟨y2, hy2, -⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨n2, l2⟩ := sig Km3 low en3 (k := 2) (by decide) hy2
    rw [show w8 (at_ wData + sigWord 2) (0 + 8 * j) = .ld .b8 (at_ wData + sigWord 2) (0 + 8 * j) from rfl, sum_ld ((at_val m3 wData).trans w3) hy2 (by omega), n2, in_load K03 L.flat low (by omega), Nat.zero_add] at a1
    rw [show w8 rec_ (sf sKey + 8 * j) = .ld .b8 (at_ kRecord) (sf sKey + 8 * j) from rfl, ld_at r3, ofNat_off _ (by omega), in_load K03 L.flat low (by omega), ← Nat.add_assoc] at a2
    rw [wAt_load L.flat a1, wAt_load L.flat a2]
  -- Its place among the keys.
  obtain ⟨m4, h1, h⟩ := Res.bind_ok h
  obtain ⟨K4, up⟩ : Keeps [(kLess, 8)] m3 m4 ∧ (i ≠ 0 → keyAt g (A (i + 1) + sf sKey) < keyAt g (A (i + 2) + sf sKey)) := by
    rcases unless_ok h1 with ⟨t, eu⟩ | ⟨t, h1⟩
    · rw [eu]
      refine ⟨.refl F3, fun nz => ?_⟩
      obtain ⟨x, a1, a2⟩ := eq_held t
      cases a2
      rw [at_val, pr3, ite_eq_right nz] at a1
      have rb := L.accounts (i + 1) (by omega)
      have := congrArg UInt64.toNat (Option.some.inj a1)
      rw [lit_toNat (by omega)] at this
      have z : (UInt64.ofNat 0).toNat = 0 := rfl
      rw [z] at this
      omega
    · have nz : i ≠ 0 := fun z => by
        obtain ⟨x, y, a1, a2, ne⟩ := eq_false t
        cases a2
        rw [at_val, pr3, ite_eq_left z] at a1
        exact ne (Option.some.inj a1).symm
      rw [ite_eq_right nz] at pr3
      have rb := L.accounts (i + 1) (by omega)
      obtain ⟨K, lt⟩ := ascends_ok F3 pr3 r3 ⟨by omega, by omega⟩ ⟨ra.1, by omega⟩ h1
      exact ⟨K, fun _ => by rwa [in_key K03 low (by omega), in_key K03 low (by omega)] at lt⟩
  obtain ⟨m5, h1, h⟩ := Res.bind_ok h
  obtain ⟨x5, v5, w5, K5⟩ := put_word (by decide) K4.flat h1
  have r4 : wd m4 kRecord = some (.ofNat (A (i + 2))) := (K4.wd F3 (by decide) (by decide)).trans r3
  obtain rfl : x5 = .ofNat (A (i + 2) + sf sKey) := by
    have := (val2 (op := .add) (b := lit (sf sKey)) ((at_val m4 kRecord).trans r4) rfl).symm.trans v5
    rw [← ofNat_add]; exact (Option.some.inj this).symm
  have r5 : wd m5 kRecord = some (.ofNat (A (i + 2))) := (K5.wd K4.flat (by decide) (by decide)).trans r4
  have tb5 : wd m5 kTable = some e := (K5.wd K4.flat (by decide) (by decide)).trans ((K4.wd F3 (by decide) (by decide)).trans tb3)
  have K05 : Keeps signW g m5 := (K03.trans (K4.mono (by decide))).trans (K5.mono (by decide))
  -- What it weighs.
  obtain ⟨m6, h1, h⟩ := Res.bind_ok h
  obtain ⟨K6, says⟩ := weight_ok K5.flat r5 ⟨ra.1, by omega⟩ tb5 h1
  obtain ⟨x6, w6, n6⟩ : ∃ x, wd m6 kWeight = some x ∧ x.toNat = counts g e (A (i + 2)) := by
    rw [← in_counts K05 L.flat low (a := A (i + 2)) ⟨ra.1, by omega⟩ e]
    unfold counts
    rcases says with ⟨c, h⟩ | ⟨c, h, -⟩
    · exact ⟨0, h, by rw [ite_eq_left c]; rfl⟩
    · exact ⟨_, h, by rw [ite_eq_right c]⟩
  have back : ∀ {q : Nat} {x : UInt64}, q < 2 ^ 40 → Off [(kLess, 8)] q 8 → Off [(kPrev, 8)] q 8 → Off [(kWeight, 8)] q 8 → wd m3 q = some x → wd m6 q = some x := fun hq o1 o2 o3 e =>
    (K6.wd K5.flat (by omega) o3).trans ((K5.wd K4.flat (by omega) o2).trans ((K4.wd F3 (by omega) o1).trans e))
  have sg6 := back (q := kSigned) (by decide) (by decide) (by decide) (by decide) sg3
  have en6 := back (q := wEntry) (by decide) (by decide) (by decide) (by decide) en3
  have nu6 := back (q := wI) (by decide) (by decide) (by decide) (by decide) nu3
  have pr6 : wd m6 kPrev = some (.ofNat (A (i + 2) + sf sKey)) := (K6.wd K5.flat (by decide) (by decide)).trans w5
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨fits, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  have fits : x6.toNat + s.toNat < 2 ^ 64 := by
    obtain ⟨x, y, a1, a2, le⟩ := le_held fits
    rw [at_val, w6] at a1; cases a1
    have := (val2 (op := .sub) (a := .lit 0xffffffffffffffff) rfl ((at_val m6 kSigned).trans sg6)).symm.trans a2
    rw [← Option.some.inj this] at le
    have top : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
    have := s.toNat_lt
    have q : (Bop.val .sub (0xffffffffffffffff : UInt64) s).toNat = 2 ^ 64 - 1 - s.toNat := toNat_sub (x := 0xffffffffffffffff) (y := s) (by omega)
    omega
  obtain ⟨m7, h1, h⟩ := Res.bind_ok h
  obtain ⟨x7, v7, w7, K7⟩ := put_word (by decide) K6.flat h1
  have n7 : x7.toNat = s.toNat + x6.toNat := by
    have := (val2 (op := .add) ((at_val m6 kSigned).trans sg6) ((at_val m6 kWeight).trans w6)).symm.trans v7
    rw [← Option.some.inj this]
    show (s + x6).toNat = _
    rw [UInt64.toNat_add]; omega
  obtain ⟨m8, h1, h9⟩ := Res.bind_ok h
  obtain ⟨x8, v8, w8, K8⟩ := put_word (by decide) K7.flat h1
  have en7 := (K7.wd K6.flat (p := wEntry) (by decide) (by decide)).trans en6
  obtain rfl : x8 = .ofNat (w + 2 + 14 * (i + 1)) := by
    have := (val2 (op := .add) (b := 14) ((at_val m7 wEntry).trans en7) rfl).symm.trans v8
    rw [← Option.some.inj this]
    show UInt64.ofNat (w + 2 + 14 * i) + UInt64.ofNat 14 = _
    rw [ofNat_add, Nat.mul_succ, ← Nat.add_assoc]
  obtain ⟨x9, v9, w9, K9⟩ := put_word (by decide) K8.flat h9
  have nu8 := (K8.wd K7.flat (p := wI) (by decide) (by decide)).trans ((K7.wd K6.flat (p := wI) (by decide) (by decide)).trans nu6)
  obtain rfl : x9 = .ofNat (i + 1) := by
    have := (val2 (op := .add) (b := 1) ((at_val m8 wI).trans nu8) rfl).symm.trans v9
    rw [← Option.some.inj this]; exact ofNat_add i 1
  refine ⟨((((K05.trans (K6.mono (by decide))).trans (K7.mono (by decide))).trans (K8.mono (by decide))).trans (K9.mono (by decide))), w9, (K9.wd K8.flat (by decide) (by decide)).trans w8, .inr (by omega), ⟨x7, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (K9.wd K8.flat (by decide) (by decide)).trans ((K8.wd K7.flat (by decide) (by decide)).trans w7)
  · rw [n7, sum, n6, List.range_succ, List.map_append, List.sum_append]; simp
  · rw [ite_eq_right (by omega)]
    exact (K9.wd K8.flat (by decide) (by decide)).trans ((K8.wd K7.flat (by decide) (by decide)).trans ((K7.wd K6.flat (by decide) (by decide)).trans pr6))
  · intro j hj
    by_cases ej : j = i
    · subst ej
      exact ⟨in_staker (I.keeps.trans K12) L.flat low L.vault.2 L.program.2 ⟨ra.1, by omega⟩ is, ⟨⟨e1, e3, e6⟩, ⟨bnd2, bnd4⟩, key, e5, said⟩⟩
    · exact I.each j (by omega)
  · intro j hj
    by_cases ej : j + 1 = i
    · subst ej; exact up (by omega)
    · exact I.ascend j (by omega)

/-- **All of them.** -/
theorem signed_all (T : Tidy S) (hf : fs[fStaker]? = some stakerF) (L : Laid g c A v p D w len e) {N : Nat} (hN : N < 2 ^ 32) (many : wd g wCount = some (.ofNat N)) : ∀ (n d i : Nat) {m m' : GuestMem}, i < N →
    Counted S g m c A v p D w len e i → (Stm.loop signer_ (Kit.lt (at_ wI) (at_ wCount))).eval S fs n d m = .ok m' → Counted S g m' c A v p D w len e N
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, m', hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    obtain ⟨-, I'⟩ := signed_one T hf L I h1
    have mn : wd u wCount = some (.ofNat N) := (I'.keeps.wd L.flat (by decide) (by decide)).trans many
    split at h2
    · cases h2
    · rename_i t
      obtain ⟨x, y, a1, a2, lt⟩ := lt_held t
      rw [at_val, I'.num] at a1; rw [at_val, mn] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at lt
      exact signed_all T hf L hN many n d (i + 1) lt I' h2
    · rename_i t
      cases h2
      obtain ⟨x, y, a1, a2, le⟩ := lt_false t
      rw [at_val, I'.num] at a1; rw [at_val, mn] at a2; cases a1; cases a2
      rw [lit_toNat (by omega), lit_toNat (by omega)] at le
      obtain rfl : i + 1 = N := by omega
      exact I'

#assert_std_axioms signed_one signed_all

end
end SolanaLift.Vault.Stakers
