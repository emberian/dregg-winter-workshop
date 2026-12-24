-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Bystanders
import SolanaLift.Vault.Settles

/-!
# A check says what it was told

`Told` is what a settlement takes for granted of the check that it is given: how many exits, their lamports, and the full subtrees over them. Here the program's own writes bring it about.

* `take_tells`: a check that `take` makes was told nothing.
* `flows_tells`: after a call of `flows` it was told what it was told before and the exits in that call's data, one after another (`toldBy`).
* `check_settle_tells`: when it is found whole, it was told what it was told before.
* `CheckLife`: a check's account from `take` on, through any of these calls and whatever leaves its bytes. `check_told`: at each moment of it there are exits that it was told.

`Stm.spots` is where a statement writes when some words of the heap are known, as the one that has the check's place is: at places of the heap, or so far into the check. `Past`: two memories between which
some places were not written, nor anything beyond the check.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## Writes to the heap and into one account -/

/-- A place: in the account, or in the memory. -/
abbrev Spot := Bool × Nat
/-- So many bytes from a place on. -/
abbrev Piece := Spot × Nat

def spotAt (a : Nat) : Spot → Nat
  | (true, o) => a + o
  | (false, o) => o

def rangeAt (a : Nat) (w : Piece) : Nat × Nat := (spotAt a w.1, w.2)

/-- Words of the heap, and the place or the constant that each has. -/
abbrev Known := List (Nat × Spot)

def Known.Holds (ks : Known) (a : Nat) (g : GuestMem) : Prop := ∀ k ∈ ks, wd g k.1 = some (.ofNat (spotAt a k.2))

/-- The place that an expression is, by the words that are known. -/
def _root_.SolanaLift.Vault.E.spot (ks : Known) : E → Option Spot
  | .lit v => some (false, v.toNat)
  | .ld w e o => match w, e, o with
    | .b8, .lit p, 0 => (ks.find? fun k => decide (UInt64.ofNat k.1 = p)).map (·.2)
    | _, _, _ => none
  | .bin op x y => (x.spot ks).bind fun u => (y.spot ks).bind fun v =>
    if v.1 then none else if op = .add then some (u.1, u.2 + v.2) else if u.1 then none else some (false, (op.val (.ofNat u.2) (.ofNat v.2)).toNat)

/-- Where a statement writes, by the words that are known. -/
def _root_.SolanaLift.Vault.Stm.spots (ks : Known) : Stm → Option (List Piece)
  | .skip | .refuse _ => some []
  | .st w e o _ => if o < 32768 then (e.spot ks).map fun x => [((x.1, x.2 + o), size w)] else none
  | .sys name args => if name = sysKeccak then (args[2]?).bind fun e => (e.spot ks).map fun x => [(x, 32)] else none
  | .seq p q => (p.spots ks).bind fun x => (q.spots ks).map (x ++ ·)
  | .unless _ s | .loop s _ => s.spots ks
  | .call f => if f = fPermute then some [((false, lanes), 448)] else none
  | .raw _ => none

/-- The bytes of a check. -/
def checkEnd : Nat := 1160
example : checkEnd = cw checkWords := rfl

/-- In the heap, or in the check. -/
def inside : Piece → Bool
  | ((true, o), n) => decide (o + n ≤ checkEnd)
  | ((false, o), n) => decide (o + n ≤ input)

/-- The two have no byte in common. -/
def apart : Piece → Piece → Bool
  | ((true, o), n), ((true, p), k) => decide (o + n ≤ p ∨ p + k ≤ o)
  | ((false, o), n), ((false, p), k) => decide (o + n ≤ p ∨ p + k ≤ o)
  | ((false, o), n), ((true, _), _) => decide (o + n ≤ input)
  | ((true, _), _), ((false, p), k) => decide (p + k ≤ input)

/-- Writes to `W` leave the places `Z`. -/
def guards (Z W : List Piece) : Bool := W.all fun w => inside w && Z.all fun z => apart z w

/-- The statement leaves the places `Z`, and the words that are known are among them. -/
def _root_.SolanaLift.Vault.Stm.clear (ks : Known) (Z : List Piece) (s : Stm) : Bool := match s.spots ks with
  | some W => (ks.all fun k => decide (((false, k.1), 8) ∈ Z) && decide (k.1 < 2 ^ 40)) && guards Z W
  | none => false

/-- From `g` to `g'` the places `Z` were not written, nor anything beyond the check at `a`. -/
def Past (Z : List Piece) (a : Nat) (g g' : GuestMem) : Prop :=
  ∃ W, Keeps W g g' ∧ (∀ z ∈ Z, Off W (spotAt a z.1) z.2) ∧ ∀ p n, a + checkEnd ≤ p → Off W p n

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g g' m m' u : GuestMem} {a : Nat} {Z : List Piece} {ks : Known}

theorem Past.refl (F : Flat g) : Past Z a g g := ⟨[], .refl F, fun _ _ _ h => by (cases h), fun _ _ _ _ h => by (cases h)⟩
theorem Past.flat (P : Past Z a g g') : Flat g' := P.elim fun _ h => h.1.flat

theorem Past.trans (P : Past Z a g m) (R : Past Z a m g') : Past Z a g g' := by
  obtain ⟨W, k1, o1, f1⟩ := P
  obtain ⟨X, k2, o2, f2⟩ := R
  refine ⟨W ++ X, (k1.mono fun _ h => List.mem_append_left _ h).trans (k2.mono fun _ h => List.mem_append_right _ h), fun z hz w hw => ?_, fun p n h w hw => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact o1 z hz w hw
    · exact o2 z hz w hw
  · rcases List.mem_append.1 hw with hw | hw
    · exact f1 p n h w hw
    · exact f2 p n h w hw

theorem Past.less {Z' : List Piece} (P : Past Z a g g') (h : ∀ z ∈ Z', z ∈ Z) : Past Z' a g g' :=
  P.elim fun W q => ⟨W, q.1, fun z hz => q.2.1 z (h z hz), q.2.2⟩

theorem Keeps.word_at {W : List (Nat × Nat)} (k : Keeps W g g') {p : Nat} (hp : p < 2 ^ 63) (o : Off W p 8) : wAt g' (.ofNat p) = wAt g (.ofNat p) := by
  have := k.bytes (a := .ofNat p) (n := 8) (by rw [lit_toNat (by omega)]; exact o) (by rw [lit_toNat (by omega)]; omega)
  rw [bytes_word, bytes_word] at this; exact leB_inj this

/-- A word of the heap that was not written. -/
theorem Past.low (P : Past Z a g g') (F : Flat g) {o n p : Nat} (z : ((false, o), n) ∈ Z) (h : o ≤ p ∧ p + 8 ≤ o + n ∧ p < 2 ^ 40) : wd g' p = wd g p := by
  obtain ⟨W, k, q, -⟩ := P
  exact k.wd F (by omega) fun w hw => by have : o + n ≤ w.1 ∨ w.1 + w.2 ≤ o := q _ z w hw; omega

/-- A word of the check that was not written. -/
theorem Past.mine (P : Past Z a g g') (F : Flat g) (ha : a < 2 ^ 41) {o n p : Nat} (z : ((true, o), n) ∈ Z) (h : o ≤ p ∧ p + 8 ≤ o + n ∧ p < 2 ^ 40) : wd g' (a + p) = wd g (a + p) := by
  obtain ⟨W, k, q, -⟩ := P
  exact k.wd F (by omega) fun w hw => by have : a + o + n ≤ w.1 ∨ w.1 + w.2 ≤ a + o := q _ z w hw; omega

theorem Past.mine_at (P : Past Z a g g') (ha : a < 2 ^ 41) {o n p : Nat} (z : ((true, o), n) ∈ Z) (h : o ≤ p ∧ p + 8 ≤ o + n ∧ p < 2 ^ 40) : wAt g' (.ofNat (a + p)) = wAt g (.ofNat (a + p)) := by
  obtain ⟨W, k, q, -⟩ := P
  exact Keeps.word_at k (by omega) fun w hw => by have : a + o + n ≤ w.1 ∨ w.1 + w.2 ≤ a + o := q _ z w hw; omega

theorem Past.mine_dg (P : Past Z a g g') (ha : a < 2 ^ 41) {o n p : Nat} (z : ((true, o), n) ∈ Z) (h : o ≤ p ∧ p + 32 ≤ o + n ∧ p < 2 ^ 40) : dgOf g' (.ofNat (a + p)) = dgOf g (.ofNat (a + p)) := by
  obtain ⟨W, k, q, -⟩ := P
  exact k.dg (by rw [lit_toNat (by omega)]; exact fun w hw => by have : a + o + n ≤ w.1 ∨ w.1 + w.2 ≤ a + o := q _ z w hw; omega) (by rw [lit_toNat (by omega)]; omega)

/-- What lies beyond the check. -/
theorem Past.beyond (P : Past Z a g g') (F : Flat g) {w : MemWidth} {p : Nat} (h : a + checkEnd ≤ p ∧ p < 2 ^ 42) : g'.load w (.ofNat p) = g.load w (.ofNat p) := by
  obtain ⟨W, k, -, q⟩ := P
  exact k.load F (by rw [lit_toNat (by omega)]; exact q _ _ h.1)

theorem Past.beyond_at (P : Past Z a g g') {p : Nat} (h : a + checkEnd ≤ p ∧ p < 2 ^ 42) : wAt g' (.ofNat p) = wAt g (.ofNat p) := by
  obtain ⟨W, k, -, q⟩ := P
  exact Keeps.word_at k (by omega) (q _ _ h.1)

theorem Past.beyond_dg (P : Past Z a g g') {p : Nat} (h : a + checkEnd ≤ p ∧ p < 2 ^ 42) : dgOf g' (.ofNat p) = dgOf g (.ofNat p) := by
  obtain ⟨W, k, -, q⟩ := P
  exact k.dg (by rw [lit_toNat (by omega)]; exact q _ _ h.1) (by rw [lit_toNat (by omega)]; omega)

theorem apart_ok (ha : input ≤ a) {z w : Piece} (h : apart z w = true) : spotAt a z.1 + z.2 ≤ spotAt a w.1 ∨ spotAt a w.1 + w.2 ≤ spotAt a z.1 := by
  obtain ⟨⟨t, o⟩, n⟩ := z
  obtain ⟨⟨s, p⟩, k⟩ := w
  cases t <;> cases s <;> simp only [apart, decide_eq_true_eq] at h <;> simp only [spotAt] <;> omega

theorem inside_ok (ha : input ≤ a ∧ a < 2 ^ 41) {w : Piece} (h : inside w = true) : spotAt a w.1 + w.2 < 2 ^ 42 ∧ spotAt a w.1 + w.2 ≤ a + checkEnd := by
  have i0 : input = 17179869184 := rfl
  have c0 : checkEnd = 1160 := rfl
  obtain ⟨⟨s, p⟩, k⟩ := w
  cases s <;> simp only [inside, decide_eq_true_eq] at h <;> simp only [spotAt] <;> omega

theorem past_of (ha : input ≤ a ∧ a < 2 ^ 41) {W : List Piece} (k : Keeps (W.map (rangeAt a)) g g') (h : guards Z W = true) : Past Z a g g' := by
  refine ⟨_, k, fun z hz w hw => ?_, fun p n hp w hw => ?_⟩
  all_goals
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    have := List.all_eq_true.mp h x hx
    simp only [Bool.and_eq_true] at this
  · exact apart_ok ha.1 (List.all_eq_true.mp this.2 z hz)
  · exact .inr (Nat.le_trans (inside_ok ha this.1).2 hp)

theorem Past.known (P : Past Z a g g') (F : Flat g) (kz : ∀ k ∈ ks, ((false, k.1), 8) ∈ Z ∧ k.1 < 2 ^ 40) (h : ks.Holds a g) : ks.Holds a g' := fun k hk =>
  (P.low F (kz k hk).1 ⟨Nat.le_refl _, Nat.le_refl _, (kz k hk).2⟩).trans (h k hk)

theorem spotAt_add (a : Nat) (x : Spot) (o : Nat) : spotAt a (x.1, x.2 + o) = spotAt a x + o := by
  obtain ⟨t, p⟩ := x
  cases t
  · rfl
  · exact (Nat.add_assoc _ _ _).symm

theorem spot_ok (h : ks.Holds a g) : ∀ {e : E} {x : Spot}, e.spot ks = some x → e.val g = some (.ofNat (spotAt a x))
  | .lit v, x, e => by
    cases e
    exact congrArg some (UInt64.ofNat_toNat).symm
  | .ld w e o, x, q => by
    unfold E.spot at q
    split at q
    · rename_i p
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 q
      have e := List.find?_some hk
      have e := of_decide_eq_true (p := UInt64.ofNat k.1 = p) e
      subst e
      exact (at_val g k.1).trans (h k (List.mem_of_find?_eq_some hk))
    · cases q
  | .bin op x y, z, q => by
    simp only [E.spot, Option.bind_eq_some_iff] at q
    obtain ⟨s, hs, v, hv, q⟩ := q
    simp only [E.val, spot_ok h hs, spot_ok h hv, Option.bind_some, Option.map_some]
    obtain ⟨tv, v⟩ := v
    cases tv with
    | true => simp at q
    | false =>
      simp only [Bool.false_eq_true, ite_false] at q
      split at q
      · rename_i e; subst e; cases q
        rw [spotAt_add, ← ofNat_add]; rfl
      · obtain ⟨ts, s⟩ := s
        cases ts with
        | true => simp at q
        | false =>
          simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at q
          subst q
          exact congrArg some (UInt64.ofNat_toNat).symm

theorem vals_get {g : GuestMem} : ∀ {es : List E} {vs : List UInt64}, vals g es = some vs → ∀ {i : Nat} {e : E}, es[i]? = some e → ∃ v, e.val g = some v ∧ vs[i]? = some v
  | [], _, _, i, e, h => by simp at h
  | e :: es, vs, h, i, e', hi => by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, ws, hw, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨x, hx, rfl⟩
    | succ i => simpa using vals_get hw (by simpa using hi)

theorem guards_append {W X : List Piece} (h : guards Z (W ++ X) = true) : guards Z W = true ∧ guards Z X = true := by
  simpa only [guards, List.all_append, Bool.and_eq_true] using h

/-- **All but these places is as it was.** -/
theorem spots_keep (T : Tidy S) (ha : input ≤ a ∧ a < 2 ^ 41) (kz : ∀ k ∈ ks, ((false, k.1), 8) ∈ Z ∧ k.1 < 2 ^ 40) :
    ∀ (n d : Nat) (s : Stm) (W : List Piece), s.spots ks = some W → guards Z W = true → ∀ g g', Flat g → ks.Holds a g → s.eval S statements n d g = .ok g' → Keeps (W.map (rangeAt a)) g g'
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, W, hW, ok, g, g', F, H, h => by
    have again := spots_keep T ha kz n d
    change s.evalWith S statements (Stm.eval S statements n) d g = .ok g' at h
    induction s generalizing W g g' with
    | skip => cases h; exact .refl F
    | refuse => cases h
    | raw => cases hW
    | call f =>
      simp only [Stm.spots] at hW
      split at hW
      · rename_i e; subst e; cases hW
        exact (permute_ok (fs := statements) (fRound := fRound) rfl F (called_ok (n := n) (b := permuteF fRound) rfl h)).2
      · cases hW
    | st w e o v =>
      simp only [Stm.spots] at hW
      split at hW
      · rename_i ho
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hW
        have h := Res.of_ok h
        simp only [spot_ok H hx, Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨y, _, h⟩ := h
        rw [off_nat ho, ofNat_add] at h
        have k := store_keeps F h
        simp only [guards, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
        have := (inside_ok ha ok.1).1
        simp only [spotAt_add] at this
        rw [lit_toNat (by omega), ← spotAt_add] at k
        exact k
      · cases hW
    | sys name args =>
      simp only [Stm.spots] at hW
      split at hW
      · rename_i e; subst e
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
        obtain ⟨e, he, x, hx, rfl⟩ := hW
        have h := Res.of_ok h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨vs, hv, ⟨r, q⟩, hs, h⟩ := h
        dsimp only at h
        split at h
        · cases h
          have k := T sysKeccak vs [(2, 32)] g r _ F rfl hs
          obtain ⟨v, h1, h2⟩ := vals_get hv he
          rw [spot_ok H hx] at h1; cases h1
          simp only [guards, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
          have : spotAt a x + 32 < 2 ^ 42 := (inside_ok ha ok.1).1
          have k : Keeps [((vs.getD 2 0).toNat, 32)] g _ := k
          rw [List.getD_eq_getElem?_getD, h2, Option.getD_some, lit_toNat (by omega)] at k
          exact k
        · cases h
      · cases hW
    | seq p q ihp ihq =>
      simp only [Stm.spots, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      obtain ⟨o1, o2⟩ := guards_append ok
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ihp x hx o1 g m F H h1
      have k2 := ihq y hy o2 m g' k.flat ((past_of ha k o1).known F kz H) h2
      rw [List.map_append]
      exact (k.mono fun w hw => List.mem_append_left _ hw).trans (k2.mono fun w hw => List.mem_append_right _ hw)
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact .refl F
      · exact ih W hW ok g g' F H h
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ih W hW ok g m F H h1
      split at h2
      · cases h2
      · exact k.trans (again (.loop s t) W hW ok m g' k.flat ((past_of ha k ok).known F kz H) h2)
      · cases h2; exact k

theorem clear_ok_ (T : Tidy S) (ha : input ≤ a ∧ a < 2 ^ 41) {n d : Nat} {s : Stm} (h : s.clear ks Z = true) (F : Flat m) (H : ks.Holds a m) (e : s.eval S statements n d m = .ok m') : Past Z a m m' ∧ ks.Holds a m' := by
  unfold Stm.clear at h
  split at h
  · rename_i W hW
    simp only [Bool.and_eq_true] at h
    have kz : ∀ k ∈ ks, ((false, k.1), 8) ∈ Z ∧ k.1 < 2 ^ 40 := fun k hk => by
      have := List.all_eq_true.mp h.1 k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
    have P := past_of ha (spots_keep T ha kz n d s W hW h.2 m m' F H e) h.2
    exact ⟨P, P.known F kz H⟩
  · cases h

theorem runs_past (T : Tidy S) (ha : input ≤ a ∧ a < 2 ^ 41) : ∀ {ss : List Stm} {m : GuestMem}, ss.all (·.clear ks Z) = true → Flat m → ks.Holds a m → Runs S statements ss m m' → Past Z a m m' ∧ ks.Holds a m'
  | [], _, _, F, H, r => by cases r; exact ⟨.refl F, H⟩
  | s :: ss, m, h, F, H, ⟨n, d, u, e, r⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨P, H⟩ := clear_ok_ T ha h.1 F H e
    obtain ⟨R, H⟩ := runs_past T ha h.2 P.flat H r
    exact ⟨P.trans R, H⟩

/-! ## What a check says, when none of that is written -/

/-- The check's length, whose it is, its count and total, the subtrees, and whether it was begun. -/
def toldZ : List Piece := [((true, 80), 8), ((true, 664), 40), ((true, 808), 16), ((true, 824), 288), ((true, 1112), 8)]

theorem Past.told {es : List Exit} (P : Past Z a m m') (F : Flat m) (ha : a < 2 ^ 41) (z : ∀ x ∈ toldZ, x ∈ Z) (E : Told K m a es) : Told K m' a es := by
  have cv : bw bVault = 664 := rfl
  have cs : bw bSeq = 696 := rfl
  have cc : bw bCount = 808 := rfl
  have ct : bw bTotal = 816 := rfl
  have cf : bw bFrontier = 824 := rfl
  refine ⟨E.few, (P.mine F ha (z ((true, 808), 16) (by decide)) (by omega)).trans E.count, ?_, fun i hi od => ?_⟩
  · obtain ⟨x, h, e⟩ := E.total
    exact ⟨x, (P.mine F ha (z ((true, 808), 16) (by decide)) (by omega)).trans h, e⟩
  · rw [P.mine_dg ha (z ((true, 824), 288) (by decide)) (by omega), P.mine_dg ha (z ((true, 664), 40) (by decide)) (by omega), P.mine_at ha (z ((true, 664), 40) (by decide)) (by omega)]
    exact E.front i hi od

/-- **The account at `a` is a check that was told the exits `es`**, and which batch it is of was fixed before the first of them. -/
structure Telling (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a : Nat) (es : List Exit) : Prop where
  told : Told K g a es
  long : ∃ x, wd g (a + aLen) = some x ∧ 8 * checkWords ≤ x.toNat
  begun : es = [] ∨ wd g (a + bw bBegun) = some 1

theorem Past.telling {es : List Exit} (P : Past Z a m m') (F : Flat m) (ha : a < 2 ^ 41) (z : ∀ x ∈ toldZ, x ∈ Z) (E : Telling K m a es) : Telling K m' a es := by
  have cb : bw bBegun = 1112 := rfl
  have cl : aLen = 80 := rfl
  refine ⟨P.told F ha z E.told, ?_, E.begun.imp id fun h => (P.mine F ha (z ((true, 1112), 8) (by decide)) (by omega)).trans h⟩
  obtain ⟨x, h, e⟩ := E.long
  exact ⟨x, (P.mine F ha (z ((true, 80), 8) (by decide)) (by omega)).trans h, e⟩
end

/-! ## Single statements -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat} {g m m' : GuestMem} {a : Nat}

theorem ck_val {w : MemWidth} {o : Nat} (hy : wd m yCheck = some (.ofNat a)) (ho : o < 32768) : (E.ld w check o).val m = m.load w (.ofNat (a + o)) := by
  rw [show check = at_ yCheck from rfl, ld_at hy, off_nat ho, ofNat_add]

theorem ck_read {o : Nat} {x : UInt64} (hy : wd m yCheck = some (.ofNat a)) (ho : o < 32768) (h : (w8 check o).val m = some x) : wd m (a + o) = some x := (ck_val (w := .b8) hy ho).symm.trans h

theorem add_lit {q : GuestMem} {e : E} {x : Nat} (o : Nat) (h : e.val q = some (.ofNat x)) : (E.bin .add e (lit o)).val q = some (.ofNat (x + o)) := by
  show (e.val q).bind (fun a => some (a + UInt64.ofNat o)) = _
  rw [h]; exact congrArg some (ofNat_add x o)

theorem sub_nat {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : UInt64.ofNat x - .ofNat y = .ofNat (x - y) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat hx, lit_toNat (by omega)]; exact h), lit_toNat hx, lit_toNat (by omega), lit_toNat (by omega)]

/-- A word put into the check. -/
theorem st_ck {o : Nat} {e : E} (F : Flat m) (ha : a < 2 ^ 41) (hy : wd m yCheck = some (.ofNat a)) (ho : o < 32768) (h : (Stm.st .b8 check o e).eval S statements (n + 1) d m = .ok m') :
    ∃ v, e.val m = some v ∧ wd m' (a + o) = some v ∧ Keeps [(a + o, 8)] m m' := by
  have h := Res.of_ok h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, v, hv, h⟩ := h
  have hp : (at_ yCheck).val m = some p := hp
  rw [at_val, hy] at hp; cases hp
  rw [off_nat ho, ofNat_add] at h
  have k := store_keeps F h
  rw [lit_toNat (by omega)] at k
  exact ⟨v, hv, store_load F h, k⟩

/-- Four words of the heap to a place after them. -/
theorem copy_dg {e : E} {b p : Nat} (F : Flat m) (hp : p + 32 ≤ b) (hb : b + 32 < 2 ^ 42) (he : ∀ q, Keeps [(b, 32)] m q → e.val q = some (.ofNat b))
    (h : (copy 32 e (lit p) 0 0).eval S statements (n + 1) d m = .ok m') : dgOf m' (.ofNat b) = dgOf m (.ofNat p) ∧ Keeps [(b, 32)] m m' := by
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} (i : Nat), i < 4 → Keeps [(b, 32)] m x → (Stm.st .b8 e (0 + 8 * i) (.ld .b8 (lit p) (0 + 8 * i))).eval S statements (n + 1) d x = .ok y →
      (∃ v, wd m (p + 8 * i) = some v ∧ wd y (b + 8 * i) = some v) ∧ Keeps [(b + 8 * i, 8)] x y := fun {x y} i hi kx e' => by
    have e' := Res.of_ok e'
    simp only [Option.bind_eq_some_iff] at e'
    obtain ⟨q, hq, v, hv, e'⟩ := e'
    rw [he x kx] at hq; cases hq
    rw [off_nat (by omega), ofNat_add, Nat.zero_add] at e'
    have k := store_keeps kx.flat e'
    rw [lit_toNat (by omega)] at k
    have hv : x.load .b8 (.ofNat p + off (.ofNat (0 + 8 * i))) = some v := hv
    rw [off_nat (by omega), ofNat_add, Nat.zero_add] at hv
    refine ⟨⟨v, ?_, store_load kx.flat e'⟩, k⟩
    rw [← kx.wd F (p := p + 8 * i) (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega]; exact hv
  have wide : ∀ {x y : GuestMem} {i : Nat}, i < 4 → Keeps [(b + 8 * i, 8)] x y → Keeps [(b, 32)] x y := fun hi k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  have still : ∀ {x y : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat x → Keeps [(b + 8 * j, 8)] x y → wd y (b + 8 * i) = wd x (b + 8 * i) := fun hi hj ne Fx k =>
    k.wd Fx (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  obtain ⟨⟨v0, s0, t0⟩, k0⟩ := one 0 (by decide) (.refl F) h1
  have K0 := wide (by decide) k0
  obtain ⟨⟨v1, s1, t1⟩, k1⟩ := one 1 (by decide) K0 h2
  have K1 := K0.trans (wide (by decide) k1)
  obtain ⟨⟨v2, s2, t2⟩, k2⟩ := one 2 (by decide) K1 h3
  have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨⟨v3, s3, t3⟩, k3⟩ := one 3 (by decide) K2 h4
  have K3 := K2.trans (wide (by decide) k3)
  refine ⟨?_, K3⟩
  have fin : ∀ i, i < 4 → ∃ v, wd m (p + 8 * i) = some v ∧ wd m' (b + 8 * i) = some v := fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ⟨v0, s0, by rw [still (by decide) (by decide) (by decide) K2.flat k3, still (by decide) (by decide) (by decide) K1.flat k2, still (by decide) (by decide) (by decide) K0.flat k1]; exact t0⟩
    · exact ⟨v1, s1, by rw [still (by decide) (by decide) (by decide) K2.flat k3, still (by decide) (by decide) (by decide) K1.flat k2]; exact t1⟩
    · exact ⟨v2, s2, by rw [still (by decide) (by decide) (by decide) K2.flat k3]; exact t2⟩
    · exact ⟨v3, s3, t3⟩
  refine Life.dg4_congr fun i hi => ?_
  obtain ⟨v, h1, h2⟩ := fin i hi
  rw [ofNat_add, ofNat_add, wAt_load K3.flat h2, wAt_load F h1]

theorem bytes_four (g : GuestMem) (p : UInt64) : bytesAt g p 4 = leB 4 (wAt g p) :=
  List.map_congr_left fun _ hi => (word_byte _ _ (Nat.lt_trans (List.mem_range.1 hi) (by decide))).symm

/-! ## One exit more -/

/-- The exit that the 80 bytes at `p` say. -/
def exitAt (g : GuestMem) (p : Nat) : Exit := ⟨dgOf g (.ofNat p), wAt g (.ofNat (p + 32)), wAt g (.ofNat (p + 40)), dgOf g (.ofNat (p + 48))⟩

def leafStm : Stm := hash (lit yNode) [(lit (nameAt 1), 8), (.bin .add check (lit (bw bVault)), 32), (.bin .add check (lit (bw bSeq)), 8), (.bin .add check (lit (bw bCount)), 4), (at_ yAt, 32),
  (.bin .add (at_ yAt) (lit 32), 8), (.bin .add (at_ yAt) (lit 40), 8), (.bin .add (at_ yAt) (lit 48), 32)]

set_option maxRecDepth 8000 in
theorem leaf_ok (T : Tidy S) (H : Hashes S K) (F : Flat m) (ha : input ≤ a ∧ a < 2 ^ 41) {p c : Nat} (hp : a + checkEnd ≤ p ∧ p + 80 < 2 ^ 41) (hy : wd m yCheck = some (.ofNat a)) (hf : wd m yAt = some (.ofNat p))
    (nm : wd m (nameAt 1) = some (word "SSQEXIT2")) (hc : wd m (a + bw bCount) = some (.ofNat c)) (h : leafStm.eval S statements (n + 1) d m = .ok m') :
    dgOf m' (.ofNat yNode) = K4 K ((exitAt m p).bytes (dgOf m (.ofNat (a + bw bVault))) (wAt m (.ofNat (a + bw bSeq))) (.ofNat c)) ∧ Keeps [(slices, 192), (yNode, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have cv : bw bVault = 664 := rfl
  have cs : bw bSeq = 696 := rfl
  have cc : bw bCount = 808 := rfl
  obtain ⟨u, h1, h2⟩ := Res.bind_ok h
  have ck : ∀ q, Keeps [(slices, 192)] m q → check.val q = some (.ofNat a) := fun q k => by
    rw [show check = at_ yCheck from rfl, at_val, k.wd F (by decide) (by decide)]; exact hy
  have fk : ∀ q, Keeps [(slices, 192)] m q → (at_ yAt).val q = some (.ofNat p) := fun q k => by rw [at_val, k.wd F (by decide) (by decide)]; exact hf
  obtain ⟨k, w, -⟩ := slices_ok (n := n) (d := d) _ 0 [(.ofNat (nameAt 1), 8), (.ofNat (a + bw bVault), 32), (.ofNat (a + bw bSeq), 8), (.ofNat (a + bw bCount), 4), (.ofNat p, 32), (.ofNat (p + 32), 8), (.ofNat (p + 40), 8), (.ofNat (p + 48), 32)]
    rfl (by simp) (fun j x y hx hy' q kq => by
      match j, hx, hy' with
      | 0, hx, hy' => cases hx; cases hy'; exact ⟨rfl, rfl⟩
      | 1, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (ck q kq), rfl⟩
      | 2, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (ck q kq), rfl⟩
      | 3, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (ck q kq), rfl⟩
      | 4, hx, hy' => cases hx; cases hy'; exact ⟨fk q kq, rfl⟩
      | 5, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (fk q kq), rfl⟩
      | 6, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (fk q kq), rfl⟩
      | 7, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (fk q kq), rfl⟩
      | j + 8, hx, hy' => simp at hx) m u (.refl F) h1
  obtain ⟨e, k2⟩ := keccak_ok T H k.flat (out := yNode) (by decide) (fun i x hx => by simpa using w i x hx) (k := 8) rfl h2
  refine ⟨?_, (k.mono (by simp)).trans (k2.mono (by simp))⟩
  have far : ∀ {x j : Nat}, input ≤ x → Off [(slices, 192)] x j := fun hx w hw => by
    cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide) hx)
  have dg : ∀ {x : Nat}, input ≤ x → x < 2 ^ 42 → bytesAt u (.ofNat x) 32 = dgB (dgOf m (.ofNat x)) := fun h1 h2 => by
    rw [bytes_dg, k.dg (by rw [lit_toNat (by omega)]; exact far h1) (by rw [lit_toNat (by omega)]; omega)]
  have wo : ∀ {x : Nat}, input ≤ x → x < 2 ^ 42 → bytesAt u (.ofNat x) 8 = leB 8 (wAt m (.ofNat x)) := fun h1 h2 => by
    rw [bytes_word, Keeps.word_at k (by omega) (far h1)]
  have b1 : bytesAt u (.ofNat (nameAt 1)) 8 = tagB "SSQEXIT2" := by
    rw [bytes_word, wAt_load k.flat (show wd u (nameAt 1) = _ by rw [k.wd F (by decide) (by decide)]; exact nm)]; rfl
  have b4 : bytesAt u (.ofNat (a + bw bCount)) 4 = leB 4 (.ofNat c) := by
    rw [bytes_four, Keeps.word_at k (by omega) (far (by omega)), wAt_load F hc]
  rw [e]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (4 : UInt64).toNat = 4 from rfl, b1, b4, dg (x := a + bw bVault) (by omega) (by omega), wo (x := a + bw bSeq) (by omega) (by omega),
    dg (x := p) (by omega) (by omega), wo (x := p + 32) (by omega) (by omega), wo (x := p + 40) (by omega) (by omega), dg (x := p + 48) (by omega) (by omega)]
  simp only [Exit.bytes, exitAt, List.append_assoc]

/-! ## The subtrees that it ends -/

theorem lev_congr {H : Comp} {f f' : Nat → Dg} : ∀ (l i : Nat), (∀ j, j < (i + 1) * 2 ^ l → f j = f' j) → lev H f l i = lev H f' l i
  | 0, i, h => h i (by simp)
  | l + 1, i, h => by
    have e : (i + 1) * 2 ^ (l + 1) = (2 * i + 2) * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ l) 2, ← Nat.mul_assoc]; congr 1; omega
    have le : (2 * i + 1) * 2 ^ l ≤ (2 * i + 2) * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
    show H _ _ = H _ _
    rw [lev_congr l (2 * i) fun j hj => h j (by omega), lev_congr l (2 * i + 1) fun j hj => h j (by rw [e]; exact hj)]

theorem nine {i : Nat} (h : i ≤ 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega

/-- A level where the new count is even had a subtree before. -/
theorem carry {c i : Nat} (hc : c < 256) (hi : i ≤ 8) (z : (c + 1) % 2 ^ i = 0) (e : (c + 1) / 2 ^ i % 2 = 0) :
    i < 8 ∧ c / 2 ^ i % 2 = 1 ∧ (c + 1) % 2 ^ (i + 1) = 0 ∧ (c + 1) / 2 ^ i / 2 = (c + 1) / 2 ^ (i + 1) ∧ c / 2 ^ (i + 1) = c / 2 ^ i / 2 := by
  rcases nine hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceAdd] at * <;> omega

/-- The first odd level gets the new subtree; those above it stay. -/
theorem rests {c t : Nat} (hc : c < 256) (ht : t ≤ 8) (z : (c + 1) % 2 ^ t = 0) (o : (c + 1) / 2 ^ t % 2 = 1) :
    (c + 1) / 2 ^ t - 1 = c / 2 ^ t ∧ ∀ i, i ≤ 8 → i ≠ t → (c + 1) / 2 ^ i % 2 = 1 → (c + 1) / 2 ^ i = c / 2 ^ i := by
  rcases nine ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at z o ⊢ <;> refine ⟨by omega, fun i hi ne q => ?_⟩ <;>
    rcases nine hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at q ⊢ <;> omega

/-- The words that the handler goes by, and what the check was told. -/
def roundZ : List Piece := [((false, yCheck), 8), ((false, yKind), 8), ((false, yAt), 8), ((false, yLeft), 8)] ++ toldZ

/-- After `i` levels, `c` exits before this one: `yNode` has the subtree that ends with it. -/
structure Climbs (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a c : Nat) (f : Nat → Dg) (i : Nat) : Prop where
  past : Past roundZ a g m
  name : wd m (nameAt 1) = some (word "SSQENOD1")
  level : wd m yI = some (.ofNat i)
  left : wd m yFound = some (.ofNat ((c + 1) / 2 ^ i))
  whole : i ≤ 8 ∧ (c + 1) % 2 ^ i = 0
  node : dgOf m (.ofNat yNode) = lev (nodeH K) f i (c / 2 ^ i)

def climbStm : Stm := .all [slicesOf [(lit (nameAt 1), 8), (frontE (at_ yI), 32), (lit yNode, 32)], .sys sysKeccak [lit slices, 3, lit yNode],
  put yI (at_ yI + 1), put yFound (.bin .rsh (at_ yFound) 1)]

theorem parity {x : Nat} (hx : x < 2 ^ 64) (h : wd m yFound = some (.ofNat x)) :
    (Kit.eq (.bin .and (at_ yFound) 1) 1).val m = some (decide (x % 2 = 1)) ∧ (Kit.eq (.bin .and (at_ yFound) 1) 0).val m = some (decide (x % 2 = 0)) := by
  have e : (E.bin .and (at_ yFound) 1).val m = some (.ofNat (x % 2)) := by
    show ((at_ yFound).val m).bind (fun a => some (a &&& 1)) = _
    rw [at_val, h]
    refine congrArg some (UInt64.toNat_inj.mp ?_)
    rw [UInt64.toNat_and, lit_toNat hx, lit_toNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor
  · show ((E.bin .and (at_ yFound) 1).val m).bind (fun a => some (a == 1)) = _
    rw [e]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with q | q <;> rw [q] <;> rfl
  · show ((E.bin .and (at_ yFound) 1).val m).bind (fun a => some (a == 0)) = _
    rw [e]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with q | q <;> rw [q] <;> rfl

theorem front_val {q : GuestMem} {i : Nat} (hi : i ≤ 8) (hy : wd q yCheck = some (.ofNat a)) (hl : wd q yI = some (.ofNat i)) : (frontE (at_ yI)).val q = some (.ofNat (a + (bw bFrontier + 32 * i))) := by
  show ((((at_ yCheck).val q).bind fun x => some (x + .ofNat (bw bFrontier))).bind fun x => (((at_ yI).val q).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
  rw [at_val, at_val, hy, hl]
  have : UInt64.ofNat i <<< ((5 : UInt64) &&& 63) = .ofNat (32 * i) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
  simp only [Option.bind_some, Option.map_some, this, ofNat_add, Nat.add_assoc]

theorem climb_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 41) (hy : wd g yCheck = some (.ofNat a)) {c i : Nat} {f : Nat → Dg} (hc : c < 256)
    (front : ∀ i, i ≤ 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) (I : Climbs K g m a c f i) (ev : (c + 1) / 2 ^ i % 2 = 0)
    (h : climbStm.eval S statements (n + 1) d m = .ok m') : Climbs K g m' a c f (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have cb : bw bFrontier = 824 := rfl
  obtain ⟨hi, od, z, half, half'⟩ := carry hc I.whole.1 I.whole.2 ev
  have small : (c + 1) / 2 ^ i ≤ 256 := Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have Fm := I.past.flat
  have y0 : wd m yCheck = some (.ofNat a) := (I.past.low F (o := yCheck) (n := 8) (by decide) (by decide)).trans hy
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have hn : (nodeStm (frontE (at_ yI)) (lit yNode) (lit yNode)).eval S statements (n + 1) d m = .ok m2 := by
    have : ((slicesOf [(lit (nameAt 1), 8), (frontE (at_ yI), 32), (lit yNode, 32)]).eval S statements (n + 1) d m).bind (fun g => (Stm.sys sysKeccak [lit slices, 3, lit yNode]).eval S statements (n + 1) d g) = .ok m2 := by
      rw [h1]; exact h2
    exact this
  obtain ⟨e, k⟩ := node_over (pa := a + (bw bFrontier + 32 * i)) (pb := yNode) T H Fm I.name (by decide)
    (fun q k => front_val I.whole.1 ((k.wd Fm (by decide) (by decide)).trans y0) ((k.wd Fm (by decide) (by decide)).trans I.level)) (fun _ _ => rfl) (by omega) (by decide)
    (fun w hw => by cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide) (by omega : input ≤ _))) (by decide) hn
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) k.flat h3
  have hv : v = .ofNat (i + 1) := by
    have : some (UInt64.ofNat i + 1) = some v := by
      rw [← hv]; show _ = ((at_ yI).val m2).bind fun a => some (a + 1)
      rw [at_val, k.wd Fm (by decide) (by decide), I.level]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) k3.flat h4
  have hv : v = .ofNat ((c + 1) / 2 ^ (i + 1)) := by
    have : some (UInt64.ofNat ((c + 1) / 2 ^ i) >>> ((1 : UInt64) &&& 63)) = some v := by
      rw [← hv]; show _ = ((at_ yFound).val m3).bind fun a => some (a >>> ((1 : UInt64) &&& 63))
      rw [at_val, k3.wd k.flat (by decide) (by decide), k.wd Fm (by decide) (by decide), I.left]; rfl
    rw [← Option.some.inj this, ← half]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
  subst hv
  have P1 : Past roundZ a m m2 := past_of ha (W := [((false, slices), 192), ((false, yNode), 32)]) k (by decide +kernel)
  have P2 : Past roundZ a m2 m3 := past_of ha (W := [((false, yI), 8)]) k3 (by decide +kernel)
  have P3 : Past roundZ a m3 m' := past_of ha (W := [((false, yFound), 8)]) k4 (by decide +kernel)
  refine ⟨((I.past.trans P1).trans P2).trans P3, ?_, ?_, w4, ⟨hi, z⟩, ?_⟩
  · rw [k4.wd k3.flat (by decide) (by decide), k3.wd k.flat (by decide) (by decide), k.wd Fm (by decide) (by decide)]; exact I.name
  · rw [k4.wd k3.flat (by decide) (by decide)]; exact w3
  · rw [k4.dg (by decide) (by decide), k3.dg (by decide) (by decide), e, I.node,
      I.past.mine_dg ha.2 (p := bw bFrontier + 32 * i) (o := 824) (n := 288) (by decide) (by omega), front i I.whole.1 od, half']
    show _ = nodeH K _ _
    rw [(odd_half od).1, (odd_half od).2]

theorem climbs_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 41) (hy : wd g yCheck = some (.ofNat a)) {c : Nat} {f : Nat → Dg} (hc : c < 256)
    (front : ∀ i, i ≤ 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) : ∀ (n d i : Nat) {m : GuestMem}, Climbs K g m a c f i → (c + 1) / 2 ^ i % 2 = 0 →
    (Stm.loop climbStm (Kit.eq (.bin .and (at_ yFound) 1) 0)).eval S statements n d m = .ok m' → ∃ t, Climbs K g m' a c f t ∧ (c + 1) / 2 ^ t % 2 = 1
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, I, ev, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := climb_ok T H F ha hy hc front I ev h1
    have small : (c + 1) / 2 ^ (i + 1) ≤ c + 1 := Nat.div_le_self _ _
    rw [(parity (by omega) J.left).2] at h2
    by_cases q : (c + 1) / 2 ^ (i + 1) % 2 = 0
    · rw [decide_eq_true q] at h2; exact climbs_ok T H F ha hy hc front n d (i + 1) J q h2
    · rw [decide_eq_false q] at h2; cases h2
      exact ⟨_, J, by omega⟩

/-! ## An exit -/

/-- What `flow` does with an exit. -/
def exitPart : Stm := match flow.list[9]? with | some (Stm.unless _ s) => s | _ => .skip

def ks0 : Known := [(yCheck, (true, 0))]
theorem ks0_holds (hy : wd m yCheck = some (.ofNat a)) : ks0.Holds a m := fun k hk => by cases List.mem_singleton.1 hk; exact hy

/-- What an exit leaves: not the count, the total and the subtrees. -/
def exitZ : List Piece := [((false, yCheck), 8), ((false, yKind), 8), ((false, yAt), 8), ((false, yLeft), 8), ((true, 80), 8), ((true, 664), 40), ((true, 1112), 8)]

theorem exit_ok (T : Tidy S) (H : Hashes S K) (F : Flat m) (ha : input ≤ a ∧ a < 2 ^ 41) {p : Nat} (hp : a + checkEnd ≤ p ∧ p + 80 < 2 ^ 41) (hy : wd m yCheck = some (.ofNat a)) (hf : wd m yAt = some (.ofNat p))
    {es : List Exit} (E : Told K m a es) (r : Runs S statements exitPart.list m m') : Told K m' a (es ++ [exitAt m p]) ∧ Past exitZ a m m' := by
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have cv : bw bVault = 664 := rfl
  have cs : bw bSeq = 696 := rfl
  have cc : bw bCount = 808 := rfl
  have ct : bw bTotal = 816 := rfl
  have cf : bw bFrontier = 824 := rfl
  -- What it owes.
  obtain ⟨u0, r0, r⟩ := Runs.cut (a := exitPart.list.take 1) (b := exitPart.list.drop 1) r
  obtain ⟨P0, -⟩ := runs_past (ks := ks0) (Z := roundZ) T ha (by decide +kernel) F (ks0_holds hy) r0
  have E0 := P0.told F ha.2 (by decide) E
  have y0 : wd u0 yCheck = some (.ofNat a) := (P0.low F (o := yCheck) (n := 8) (by decide) (by decide)).trans hy
  -- There is room.
  obtain ⟨n1, d1, u1, e1, r⟩ := Runs.cons (b := must 421 (Kit.lt (w8 check (bw bCount)) 256)) (k := exitPart.list.drop 2) r
  obtain ⟨t1, e⟩ := must_ok e1
  rw [e] at r
  have hc : es.length < 256 := by
    obtain ⟨x, y, h1, h2, lt⟩ := lt_held t1
    have h1 := ck_read y0 (by decide) h1
    rw [E0.count] at h1
    cases h1; cases h2
    have := E.few
    rw [lit_toNat (by omega)] at lt; exact lt
  -- Its leaf.
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := putName 1 "SSQEXIT2") (k := exitPart.list.drop 3) r
  obtain ⟨v, hv, w2, k2⟩ := put_word (by decide) P0.flat e2
  cases hv
  have P2 := P0.trans (past_of ha (W := [((false, nameAt 1), 8)]) k2 (by decide +kernel))
  have E2 := P2.told F ha.2 (by decide) E
  obtain ⟨n3, d3, u3, e3, r⟩ := Runs.cons (b := leafStm) (k := exitPart.list.drop 4) r
  obtain ⟨leaf, k3⟩ := leaf_ok T H P2.flat ha hp ((P2.low F (o := yCheck) (n := 8) (by decide) (by decide)).trans hy) ((P2.low F (o := yAt) (n := 8) (by decide) (by decide)).trans hf) w2 E2.count e3
  have same : exitAt u2 p = exitAt m p := by
    unfold exitAt
    rw [P2.beyond_dg (by omega), P2.beyond_at (by omega), P2.beyond_at (by omega), P2.beyond_dg (by omega)]
  rw [same, P2.mine_dg ha.2 (p := bw bVault) (o := 664) (n := 40) (by decide) (by omega), P2.mine_at ha.2 (p := bw bSeq) (o := 664) (n := 40) (by decide) (by omega)] at leaf
  have P3 := P2.trans (past_of ha (W := [((false, slices), 192), ((false, yNode), 32)]) k3 (by decide +kernel))
  -- The words that it climbs with.
  obtain ⟨n4, d4, u4, e4, r⟩ := Runs.cons (b := put yI 0) (k := exitPart.list.drop 5) r
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) P3.flat e4
  cases hv
  have P4 := P3.trans (past_of ha (W := [((false, yI), 8)]) k4 (by decide +kernel))
  have E4 := P4.told F ha.2 (by decide) E
  obtain ⟨n5, d5, u5, e5, r⟩ := Runs.cons (b := put yFound (w8 check (bw bCount) + 1)) (k := exitPart.list.drop 6) r
  have more : ∀ {u : GuestMem} {v : UInt64}, wd u yCheck = some (.ofNat a) → wd u (a + bw bCount) = some (.ofNat es.length) → (w8 check (bw bCount) + 1 : Vault.E).val u = some v → v = .ofNat (es.length + 1) := fun {u v} hy hc hv => by
    have := add_lit 1 ((ck_val (w := .b8) (o := bw bCount) hy (by decide)).trans hc)
    exact Option.some.inj (hv.symm.trans this)
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) P4.flat e5
  obtain rfl := more ((P4.low F (o := yCheck) (n := 8) (by decide) (by decide)).trans hy) E4.count hv
  have P5 := P4.trans (past_of ha (W := [((false, yFound), 8)]) k5 (by decide +kernel))
  obtain ⟨n6, d6, u6, e6, r⟩ := Runs.cons (b := putName 1 "SSQENOD1") (k := exitPart.list.drop 7) r
  obtain ⟨v, hv, w6, k6⟩ := put_word (by decide) P5.flat e6
  cases hv
  have P6 := P5.trans (past_of ha (W := [((false, nameAt 1), 8)]) k6 (by decide +kernel))
  -- The leaves with it.
  generalize hV : dgOf m (.ofNat (a + bw bVault)) = V at leaf
  generalize hs : wAt m (.ofNat (a + bw bSeq)) = s at leaf
  have at_c : leaves K V s (es ++ [exitAt m p]) es.length = K4 K ((exitAt m p).bytes V s (.ofNat es.length)) := by
    unfold leaves; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have old : ∀ i, i ≤ 8 → es.length / 2 ^ i % 2 = 1 → dgOf m (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) (leaves K V s (es ++ [exitAt m p])) i (es.length / 2 ^ i - 1) := fun i hi od => by
    rw [E.front i hi od, hV, hs]
    refine lev_congr i _ fun j hj => ?_
    have : es.length / 2 ^ i * 2 ^ i ≤ es.length := Nat.div_mul_le_self _ _
    have pos : 0 < es.length / 2 ^ i := Nat.pos_of_ne_zero fun h => by rw [h] at od; cases od
    rw [Nat.sub_add_cancel pos] at hj
    unfold leaves; rw [List.getElem?_append_left (by omega)]
  have I : Climbs K m u6 a es.length (leaves K V s (es ++ [exitAt m p])) 0 := by
    refine ⟨P6, w6, ?_, ?_, ⟨by decide, by rw [Nat.pow_zero, Nat.mod_one]⟩, ?_⟩
    · rw [k6.wd k5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide)]; exact w4
    · rw [k6.wd k5.flat (by decide) (by decide), Nat.pow_zero, Nat.div_one]; exact w5
    · rw [k6.dg (by decide) (by decide), k5.dg (by decide) (by decide), k4.dg (by decide) (by decide), leaf, Nat.pow_zero, Nat.div_one]; exact at_c.symm
  obtain ⟨n7, d7, u7, e7, r⟩ := Runs.cons (b := .unless (Kit.eq (.bin .and (at_ yFound) 1) 1) (.loop climbStm (Kit.eq (.bin .and (at_ yFound) 1) 0))) (k := exitPart.list.drop 8) r
  have fin : ∃ t, Climbs K m u7 a es.length (leaves K V s (es ++ [exitAt m p])) t ∧ (es.length + 1) / 2 ^ t % 2 = 1 := by
    have tv := (parity (by have := Nat.div_le_self (es.length + 1) (2 ^ 0); omega) I.left).1
    rcases unless_ok e7 with ⟨t, e⟩ | ⟨t, e⟩
    · rw [tv] at t
      rw [e]; exact ⟨0, I, of_decide_eq_true (Option.some.inj t)⟩
    · rw [tv] at t
      have := of_decide_eq_false (Option.some.inj t)
      exact climbs_ok T H F ha hy hc old _ _ 0 I (by omega) e
  obtain ⟨t, J, od⟩ := fin
  have t8 := J.whole.1
  obtain ⟨last, above⟩ := rests hc t8 J.whole.2 od
  have E7 := J.past.told F ha.2 (by decide) E
  have y7 : wd u7 yCheck = some (.ofNat a) := (J.past.low F (o := yCheck) (n := 8) (by decide) (by decide)).trans hy
  -- It is put in its place.
  obtain ⟨n8, d8, u8, e8, r⟩ := Runs.cons (b := must 423 (Kit.le (at_ yI) 8)) (k := exitPart.list.drop 9) r
  rw [(must_ok e8).2] at r
  obtain ⟨n9, d9, u9, e9, r⟩ := Runs.cons (b := copy 32 (frontE (at_ yI)) (lit yNode)) (k := exitPart.list.drop 10) r
  have far : ∀ {b k p' : Nat}, input ≤ b → p' + 8 ≤ input → Off [(b, k)] p' 8 := fun hb hp w hw => by cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans hp hb)
  obtain ⟨c9, k9⟩ := copy_dg (b := a + (bw bFrontier + 32 * t)) J.past.flat (Nat.le_trans (by decide : yNode + 32 ≤ input) (by omega)) (by omega)
    (fun q k => front_val t8 ((k.wd J.past.flat (by decide) (far (by omega) (by decide))).trans y7) ((k.wd J.past.flat (by decide) (far (by omega) (by decide))).trans J.level)) e9
  have y9 : wd u9 yCheck = some (.ofNat a) := (k9.wd J.past.flat (by decide) (far (by omega) (by decide))).trans y7
  have clear_ : ∀ {b k o j : Nat}, o + j ≤ b ∨ b + k ≤ o → Off [(a + b, k)] (a + o) j := fun h w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  -- The count.
  obtain ⟨n10, d10, u10, e10, r⟩ := Runs.cons (b := .st .b8 check (bw bCount) (w8 check (bw bCount) + 1)) (k := exitPart.list.drop 11) r
  obtain ⟨v, hv, w10, k10⟩ := st_ck k9.flat ha.2 y9 (by decide) e10
  obtain rfl := more y9 ((k9.wd J.past.flat (by omega) (clear_ (by omega))).trans E7.count) hv
  have y10 : wd u10 yCheck = some (.ofNat a) := (k10.wd k9.flat (by decide) (far (by omega) (by decide))).trans y9
  -- The total.
  obtain ⟨x, hx, ex⟩ := E7.total
  have x10 : wd u10 (a + bw bTotal) = some x := by rw [k10.wd k9.flat (by omega) (clear_ (by omega)), k9.wd J.past.flat (by omega) (clear_ (by omega))]; exact hx
  obtain ⟨n11, d11, u11, e11, r⟩ := Runs.cons (b := must 422 (Kit.le (w8 (at_ yAt) 32) (.lit 0xffffffffffffffff - w8 check (bw bTotal)))) (k := exitPart.list.drop 12) r
  obtain ⟨t11, e⟩ := must_ok e11
  rw [e] at r
  obtain ⟨n12, d12, e12⟩ := Runs.single (s := .st .b8 check (bw bTotal) (w8 check (bw bTotal) + w8 (at_ yAt) 32)) r
  obtain ⟨v, hv, w12, k12⟩ := st_ck k10.flat ha.2 y10 (by decide) e12
  have P9 : Past exitZ a u7 u9 := past_of ha (W := [((true, bw bFrontier + 32 * t), 32)]) k9 (by rcases nine t8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
  have P10 : Past exitZ a u9 u10 := past_of ha (W := [((true, bw bCount), 8)]) k10 (by decide +kernel)
  have P12 : Past exitZ a u10 m' := past_of ha (W := [((true, bw bTotal), 8)]) k12 (by decide +kernel)
  have Q10 := ((J.past.less (Z' := exitZ) (by decide)).trans P9).trans P10
  have Q := Q10.trans P12
  have f10 : wd u10 yAt = some (.ofNat p) := (Q10.low F (o := yAt) (n := 8) (by decide) (by decide)).trans hf
  have nv : ∀ {y : UInt64}, (w8 (at_ yAt) 32).val u10 = some y → y = (exitAt m p).n := fun {y} h => by
    rw [w8, ld_at f10, off_nat (by decide), ofNat_add] at h
    exact (wAt_load Q10.flat h).symm.trans (Q10.beyond_at (by omega))
  have tv : (w8 check (bw bTotal)).val u10 = some x := (ck_val (w := .b8) (o := bw bTotal) y10 (by decide)).trans x10
  have room : (exitAt m p).n.toNat ≤ 2 ^ 64 - 1 - x.toNat := by
    obtain ⟨y, z, h1, h2, le⟩ := le_held t11
    obtain rfl := nv h1
    have h2 : ((w8 check (bw bTotal)).val u10).map (fun b => (0xffffffffffffffff : UInt64) - b) = some z := h2
    rw [tv] at h2
    have h2 := Option.some.inj h2
    dsimp only at h2
    rw [← h2] at le
    have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
    have := x.toNat_lt
    rwa [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at le
  have sum : v.toNat = x.toNat + (exitAt m p).n.toNat := by
    have hv : ((w8 check (bw bTotal)).val u10).bind (fun b => ((w8 (at_ yAt) 32).val u10).map (b + ·)) = some v := hv
    rw [tv] at hv
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hv
    obtain rfl := nv hy
    have e : x + (exitAt m p).n = v := e
    have := x.toNat_lt
    rw [← e, UInt64.toNat_add]; omega
  have len : (es ++ [exitAt m p]).length = es.length + 1 := by rw [List.length_append]; rfl
  refine ⟨⟨by rw [len]; omega, ?_, ⟨v, w12, ?_⟩, fun i hi q => ?_⟩, Q⟩
  · rw [len, k12.wd k10.flat (by omega) (clear_ (by omega))]; exact w10
  · rw [Life.flows, List.map_append, amt_append, sum, ex]; simp [amt, Life.flows]
  · rw [len] at q ⊢
    have dgs : ∀ {x y : GuestMem} {b k o : Nat}, Keeps [(a + b, k)] x y → o + 32 ≤ b ∨ b + k ≤ o → o < 2 ^ 20 → dgOf y (.ofNat (a + o)) = dgOf x (.ofNat (a + o)) := fun k h ho =>
      k.dg (by rw [lit_toNat (by omega)]; exact clear_ h) (by rw [lit_toNat (by omega)]; omega)
    rw [Q.mine_dg ha.2 (p := bw bVault) (o := 664) (n := 40) (by decide) (by omega), Q.mine_at ha.2 (p := bw bSeq) (o := 664) (n := 40) (by decide) (by omega), hV, hs, dgs k12 (by omega) (by omega), dgs k10 (by omega) (by omega)]
    by_cases it : i = t
    · subst it
      rw [c9, J.node, last]
    · rw [dgs k9 (by omega) (by omega), J.past.mine_dg ha.2 (p := bw bFrontier + 32 * i) (o := 824) (n := 288) (by decide) (by omega), above i hi it q]
      exact old i hi (by rw [← above i hi it q]; exact q)

/-! ## One flow after another -/

/-- The exits that the `j` first flows at `D + 2` say. -/
def paidBy (g : GuestMem) (D j : Nat) : List Exit := (List.range j).map fun i => exitAt g (D + 2 + 80 * i)

/-- Before the flow number `j` of the call's data, `l` bytes at `D`: of kind `k`, from the memory `g` in which the check was told `es`. -/
structure Round (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a D l k j : Nat) (es : List Exit) : Prop where
  past : Past [((true, 80), 8), ((true, 1112), 8)] a g m
  check : wd m yCheck = some (.ofNat a)
  kind : wd m yKind = some (.ofNat k)
  here : wd m yAt = some (.ofNat (D + 2 + 80 * j))
  left : wd m yLeft = some (.ofNat (l - 2 - 80 * j))
  fits : 2 + 80 * j ≤ l
  told : Told K m a (es ++ if k = 2 then paidBy g D j else [])

def roundStm : Stm := must 436 (Kit.le (lit flowLen) (at_ yLeft)) ++ flow

def ks1 (k : Nat) : Known := [(yCheck, (true, 0)), (yKind, (false, k))]

/-- What comes before an exit, whatever the kind, leaves what the check was told. -/
theorem fore_clear : ∀ k, k = 1 ∨ k = 2 → (flow.list.take 9).all (·.clear (ks1 k) roundZ) = true := by
  rintro k (rfl | rfl) <;> decide +kernel

theorem round_ok (T : Tidy S) (H : Hashes S K) (ha : input ≤ a ∧ a < 2 ^ 41) {D l k j : Nat} (hD : a + checkEnd ≤ D ∧ D + l < 2 ^ 40) (hk : k = 1 ∨ k = 2) {es : List Exit} (I : Round K g m a D l k j es)
    (h : roundStm.eval S statements (n + 1) d m = .ok m') : Round K g m' a D l k (j + 1) es := by
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have Fm := I.past.flat
  obtain ⟨u, h1, h2⟩ := Res.bind_ok h
  obtain ⟨t, e⟩ := must_ok (n := n) (d := d) h1
  rw [e] at h2
  have fits : 80 ≤ l - 2 - 80 * j := by
    obtain ⟨x, y, h1, h2, le⟩ := le_held t
    cases h1
    rw [at_val, I.left] at h2; cases h2
    rw [lit_toNat (n := l - 2 - 80 * j) (by omega)] at le; exact le
  have r := Runs.list (Runs.one (S := S) (fs := statements) (n := n + 1) (d := d) (show flow.eval S statements (n + 1) d m = .ok m' from h2))
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := flow.list.take 9) (b := flow.list.drop 9) r
  have hk0 : (ks1 k).Holds a m := fun x hx => by
    simp only [ks1, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact I.check
    · exact I.kind
  obtain ⟨P1, -⟩ := runs_past T ha (fore_clear k hk) Fm hk0 r1
  have E1 := P1.told Fm ha.2 (by decide) I.told
  have low1 : ∀ {p : Nat}, ((false, p), 8) ∈ roundZ → p < 2 ^ 40 → wd u1 p = wd m p := fun z hp => P1.low Fm z ⟨Nat.le_refl _, Nat.le_refl _, hp⟩
  -- An exit, if it is one.
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := .unless (Kit.ne (at_ yKind) 2) exitPart) (k := flow.list.drop 10) r
  have mid : Told K u2 a (es ++ if k = 2 then paidBy g D (j + 1) else []) ∧ Past exitZ a u1 u2 := by
    have kv : (at_ yKind).val u1 = some (.ofNat k) := by rw [at_val, low1 (by decide) (by decide)]; exact I.kind
    rcases unless_ok e2 with ⟨t, e⟩ | ⟨t, e⟩
    · obtain ⟨x, y, h1, h2, ne⟩ := ne_held t
      rw [kv] at h1; cases h1; cases h2
      have k1 : k = 1 := hk.resolve_right fun e => ne (by rw [e])
      subst k1
      rw [e]; exact ⟨by simpa using E1, .refl P1.flat⟩
    · obtain ⟨x, h1, h2⟩ := ne_false t
      rw [kv] at h1; cases h1
      have k2 : k = 2 := hk.resolve_left fun e => by
        subst e
        have h2 : some (UInt64.ofNat 2) = some (.ofNat 1) := h2
        exact absurd (Option.some.inj h2) (by decide)
      subst k2
      obtain ⟨E2, P2⟩ := exit_ok T H P1.flat ha (p := D + 2 + 80 * j) (by omega) ((low1 (by decide) (by decide)).trans I.check) ((low1 (by decide) (by decide)).trans I.here) E1 (Runs.list (Runs.one e))
      refine ⟨?_, P2⟩
      have same : exitAt u1 (D + 2 + 80 * j) = exitAt g (D + 2 + 80 * j) := by
        unfold exitAt
        rw [P1.beyond_dg (by omega), P1.beyond_at (by omega), P1.beyond_at (by omega), P1.beyond_dg (by omega), I.past.beyond_dg (by omega), I.past.beyond_at (by omega), I.past.beyond_at (by omega), I.past.beyond_dg (by omega)]
      rw [same] at E2
      simp only [eq_self, ite_true] at E2 ⊢
      rw [paidBy, List.range_succ, List.map_append, ← List.append_assoc]; exact E2
  obtain ⟨E2, P2⟩ := mid
  have low2 : ∀ {p : Nat}, ((false, p), 8) ∈ exitZ → p < 2 ^ 40 → wd u2 p = wd u1 p := fun z hp => P2.low P1.flat z ⟨Nat.le_refl _, Nat.le_refl _, hp⟩
  have at2 : wd u2 yAt = some (.ofNat (D + 2 + 80 * j)) := by rw [low2 (by decide) (by decide), low1 (by decide) (by decide)]; exact I.here
  have le2 : wd u2 yLeft = some (.ofNat (l - 2 - 80 * j)) := by rw [low2 (by decide) (by decide), low1 (by decide) (by decide)]; exact I.left
  -- And on to the next.
  obtain ⟨n3, d3, u3, e3, r⟩ := Runs.cons (b := put yAt (at_ yAt + lit flowLen)) (k := flow.list.drop 11) r
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) P2.flat e3
  have hv : v = .ofNat (D + 2 + 80 * (j + 1)) := by
    have := Option.some.inj (hv.symm.trans (add_lit flowLen ((at_val _ _).trans at2)))
    rw [this, show flowLen = 80 from rfl]; exact congrArg _ (by omega)
  subst hv
  obtain ⟨n4, d4, e4⟩ := Runs.single (s := put yLeft (at_ yLeft - lit flowLen)) r
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) k3.flat e4
  have hv : v = .ofNat (l - 2 - 80 * (j + 1)) := by
    have hv : ((at_ yLeft).val u3).bind (fun a => some (a - UInt64.ofNat 80)) = some v := hv
    rw [at_val, k3.wd P2.flat (by decide) (by decide), le2] at hv
    have hv : some (UInt64.ofNat (l - 2 - 80 * j) - .ofNat 80) = some v := hv
    rw [← Option.some.inj hv, sub_nat fits (by omega)]; exact congrArg _ (by omega)
  subst hv
  have P3 : Past (((false, yCheck), 8) :: ((false, yKind), 8) :: toldZ) a u2 m' :=
    (past_of ha (W := [((false, yAt), 8)]) k3 (by decide +kernel)).trans (past_of ha (W := [((false, yLeft), 8)]) k4 (by decide +kernel))
  have low3 : ∀ {p : Nat}, ((false, p), 8) ∈ ((false, yCheck), 8) :: ((false, yKind), 8) :: toldZ → p < 2 ^ 40 → wd m' p = wd u2 p := fun z hp => P3.low P2.flat z ⟨Nat.le_refl _, Nat.le_refl _, hp⟩
  refine ⟨((I.past.trans (P1.less (by decide))).trans (P2.less (by decide))).trans (P3.less (by decide)), ?_, ?_, ?_, w4, by omega, P3.told P2.flat ha.2 (by decide) E2⟩
  · rw [low3 (by decide) (by decide), low2 (by decide) (by decide), low1 (by decide) (by decide)]; exact I.check
  · rw [low3 (by decide) (by decide), low2 (by decide) (by decide), low1 (by decide) (by decide)]; exact I.kind
  · rw [k4.wd k3.flat (by decide) (by decide)]; exact w3

theorem rounds_ok (T : Tidy S) (H : Hashes S K) (ha : input ≤ a ∧ a < 2 ^ 41) {D l k : Nat} (hD : a + checkEnd ≤ D ∧ D + l < 2 ^ 40) (hk : k = 1 ∨ k = 2) {es : List Exit} :
    ∀ (n d j : Nat) {m : GuestMem}, Round K g m a D l k j es → (Stm.loop roundStm (Kit.ne (at_ yLeft) 0)).eval S statements n d m = .ok m' → ∃ j, Round K g m' a D l k j es ∧ l = 2 + 80 * j
  | 0, _, _, _, _, h => by cases h
  | n + 1, d, j, m, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := round_ok T H ha hD hk I h1
    split at h2
    · cases h2
    · exact rounds_ok T H ha hD hk n d (j + 1) J h2
    · rename_i t
      cases h2
      obtain ⟨x, e1, e2⟩ := ne_false t
      rw [at_val, J.left] at e1; cases e1
      have := congrArg UInt64.toNat (Option.some.inj e2)
      rw [lit_toNat (n := l - 2 - 80 * (j + 1)) (by omega)] at this
      have this : l - 2 - 80 * (j + 1) = 0 := this.symm
      have := J.fits
      exact ⟨j + 1, J, by omega⟩
end

/-! ## The three instructions -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

/-- The exits that the data of a call of `flows` tells, `l` bytes at `D`: none when it tells entries. -/
def toldBy (g : GuestMem) (D l : Nat) : List Exit := if g.load .b1 (.ofNat (D + 1)) = some 2 then paidBy g D ((l - 2) / 80) else []

theorem check_at (B : Began g0 g c A L D l) (h : 2 < c) : (input ≤ A 2 ∧ A 2 < 2 ^ 41) ∧ (A 2 + checkEnd ≤ D ∧ D + l < 2 ^ 40) := by
  have ce : checkEnd = 1160 := rfl
  have := B.walked.walk.low 2 h; have t := B.walked.walk.top 2 h; have := B.walked.high; have := B.walked.low
  simp only [span, aData, growth] at t; omega

/-- The tables of the accounts and of the instruction. -/
def tableP : Piece := ((false, heap), 288)

theorem put_check {m m' : GuestMem} (B : Began g0 g c A L D l) (h : 2 < c) {Z : List Piece} (tz : tableP ∈ Z) (P : Past Z (A 2) g m) (gz : guards Z [((false, yCheck), 8)] = true)
    (e : (put yCheck (acct 2)).eval S statements (n + 1) d m = .ok m') : wd m' yCheck = some (.ofNat (A 2)) ∧ Past Z (A 2) g m' := by
  obtain ⟨v, hv, w, k⟩ := put_word (by decide) P.flat e
  rw [show acct 2 = at_ (table + 8 * 2) from rfl, at_val, P.low B.flat (o := heap) (n := 288) tz (by decide), B.walked.walk.table 2 h] at hv
  cases hv
  exact ⟨w, P.trans (past_of (check_at B h).1 (W := [((false, yCheck), 8)]) k gz)⟩

/-! ### A check is made -/

def zeroStm : Stm := must 419 (Kit.eq (w8 (check + at_ yI) aData) 0) ++ put yI (at_ yI + 8)

theorem zeroed {a : Nat} (F : Flat g) (ha : input ≤ a ∧ a < 2 ^ 41) (hy : wd g yCheck = some (.ofNat a)) : ∀ (n d j : Nat) {m m' : GuestMem}, j < checkWords → Keeps [(yI, 8)] g m → wd m yI = some (.ofNat (8 * j)) →
    (∀ i, i < j → wd g (a + (aData + 8 * i)) = some 0) → (Stm.loop zeroStm (Kit.lt (at_ yI) (lit (8 * checkWords)))).eval S statements n d m = .ok m' → Keeps [(yI, 8)] g m' ∧ ∀ i, i < checkWords → wd g (a + (aData + 8 * i)) = some 0
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, j, m, m', hj, k, w, z, h => by
    have i0 : input = 17179869184 := rfl
    have cd : aData = 88 := rfl
    have cw_ : checkWords = 134 := rfl
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    obtain ⟨u1, e1, e2⟩ := Res.bind_ok h1
    obtain ⟨t, e⟩ := must_ok (n := n) (d := d) e1
    rw [e] at e2
    have here : wd g (a + (aData + 8 * j)) = some 0 := by
      obtain ⟨x, q1, q2⟩ := eq_held t
      cases q2
      have av : (check + at_ yI : E).val m = some (.ofNat (a + 8 * j)) := by
        show ((at_ yCheck).val m).bind (fun x => ((at_ yI).val m).map (x + ·)) = _
        rw [at_val, at_val, k.wd F (by decide) (by decide), hy, w]
        exact congrArg some (ofNat_add _ _)
      have q1 : ((check + at_ yI : E).val m).bind (fun x => m.load .b8 (x + off (.ofNat aData))) = some 0 := q1
      rw [av, Option.bind_some, off_nat (by decide), ofNat_add, show a + 8 * j + aData = a + (aData + 8 * j) by omega] at q1
      rw [← k.wd F (p := a + (aData + 8 * j)) (by omega) fun w hw => by cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide : yI + 8 ≤ input) (by omega))]; exact q1
    obtain ⟨v, hv, w', k'⟩ := put_word (by decide) k.flat (show (put yI (at_ yI + 8)).eval S statements (n + 1) d m = .ok u from e2)
    obtain rfl : v = .ofNat (8 * (j + 1)) := Option.some.inj (hv.symm.trans (add_lit 8 ((at_val _ _).trans w)))
    have K' := k.trans k'
    have z' : ∀ i, i < j + 1 → wd g (a + (aData + 8 * i)) = some 0 := fun i hi => by
      by_cases q : i = j
      · subst q; exact here
      · exact z i (by omega)
    have tv : (Kit.lt (at_ yI) (lit (8 * checkWords))).val u = some (decide (8 * (j + 1) < 8 * checkWords)) := by
      show ((at_ yI).val u).bind (fun a => some (decide (a < UInt64.ofNat (8 * checkWords)))) = _
      rw [at_val, w', Option.bind_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega), lit_toNat (by omega)]))
    rw [tv] at h2
    by_cases q : 8 * (j + 1) < 8 * checkWords
    · rw [decide_eq_true q] at h2; exact zeroed F ha hy n d (j + 1) (by omega) K' w' z' h2
    · rw [decide_eq_false q] at h2; cases h2
      exact ⟨K', fun i hi => z' i (by omega)⟩

/-- What `take` leaves of what it found zero. -/
def takeZ : List Piece := [((false, yCheck), 8), ((true, 80), 8), ((true, 808), 16), ((true, 1112), 8)]

/-- **A check that is made was told nothing.** -/
theorem take_tells (T : Tidy' S) (B : Began g0 g c A L D l) (r : take.eval S statements (n + 1) d g = .ok g') : Telling K g' (A 2) [] := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B r
  obtain ⟨ha, -⟩ := check_at B (by decide)
  have cl : aLen = 80 := rfl
  have cd : aData = 88 := rfl
  have cw_ : checkWords = 134 := rfl
  have cc : bw bCount = 808 := rfl
  have ct : bw bTotal = 816 := rfl
  have cb : bw bBegun = 1112 := rfl
  have r := Runs.list (Runs.one r)
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := take.list.take 2) (b := take.list.drop 2) r
  obtain ⟨P1, -⟩ := runs_past (ks := []) (Z := tableP :: ((true, 0), checkEnd) :: []) T.tidy ha (by decide +kernel) B.flat (fun _ h => by cases h) r1
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := put yCheck (acct 2)) (k := take.list.drop 3) r
  obtain ⟨y2, P2⟩ := put_check B (by decide) (by decide) P1 (by decide +kernel) e2
  -- What is asked before anything is written.
  obtain ⟨u3, r3, r⟩ := Runs.cut (a := (take.list.drop 3).take 6) (b := take.list.drop 9) r
  obtain ⟨P3, k3⟩ := runs_past (ks := ks0) (Z := ((false, yCheck), 8) :: ((true, 0), checkEnd) :: []) T.tidy ha (by decide +kernel) P2.flat (ks0_holds y2) r3
  have y3 : wd u3 yCheck = some (.ofNat (A 2)) := k3 _ (List.mem_singleton_self _)
  obtain ⟨n4, d4, u4, e4, r⟩ := Runs.cons (b := must 418 (Kit.eq (.bin .rsh (w8 check aLen) 3) (lit checkWords))) (k := take.list.drop 10) r
  obtain ⟨t4, e⟩ := must_ok e4
  rw [e] at r
  have long : ∃ x, wd u3 (A 2 + aLen) = some x ∧ 8 * checkWords ≤ x.toNat := by
    obtain ⟨y, h1, h2⟩ := eq_held t4
    cases h2
    have h1 : ((w8 check aLen).val u3).bind (fun x => some (x >>> ((3 : UInt64) &&& 63))) = some (.ofNat checkWords) := h1
    obtain ⟨x, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    refine ⟨x, ck_read y3 (by decide) h3, ?_⟩
    have := congrArg UInt64.toNat (Option.some.inj h4)
    rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, lit_toNat (by decide), Nat.shiftRight_eq_div_pow] at this
    omega
  -- All its words are zero.
  obtain ⟨n5, d5, u5, e5, r⟩ := Runs.cons (b := put yI 0) (k := take.list.drop 11) r
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) P3.flat e5
  cases hv
  obtain ⟨n6, d6, u6, e6, r⟩ := Runs.cons (b := .loop zeroStm (Kit.lt (at_ yI) (lit (8 * checkWords)))) (k := take.list.drop 12) r
  obtain ⟨k6, z⟩ := zeroed (g := u3) (a := A 2) P3.flat ha y3 _ _ 0 (by decide) k5 w5 (fun _ h => absurd h (Nat.not_lt_zero _)) e6
  -- Then it is written, but not there.
  have P6 : Past takeZ (A 2) u3 u6 := past_of ha (W := [((false, yI), 8)]) k6 (by decide +kernel)
  obtain ⟨P7, -⟩ := runs_past (ks := ks0) (Z := takeZ) T.tidy ha (by decide +kernel) P6.flat (ks0_holds ((P6.low P3.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y3)) r
  have P := P6.trans P7
  have z1 := z 90 (by decide)
  have z2 := z 91 (by decide)
  refine ⟨⟨Nat.zero_le _, ?_, ⟨0, ?_, rfl⟩, fun i _ h => ?_⟩, ?_, .inl rfl⟩
  · rw [P.mine P3.flat ha.2 (o := 808) (n := 16) (by decide) (by omega)]; exact z1
  · rw [P.mine P3.flat ha.2 (o := 808) (n := 16) (by decide) (by omega)]; exact z2
  · simp at h
  · obtain ⟨x, h, e⟩ := long
    exact ⟨x, (P.mine P3.flat ha.2 (o := 80) (n := 8) (by decide) (by omega)).trans h, e⟩

/-! ### It is told -/

/-- The first call fixes which batch it is. -/
def beginPart : Stm := match flows.list[9]? with | some (Stm.unless _ s) => s | _ => .skip

/-- **It is told what the call's data says, after what it was told before.** -/
theorem flows_tells (T : Tidy' S) (H : Hashes S K) (B : Began g0 g c A L D l) (r : flows.eval S statements (n + 1) d g = .ok g') {es : List Exit} (E : Telling K g (A 2) es) :
    Telling K g' (A 2) (es ++ toldBy g D l) := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B r
  obtain ⟨ha, hD⟩ := check_at B (by decide)
  have F := B.flat
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have cl : aLen = 80 := rfl
  have cc : bw bCount = 808 := rfl
  have ct : bw bTotal = 816 := rfl
  have cb : bw bBegun = 1112 := rfl
  have r := Runs.list (Runs.one r)
  -- How long the data is.
  obtain ⟨n0, d0, v0, e0, r⟩ := Runs.cons (b := must 430 (Kit.eq (at_ countAt) 3)) (k := flows.list.drop 1) r
  rw [(must_ok e0).2] at r
  obtain ⟨n1, d1, v1, e1, r⟩ := Runs.cons (b := must 431 (Kit.le 2 ixl)) (k := flows.list.drop 2) r
  obtain ⟨t1, e⟩ := must_ok e1
  rw [e] at r
  have l2 : 2 ≤ l := by
    obtain ⟨x, y, h1, h2, le⟩ := le_held t1
    cases h1
    rw [show ixl = at_ lenAt from rfl, at_val, B.walked.long] at h2; cases h2
    rw [lit_toNat (n := l) (by omega)] at le; exact le
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := (flows.list.drop 2).take 2) (b := flows.list.drop 4) r
  obtain ⟨P1, -⟩ := runs_past (ks := []) (Z := tableP :: toldZ) T.tidy ha (by decide +kernel) F (fun _ h => by cases h) r1
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := put yCheck (acct 2)) (k := flows.list.drop 5) r
  obtain ⟨y2, P2⟩ := put_check B (by decide) (by decide) P1 (by decide +kernel) e2
  obtain ⟨u3, r3, r⟩ := Runs.cut (a := (flows.list.drop 5).take 4) (b := flows.list.drop 9) r
  obtain ⟨P3, k3⟩ := runs_past (ks := ks0) (Z := ((false, yCheck), 8) :: tableP :: toldZ) T.tidy ha (by decide +kernel) P2.flat (ks0_holds y2) r3
  have y3 : wd u3 yCheck = some (.ofNat (A 2)) := k3 _ (List.mem_singleton_self _)
  have Q3 := P2.trans (P3.less (by decide))
  have E3 := Q3.telling F ha.2 (by decide) E
  -- Which batch it is of.
  obtain ⟨n4, d4, u4, e4, r⟩ := Runs.cons (b := .unless (Kit.ne (w8 check (bw bBegun)) 0) beginPart) (k := flows.list.drop 10) r
  have mid : Told K u4 (A 2) es ∧ Past [((false, yCheck), 8), tableP, ((true, 80), 8)] (A 2) u3 u4 := by
    rcases unless_ok e4 with ⟨-, e⟩ | ⟨t, e⟩
    · rw [e]; exact ⟨E3.told, .refl P3.flat⟩
    · obtain ⟨x, h1, h2⟩ := ne_false t
      cases h2
      have h1 : wd u3 (A 2 + bw bBegun) = some 0 := ck_read y3 (by decide) h1
      have none : es = [] := E3.begun.resolve_right fun h => by rw [h1] at h; cases h
      subst none
      obtain ⟨P4, -⟩ := clear_ok_ (ks := ks0) (Z := [((false, yCheck), 8), tableP, ((true, 80), 8), ((true, 808), 16)]) T.tidy ha (by decide +kernel) P3.flat (ks0_holds y3) e
      obtain ⟨x, h, ex⟩ := E3.told.total
      exact ⟨⟨E3.told.few, (P4.mine P3.flat ha.2 (o := 808) (n := 16) (by decide) (by omega)).trans E3.told.count,
        ⟨x, (P4.mine P3.flat ha.2 (o := 808) (n := 16) (by decide) (by omega)).trans h, ex⟩, fun i _ h => by simp at h⟩, P4.less (by decide)⟩
  obtain ⟨E4, P4⟩ := mid
  have y4 : wd u4 yCheck = some (.ofNat (A 2)) := (P4.low P3.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y3
  have Q4 : Past [tableP, ((true, 80), 8)] (A 2) g u4 := (Q3.less (by decide)).trans (P4.less (by decide))
  obtain ⟨n5, d5, u5, e5, r⟩ := Runs.cons (b := must 433 (Kit.eq (w8 check (bw bBegun)) 1)) (k := flows.list.drop 11) r
  obtain ⟨t5, e⟩ := must_ok e5
  rw [e] at r
  have b4 : wd u4 (A 2 + bw bBegun) = some 1 := by
    obtain ⟨x, h1, h2⟩ := eq_held t5
    cases h2
    exact ck_read y4 (by decide) h1
  -- The kind, and where the flows are.
  obtain ⟨u6, r6, r⟩ := Runs.cut (a := (flows.list.drop 11).take 1) (b := flows.list.drop 12) r
  obtain ⟨P6, k6⟩ := runs_past (ks := ks0) (Z := ((false, yCheck), 8) :: tableP :: toldZ) T.tidy ha (by decide +kernel) P4.flat (ks0_holds y4) r6
  have y6 : wd u6 yCheck = some (.ofNat (A 2)) := k6 _ (List.mem_singleton_self _)
  have Q6 := Q4.trans (P6.less (by decide))
  have dt : ∀ {u : GuestMem}, Past [tableP, ((true, 80), 8)] (A 2) g u → wd u dataAt = some (.ofNat D) ∧ wd u lenAt = some (.ofNat l) := fun Q =>
    ⟨(Q.low F (o := heap) (n := 288) (by decide) (by decide)).trans B.walked.data, (Q.low F (o := heap) (n := 288) (by decide) (by decide)).trans B.walked.long⟩
  obtain ⟨n7, d7, u7, e7, r⟩ := Runs.cons (b := put yKind (w1 ixd 1)) (k := flows.list.drop 13) r
  obtain ⟨v, hv, w7, k7⟩ := put_word (by decide) P6.flat e7
  have kv : g.load .b1 (.ofNat (D + 1)) = some v := by
    rw [w1, show ixd = at_ dataAt from rfl, ld_at (dt Q6).1, off_nat (by decide), ofNat_add, Q6.beyond F (by omega)] at hv; exact hv
  obtain ⟨n8, d8, u8, e8, r⟩ := Runs.cons (b := must 435 (Kit.ne (at_ yKind) 0)) (k := flows.list.drop 14) r
  obtain ⟨t8, e⟩ := must_ok e8
  rw [e] at r
  obtain ⟨n9, d9, u9, e9, r⟩ := Runs.cons (b := must 435 (Kit.le (at_ yKind) 2)) (k := flows.list.drop 15) r
  obtain ⟨t9, e⟩ := must_ok e9
  rw [e] at r
  have hk : v.toNat = 1 ∨ v.toNat = 2 := by
    obtain ⟨x, y, h1, h2, ne⟩ := ne_held t8
    rw [at_val, w7] at h1; cases h1; cases h2
    obtain ⟨x, y, h1, h2, le⟩ := le_held t9
    rw [at_val, w7] at h1; cases h1; cases h2
    have two : (2 : UInt64).toNat = 2 := rfl
    have : v.toNat ≠ 0 := fun h => ne (UInt64.toNat_inj.mp h)
    have le : v.toNat ≤ (2 : UInt64).toNat := le
    omega
  have P7 : Past (((false, yCheck), 8) :: tableP :: toldZ) (A 2) u6 u7 := past_of ha (W := [((false, yKind), 8)]) k7 (by decide +kernel)
  have Q7 := Q6.trans (P7.less (by decide))
  obtain ⟨n10, d10, u10, e10, r⟩ := Runs.cons (b := put yAt (ixd + 2)) (k := flows.list.drop 16) r
  obtain ⟨x, hx, w10, k10⟩ := put_word (by decide) P7.flat e10
  obtain rfl : x = .ofNat (D + 2) := Option.some.inj (hx.symm.trans (add_lit 2 ((at_val _ _).trans (dt Q7).1)))
  have P10 : Past (((false, yCheck), 8) :: tableP :: toldZ) (A 2) u7 u10 := past_of ha (W := [((false, yAt), 8)]) k10 (by decide +kernel)
  have Q10 := Q7.trans (P10.less (by decide))
  obtain ⟨n11, d11, u11, e11, r⟩ := Runs.cons (b := put yLeft (ixl - 2)) (k := flows.list.drop 17) r
  obtain ⟨x, hx, w11, k11⟩ := put_word (by decide) P10.flat e11
  obtain rfl : x = .ofNat (l - 2) := by
    have hx : ((at_ lenAt).val u10).bind (fun a => some (a - UInt64.ofNat 2)) = some x := hx
    rw [at_val, (dt Q10).2] at hx
    have hx : some (UInt64.ofNat l - .ofNat 2) = some x := hx
    rw [← Option.some.inj hx, sub_nat l2 (by omega)]
  have P11 : Past (((false, yCheck), 8) :: tableP :: toldZ) (A 2) u10 u11 := past_of ha (W := [((false, yLeft), 8)]) k11 (by decide +kernel)
  have R4 := ((P6.trans P7).trans P10).trans P11
  have Q11 := Q10.trans (P11.less (by decide))
  have b11 : wd u11 (A 2 + bw bBegun) = some 1 := (R4.mine P4.flat ha.2 (o := 1112) (n := 8) (by decide) (by omega)).trans b4
  have I : Round K u11 u11 (A 2) D l v.toNat 0 es := by
    refine ⟨.refl P11.flat, (R4.low P4.flat (o := yCheck) (n := 8) (by decide) (by decide)).trans y4, ?_, ?_, w11, l2, ?_⟩
    · rw [k11.wd k10.flat (by decide) (by decide), k10.wd k7.flat (by decide) (by decide), UInt64.ofNat_toNat]; exact w7
    · rw [k11.wd k10.flat (by decide) (by decide)]; exact w10
    · have := R4.told P4.flat ha.2 (by decide) E4
      simpa [paidBy] using this
  -- One after another.
  obtain ⟨n12, d12, e12⟩ := Runs.single (s := .unless (Kit.eq (at_ yLeft) 0) (.loop roundStm (Kit.ne (at_ yLeft) 0))) r
  have fin : ∃ j, Round K u11 g' (A 2) D l v.toNat j es ∧ l = 2 + 80 * j := by
    rcases unless_ok e12 with ⟨t, e⟩ | ⟨-, e⟩
    · obtain ⟨x, h1, h2⟩ := eq_held t
      rw [at_val, w11] at h1; cases h1
      have := congrArg UInt64.toNat (Option.some.inj h2)
      rw [lit_toNat (n := l - 2) (by omega)] at this
      have this : l - 2 = 0 := this.symm
      rw [e]; exact ⟨0, I, by omega⟩
    · exact rounds_ok T.tidy H ha hD hk _ _ 0 I e
  obtain ⟨j, J, hl⟩ := fin
  refine ⟨?_, ?_, .inr ((J.past.mine P11.flat ha.2 (o := 1112) (n := 8) (by decide) (by omega)).trans b11)⟩
  · have e : toldBy g D l = if v.toNat = 2 then paidBy u11 D j else [] := by
      have : (some v = some (2 : UInt64)) = (v.toNat = 2) := propext ⟨fun h => by rw [Option.some.inj h]; rfl, fun h => congrArg some (UInt64.toNat_inj.mp h)⟩
      unfold toldBy
      rw [kv, show (l - 2) / 80 = j by omega]
      simp only [this]
      split
      · refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.1 hi
        unfold exitAt
        rw [Q11.beyond_dg (by omega), Q11.beyond_at (by omega), Q11.beyond_at (by omega), Q11.beyond_dg (by omega)]
      · rfl
    rw [e]; exact J.told
  · obtain ⟨x, h, ex⟩ := E.long
    exact ⟨x, by rw [J.past.mine P11.flat ha.2 (o := 80) (n := 8) (by decide) (by omega), Q11.mine F ha.2 (o := 80) (n := 8) (by decide) (by omega)]; exact h, ex⟩

/-! ### It is found whole -/

/-- **A check that is found whole was told what it was told before.** -/
theorem check_settle_tells (T : Tidy' S) (B : Began g0 g c A L D l) (r : checkSettle.eval S statements (n + 1) d g = .ok g') {es : List Exit} (E : Telling K g (A 2) es) : Telling K g' (A 2) es := by
  have few := B.walked.few
  have c3 : 2 < c := by
    obtain ⟨m, h1, -⟩ := Res.bind_ok r
    obtain ⟨t, ht, e⟩ := need_held h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have go : ∀ {N : Nat}, 3 ≤ N → N < 2 ^ 64 → (Kit.eq (at_ countAt) (lit N)).val g = some true → 2 < c := fun {N} h3 hN e => by
      obtain ⟨x, e1, e2⟩ := eq_held e
      rw [at_val, B.walked.count] at e1; cases e1
      have e := congrArg UInt64.toNat (Option.some.inj e2)
      rw [lit_toNat hN, lit_toNat (n := c) (by omega)] at e; omega
    rcases ht with rfl | rfl
    · exact go (N := 3) (by decide) (by decide) e
    · exact go (N := 4) (by decide) (by decide) e
  obtain ⟨ha, -⟩ := check_at B c3
  have r := Runs.list (Runs.one r)
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := checkSettle.list.take 3) (b := checkSettle.list.drop 3) r
  obtain ⟨P1, -⟩ := runs_past (ks := []) (Z := tableP :: toldZ) T.tidy ha (by decide +kernel) B.flat (fun _ h => by cases h) r1
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := put yCheck (acct 2)) (k := checkSettle.list.drop 4) r
  obtain ⟨y2, P2⟩ := put_check B c3 (by decide) P1 (by decide +kernel) e2
  obtain ⟨P3, -⟩ := runs_past (ks := ks0) (Z := ((false, yCheck), 8) :: toldZ) T.tidy ha (by decide +kernel) P2.flat (ks0_holds y2) r
  exact ((P2.less (by decide)).trans (P3.less (by decide)) : Past toldZ (A 2) g g').telling B.flat ha.2 (fun _ h => h) E
end

/-! ## The life of a check -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64}

/-- How long the data of the account at `a` is, as its header has it. -/
def lenAt_ (g : GuestMem) (a : Nat) : Nat := ((wd g (a + aLen)).getD 0).toNat

/-- The account at `a'` in `g'` has the length and the data of the one at `a` in `g`. -/
structure Laid (g : GuestMem) (a : Nat) (g' : GuestMem) (a' : Nat) : Prop where
  len : wd g' (a' + aLen) = wd g (a + aLen)
  word : ∀ o, o + 8 ≤ lenAt_ g a → dw g' a' o = dw g a o
  byte : ∀ o, o < lenAt_ g a → (memOf g').byte (.ofNat (a' + (aData + o))) = (memOf g).byte (.ofNat (a + (aData + o)))

theorem Laid.bytes {g g' : GuestMem} {a a' : Nat} (h : Laid g a g' a') {o n : Nat} (hn : o + n ≤ lenAt_ g a) : bytesAt g' (.ofNat (a' + (aData + o))) n = bytesAt g (.ofNat (a + (aData + o))) n :=
  List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    rw [ofNat_add, ofNat_add, show a' + (aData + o) + i = a' + (aData + (o + i)) by omega, show a + (aData + o) + i = a + (aData + (o + i)) by omega]
    exact h.byte _ (by omega)

/-- **A check says what it was told wherever its bytes are.** -/
theorem Telling.laid {g g' : GuestMem} {a a' : Nat} {es : List Exit} (h : Laid g a g' a') (E : Telling K g a es) : Telling K g' a' es := by
  obtain ⟨x, hx, ex⟩ := E.long
  have long : 1072 ≤ lenAt_ g a := by
    unfold lenAt_
    rw [hx]; exact ex
  have dg : ∀ o, o + 32 ≤ 1072 → dgOf g' (.ofNat (a' + (aData + o))) = dgOf g (.ofNat (a + (aData + o))) := fun o ho => by
    have := h.bytes (o := o) (n := 32) (by omega); rw [bytes_dg, bytes_dg] at this; exact dgB_inj this
  have wo : ∀ o, o + 8 ≤ 1072 → wAt g' (.ofNat (a' + (aData + o))) = wAt g (.ofNat (a + (aData + o))) := fun o ho => by
    have := h.bytes (o := o) (n := 8) (by omega); rw [bytes_word, bytes_word] at this; exact leB_inj this
  refine ⟨⟨E.told.few, (h.word 720 (by omega)).trans E.told.count, ?_, fun i hi od => ?_⟩, ⟨x, h.len.trans hx, ex⟩, E.begun.imp id fun b => (h.word 1024 (by omega)).trans b⟩
  · obtain ⟨x, hx, e⟩ := E.told.total
    exact ⟨x, (h.word 728 (by omega)).trans hx, e⟩
  · have f := E.told.front i hi od
    have e : bw bFrontier + 32 * i = aData + (736 + 32 * i) := by rw [show bw bFrontier = 824 from rfl, show aData = 88 from rfl]; omega
    rw [e] at f ⊢
    rw [dg _ (by omega), show dgOf g' (.ofNat (a' + bw bVault)) = dgOf g (.ofNat (a + bw bVault)) from dg 576 (by decide), show wAt g' (.ofNat (a' + bw bSeq)) = wAt g (.ofNat (a + bw bSeq)) from wo 608 (by decide)]
    exact f

/-- **The life of a check's account**: the program makes it, tells it and finds it whole, whoever sends that and as often as they like; and whatever else happens leaves its length and its data. -/
inductive CheckLife (S : Runtime) : GuestMem → Nat → Prop where
  | taken {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : take.eval S statements (n + 1) d g = .ok g') : CheckLife S g' (A 2)
  | told {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (was : CheckLife S g (A 2)) (B : Began g0 g c A L D l) (r : flows.eval S statements (n + 1) d g = .ok g') : CheckLife S g' (A 2)
  | whole {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (was : CheckLife S g (A 2)) (B : Began g0 g c A L D l) (r : checkSettle.eval S statements (n + 1) d g = .ok g') : CheckLife S g' (A 2)
  | other {g g' : GuestMem} {a a' : Nat} (was : CheckLife S g a) (laid : Laid g a g' a') : CheckLife S g' a'

/-- **At each moment of its life there are exits that a check was told.** -/
theorem check_told (T : Tidy' S) (H : Hashes S K) {g : GuestMem} {a : Nat} (life : CheckLife S g a) : ∃ es, Telling K g a es := by
  induction life with
  | taken B r => exact ⟨[], take_tells T B r⟩
  | told _ B r ih => exact ih.elim fun _ E => ⟨_, flows_tells T H B r E⟩
  | whole _ B r ih => exact ih.elim fun es E => ⟨es, check_settle_tells T B r E⟩
  | other _ laid ih => exact ih.elim fun es E => ⟨es, E.laid laid⟩

/-- **What a settlement takes for granted of its check** (`Fit.settle`), of an account that has had such a life whenever it is this program's and bears a check's tag. -/
theorem settles_by_a_check (T : Tidy' S) (H : Hashes S K) {g : GuestMem} {A : Nat → Nat} {D l : Nat} (life : Proof_ g A D l → CheckLife S g (A 7)) : Proof_ g A D l → ∃ es, Told K g (A 7) es := fun p =>
  (check_told T H (life p)).elim fun es E => ⟨es, E.told⟩
end

#assert_std_axioms take_tells flows_tells check_settle_tells Telling.laid check_told settles_by_a_check
end SolanaLift.Vault.Settle
