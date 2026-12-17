-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingCert

/-!
# The wiring fields of a sparse table

`P3HidingMaps.wirePacket` is the wiring prover's message stream on a
committed table: the share round, then one product round per variable of the
weights against the table folded at the coins so far. `P3HidingCert.wiresOK`
needs those fields on every generator of a certificate, and a generator has
few nonzero bits next to the `2^23` of the table.

This module evaluates the fields over the entries of a sparse table. A table
is a list of (index, value) entries (`sem`). Folding it at a coin folds each
entry (`foldS`, `foldS_sem`), and the two fields of a product round are sums
over the entries (`lowS`, `leadS`, `lowS_eq`, `leadS_eq`), so with the weight
tables of the rounds (`tables`: the weights, then the weights folded at each
coin) the whole stream is `sparseFields` (`sparse_round`), and `wire_sparse`
is the statement for `wirePacket`: for every weight table, every tape and
every table whose share fold is `sem sp`,

    fields (wirePacket w z n) [] (s :: ts) = dotS w sp0 :: sparseFields (tables w ts) sp ts.

**S03.** One lane of a table of cells, folded at the share coin, is the
sparse table `laneSp` (`lane_fold`): logical bit `b + 64 (l + 256 g)` carries
`1 + s` for a set bit of the first share's word and `s` for one of the
second's. So `s03Wire` of a lane is `laneFields` (`s03Wire_lane`), a table of
cells is the XOR of its lanes (`ofCells_lanes`), and a generator's wiring
fields are `Cert.genWire` (`genWire_eq`). `Cert.acceptsWith` is
`P3HidingCert.Cert.accepts` with the wire check through `genWire`, and
`accepts_of_with` proves it accepts only what `accepts` does, for any weight
tables equal to `tables` of the S03 weights; `accepts_of_fast` is the
instance at `tables` itself.

**What a run still needs.** The cost of `genWire` is two products per entry,
round and lane, given the weight tables. Three things are not here:
* the weight tables as data. `tables w ts` is the definition, and the S03
  weight of one table bit is by definition a sum over all `2^22` gate bits.
  A table accumulated from the gate sides' terms and the mask fields (what
  `p3_native_hiding::wire_coefficients` builds), folded coin by coin, with
  the theorem that it equals `tables w ts`, discharges `accepts_of_with`'s
  two hypotheses;
* fewer entries. A lane of a generator has up to 2 · 64 · 256 entries in
  every round. Entries with the same index can be merged after each fold
  (after the six bit rounds 256 indices are left), entries whose weights
  vanish dropped, and the rounds of the 64 shifts `X^q` shared; each is an
  equality of `sem`;
* field arithmetic on machine words in place of `P3GateField.F`'s lists.
-/
namespace Dreggference.Evm.P3HidingWire
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3HidingMaps

/-! ## Sparse tables -/

section Sparse
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The table with value `e.2` at index `e.1` and zero elsewhere. -/
def single (e : Nat × R) (j : Nat) : R := if e.1 = j then e.2 else zero

/-- The table a list of (index, value) entries stands for: entry values at
the same index add. -/
def sem (sp : List (Nat × R)) (j : Nat) : R := (sp.map fun e => single e j).foldr add zero

omit [DecidableEq R] in
/-- An additive reading of a sparse table is the sum of its readings of the
entries. -/
theorem sem_linear (Φ : (Nat → R) → R) (h0 : Φ (fun _ => zero) = zero)
    (hadd : ∀ f g, Φ (fun j => add (f j) (g j)) = add (Φ f) (Φ g)) :
    ∀ sp : List (Nat × R), Φ (sem sp) = (sp.map fun e => Φ (single e)).foldr add zero
  | [] => h0
  | e :: sp => by
    show Φ (fun j => add (single e j) (sem sp j)) = add (Φ (single e)) _
    rw [hadd, sem_linear Φ h0 hadd sp]

omit [DecidableEq R] in
theorem sem_append (x y : List (Nat × R)) (j : Nat) : sem (x ++ y) j = add (sem x j) (sem y j) := by
  induction x with
  | nil => exact (LawfulCommRing.zero_add _).symm
  | cons e x ih =>
    show add (single e j) (sem (x ++ y) j) = add (add (single e j) (sem x j)) (sem y j)
    rw [ih, LawfulCommRing.add_assoc]

omit [DecidableEq R] in
theorem sem_flatMap (f : Nat → List (Nat × R)) (j : Nat) : ∀ n,
    sem ((List.range n).flatMap f) j = sumTo (fun g => sem (f g) j) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, sem_append, sem_flatMap f j n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

omit [DecidableEq R] in
private theorem foldr_congr {f g : Nat × R → R} : ∀ (sp : List (Nat × R)),
    (∀ e ∈ sp, f e = g e) → (sp.map f).foldr add zero = (sp.map g).foldr add zero
  | [], _ => rfl
  | e :: sp, h => by
    show add (f e) _ = add (g e) _
    rw [h e List.mem_cons_self, foldr_congr sp fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `Σ_i w i · b i` over the entries of `b`. -/
def dotS (w : Nat → R) (sp : List (Nat × R)) : R := (sp.map fun e => mul (w e.1) e.2).foldr add zero

/-- The value at zero of a product round, over the entries of `b`. -/
def lowS (a : Nat → R) (sp : List (Nat × R)) : R :=
  (sp.map fun e => if e.1 % 2 = 0 then mul (a e.1) e.2 else zero).foldr add zero

/-- The leading coefficient of a product round, over the entries of `b`. -/
def leadS (a : Nat → R) (sp : List (Nat × R)) : R :=
  (sp.map fun e => mul (add (a (2 * (e.1 / 2))) (a (2 * (e.1 / 2) + 1))) e.2).foldr add zero

/-- One fold of a sparse table at the coin `t`, entry by entry. -/
def foldS (sp : List (Nat × R)) (t : R) : List (Nat × R) :=
  sp.map fun e => (e.1 / 2, if e.1 % 2 = 1 then mul t e.2 else mul (add one t) e.2)

omit [DecidableEq R] in
theorem dot_eq (w : Nat → R) (n : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ n) :
    sumTo (fun i => mul (w i) (sem sp i)) (2 ^ n) = dotS w sp := by
  rw [sem_linear (fun b => sumTo (fun i => mul (w i) (b i)) (2 ^ n))
    (sumTo_eq_zero _ fun _ _ => LawfulCommRing.mul_zero _)
    (fun f g => by simp only [LawfulCommRing.left_distrib, sumTo_add])]
  apply foldr_congr
  intro e he
  show sumTo (fun i => mul (w i) (single e i)) (2 ^ n) = mul (w e.1) e.2
  rw [P3HidingCert.sumTo_single _ e.1 _ (bound e he) (fun i _ ne => by
    rw [single, ite_eq_right (Ne.symm ne), LawfulCommRing.mul_zero]), single, ite_eq_left rfl]

omit [DecidableEq R] in
private theorem half_lt {i m : Nat} (h : i < 2 ^ (m + 1)) : i / 2 < 2 ^ m := by
  rw [Nat.pow_succ] at h
  omega

omit [DecidableEq R] in
theorem lowS_eq (a : Nat → R) (m : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ (m + 1)) :
    low a (sem sp) m = lowS a sp := by
  rw [sem_linear (fun b => low a b m)
    (sumTo_eq_zero _ fun _ _ => LawfulCommRing.mul_zero _)
    (fun f g => by simp only [low, LawfulCommRing.left_distrib, sumTo_add])]
  apply foldr_congr
  intro e he
  show sumTo (fun j => mul (a (2 * j)) (single e (2 * j))) (2 ^ m) = _
  by_cases even : e.1 % 2 = 0
  · rw [ite_eq_left even, P3HidingCert.sumTo_single _ (e.1 / 2) _ (half_lt (bound e he))
      (fun j _ ne => by
        rw [single, ite_eq_right (by omega), LawfulCommRing.mul_zero]),
      show 2 * (e.1 / 2) = e.1 by omega, single, ite_eq_left rfl]
  · rw [ite_eq_right even]
    exact sumTo_eq_zero _ fun j _ => by
      rw [single, ite_eq_right (by omega), LawfulCommRing.mul_zero]

omit [DecidableEq R] in
theorem leadS_eq (a : Nat → R) (m : Nat) (sp : List (Nat × R)) (bound : ∀ e ∈ sp, e.1 < 2 ^ (m + 1)) :
    lead a (sem sp) m = leadS a sp := by
  rw [sem_linear (fun b => lead a b m)
    (sumTo_eq_zero _ fun _ _ => by
      rw [LawfulCommRing.add_zero, LawfulCommRing.mul_zero])
    (fun f g => by
      simp only [lead]
      rw [← sumTo_add]
      apply sumTo_congr
      intro j _
      rw [add_add_add_comm (f (2 * j)), LawfulCommRing.left_distrib])]
  apply foldr_congr
  intro e he
  show sumTo (fun j => mul (add (a (2 * j)) (a (2 * j + 1)))
    (add (single e (2 * j)) (single e (2 * j + 1)))) (2 ^ m) = _
  rw [P3HidingCert.sumTo_single _ (e.1 / 2) _ (half_lt (bound e he)) (fun j _ ne => by
    rw [single, single, ite_eq_right (by omega), ite_eq_right (by omega), LawfulCommRing.add_zero,
      LawfulCommRing.mul_zero])]
  congr 1
  by_cases even : e.1 % 2 = 0
  · rw [single, single, ite_eq_left (by omega), ite_eq_right (by omega), LawfulCommRing.add_zero]
  · rw [single, single, ite_eq_right (by omega), ite_eq_left (by omega), LawfulCommRing.zero_add]

omit [DecidableEq R] in
private theorem sub2 (two : ∀ x : R, add x x = zero) (x y : R) : sub x y = add x y := by
  have neg : neg y = y := by
    apply add_left_cancel (a := y)
    rw [add_right_neg, two]
  rw [sub_eq_add_neg, neg]

omit [DecidableEq R] in
private theorem fold_single (two : ∀ x : R, add x x = zero) (e : Nat × R) (t : R) :
    foldLow (single e) t =
      single (e.1 / 2, if e.1 % 2 = 1 then mul t e.2 else mul (add one t) e.2) := by
  funext j
  unfold foldLow
  rw [sub2 two]
  by_cases hj : e.1 / 2 = j
  · by_cases odd : e.1 % 2 = 1
    · rw [single, single, single, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hj,
        ite_eq_left odd, LawfulCommRing.zero_add, LawfulCommRing.add_zero]
    · rw [single, single, single, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hj,
        ite_eq_right odd, LawfulCommRing.zero_add, LawfulCommRing.right_distrib,
        LawfulCommRing.one_mul]
  · rw [single, single, single, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hj,
      LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

omit [DecidableEq R] in
/-- **Folding a sparse table folds its entries.** -/
theorem foldS_sem (two : ∀ x : R, add x x = zero) (t : R) :
    ∀ sp : List (Nat × R), foldLow (sem sp) t = sem (foldS sp t)
  | [] => by
    funext j
    show add zero (mul t (sub zero zero)) = zero
    rw [sub2 two, LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | e :: sp => by
    show foldLow (fun j => add (single e j) (sem sp j)) t = fun j => add (single _ j) (sem (foldS sp t) j)
    rw [foldLow_add, foldS_sem two t sp, fold_single two]

/-! ## The product rounds over the entries -/

/-- The fields the product rounds of `Σ_j a j * b j` send along the coins. -/
def roundFields (a b : Nat → R) : Nat → List R → List R
  | m + 1, t :: ts => low a b m :: lead a b m :: roundFields (foldLow a t) (foldLow b t) m ts
  | _, _ => []

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem fields_shift (f : List R → Packet R) (pre : List R) :
    ∀ (ts pref : List R), fields f (pre ++ pref) ts = fields (fun p => f (pre ++ p)) pref ts
  | [], _ => rfl
  | t :: ts, pref => by
    simp only [fields]
    rw [← fields_shift f pre ts (pref ++ [t]), List.append_assoc]

omit [DecidableEq R] in
theorem fields_round : ∀ (ts : List R) (k : Nat) (a b : Nat → R), ts.length ≤ k →
    fields (roundPacket a b k) [] ts = roundFields a b k ts
  | [], k, _, _, _ => by cases k <;> rfl
  | t :: ts, 0, _, _, h => by simp at h
  | t :: ts, m + 1, a, b, h => by
    have shift := fields_shift (roundPacket a b (m + 1)) [t] ts []
    simp only [List.append_nil] at shift
    show low a b m :: ([lead a b m] ++ fields (roundPacket a b (m + 1)) ([] ++ [t]) ts) = _
    rw [List.nil_append, shift]
    show low a b m :: lead a b m :: fields (roundPacket (foldLow a t) (foldLow b t) m) [] ts = _
    rw [fields_round ts m _ _ (by simpa using h)]
    rfl

/-- The weight tables of the rounds: `a`, then `a` folded at each coin. -/
def tables (a : Nat → R) : List R → List (Nat → R)
  | [] => []
  | t :: ts => a :: tables (foldLow a t) ts

/-- The product rounds against a sparse table, over its entries. -/
def sparseFields : List (Nat → R) → List (Nat × R) → List R → List R
  | a :: as, sp, t :: ts => lowS a sp :: leadS a sp :: sparseFields as (foldS sp t) ts
  | _, _, _ => []

omit [DecidableEq R] in
/-- **The product rounds of a sparse table**: with the weight tables of the
rounds, the fields are sums over the table's entries. -/
theorem sparse_round (two : ∀ x : R, add x x = zero) : ∀ (ts : List R) (k : Nat) (a : Nat → R)
    (sp : List (Nat × R)), ts.length ≤ k → (∀ e ∈ sp, e.1 < 2 ^ k) →
    sparseFields (tables a ts) sp ts = roundFields a (sem sp) k ts
  | [], k, _, _, _, _ => by cases k <;> rfl
  | t :: ts, 0, _, _, h, _ => by simp at h
  | t :: ts, m + 1, a, sp, h, bound => by
    show lowS a sp :: leadS a sp :: sparseFields (tables (foldLow a t) ts) (foldS sp t) ts =
      low a (sem sp) m :: lead a (sem sp) m :: roundFields (foldLow a t) (foldLow (sem sp) t) m ts
    rw [sparse_round two ts m (foldLow a t) (foldS sp t) (by simpa using h) (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        exact half_lt (bound x hx)),
      lowS_eq a m sp bound, leadS_eq a m sp bound, foldS_sem two t sp]

omit [DecidableEq R] in
/-- **The wiring fields of a table whose share fold is sparse.** `sp0` holds
the first share (the table at even indices) and `sp` the table folded at the
share coin `s`. -/
theorem wire_sparse (two : ∀ x : R, add x x = zero) (w z : Nat → R) (n : Nat) (s : R) (ts : List R)
    (sp0 sp : List (Nat × R)) (len : ts.length ≤ n)
    (h0 : (fun i => z (2 * i)) = sem sp0) (b0 : ∀ e ∈ sp0, e.1 < 2 ^ n)
    (hs : foldLow z s = sem sp) (bs : ∀ e ∈ sp, e.1 < 2 ^ n) :
    fields (wirePacket w z n) [] (s :: ts) = dotS w sp0 :: sparseFields (tables w ts) sp ts := by
  have shift := fields_shift (wirePacket w z n) [s] ts []
  simp only [List.append_nil] at shift
  show sumTo (fun i => mul (w i) (z (2 * i))) (2 ^ n) ::
    ([] ++ fields (wirePacket w z n) ([] ++ [s]) ts) = _
  rw [List.nil_append, List.nil_append, shift]
  show _ :: fields (roundPacket w (foldLow z s) n) [] ts = _
  rw [fields_round ts n _ _ len, hs, ← sparse_round two ts n w sp len bs, ← dot_eq w n sp0 b0, ← h0]

end Sparse

/-! ## One lane of the S03 table as a sparse table -/

open Dreggference.Evm.P3GateField Dreggference.Evm.P3GatePrivacy Dreggference.Evm.P3Privacy
open Dreggference.Evm.P3HidingOpening Dreggference.Evm.P3HidingCert

/-- The table with the word `V p` at high position `p` of lane `l`. -/
def laneT (V : Nat → GF2_64) (l : Nat) (p l' : Nat) : GF2_64 := if l' = l then V p else zero

/-- The entries of `laneT V l` folded at the share coin `s`: logical bit
`b + 64 (l + 256 g)` carries `1 + s` for a set bit of the first share's word
and `s` for one of the second's. -/
def laneSp (s : F) (V : Nat → GF2_64) (l : Nat) : List (Nat × F) :=
  (List.range 256).flatMap fun g => (List.range 64).flatMap fun b =>
    (if (V g).val.testBit b then [(b + 64 * (l + 256 * g), add one s)] else []) ++
      (if (V (g + 256)).val.testBit b then [(b + 64 * (l + 256 * g), s)] else [])

private theorem sem_bit (t : Bool) (i : Nat) (c : F) (j : Nat) :
    sem (if t then [(i, c)] else []) j = if i = j then mul c (bitF t) else zero := by
  cases t
  · show zero = _
    split
    · exact (LawfulCommRing.mul_zero _).symm
    · rfl
  · show add (if i = j then c else zero) zero = _
    rw [LawfulCommRing.add_zero]
    split
    · exact (LawfulCommRing.mul_one _).symm
    · rfl

theorem laneSp_sem (s : F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) (j : Nat) :
    sem (laneSp s V l) j =
      if j < 2 ^ 22 ∧ j / 64 % 256 = l then
        add (mul (add one s) (bitF ((V (j / 16384)).val.testBit (j % 64))))
          (mul s (bitF ((V (j / 16384 + 256)).val.testBit (j % 64))))
      else zero := by
  have cell : ∀ g b, sem ((if (V g).val.testBit b then [(b + 64 * (l + 256 * g), add one s)] else []) ++
        (if (V (g + 256)).val.testBit b then [(b + 64 * (l + 256 * g), s)] else [])) j =
      if b + 64 * (l + 256 * g) = j then
        add (mul (add one s) (bitF ((V g).val.testBit b))) (mul s (bitF ((V (g + 256)).val.testBit b)))
      else zero := by
    intro g b
    rw [sem_append, sem_bit, sem_bit]
    split
    · rfl
    · exact LawfulCommRing.add_zero _
  unfold laneSp
  rw [sem_flatMap]
  by_cases h : j < 2 ^ 22 ∧ j / 64 % 256 = l
  · rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := h
    have dj : j = j % 64 + 64 * (j / 64 % 256 + 256 * (j / 16384)) := by omega
    rw [P3HidingCert.sumTo_single _ (j / 16384) 256 (by omega) (fun g hg ne => by
      rw [sem_flatMap]
      exact sumTo_eq_zero 64 fun b hb => by
        rw [cell, ite_eq_right (by omega)]), sem_flatMap,
      P3HidingCert.sumTo_single _ (j % 64) 64 (by omega) (fun b hb ne => by
        rw [cell, ite_eq_right (by omega)]), cell, ite_eq_left (by omega)]
  · rw [ite_eq_right h]
    apply sumTo_eq_zero
    intro g hg
    rw [sem_flatMap]
    apply sumTo_eq_zero
    intro b hb
    rw [cell, ite_eq_right]
    intro e
    apply h
    omega

theorem laneSp_lt (s : F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    ∀ e ∈ laneSp s V l, e.1 < 2 ^ 22 := by
  intro e he
  simp only [laneSp, List.mem_flatMap, List.mem_range, List.mem_append] at he
  obtain ⟨g, hg, b, hb, h | h⟩ := he <;> split at h <;> simp at h <;> (subst h; show _ < 2 ^ 22; omega)

private theorem even_index (j : Nat) :
    highOf s03 (2 * j) = j / 16384 ∧ laneOf s03 (2 * j) = j / 64 % 256 ∧ bitOf (2 * j) = j % 64 ∧
    highOf s03 (2 * j + 1) = j / 16384 + 256 ∧ laneOf s03 (2 * j + 1) = j / 64 % 256 ∧
    bitOf (2 * j + 1) = j % 64 := by
  simp only [highOf_s03, laneOf_s03, bitOf, wordOf, shareOf]
  omega

/-- **The share fold of one lane is the sparse table `laneSp`.** -/
theorem lane_fold (s : F) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    foldLow (tableOf (ofCells (laneT V l))) s = sem (laneSp s V l) := by
  funext j
  rw [laneSp_sem s V l hl]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := even_index j
  have sub (x y : F) : sub x y = add x y := by
    have neg : neg y = y := by
      apply add_left_cancel (a := y)
      rw [add_right_neg, two]
    rw [sub_eq_add_neg, neg]
  unfold foldLow tableOf
  rw [sub]
  by_cases hj : j < 2 ^ 22
  · have h0 : 2 * j < s03.bits := by rw [s03_bits]; omega
    have h1 : 2 * j + 1 < s03.bits := by rw [s03_bits]; omega
    rw [ofCells_bit _ h0, ofCells_bit _ h1, e1, e2, e3, e4, e5, e6]
    unfold laneT
    by_cases hlane : j / 64 % 256 = l
    · rw [ite_eq_left hlane, ite_eq_left hlane, ite_eq_left ⟨hj, hlane⟩]
      field_alg
    · rw [ite_eq_right hlane, ite_eq_right hlane, ite_eq_right (fun h => hlane h.2)]
      have z : (zero : GF2_64).val.testBit (j % 64) = false := Nat.zero_testBit _
      rw [z]
      show add zero (mul s (add zero zero)) = zero
      rw [LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  · rw [ite_eq_right (fun h => hj h.1)]
    unfold ofCells
    rw [ofPred_bit, ofPred_bit, decide_eq_false (by rw [s03_bits]; omega),
      decide_eq_false (by rw [s03_bits]; omega)]
    show add zero (mul s (add zero zero)) = zero
    rw [LawfulCommRing.add_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem lane_even (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    (fun i => tableOf (ofCells (laneT V l)) (2 * i)) = sem (laneSp zero V l) := by
  rw [← lane_fold zero V l hl]
  funext i
  exact (foldLow_zero _ i).symm

/-- The wiring fields of one lane from the weight tables `as` of the rounds:
the share round over the first share's entries, then the product rounds over
the folded entries. `S03` sends the first 43. -/
def laneFields (w : Nat → F) (as : List (Nat → F)) (v : List F) (V : Nat → GF2_64) (l : Nat) :
    List F :=
  (dotS w (laneSp zero V l) :: sparseFields as (laneSp (v.headD zero) V l) v.tail).take 43

/-- **`s03Wire` of one lane, over its entries.** -/
theorem s03Wire_lane (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (hv : v ≠ []) (len : v.length ≤ 23) (V : Nat → GF2_64) (l : Nat) (hl : l < 256) :
    s03Wire basis pub u g e v (tableOf (ofCells (laneT V l))) =
      laneFields ((P3S03Program.system basis pub).program.weight u g e)
        (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v V l := by
  obtain ⟨s, ts, rfl⟩ := List.exists_cons_of_ne_nil hv
  unfold s03Wire laneFields
  rw [wire_sparse two _ _ 22 s ts (laneSp zero V l) (laneSp s V l) (by simpa using len)
    (lane_even V l hl) (laneSp_lt zero V l hl) (lane_fold s V l hl) (laneSp_lt s V l hl)]
  rfl

/-! ## The generators' wiring fields, lane by lane -/

/-- The first 43 fields of a list, packed as the observer sees them. -/
def pack43 (fs : List F) : BitVec (192 * 43) := pack fun k : Fin 43 => fs.getD k.val zero

/-- The XOR of `f 0, …, f (k - 1)`. -/
def xorTo {n : Nat} (f : Nat → BitVec n) : Nat → BitVec n
  | 0 => 0
  | k + 1 => xorTo f k ^^^ f k

theorem map_xorTo {a b : Nat} (h : BitVec a → BitVec b) (lin : ∀ x y, h (x ^^^ y) = h x ^^^ h y)
    (f : Nat → BitVec a) : ∀ k, h (xorTo f k) = xorTo (fun l => h (f l)) k
  | 0 => by
    show h 0 = 0
    simpa using lin 0 0
  | k + 1 => by
    show h (xorTo f k ^^^ f k) = xorTo (fun l => h (f l)) k ^^^ h (f k)
    rw [lin, map_xorTo h lin f k]

theorem xorTo_congr {n : Nat} {f g : Nat → BitVec n} : ∀ k, (∀ l, l < k → f l = g l) →
    xorTo f k = xorTo g k
  | 0, _ => rfl
  | k + 1, h => by
    show xorTo f k ^^^ f k = xorTo g k ^^^ g k
    rw [xorTo_congr k (fun l hl => h l (by omega)), h k (by omega)]

/-- **A table of cells is the XOR of its lanes.** -/
theorem ofCells_lanes (T : Nat → Nat → GF2_64) :
    ofCells T = xorTo (fun l => ofCells (laneT (fun p => T p l) l)) 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have part : ∀ k, (xorTo (fun l => ofCells (laneT (fun p => T p l) l)) k).getLsbD j =
      (decide (laneOf s03 j < k) && (ofCells T).getLsbD j) := by
    intro k
    induction k with
    | zero => simp [xorTo]
    | succ k ih =>
      show (xorTo _ k ^^^ ofCells (laneT (fun p => T p k) k)).getLsbD j = _
      rw [BitVec.getLsbD_xor, ih, ofCells_bit _ hj, ofCells_bit _ hj]
      unfold laneT
      by_cases e : laneOf s03 j = k
      · rw [ite_eq_left e, e]
        simp
      · rw [ite_eq_right e]
        have z : (zero : GF2_64).val.testBit (bitOf j) = false := Nat.zero_testBit _
        rw [z, Bool.xor_false]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
  rw [part 256, decide_eq_true (by rw [laneOf_s03]; exact Nat.mod_lt _ (by decide)), Bool.true_and]

namespace Cert
open P3HidingCert.Cert
variable (c : P3HidingCert.Cert)

/-- The wiring fields of generator `i`, lane by lane over its entries, from
the weights `w` and the weight tables `as` of the rounds. -/
def genWire (w : Nat → F) (as : List (Nat → F)) (v : List F) (i : Nat) : BitVec (192 * 43) :=
  xorTo (fun l => pack43 (laneFields w as v (fun p => c.genT i p l) l)) 256

/-- The wire check over the entries: the tape has its 1 to 23 wiring coins
and, for each wire bit, the generators `solve` names have fields that sum to
it. -/
def wiresFast (w : Nat → F) (as : List (Nat → F)) (v : List F) : Bool :=
  !v.isEmpty && decide (v.length ≤ 23) &&
    (List.range (192 * 43)).all fun j =>
      if h : j < 192 * 43 then
        RankColumns.mix (fun i : Fin (64 * c.pairs.length) => genWire c w as v i.val)
          (ofPred _ (c.solve j)) == RankColumns.unit (⟨j, h⟩ : Fin (192 * 43))
      else true

/-- The checker with the wire check over the generators' entries, from given
weight tables. -/
def acceptsWith (w : Nat → F) (as : List (Nat → F)) (free : Nat → Bool) (v : List F)
    (ood : List (F × Nat)) (selected : List Nat) (low : List F) : Bool :=
  let rows := highRowsK ((v.drop 15) ++ [v.headD zero]) ood selected
  c.quietOK free rows low && c.highOK free rows && c.lowOK free low && wiresFast c w as v

end Cert

/-- **A generator's wiring fields are `genWire`** at the S03 weights and
their round tables, when its shares agree off the free words. -/
theorem genWire_eq (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (hv : v ≠ []) (len : v.length ≤ 23)
    (i : Nat) (sym : Sym free (c.genT i)) :
    s03W basis pub u g e v (embed s03 free (pre (ofCells (c.genT i)))) =
      Cert.genWire c ((P3S03Program.system basis pub).program.weight u g e)
        (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v i := by
  rw [embed_pre free _ sym, ofCells_lanes, map_xorTo _ (s03W_xor basis pub u g e v)]
  apply xorTo_congr
  intro l hl
  show pack43 (s03Wire basis pub u g e v (tableOf (ofCells (laneT (fun p => c.genT i p l) l)))) = _
  rw [s03Wire_lane basis pub u g e v hv len _ l hl]

/-- **The checker over the entries accepts only what `Cert.accepts` does.**
`w` and `as` are the S03 weights at the tape and their round tables; the
hypotheses hold by `rfl` for `tables` itself (`accepts_of_fast`), and a
faster source of the tables discharges them by proving it equal. -/
theorem accepts_of_with (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F) (w : Nat → F) (as : List (Nat → F))
    (hw : w = (P3S03Program.system basis pub).program.weight u g e) (has : as = tables w v.tail)
    (ok : Cert.acceptsWith c w as free v ood selected low = true) :
    c.accepts free basis pub u g e v ood selected low = true := by
  subst hw has
  simp only [Cert.acceptsWith, Cert.wiresFast, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨q, h⟩, l⟩, ⟨hv, len⟩, wires⟩ := ok
  have hv' : v ≠ [] := by
    intro e
    rw [e] at hv
    simp at hv
  have len' : v.length ≤ 23 := of_decide_eq_true len
  have images : (fun i : Fin (64 * c.pairs.length) =>
      s03W basis pub u g e v (embed s03 free (pre (ofCells (c.genT i.val))))) =
      fun i : Fin (64 * c.pairs.length) =>
        Cert.genWire c ((P3S03Program.system basis pub).program.weight u g e)
          (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v i.val := by
    funext i
    apply genWire_eq c free basis pub u g e v hv' len'
    have d := c.pair_ok q (i.val / 64)
    apply sym_tensor
    intro g' l' hg hl hf
    rcases d.sym g' l' hg hl hf with e | e
    · exact .inl (by rw [e])
    · exact .inr e
  simp only [P3HidingCert.Cert.accepts, P3HidingCert.Cert.wiresOK, Bool.and_eq_true]
  refine ⟨⟨⟨q, h⟩, l⟩, ?_⟩
  rw [images]
  exact wires

/-- The checker over the entries with the round tables by definition. -/
theorem accepts_of_fast (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F)
    (ok : Cert.acceptsWith c ((P3S03Program.system basis pub).program.weight u g e)
      (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) free v ood selected
      low = true) :
    c.accepts free basis pub u g e v ood selected low = true :=
  accepts_of_with c free basis pub u g e v ood selected low _ _ rfl rfl ok

end Dreggference.Evm.P3HidingWire

open Dreggference.Evm.P3HidingWire in
#assert_std_axioms sem_linear dot_eq lowS_eq leadS_eq foldS_sem fields_round sparse_round wire_sparse
  laneSp_sem lane_fold s03Wire_lane ofCells_lanes genWire_eq accepts_of_with accepts_of_fast
