-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingWire
import Dreggference.Evm.P3MaskClosed
import Dreggference.Evm.P3OrdinarySplit
import Dreggference.Evm.P3OrdinaryTables

/-!
# The S03 weights as data

`P3HidingWire.accepts_of_with` reduces the wire check of the S03 certificate
checker to sums over a generator's entries, given the weights `w` of the S03
program at the tape and their round tables `as`, with two hypotheses:
`w = (system basis pub).program.weight u g e` and `as = tables w v.tail`. By
definition one weight is a sum over all `2^22` gate bits. This module gives the
weights as a list of entries and as an array, and discharges both hypotheses.

**Entries** (`weightEntries`). Gate `G`, bit `b`, side `σ`: every term `(x, op)`
of the side whose shift moves input bit `s` of word `x` to output bit `b`
(`opBit op b = some s`) gives the entry `(64 x + s, eq(u, 64 G + b) γ^σ)`,
with `eq(u, 64 G + b)` split as `tab (u.take 6) b · tab (u.drop 6) G`
(`gateEntries`); mask field `f` gives `(64 (maskAt + 4 f + k / 64) + k % 64,
maskW f · basis k)` for its 192 bits `k` (`maskEntries`, with the field weights
`P3MaskClosed.maskW` the verifier's mask terms use). `weight_sem`: at a gate
point of 22 coordinates, in every integral domain of characteristic two, for
every basis, statement and challenges,

    (system basis pub).program.weight u g e j = sem (weightEntries basis pub u g e) j.

The proof is structural: `mle` is the sum against `eqTab`, a gate side's bit
form on a unit table is the sum of its terms' indicators, and the masks' part
is `P3MaskClosed.weight_closed`. The graph is never evaluated.

**Array** (`weightArray`). The entries added into an array of `2^22` zeros
(`addAt`, `foldl_addAt`), gate by gate and bit by bit with the two equality
tables and the rows as arrays, so the entry list is never built
(`weightArray_eq`: its reading is the weight table). `foldArr` folds an array
at a coin and `arrTables` lists the round tables (`arrTables_eq`).

**The checker** `acceptsRun` is `Cert.acceptsWith` at these arrays, after a
check that the gate point has 22 coordinates. `accepts_of_run` proves it
accepts only what `P3HidingCert.Cert.accepts` does, with no hypothesis, and
`s03_hiding_run` is the S03 hiding theorem with `acceptsRun` at the tape as its
one hypothesis.
-/
namespace Dreggference.Evm.P3HidingWeights
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear Dreggference.Evm.P3S03Program
open Dreggference.Evm.P3HidingWire
open Dreggference.Evm.P3OrdinaryTape (tab maskWeight total total_range regroup_sides mle_horner tab_eq
  tab_append)
open Dreggference.Evm.P3MaskClosed (maskW weight_closed)

variable {R : Type} [LawfulIntegralDomain R]

/-! ## The entries of one gate bit -/

theorem sem_cons (e : Nat × R) (L : List (Nat × R)) (j : Nat) :
    sem (e :: L) j = add (P3HidingWire.single e j) (sem L j) := rfl

/-- The entries of bit `b` of a linear form: each term the form reads at that
bit, with value `c`. -/
def termEntries (l : SlabLin) (b : Nat) (c : R) : List (Nat × R) :=
  l.terms.filterMap fun x => (opBit x.2 b).map fun s => (64 * x.1 + s, c)

private theorem terms_sem (b : Nat) (c : R) (j : Nat) : ∀ ts : List (Nat × SlabShiftOp),
    sem (ts.filterMap fun x => (opBit x.2 b).map fun s => (64 * x.1 + s, c)) j =
      mul c ((ts.map (termBit b · (unit j))).foldr add zero)
  | [] => (mul_zero c).symm
  | x :: ts => by
    rw [List.map_cons, List.foldr_cons, left_distrib, ← terms_sem b c j ts]
    unfold termBit
    cases h : opBit x.2 b with
    | none =>
      simp only [List.filterMap_cons, h, Option.map_none, Option.elim_none, mul_zero, zero_add]
    | some s =>
      simp only [List.filterMap_cons, h, Option.map_some, Option.elim_some]
      rw [sem_cons]
      congr 1
      unfold P3HidingWire.single unit
      by_cases e : 64 * x.1 + s = j
      · rw [ite_eq_left e, ite_eq_left e, LawfulCommRing.mul_one]
      · rw [ite_eq_right e, ite_eq_right e, LawfulCommRing.mul_zero]

theorem termEntries_sem (l : SlabLin) (b : Nat) (c : R) (j : Nat) :
    sem (termEntries l b c) j = mul c (linBit l b (unit j)) :=
  terms_sem b c j l.terms

/-- The three sides of gate bit `b` of row `r`, joined by powers of `g`, on the
unit table at `j`. -/
def sideAt (r : SlabAndRow) (b : Nat) (g : R) (j : Nat) : R :=
  add (linBit r.a b (unit j)) (mul g (add (linBit r.b b (unit j)) (mul g (linBit r.c b (unit j)))))

/-- The entries of gate bit `b` of row `r` with weight `c`. -/
def bitEntries (r : SlabAndRow) (b : Nat) (g c : R) : List (Nat × R) :=
  termEntries r.a b c ++ (termEntries r.b b (mul c g) ++ termEntries r.c b (mul c (mul g g)))

theorem bitEntries_sem (r : SlabAndRow) (b : Nat) (g c : R) (j : Nat) :
    sem (bitEntries r b g c) j = mul c (sideAt r b g j) := by
  rw [bitEntries, sem_append, sem_append, termEntries_sem, termEntries_sem, termEntries_sem]
  unfold sideAt
  field_alg

/-! ## The gate part -/

/-- The gate sides' part of the weight of table bit `j`. -/
def gateW (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => sideAt (rowAt pub (i / 64)) (i % 64) g j) u

/-- Every gate bit's entries, gate by gate. -/
def gateEntries (pub : List (BitVec 64)) (u : List R) (g : R) : List (Nat × R) :=
  (List.range 65536).flatMap fun G => (List.range 64).flatMap fun b =>
    bitEntries (rowAt pub G) b g (mul (tab (u.take 6) b) (tab (u.drop 6) G))

theorem gate_sem (two : ∀ x : R, add x x = zero) (pub : List (BitVec 64)) (u : List R)
    (hu : u.length = 22) (g : R) (j : Nat) :
    gateW pub u g j = sem (gateEntries pub u g) j := by
  unfold gateW gateEntries
  rw [← sum_eq_mul_eq_mle, hu, show (2 : Nat) ^ 22 = 64 * 65536 from rfl, sumTo_mul_split,
    sem_flatMap]
  apply sumTo_congr
  intro G _
  rw [sem_flatMap]
  apply sumTo_congr
  intro b hb
  rw [bitEntries_sem, ← tab_eq two, ← List.take_append_drop 6 u, tab_append,
    List.take_append_drop, List.length_take, hu, show min 6 22 = 6 from rfl,
    show (2 : Nat) ^ 6 = 64 from rfl, show (b + 64 * G) % 64 = b by omega,
    show (b + 64 * G) / 64 = G by omega]

/-! ## The masks' part -/

/-- Mask field `f`'s 192 bits, each with the field's weight times its basis
element. -/
def maskEntries (basis : Nat → R) (u : List R) (g e : R) : List (Nat × R) :=
  (List.range 71).flatMap fun f => (List.range 192).flatMap fun k =>
    [(64 * (maskAt + 4 * f + k / 64) + k % 64, mul (maskW 22 u g e f) (basis k))]

theorem mask_sem (basis : Nat → R) (u : List R) (hu : u.length = 22) (g e : R) (j : Nat) :
    maskWeight basis u g e j = sem (maskEntries basis u g e) j := by
  have closed := weight_closed 22 (by decide) u hu g e (fun f => maskField basis f (unit j))
    (fun i => (roundMask basis i).packet (unit j)) rfl (fun i h1 h2 => by
      show (roundMask basis i).packet (unit j) = _
      unfold roundMask
      rw [ite_eq_right (by omega), ite_eq_left h2]
      rfl)
  unfold maskWeight
  refine closed.trans ?_
  unfold maskEntries
  rw [sem_flatMap]
  apply sumTo_congr
  intro f _
  rw [sem_flatMap]
  show mul (maskW 22 u g e f) (total _) = _
  rw [total_range, ← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  show _ = add (P3HidingWire.single _ j) zero
  rw [add_zero]
  unfold P3HidingWire.single unit
  by_cases h : 64 * (maskAt + 4 * f + k / 64) + k % 64 = j
  · rw [ite_eq_left h, ite_eq_left h, LawfulCommRing.mul_one]
  · rw [ite_eq_right h, ite_eq_right h, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]

/-! ## The weights -/

/-- **The entries of the S03 weights** at a gate point. -/
def weightEntries (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) :
    List (Nat × R) :=
  gateEntries pub u g ++ maskEntries basis u g e

/-- **The S03 weights are the table of their entries**, for every basis,
statement, gate point of 22 coordinates and pair of challenges. -/
theorem weight_sem (two : ∀ x : R, add x x = zero) (basis : Nat → R) (pub : List (BitVec 64))
    (u : List R) (hu : u.length = 22) (g e : R) (j : Nat) :
    (system basis pub).program.weight u g e j = sem (weightEntries basis pub u g e) j := by
  rw [weightEntries, sem_append, ← gate_sem two pub u hu, ← mask_sem basis u hu]
  unfold gateW sideAt maskWeight
  rw [mle_horner]
  show add (add (add (mle _ u) _) (mul g (add (add (mle _ u) _) (mul g (add (mle _ u) _))))) _ = _
  rw [regroup_sides, add_assoc]
  rfl

/-! ## Arrays -/

/-- The table an array stands for: zero past its end. -/
def readArr (a : Array R) (j : Nat) : R := a.getD j zero

/-- Add the entry's value at its index. -/
def addAt (a : Array R) (e : Nat × R) : Array R := a.modify e.1 fun x => add x e.2

theorem addAt_size (a : Array R) (e : Nat × R) : (addAt a e).size = a.size := Array.size_modify

theorem addAt_getD (a : Array R) (e : Nat × R) (he : e.1 < a.size) (j : Nat) :
    (addAt a e).getD j zero = add (a.getD j zero) (P3HidingWire.single e j) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, addAt, Array.getElem?_modify]
  unfold P3HidingWire.single
  by_cases h : e.1 = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, Array.getElem?_eq_getElem he]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

/-- **Adding a list of entries into an array** adds their table. -/
theorem foldl_addAt : ∀ (L : List (Nat × R)) (a : Array R), (∀ e ∈ L, e.1 < a.size) → ∀ j,
    (L.foldl addAt a).getD j zero = add (a.getD j zero) (sem L j)
  | [], a, _, j => (add_zero _).symm
  | e :: L, a, h, j => by
    rw [List.foldl_cons, foldl_addAt L (addAt a e)
      (fun x hx => (addAt_size a e).symm ▸ h x (List.mem_cons_of_mem _ hx)),
      addAt_getD a e (h e List.mem_cons_self), sem_cons, add_assoc]

omit [LawfulIntegralDomain R] in
private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
    Array.getElem_ofFn]
  rfl

theorem replicate_getD (n j : Nat) : (Array.replicate n (zero : R)).getD j zero = zero := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : j < n
  · rw [Array.getElem?_eq_getElem (by rw [Array.size_replicate]; exact h), Array.getElem_replicate]
    rfl
  · rw [Array.getElem?_eq_none (by rw [Array.size_replicate]; omega)]
    rfl

/-- An array of `n` zeros, built where it is used. -/
@[never_extract] def zeros (n : Nat) : Array R := Array.replicate n zero

theorem zeros_size (n : Nat) : (zeros (R := R) n).size = n := Array.size_replicate

/-- The equality table of the gate point's six bit coordinates. -/
def loArr (u : List R) : Array R := Array.ofFn (n := 64) fun b => tab (u.take 6) b.val

/-- The equality table of the gate point's sixteen gate coordinates. -/
def hiArr (u : List R) : Array R := Array.ofFn (n := 65536) fun G => tab (u.drop 6) G.val

/-- The rows of the S03 graph by gate. -/
def rowArr (pub : List (BitVec 64)) : Array SlabAndRow := Array.ofFn (n := 65536) fun G => rowAt pub G.val

/-- The gate bits' entries added into `a`, gate by gate and bit by bit. -/
def addGates (rows : Array SlabAndRow) (lo hi : Array R) (g : R) (a : Array R) : Array R :=
  (List.range 65536).foldl (fun a G =>
    (List.range 64).foldl (fun a b =>
      (bitEntries (rows.getD G zeroRow) b g (mul (lo.getD b zero) (hi.getD G zero))).foldl addAt a) a) a

/-- **The S03 weights as an array**: the gate bits' entries added into `2^22`
zeros, then the masks'. -/
def weightArray (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) : Array R :=
  (maskEntries basis u g e).foldl addAt (addGates (rowArr pub) (loArr u) (hiArr u) g (zeros (2 ^ 22)))

omit [LawfulIntegralDomain R] in
private theorem termEntries_lt (l : SlabLin) (hl : SideFits l) (b : Nat) (hb : b < 64) (c : R) :
    ∀ e ∈ termEntries l b c, e.1 < 2 ^ 22 := by
  intro e he
  simp only [termEntries, List.mem_filterMap, Option.map_eq_some_iff] at he
  obtain ⟨x, hx, s, hs, rfl⟩ := he
  have h1 := hl x hx
  have h2 := opBit_lt x.2 b hb s hs
  show 64 * x.1 + s < 2 ^ 22
  omega

private theorem weightEntries_lt (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) :
    ∀ x ∈ weightEntries basis pub u g e, x.1 < 2 ^ 22 := by
  intro x hx
  simp only [weightEntries, gateEntries, maskEntries, bitEntries, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_singleton] at hx
  rcases hx with ⟨G, hG, b, hb, h | h | h⟩ | ⟨f, hf, k, hk, rfl⟩
  · exact termEntries_lt _ (rowAt_fits pub G).1 b hb _ x h
  · exact termEntries_lt _ (rowAt_fits pub G).2.1 b hb _ x h
  · exact termEntries_lt _ (rowAt_fits pub G).2.2 b hb _ x h
  · show 64 * (65024 + 4 * f + k / 64) + k % 64 < 2 ^ 22
    omega

private theorem foldl_nested (N M : Nat) (f : Nat → Nat → List (Nat × R)) (a0 : Array R) :
    (List.range N).foldl (fun a G => (List.range M).foldl (fun a b => (f G b).foldl addAt a) a) a0 =
      ((List.range N).flatMap fun G => (List.range M).flatMap fun b => f G b).foldl addAt a0 := by
  simp only [List.foldl_flatMap]

private theorem flatMap_range_congr {β : Type} (f g : Nat → List β) : ∀ N, (∀ i, i < N → f i = g i) →
    (List.range N).flatMap f = (List.range N).flatMap g
  | 0, _ => rfl
  | N + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      flatMap_range_congr f g N (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, h N (by omega)]

theorem addGates_entries (pub : List (BitVec 64)) (u : List R) (g : R) (a : Array R) :
    addGates (rowArr pub) (loArr u) (hiArr u) g a = (gateEntries pub u g).foldl addAt a := by
  unfold addGates gateEntries
  rw [foldl_nested]
  refine congrArg (fun (L : List (Nat × R)) => L.foldl addAt a) ?_
  apply flatMap_range_congr
  intro G hG
  apply flatMap_range_congr
  intro b hb
  rw [rowArr, loArr, hiArr, getD_ofFn (fun G : Fin 65536 => rowAt pub G.val) zeroRow G hG,
    getD_ofFn _ _ _ hG, getD_ofFn _ _ _ hb]

theorem weightArray_entries (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) :
    weightArray basis pub u g e = (weightEntries basis pub u g e).foldl addAt (zeros (2 ^ 22)) := by
  rw [weightArray, addGates_entries, weightEntries, List.foldl_append]

/-- **The reading of `weightArray` is the S03 weight table**, at every index. -/
theorem weightArray_eq (two : ∀ x : R, add x x = zero) (basis : Nat → R) (pub : List (BitVec 64))
    (u : List R) (hu : u.length = 22) (g e : R) :
    readArr (weightArray basis pub u g e) = (system basis pub).program.weight u g e := by
  funext j
  rw [readArr, weightArray_entries, foldl_addAt _ _ (fun x hx => by
      rw [zeros_size]; exact weightEntries_lt basis pub u g e x hx),
    zeros, replicate_getD, zero_add, weight_sem two basis pub u hu]

/-! ## The round tables -/

/-- An array folded at a coin: entry `j` is `a(2j) + t (a(2j+1) - a(2j))`. -/
def foldArr (a : Array R) (t : R) : Array R :=
  Array.ofFn (n := (a.size + 1) / 2) fun j =>
    let x := a.getD (2 * j.val) zero
    add x (mul t (sub (a.getD (2 * j.val + 1) zero) x))

private theorem getD_out (a : Array R) (i : Nat) (hi : a.size ≤ i) : a.getD i zero = zero := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi]
  rfl

theorem foldArr_read (a : Array R) (t : R) :
    readArr (foldArr a t) = foldLow (readArr a) t := by
  funext j
  unfold foldLow readArr
  by_cases h : j < (a.size + 1) / 2
  · rw [foldArr, getD_ofFn _ _ _ h]
  · rw [getD_out _ _ (by rw [foldArr, Array.size_ofFn]; omega), getD_out a (2 * j) (by omega),
      getD_out a (2 * j + 1) (by omega), sub_self, mul_zero, add_zero]

/-- The round tables of an array: the array, then its folds at each coin. -/
def arrTables (a : Array R) : List R → List (Array R)
  | [] => []
  | t :: ts => a :: arrTables (foldArr a t) ts

theorem arrTables_eq : ∀ (a : Array R) (ts : List R),
    (arrTables a ts).map readArr = tables (readArr a) ts
  | _, [] => rfl
  | a, t :: ts => by
    show readArr a :: (arrTables (foldArr a t) ts).map readArr = _ :: tables _ ts
    rw [arrTables_eq (foldArr a t) ts, foldArr_read]

/-! ## The checker at the arrays -/

open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingCert Dreggference.Evm.P3HidingOpening

/-- **The S03 certificate checker at a tape**, with the weights and their
round tables as arrays. -/
def acceptsRun (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F) :
    Bool :=
  let W := weightArray basis pub u g e
  u.length == 22 &&
    Cert.acceptsWith c (readArr W) ((arrTables W v.tail).map readArr) free v ood selected low

/-- **`acceptsRun` accepts only what `Cert.accepts` does.** -/
theorem accepts_of_run (c : P3HidingCert.Cert) (free : Nat → Bool) (basis : Nat → F)
    (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F) (ood : List (F × Nat))
    (selected : List Nat) (low : List F)
    (ok : acceptsRun c free basis pub u g e v ood selected low = true) :
    c.accepts free basis pub u g e v ood selected low = true := by
  unfold acceptsRun at ok
  dsimp only at ok
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨hu, ok⟩ := ok
  have hw := weightArray_eq two basis pub u hu g e
  exact accepts_of_with c free basis pub u g e v ood selected low _ _ hw
    (by rw [arrTables_eq, hw]) ok

/-- **Hiding at one S03 tape, with the spare words of the graph, for a
certificate `acceptsRun` accepts.** `P3HidingCert.s03_hiding_spare` with its
hypothesis given by the checker over the weight arrays. -/
theorem s03_hiding_run (c : P3HidingCert.Cert) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : acceptsRun c (s03Free pub) basis pub u g e v ood selected low = true)
    {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : P3GatePrivacy.Vec 3)
    (messages : P3GatePrivacy.Vec 3 → P3GatePrivacy.Vec 68)
    (offset : P3Privacy.Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : P3Privacy.View (192*3) (192*68)
      (192 * (512 + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (P3Privacy.Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 (s03Free pub) c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  s03_hiding_spare c basis pub u g e v ood selected low
    (accepts_of_run c (s03Free pub) basis pub u g e v ood selected low ok) h₀ h₁ plain messages
    offset observe coins distinct full

end Dreggference.Evm.P3HidingWeights

open Dreggference.Evm.P3HidingWeights in
#assert_std_axioms termEntries_sem bitEntries_sem gate_sem mask_sem weight_sem foldl_addAt
  weightArray_entries weightArray_eq foldArr_read arrTables_eq accepts_of_run s03_hiding_run
