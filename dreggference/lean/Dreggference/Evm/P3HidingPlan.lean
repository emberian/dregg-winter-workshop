-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingFast

/-!
# The S03 certificate as a plan, and its checker at the cost of the screen

`P3HidingCert.Cert` lists its generator pairs `(D, E)`. The screen takes one
kernel vector `D` for all of S03's pairs, and its cost comes from sharing the
raw lane columns of `D` among them. A `Plan` names the kernel vectors once
(`ds`) and each pair by the index of its `D` and its lane vector `E`;
`Plan.cert` is the certificate it stands for.

`Plan.raw k l r` is the 43 packed wiring fields of lane `l` holding
`ds[k] p · X^r`, by `P3HidingFast.fastLane` with the lane's coefficient table
computed once (`coefArr`). `Plan.col i` is generator `i`'s packed fields: the
XOR over lanes `l` and set bits `r` of `X^q · E l` of `raw` (`col_eq`, from
`genWire_raw` and `pack43_fast`). The columns are computed once (`cols`), and
`Plan.wires` checks each wire bit's combination against them.

`acceptsPlan` is the S03 checker over the weight arrays of
P3HidingWeights.lean with this wire check; `accepts_of_plan` proves that it
accepts only what `P3HidingCert.Cert.accepts` does, for the plan's
certificate, and `s03_hiding_plan` is the S03 hiding theorem with
`acceptsPlan` at the tape as its one hypothesis.
-/
namespace Dreggference.Evm.P3HidingPlan
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3HidingWire Dreggference.Evm.P3HidingMaps
open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingOpening Dreggference.Evm.P3HidingCert
open Dreggference.Evm.P3HidingFast Dreggference.Evm.P3HidingWeights Dreggference.Evm.P3Privacy

/-- A function read through a table of its first values: `a[p]` below the
table's size, `f p` past it. Compiled code evaluates the array argument once
where `readMemo a f` is formed; a function value computed inside a definition
body would be recomputed on every read, since the compiler eta-expands it. -/
def readMemo {α : Type} (a : Array α) (f : Nat → α) (p : Nat) : α :=
  if h : p < a.size then a[p] else f p

theorem readMemo_eq {α : Type} (a : Array α) (f : Nat → α) (h : ∀ p (hp : p < a.size), a[p] = f p) :
    readMemo a f = f := by
  funext p
  unfold readMemo
  split
  · exact h p (by assumption)
  · rfl

theorem readMemo_ofFn {α : Type} (n : Nat) (f : Nat → α) :
    readMemo (Array.ofFn (n := n) fun p => f p.val) f = f :=
  readMemo_eq _ f fun p hp => by rw [Array.getElem_ofFn]

/-- **A certificate with its kernel vectors named once.** Pair `n` is
`(ds[es[n].1], es[n].2)`. -/
structure Plan where
  ds : Array (Nat → GF2_64)
  es : List (Nat × (Nat → GF2_64))
  high : Nat → Nat → GF2_64
  low : Nat → Nat → Nat → GF2_64
  solve : Nat → Nat → Bool

namespace Plan
variable (pl : Plan)

def dOf (k : Nat) : Nat → GF2_64 := pl.ds.getD k fun _ => zero

/-- The certificate a plan stands for. -/
def cert : P3HidingCert.Cert where
  pairs := pl.es.map fun x => (pl.dOf x.1, x.2)
  high := pl.high
  low := pl.low
  solve := pl.solve

/-- The bit-round coefficient table of lane `l`: entry `(g, b)` is the
twelve bit-round fields of the single entry `(b + 64 (l + 256 g), 1)`. -/
def coefArr {R : Type} [LawfulIntegralDomain R] (as : List (Nat → R)) (ts : List R) (l : Nat) :
    Array (Array (List R)) :=
  Array.ofFn (n := 256) fun g => Array.ofFn (n := 64) fun b =>
    sparseFields (as.take 6) [(b + 64 * (l + 256 * g.val), one)] (ts.take 6)

def ebArr {R : Type} [LawfulIntegralDomain R] (ts : List R) : Array R := Array.ofFn (n := 64) fun b => eqTab (ts.take 6) b.val

/-- Whether some pair with kernel vector `k` has lane `l` in its support. -/
def needed (k l : Nat) : Bool := pl.es.any fun x => x.1 == k && x.2 l != zero

/-- The raw lane columns of kernel vector `k` on lane `l`, one per shift `r`, computed in a
ring `R` whose elements `h` reads in `F`. -/
def rawLane {R : Type} [LawfulIntegralDomain R] (h : R → F) (w : Nat → R) (as : List (Nat → R))
    (v : List R) (eb : Array R) (k l : Nat) : Array (BitVec (192 * 43)) :=
  if pl.needed k l then
    let co := coefArr as v.tail l
    Array.ofFn (n := 64) fun r =>
      let V := fun p => mul (pl.dOf k p) (GF2_64.ofNat (2 ^ r.val))
      pack43 ((fastLane w as v (fun g b => (co.getD g #[]).getD b []) (fun b => eb.getD b zero)
        (readMemo (Array.ofFn (n := 512) fun p => V p.val) V) l).map h)
  else #[]

/-- Every kernel vector's raw lane columns. -/
def rawAll {R : Type} [LawfulIntegralDomain R] (h : R → F) (w : Nat → R) (as : List (Nat → R))
    (v : List R) : Array (Array (Array (BitVec (192 * 43)))) :=
  let eb := ebArr v.tail
  Array.ofFn (n := pl.ds.size) fun k => Array.ofFn (n := 256) fun l => pl.rawLane h w as v eb k.val l.val

/-- Generator `i`'s packed wiring fields from the raw lane columns. -/
def colOf (raw : Array (Array (Array (BitVec (192 * 43))))) (i : Nat) : BitVec (192 * 43) :=
  let x := pl.es.getD (i / 64) (0, fun _ => zero)
  let lanes := raw.getD x.1 #[]
  xorTo (fun l =>
    let y := mul (GF2_64.ofNat (2 ^ (i % 64))) (x.2 l)
    let cs := lanes.getD l #[]
    xorTo (fun r => if y.val.testBit r then cs.getD r 0 else 0) 64) 256

/-- The wire check over the columns, computed once. -/
def wiresFrom (raw : Array (Array (Array (BitVec (192 * 43))))) (v : List F) : Bool :=
  let cols := Array.ofFn (n := 64 * pl.cert.pairs.length) fun i => pl.colOf raw i.val
  v.length == 23 && pl.es.all (fun x => decide (x.1 < pl.ds.size)) &&
    (List.range (192 * 43)).all fun j =>
      if h : j < 192 * 43 then
        RankColumns.mix (fun i : Fin (64 * pl.cert.pairs.length) => cols.getD i.val 0)
          (ofPred _ (pl.solve j)) ==
          RankColumns.unit (⟨j, h⟩ : Fin (192 * 43))
      else true

/-- The wire check at the weights `w` and their round tables `as`. -/
def wires (w : Nat → F) (as : List (Nat → F)) (v : List F) : Bool :=
  pl.wiresFrom (pl.rawAll id w as v) v

end Plan

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
    Array.getElem_ofFn]
  rfl

theorem Plan.pair_eq (pl : Plan) (n : Nat) (hn : n < pl.es.length) :
    pl.cert.pair n = (pl.dOf (pl.es.getD n (0, fun _ => zero)).1, (pl.es.getD n (0, fun _ => zero)).2) := by
  unfold P3HidingCert.Cert.pair Plan.cert
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn,
    Option.map_some, Option.getD_some]

theorem Plan.needed_of (pl : Plan) (n : Nat) (hn : n < pl.es.length) (l : Nat)
    (h : (pl.es.getD n (0, fun _ => zero)).2 l ≠ zero) :
    pl.needed (pl.es.getD n (0, fun _ => zero)).1 l = true := by
  unfold Plan.needed
  rw [List.any_eq_true]
  refine ⟨pl.es.getD n (0, fun _ => zero), ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  · show ((pl.es.getD n (0, fun _ => zero)).1 == (pl.es.getD n (0, fun _ => zero)).1 &&
      (pl.es.getD n (0, fun _ => zero)).2 l != zero) = true
    rw [beq_self_eq_true, Bool.true_and, bne_iff_ne]
    exact h

theorem mul_zero_bit (a : GF2_64) (r : Nat) : (mul a zero).val.testBit r = false := by
  rw [LawfulCommRing.mul_zero]
  exact Nat.zero_testBit r

/-- **A column is generator `i`'s packed wiring fields.** -/
theorem Plan.col_eq (pl : Plan) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (hv : v.length = 23)
    (hd : pl.es.all (fun x => decide (x.1 < pl.ds.size)) = true)
    (i : Nat) (hi : i < 64 * pl.cert.pairs.length) (sym : Sym free (pl.cert.genT i)) :
    s03W basis pub u g e v (embed s03 free (pre (ofCells (pl.cert.genT i)))) =
      pl.colOf (pl.rawAll id ((P3S03Program.system basis pub).program.weight u g e)
        (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v) i := by
  have hv0 : v ≠ [] := by
    intro h
    rw [h] at hv
    simp at hv
  have hn : i / 64 < pl.es.length := by
    simp only [Plan.cert, List.length_map] at hi
    omega
  rw [genWire_raw pl.cert free basis pub u g e v hv0 (by omega) i sym, pl.pair_eq (i / 64) hn]
  unfold Plan.colOf
  dsimp only
  apply xorTo_congr
  intro l hl
  apply xorTo_congr
  intro r hr
  split
  · rename_i bit
    have ne : (pl.es.getD (i / 64) (0, fun _ => zero)).2 l ≠ zero := by
      intro z
      rw [z, mul_zero_bit] at bit
      exact Bool.false_ne_true bit
    have hk : (pl.es.getD (i / 64) (0, fun _ => zero)).1 < pl.ds.size := by
      have := List.all_eq_true.1 hd (pl.es.getD (i / 64) (0, fun _ => zero))
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
            exact List.getElem_mem hn)
      exact of_decide_eq_true this
    unfold Plan.rawAll
    rw [getD_ofFn _ _ _ hk, getD_ofFn _ _ _ hl]
    unfold Plan.rawLane
    rw [ite_eq_left (pl.needed_of (i / 64) hn l ne), getD_ofFn _ _ _ hr]
    dsimp only
    rw [readMemo_eq _ _ (fun p hp => by simp only [Array.getElem_ofFn])]
    rw [List.map_id]
    refine pack43_fast _ v hv _ _ _ l hl (fun g' b hg hb => ?_) (fun b hb => ?_)
    · unfold Plan.coefArr
      rw [getD_ofFn _ _ _ hg, getD_ofFn _ _ _ hb]
    · unfold Plan.ebArr
      rw [getD_ofFn _ _ _ hb]
  · rfl

/-! ## The opening's rows as arrays -/

/-- A row of the opening tabulated on the 512 high positions. -/
def tab512 (r : Nat → GF2_64) : Array GF2_64 := Array.ofFn (n := 512) fun p => r p.val

/-- A row read through its table. -/
def tabRow (r : Nat → GF2_64) : Nat → GF2_64 := readArr (tab512 r)

/-- The opening's rows at a tape, each tabulated once: the arrays are built
when the list is, and each row is read through its array. -/
def rowsOf (v : List F) (ood : List (F × Nat)) (selected : List Nat) : List (Nat → GF2_64) :=
  ((highRowsK ((v.drop 15) ++ [v.headD zero]) ood selected).map tab512).map readArr

theorem rowsOf_eq (v : List F) (ood : List (F × Nat)) (selected : List Nat) :
    rowsOf v ood selected = (highRowsK ((v.drop 15) ++ [v.headD zero]) ood selected).map tabRow := by
  unfold rowsOf
  rw [List.map_map]
  rfl

theorem tabRow_lt (r : Nat → GF2_64) (p : Nat) (hp : p < 512) : tabRow r p = r p := by
  unfold tabRow tab512 readArr
  exact getD_ofFn _ _ _ hp

theorem all_congr_mem {α : Type} {f g : α → Bool} : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      all_congr_mem l fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem killsRows_tab (rows : List (Nat → GF2_64)) (D : Nat → GF2_64) :
    killsRows (rows.map tabRow) D = killsRows rows D := by
  unfold killsRows
  rw [List.all_map]
  exact all_congr_mem rows fun r _ => by
    show (sumTo (fun p => mul (tabRow r p) (D p)) 512 == zero) = _
    rw [sumTo_congr 512 (fun p hp => by rw [tabRow_lt r p hp])]

/-- **`quietOK` reads the rows only on the high positions.** -/
theorem quietOK_tab (c : P3HidingCert.Cert) (free : Nat → Bool) (rows : List (Nat → GF2_64)) (low : List F) :
    c.quietOK free (rows.map tabRow) low = c.quietOK free rows low := by
  simp only [P3HidingCert.Cert.quietOK, killsRows_tab]

/-- **`highOK` reads the rows only on the high positions.** -/
theorem highOK_tab (c : P3HidingCert.Cert) (free : Nat → Bool) (rows : List (Nat → GF2_64)) :
    c.highOK free (rows.map tabRow) = c.highOK free rows := by
  unfold P3HidingCert.Cert.highOK
  refine all_congr_mem _ fun p hp => ?_
  have hp := List.mem_range.1 hp
  rw [List.all_map, all_congr_mem rows (g := fun r => sumTo (fun p' => mul (r p') (c.high p p')) 512 == r p)
    fun r _ => by
      show (sumTo (fun p' => mul (tabRow r p') (c.high p p')) 512 == tabRow r p) = _
      rw [sumTo_congr 512 (fun p' hp' => by rw [tabRow_lt r p' hp']), tabRow_lt r p hp]]

/-- **The S03 checker for a plan**, over the weight arrays and the opening's
rows tabulated on the high positions. -/
def acceptsPlan (pl : Plan) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F) :
    Bool :=
  let W := weightArray basis pub u g e
  let rows := rowsOf v ood selected
  u.length == 22 && pl.cert.quietOK free rows low && pl.cert.highOK free rows &&
    pl.cert.lowOK free low && pl.wires (readArr W) ((arrTables W v.tail).map readArr) v

/-- **`acceptsPlan` accepts only what `Cert.accepts` does**, for the plan's
certificate. -/
theorem accepts_of_plan (pl : Plan) (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : acceptsPlan pl free basis pub u g e v ood selected low = true) :
    pl.cert.accepts free basis pub u g e v ood selected low = true := by
  unfold acceptsPlan at ok
  dsimp only at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hu, q⟩, h⟩, l⟩, wires⟩ := ok
  rw [rowsOf_eq] at q h
  rw [quietOK_tab] at q
  rw [highOK_tab] at h
  have hw := weightArray_eq two basis pub u hu g e
  rw [arrTables_eq, hw] at wires
  unfold Plan.wires Plan.wiresFrom at wires
  dsimp only at wires
  simp only [Bool.and_eq_true, beq_iff_eq] at wires
  obtain ⟨⟨hv, hd⟩, cols⟩ := wires
  simp only [P3HidingCert.Cert.accepts, P3HidingCert.Cert.wiresOK, Bool.and_eq_true]
  refine ⟨⟨⟨q, h⟩, l⟩, ?_⟩
  apply List.all_eq_true.2
  intro j hj
  have hj' := List.mem_range.1 hj
  rw [dite_eq_left hj']
  have cj := List.all_eq_true.1 cols j hj
  rw [dite_eq_left hj'] at cj
  have hf : (fun i : Fin (64 * pl.cert.pairs.length) =>
      s03W basis pub u g e v (embed s03 free (pre (ofCells (pl.cert.genT i.val))))) =
      fun i => (Array.ofFn (n := 64 * pl.cert.pairs.length) fun i =>
        pl.colOf (pl.rawAll id ((P3S03Program.system basis pub).program.weight u g e)
          (tables ((P3S03Program.system basis pub).program.weight u g e) v.tail) v) i.val).getD i.val 0 := by
    funext i
    rw [getD_ofFn _ _ _ i.isLt]
    have d := pl.cert.pair_ok q (i.val / 64)
    refine pl.col_eq free basis pub u g e v hv hd i.val i.isLt ?_
    apply sym_tensor
    intro g' l' hg hl hf
    rcases d.sym g' l' hg hl hf with x | x
    · exact .inl (by rw [x])
    · exact .inr x
  rw [hf]
  exact cj

/-- **Hiding at one S03 tape, with the spare words of the graph, for a plan
`acceptsPlan` accepts.** -/
theorem s03_hiding_plan (pl : Plan) (basis : Nat → F) (pub : List (BitVec 64))
    (u : List F) (g e : F) (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (ok : acceptsPlan pl (s03Free pub) basis pub u g e v ood selected low = true)
    {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one) (plain : P3GatePrivacy.Vec 3)
    (messages : P3GatePrivacy.Vec 3 → P3GatePrivacy.Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (512 + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 (s03Free pub) c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  s03_hiding_spare pl.cert basis pub u g e v ood selected low
    (accepts_of_plan pl (s03Free pub) basis pub u g e v ood selected low ok) h₀ h₁ plain messages
    offset observe coins distinct full

end Dreggference.Evm.P3HidingPlan

open Dreggference.Evm.P3HidingPlan in
#assert_std_axioms Plan.col_eq quietOK_tab highOK_tab accepts_of_plan s03_hiding_plan
