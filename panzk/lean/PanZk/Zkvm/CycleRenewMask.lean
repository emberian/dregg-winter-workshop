-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewMaskRows

/-! # Reading the D12 sparse rows at any candidate table -/

namespace PanZk.Zkvm.CycleRenewMask

open Dsig.BinField Dsig.Spine Dsig.Category
open Dsig.Sheetpan (Seg)
open Dsig.Verifier.FlatCHid (BH)
open Dsig.Crypto.UniformShippedInstances (machineSpendReserved machineSpend_bank_indices)
open TransparentRun (Streams extAt)
open TransparentVmSumcheck (roundCh quadRounds_snoc rrVal)
open TransparentClosingTiling (prodL twVal)
open TransparentHidingSpec TransparentHidingOpeningSpec
open BankedSpendReceiver (bank publicBits)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

theorem short : slots.length ≤ 180 := by simp [slots]

namespace Q

theorem eval_handle (q : Q) (m : Pads bin192) : q.handle.eval m = q.eval m := rfl

theorem eval_plus (m : Pads bin192) (q p : Q) :
    (q.plus p).eval m = q.eval m + p.eval m := by
  change evalTermsVal m (q.c + p.c) (q.ts ++ p.ts) = _
  rw [show evalTermsVal m (q.c + p.c) (q.ts ++ p.ts) =
    evalTermsVal m (evalTermsVal m (q.c + p.c) q.ts) p.ts by simp only [evalTermsVal, List.foldl_append]]
  unfold eval
  rw [evalTermsVal_start m p.ts, evalTermsVal_start m q.ts,
    evalTermsVal_start m q.ts q.c, evalTermsVal_start m p.ts p.c]
  grind

theorem eval_scale (m : Pads bin192) (q : Q) (r : bin192.E) :
    (q.scale r).eval m = q.eval m * r := by
  obtain ⟨c,ts⟩ := q
  change evalTermsVal m (c*r) (ts.map fun t => (t.1, t.2*r)) = evalTermsVal m c ts * r
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    change evalTermsVal m (c*r + t.2*r*m t.1) (ts.map fun t => (t.1,t.2*r)) = evalTermsVal m (c+t.2*m t.1) ts * r
    rw [show c*r + t.2*r*m t.1 = (c + t.2*m t.1)*r by grind]
    exact ih _

theorem eval_pad (m : Pads bin192) (x : bin192.E) (i : Nat) :
    (pad x i).eval m = (BH.pad x i).eval m := by
  change x + 1*m i = x + m i
  grind

theorem eval_read (m : Pads bin192) (S : Streams) (a i : Nat) :
    (read S a i).eval m = extAt S 0 a + m i := eval_pad m _ _

theorem eval_fixed (m : Pads bin192) (x : bin192.E) : (fixed x).eval m = x := rfl

private theorem unit6 : (bin192.base 2 * (bin192.base 2 + 1)) * inv6 = 1 := by
  decide +kernel

private theorem inverse_of_unit (d v : bin192.E) (h : d * v = 1) : bin192.inv d = v := by
  have hn : d ≠ 0 := by
    intro hz
    rw [hz, show (0 : bin192.E) * v = 0 by grind] at h
    exact Dsig.Piop.LawfulIntegralDomain.zero_ne_one h
  have hi : d * bin192.inv d = 1 := Dsig.Piop.LawfulField.mul_inv_cancel d hn
  calc
    bin192.inv d = bin192.inv d * (d*v) := by rw [h]; grind
    _ = v * (d * bin192.inv d) := by grind
    _ = v := by rw [hi]; grind

private theorem four_weights :
    TransparentVm.cachedWeights bin192 3 = [inv6,inv6,inv6,inv6] := by
  rw [TransparentVm.cachedWeights_eq]
  let a := bin192.base 0
  let b := bin192.base 1
  let x := bin192.base 2
  let y := bin192.base 3
  change [bin192.inv (1*(a+b)*(a+x)*(a+y)), bin192.inv (1*(b+a)*(b+x)*(b+y)),
    bin192.inv (1*(x+a)*(x+b)*(x+y)), bin192.inv (1*(y+a)*(y+b)*(y+x))] = _
  dsimp only [a, b, x, y]
  simp only [List.cons.injEq, and_true]
  refine ⟨inverse_of_unit _ _ ?_, inverse_of_unit _ _ ?_, inverse_of_unit _ _ ?_,
    inverse_of_unit _ _ ?_⟩ <;> decide +kernel

private theorem reverse_alg {F : ChallengeField} (s r c u v w a k : F.E)
    (h : a * (a+1) * k = 1) :
    let t := s * r * (r+1) * k
    let b := t * (r+a)
    c * ((s+t)*r) + u * (s+t) + v * (t+b) + w * b =
      (0 + k * (u * (1+r) * (a+r) * (a+1+r)) + k * ((c+u) * r * (a+r) * (a+1+r)) +
        k * (v * r * (1+r) * (a+1+r)) + k * (w * r * (1+r) * (a+r))) * s := by
  dsimp only
  have eq : k * ((a+r)*(a+1+r)) = 1 + k * r * (r+1) := by
    calc
      _ = a*(a+1)*k + k*r*(r+1) := by grind
      _ = _ := by rw [h]
  calc
    _ = (c*r+u) * s * (k * ((a+r)*(a+1+r))) +
        (v * (a+1+r) + w * (a+r)) * (s * r * (r+1) * k) := by rw [eq]; grind
    _ = _ := by grind

/-- One step of the reverse coefficient loop in mask::rounds. The
incoming suffix s includes all subsequent rounds. -/
theorem reverse_cubic (s r c u v w : bin192.E) :
    let t := s * r * (r+1) * inv6
    let a := t * (r + bin192.base 2)
    c * ((s+t)*r) + u * (s+t) + v * (t+a) + w * a =
      rrVal 3 c [u,v,w] r * s := by
  dsimp only
  rw [rrVal_three, four_weights]
  let x := bin192.base 2
  have h : x * (x+1) * inv6 = 1 := unit6
  have h0 : dn r 0 = r := by
    change bin192.base 0 + 1*r = r
    rw [show bin192.base 0 = 0 by decide +kernel]
    grind
  have h1 : dn r 1 = 1+r := by
    change bin192.base 1 + 1*r = 1+r
    rw [show bin192.base 1 = 1 by decide +kernel]
    grind
  have h2 : dn r 2 = x+r := by change x + 1*r = x+r; grind
  have h3 : dn r 3 = x+1+r := by
    change bin192.base 3 + 1*r = x+1+r
    rw [show bin192.base 3 = bin192.base 2+1 by decide +kernel]
    grind
  simp only [List.getD_cons_zero, List.getD_cons_succ, h0, h1, h2, h3]
  exact reverse_alg s r c u v w x inv6 h

private theorem interp (c x y z r : bin192.E) :
    let t := 1 * r * (r+1) * inv6
    let u := t * (r + bin192.base 2)
    c * ((1+t)*r) + x * (1+t) + y * (t+u) + z * u = rrVal 3 c [x,y,z] r := by
  have e := reverse_cubic 1 r c x y z
  exact e.trans (show rrVal 3 c [x,y,z] r * 1 = rrVal 3 c [x,y,z] r by grind)

theorem eval_outer (m : Pads bin192) (S : Streams) (a b n : Nat) :
    (outer S a b n).eval m = outerAt S a b m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [outer, outerAt]
    simp only [cubic, eval_plus, eval_scale, eval_read, ih]
    exact interp _ _ _ _ _

theorem eval_quads (m : Pads bin192) (S : Streams) (a b i : Nat) (init : Q) (n : Nat) :
    (quads S a b i init n).eval m =
      Sumcheck.quadRounds (roundCh S b) 0 (init.eval m) (quadPadded S a i n m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have len : (quadPadded S a i n m).length = n := by simp [quadPadded]
    rw [quads, quadPadded_succ, quadRounds_snoc, len, Nat.zero_add]
    simp only [eval_plus, eval_scale, eval_read, ih, Dsig.Crypto.HiddenAlgebra.quadNext]
    change _ = extAt S 0 (a+6*n) + m (i+2*n) + (_ + (extAt S 0 (a+6*n+3) + m (i+2*n+1)) +
      (extAt S 0 (a+6*n+3) + m (i+2*n+1)) * roundCh S b n) * roundCh S b n
    grind

theorem eval_combine (m : Pads bin192) (l : bin192.E) (qs : List Q) :
    (combine l qs).eval m = foldQ l (qs.map fun q => q.handle.eval m) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [combine, eval_plus, eval_scale, ih, List.map_cons, foldQ]
    change q.eval m + _ = _ + q.eval m
    grind

end Q

open Q (read fixed)

/-! ## Supports and the 191 coalesced coefficients -/

namespace Q

def keys (q : Q) := q.ts.map Prod.fst

theorem keys_plus (a b : Q) : (a.plus b).keys = a.keys ++ b.keys := List.map_append
theorem keys_scale (a : Q) (r : bin192.E) : (a.scale r).keys = a.keys := by
  simp [keys, scale, List.map_map]
theorem keys_read (S : Streams) (a i : Nat) : (read S a i).keys = [i] := rfl
theorem keys_fixed (v : bin192.E) : (fixed v).keys = [] := rfl

theorem keys_outer (S : Streams) (a b n : Nat) :
    (outer S a b n).keys = List.range' 0 (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [outer, cubic, keys_plus, keys_scale, keys_read, ih, List.append_assoc]
    rw [Nat.mul_succ, ← List.range'_append_1, Nat.zero_add] <;> rfl

theorem keys_quads (S : Streams) (a b i : Nat) (q : Q) (n : Nat) :
    (quads S a b i q n).keys = q.keys ++ List.range' i (2*n) := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ n ih =>
    simp only [quads, keys_plus, keys_scale, keys_read, ih, List.append_assoc]
    rw [Nat.mul_succ, ← List.range'_append_1] <;> rfl

theorem keys_combine (l : bin192.E) (qs : List Q) :
    (combine l qs).keys = (qs.map keys).flatten := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [combine, keys_plus, keys_scale, ih] <;> rfl

end Q

/-- Sorted supports, including zero coefficients. Shared slots such
as 103 occur once in each using query, even when lambda is zero. -/
def supports : List (List Nat) :=
  [List.range' 0 60 ++ [62,104], List.range' 60 44, [60,105], [61,104,106],
    [107], List.range' 107 42, [103,148] ++ List.range' 149 42]

theorem footprints (w : Seg) : (queries w).map Q.keys = supports := by
  simp only [queries, wordQs, wireQs, batchQ, List.map_append, List.map_cons, List.map_nil,
    Q.keys_plus, Q.keys_scale, Q.keys_fixed, Q.keys_read, Q.keys_quads, Q.keys_outer,
    Q.keys_combine]
  rfl

theorem bounded (w : Seg) : ∀ t ∈ (folded w).ts, t.1 < 191 := by
  intro t ht
  have hi : t.1 ∈ (folded w).keys := List.mem_map_of_mem ht
  rw [folded, Q.keys_combine, footprints] at hi
  have b : supports.flatten.all (fun i => decide (i < 191)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp b _ hi)

private def cut (m : Pads bin192) (n : Nat) : Pads bin192 :=
  fun i => if i < n then m i else 0

private theorem eval_cons (m : Pads bin192) (t : Nat × bin192.E) (ts : Terms) :
    evalTermsVal m 0 (t :: ts) = t.2 * m t.1 + evalTermsVal m 0 ts := by
  change evalTermsVal m (0 + t.2 * m t.1) ts = _
  rw [evalTermsVal_start]
  grind

private theorem cut_next (m : Pads bin192) (ts : Terms) (n : Nat) :
    evalTermsVal (cut m (n+1)) 0 ts =
      evalTermsVal (cut m n) 0 ts + coeff ts n * m n := by
  induction ts with
  | nil => change (0 : bin192.E) = 0 + 0 * m n; grind
  | cons t ts ih =>
    rw [eval_cons, eval_cons (cut m n), ih]
    by_cases eq : t.1 = n
    · simp only [coeff, List.foldr_cons, cut, eq, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
      grind
    · have same : t.1 < n+1 ↔ t.1 < n := by omega
      simp only [coeff, List.foldr_cons, cut, eq, same, ↓reduceIte]
      grind

private theorem cells_cut (m : Pads bin192) (ts : Terms) (n : Nat) :
    evalTermsVal m 0 (cells ts n) = evalTermsVal (cut m n) 0 ts := by
  induction n with
  | zero =>
    change (0 : bin192.E) = _
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [eval_cons, ← ih]
      simp only [cut, Nat.not_lt_zero, ↓reduceIte]
      grind
  | succ n ih =>
    rw [cut_next, ← ih]
    simp only [cells, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      evalTermsVal, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cells_eval (m : Pads bin192) (ts : Terms) (n : Nat) (h : ∀ t ∈ ts, t.1 < n) :
    evalTermsVal m 0 (cells ts n) = evalTermsVal m 0 ts := by
  rw [cells_cut]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [eval_cons, eval_cons m, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rw [show cut m n t.1 = m t.1 from ite_eq_left (h t (List.mem_cons_self ..))]

theorem word_eval (S : Streams) (p l : TransparentHiding.Rows) (m : Pads bin192) :
    (wordQs S (run.word.konst S p l) (run.word.weight S p l)).map (Q.eval m) =
      (run.word.queries S p l).map (· m) := by
  simp only [wordQs, List.map_cons, List.map_nil, Q.eval_plus, Q.eval_scale,
    Q.eval_fixed, Q.eval_read, Q.eval_quads, Q.eval_outer]
  rw [show extAt S 0 290 + m 62 + (extAt S 0 416 + m 104) =
    extAt S 0 416 + m 104 + (extAt S 0 290 + m 62) by grind] <;> rfl

theorem one_block : wiring.blocks = [(0,20)] := by decide +kernel

private theorem shares_eq (S : Streams) :
    run.wire.shares S = [fun m => extAt S 0 476 + m 107] := rfl

private theorem out_eq (S : Streams) :
    run.wire.out S wiring =
      [((wirePoint S, fun m => extAt S 0 599 + m 148),
        fun m => Sumcheck.quadRounds (roundCh S 51) 0 (extAt S 0 476 + m 107)
          (quadPadded S 479 108 20 m) +
          (extAt S 0 599 + m 148) * wireWeight wiring (run.wire.r S) (wirePoint S))] := by
  simp only [WireAt.out, one_block, shares_eq, List.zip_cons_cons, List.zip_nil_left,
    blockOut, show wiring.bitVars = 20 from rfl, Nat.sub_self, TransparentTables.bitsV,
    List.range_zero, List.map_nil, List.append_nil] <;> rfl

theorem wire_eval (S : Streams) (bv : List (List bin192.E)) (m : Pads bin192) :
    (wireQs S bv).map (Q.eval m) =
      ((fun x => (run.wire.shares S).foldl (fun a f => a + f x)
        (wireTarget wiring [37] (run.wire.r S) bv)) ::
        (run.wire.out S wiring).map Prod.snd).map (· m) := by
  simp only [wireQs, List.map_cons, List.map_nil, Q.eval_plus, Q.eval_fixed,
    Q.eval_read, Q.eval_quads, Q.eval_scale, out_eq, shares_eq, List.foldl_cons, List.foldl_nil] <;> rfl

/-- The two claim values are reabsorbed in this order before drawing
the batch challenge. The final value at 735 has no pad. -/
def copies (S : Streams) : Prop :=
  extAt (F := bin192) S 0 603 = extAt S 0 413 ∧ extAt (F := bin192) S 0 606 = extAt S 0 599

theorem batch_eval (S : Streams) (h : copies S) (m : Pads bin192) :
    (batchQ S).eval m = run.residual S wiring tiling m := by
  simp only [batchQ, Q.eval_plus, Q.eval_fixed, Q.eval_quads, Q.eval_combine,
    List.map_cons, List.map_nil, Q.eval_handle, Q.eval_read, h.1, h.2,
    RunAt.residual, RunAt.claims, out_eq, RunAt.value, RunAt.msgs, one_block] <;> rfl

/-- The exact row weight and the untransported constant at this
transcript. Decoding both from the slot-zero polynomial is external. -/
def decoded (w : Seg) (p l : TransparentHiding.Rows) : Prop :=
  konst w = run.word.konst (streams w) p l ∧ weight w = run.word.weight (streams w) p l

/-- Independent replay for a caller holding the registered product
and linear systems. Compare the six actual scalar words in field order.
The expanded Base uses its deferred polynomial in place of this replay. -/
def replayRows (w : Seg) (p l : TransparentHiding.Rows) : Bool :=
  let S := streams w
  let limbs := [8*valueSlot,8*valueSlot+1,8*valueSlot+2,8*valueSlot+3,8*1515,8*1516]
  decide (limbs.map (fun i => GF2_64.ofNat (w i).toNat) =
    (run.word.weight S p l).1 ++ (run.word.konst S p l).1)

theorem replayed (w : Seg) (p l : TransparentHiding.Rows) (h : replayRows w p l = true) :
    decoded w p l := by
  let S := streams w
  have limbs : (weight w).1 ++ (konst w).1 =
      (run.word.weight S p l).1 ++ (run.word.konst S p l).1 := by
    unfold replayRows at h
    exact of_decide_eq_true h
  have left : (weight w).1.length = 3 := (weight w).2
  have right : (run.word.weight S p l).1.length = 3 := (run.word.weight S p l).2
  have first := congrArg (List.take 3) limbs
  have last := congrArg (List.drop 3) limbs
  rw [List.take_left' left, List.take_left' right] at first
  rw [List.drop_left' left, List.drop_left' right] at last
  exact ⟨K.ext last, K.ext first⟩

def clear (w : Seg) (p l : TransparentHiding.Rows) :=
  run.queries (streams w) p l wiring [37] (publicBits (statement w)) tiling

theorem ordered (w : Seg) (h : copies (streams w)) (p l : TransparentHiding.Rows)
    (d : decoded w p l) (m : Pads bin192) :
    (queries w).map (fun q => q.handle.eval m) = (clear w p l).map (· m) := by
  change (queries w).map (Q.eval m) = _
  unfold queries clear RunAt.queries
  simp only [List.map_append, d.1, d.2, word_eval, wire_eval,
    List.map_cons, List.map_nil, batch_eval _ h]

/-! ## The word claim at the PCS boundary -/

theorem bank_index (i : Nat) (hi : i < 573) :
    bank.getD i 0 = if i < 448 then (64+i)*64 else (64+(i-448))*64+1 := by
  simp only [bank, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, (machineSpend_bank_indices i hi).2]

/-- Slot 149 crosses between the two reserved rows. -/
theorem boundary :
    bank.getD 447 0 = 32704 ∧ bank.getD 448 0 = 4097 ∧ bank.getD 449 0 = 4161 := by
  rw [bank_index 447 (by decide), bank_index 448 (by decide), bank_index 449 (by decide)]
  decide

theorem weight_mle (w : Seg) :
    bankWeight w = mle (rs w) (fun bs => sparseAt (bankTerms w) (bitsNat bs)) := by
  apply bankWeight_eq_mle bank (coalesced w)
  intro slot c ht i hi
  obtain ⟨j, hj, h⟩ := List.mem_map.mp ht
  have eq : j = slot := congrArg Prod.fst h
  have lt := List.mem_range.mp hj
  rw [bank_index (3*slot+i) (by omega), show (rs w).length = 15 by simp [rs]]
  split <;> omega

/-- The unconditioned identity for every candidate table, whether
or not it is bound by the commitment. -/
theorem on_table (w : Seg) (t : Nat → GF2_64) :
    bankValue w + wordTrue t (bankTerms w) =
      foldQ (run.lambda (streams w)) ((queries w).map fun q =>
        q.handle.eval (padsOfTable bank t)) := by
  rw [bankTerms, wordTrue_bankTerms, coalesced, cells_eval _ _ _ (bounded w)]
  rw [← Q.eval_combine]
  change (folded w).c + _ = evalTermsVal (padsOfTable bank t) (folded w).c (folded w).ts
  rw [evalTermsVal_start _ _ (folded w).c]

def defects (w : Seg) (t : Nat → GF2_64) :=
  (queries w).map fun q => q.handle.eval (padsOfTable bank t)

/-- A root count on this fixed vector. It assigns no distribution to the
duplex challenge and includes the actual lambda of the accepted word. -/
def missed (w : Seg) (t : Nat → GF2_64) : Prop :=
  let v := defects w t
  (∃ x ∈ v, x ≠ 0) ∧ foldQ (run.lambda (streams w)) v = 0 ∧
    (bin192.elems.filter fun a => decide (foldQ a v = 0)).length ≤ 6

theorem split_fold (w : Seg) (t : Nat → GF2_64) (op : wordTrue t (bankTerms w) = bankValue w) :
    (∀ x ∈ defects w t, x = 0) ∨ missed w t := by
  by_cases ok : ∀ x ∈ defects w t, x = 0
  · exact .inl ok
  have ne : ∃ x ∈ defects w t, x ≠ 0 := Classical.byContradiction fun none =>
    ok fun x hx => Classical.byContradiction fun bad => none ⟨x,hx,bad⟩
  have count := fold_hides_few _ ne _ bin192.nodup_elems
  have len : (defects w t).length = 7 := by rw [defects, List.length_map] <;> rfl
  rw [len] at count
  refine .inr ⟨ne, ?_, count⟩
  rw [defects, ← on_table, op]
  exact bin192.add_self _

/-- The transcript checks at the mask boundary, in addition to the
duplex, state-port, ring-switch and PCS equations of the enclosing leaf.
The first 171 slots copy r, the linear point, gamma and rho. -/
def argWord (i : Nat) : Nat :=
  if i < 60 then CycleRenewLeaf.draw (4 + i/3) (i%3)
  else if i < 111 then CycleRenewLeaf.draw (24 + (i-60)/17) ((i-60)%17)
  else CycleRenewLeaf.draw (27 + (i-111)/3) ((i-111)%3)

def wireHead : List (BitVec 64) := [0,0,0,0,0,0,0,0,1,0,1,37]

structure checks (w : Seg) : Prop where
  word : streams w 0 102 = 0 ∧ streams w 0 103 = 0
  wire : streams w 0 425 = 1 ∧ streams w 0 426 = 392 ∧
    ∀ i < 12, streams w 0 (427+i) = wireHead.getD i 0
  tied : ∀ j < 37, w (CycleRenewLeaf.message (439+j)) = w (8*(1280+j))
  batch : streams w 0 602 = 2
  values : copies (streams w)
  args : ∀ i < 171, w (8*(1344+i)) = w (argWord i)
  high : ∀ i < 173, ∀ j, 1 ≤ j → j < 5 → w (8*(1344+i)+j) = 0
  norm : w (8*valueSlot+4) = 0

/-- Executable test of the clear words, the repeated public slice,
the two reabsorbed triples and every coordinate sent to the carry. -/
def check (w : Seg) : Bool :=
  let S := streams w
  decide (S 0 102 = 0 ∧ S 0 103 = 0 ∧ S 0 425 = 1 ∧ S 0 426 = 392 ∧ S 0 602 = 2 ∧
    w (8*valueSlot+4) = 0) &&
  (List.range 12).all (fun i => decide (S 0 (427+i) = wireHead.getD i 0)) &&
  (List.range 37).all (fun i => decide (w (CycleRenewLeaf.message (439+i)) = w (8*(1280+i)))) &&
  (List.range 3).all (fun j => decide (S 0 (603+j) = S 0 (413+j) ∧ S 0 (606+j) = S 0 (599+j))) &&
  (List.range 171).all (fun i => decide (w (8*(1344+i)) = w (argWord i))) &&
  (List.range 173).all fun i =>
    (List.range 5).all fun j => decide (1 ≤ j → w (8*(1344+i)+j) = 0)

/-- Read the repeated claims limb by limb before decoding them in GF192. -/
theorem copied (w : Seg)
    (cs : ∀ j < 3, streams w 0 (603+j) = streams w 0 (413+j) ∧
      streams w 0 (606+j) = streams w 0 (599+j)) : copies (streams w) := by
  have same (i j : Nat) (eq : ∀ k < 3, streams w 0 (i+k) = streams w 0 (j+k)) :
      extAt (F := bin192) (streams w) 0 i = extAt (streams w) 0 j := by
    rw [TransparentRun.extAt_bin192, TransparentRun.extAt_bin192,
      show streams w 0 i = streams w 0 j from eq 0 (by decide),
      eq 1 (by decide), eq 2 (by decide)]
  exact ⟨same _ _ fun k hk => (cs k hk).1, same _ _ fun k hk => (cs k hk).2⟩

theorem checked (w : Seg) (h : check w = true) : checks w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨z,zz,tag,sz,n,last⟩,hdr⟩,ties⟩,cs⟩,args⟩,high⟩ := h
  exact ⟨⟨z,zz⟩, ⟨tag,sz,hdr⟩, ties, n, copied w cs, args, fun i hi j hj hj' =>
    high i hi j hj' hj, last⟩

def accepted (w : Seg) (p l : TransparentHiding.Rows) (t : Nat → GF2_64) :=
  Accepted run (streams w) p l wiring [37] (publicBits (statement w)) tiling (padsOfTable bank t)

theorem unmask (w : Seg) (h : checks w) (p l : TransparentHiding.Rows) (d : decoded w p l)
    (t : Nat → GF2_64) (op : wordTrue t (bankTerms w) = bankValue w) :
    accepted w p l t ∨ missed w t := by
  rcases split_fold w t op with ok | missedFold
  · left
    unfold defects at ok
    rw [ordered w h.values p l d] at ok
    apply accepted_of_zero
    intro q hq
    exact ok _ (List.mem_map_of_mem hq)
  · exact .inr missedFold

structure result (w : Seg) : Prop where
  inputs : checks w
  stated : statement w = (List.range 37).map fun j => (w (8*(1280+j))).toBitVec
  order : (queries w).map Q.keys = supports
  last : bankWeight w = mle (rs w) (fun bs => sparseAt (bankTerms w) (bitsNat bs))
  table : ∀ t, bankValue w + wordTrue t (bankTerms w) =
    foldQ (run.lambda (streams w)) (defects w t)
  replay : ∀ p l, replayRows w p l = true → ∀ t, wordTrue t (bankTerms w) = bankValue w →
    accepted w p l t ∨ missed w t
  reduce : ∀ p l, decoded w p l → ∀ t, wordTrue t (bankTerms w) = bankValue w →
    accepted w p l t ∨ missed w t

theorem sound (w : Seg) (h : checks w) : result w := by
  refine ⟨h, ?_, footprints w, weight_mle w, on_table w,
    fun p l rows => unmask w h p l (replayed w p l rows), unmask w h⟩
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt64.toBitVec (h.tied j (List.mem_range.mp hj))

/-- A checkable segment for the clear boundary alone. The two reabsorbed
values are distinct. Replacing the second with the first must fail. -/
private def sample (i : Nat) : UInt64 :=
  let msg := CycleRenewLeaf.message
  if 8*1280 < i then 0
  else if i = msg 425 ∨ i = msg 435 ∨ i = msg 437 then 1
  else if i = msg 426 then 392
  else if i = msg 438 then 37
  else if i = msg 602 then 2
  else if i = msg 439 ∨ i = 8*1280 then 42
  else if i = msg 413 ∨ i = msg 603 then 11
  else if i = msg 599 ∨ i = msg 606 then 17 else 0

theorem exercised : ∃ w : Seg, checks w ∧
    check (fun i => if i = CycleRenewLeaf.message 606 then w (CycleRenewLeaf.message 603)
      else w i) = false := by
  refine ⟨sample, checked sample ?_, ?_⟩ <;> decide +kernel

#tooth changed_public :
    ∀ (w : Seg) (j : Nat), j < 37 →
      w (CycleRenewLeaf.message (439+j)) ≠ w (8*(1280+j)) → ¬ checks w := by
  intro w j hj different h
  exact different (h.tied j hj)

#tooth wrong_batch :
    ∀ w : Seg, extAt (F := bin192) (streams w) 0 606 ≠ extAt (streams w) 0 599 →
      ¬ checks w := by
  intro w different h
  exact different h.values.2

#assert_std_axioms short Q.eval_pad Q.reverse_cubic Q.eval_outer Q.eval_quads Q.eval_combine
  footprints bounded cells_eval word_eval one_block wire_eval batch_eval replayed ordered bank_index boundary
  weight_mle on_table split_fold copied checked unmask sound exercised changed_public wrong_batch

end PanZk.Zkvm.CycleRenewMask
