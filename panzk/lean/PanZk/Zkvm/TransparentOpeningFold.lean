import PanZk.Zkvm.TransparentOpeningClimbLane
import PanZk.Zkvm.TransparentOpeningW

/-! # A leaf lane's fold, from its run

A leaf lane folds its fiber with `SemVmQueryPhase.foldSP` and checks the fold against a cell of the
stage's fold table (`foldBad`). `foldSP` computes each fold pair's coefficient `x + alpha + beta y`
from constants and a linear form over the bits of the fiber index `q`: at `2^m q + u` (`u < 2^m`,
`q < 2^h`) the twiddle and the point are their values at `u` plus `linG` of the step's basis
(`twiddle_shift`, `point_shift`, from `twiddle` and `point` as sums over the index bits). With that,
`tri_foldSP`: `foldSP` is `BinPcsVerify.foldFiber`, round by round (`iterA`, `foldFiber_iterA`).

`tri_fold0K` is stage `0`'s fold check in a lane proof (`TransparentOpeningLeaf0.tri_leaf0Prog`):
the challenges read from the arena (`tri_stageChals`, as the fold rounds `chalArr`), the base symbols
as field values (`tri_symsMap`), `foldSP` and `foldBad`, its fact `Fold0Fact`: a clear check means
the table cell holds the fold. `foldFiber` reads only its own rounds (`foldFiber_congr`). -/

namespace PanZk.Zkvm.TransparentOpeningFold

open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Piop.CommRingOps (add mul zero one)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (Subspaces twiddle point foldPair foldFiberGo foldFiber)
open Dsig.Spine.BinPcsVerifyEval (rsum_append_range rsum_congr' rsum_shift rsum_zero')

set_option autoImplicit false

/-! ## Twiddles and points as sums over the bits of the index -/

/-- `Σ_{i < n} [bit i of j] b_i`. -/
def bitSum (b : List GF2_64) (j n : Nat) : GF2_64 := rsum n fun i => if j.testBit i then b.getD i zero else zero

theorem foldl_zipIdx (j : Nat) : ∀ (v : List GF2_64) (s : Nat) (acc : GF2_64),
    (v.zipIdx s).foldl (fun acc (p : GF2_64 × Nat) => if j.testBit p.2 then add acc p.1 else acc) acc =
      add acc (rsum v.length fun i => if j.testBit (s + i) then v.getD i zero else zero)
  | [], _, acc => (LawfulCommRing.add_zero acc).symm
  | t :: v, s, acc => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_zipIdx j v (s + 1), List.length_cons, rsum_shift]
    have e : (rsum v.length fun k => if j.testBit (s + (k + 1)) then (t :: v).getD (k + 1) zero else zero) =
        rsum v.length fun i => if j.testBit (s + 1 + i) then v.getD i zero else zero :=
      rsum_congr' _ fun y _ => by rw [show s + (y + 1) = s + 1 + y by omega]; rfl
    rw [e]
    simp only [Nat.add_zero, List.getD_cons_zero]
    split <;> rename_i hb
    · rw [LawfulCommRing.add_assoc]
    · rw [LawfulCommRing.zero_add]

theorem twiddle_bitSum (tws : Subspaces) (st j : Nat) :
    twiddle tws st j = add (tws.getD st (zero, [])).1
      (bitSum (tws.getD st (zero, [])).2 j (tws.getD st (zero, [])).2.length) := by
  unfold twiddle bitSum
  generalize tws.getD st (zero, []) = p
  rcases p with ⟨o, tw⟩
  have := foldl_zipIdx j tw 0 o
  simp only [Nat.zero_add] at this
  exact this

/-- Past the basis the bits add nothing. -/
theorem bitSum_ext (b : List GF2_64) (j t : Nat) : bitSum b j (b.length + t) = bitSum b j b.length := by
  unfold bitSum
  rw [rsum_append_range, rsum_congr' t (g := fun _ => zero) fun y _ => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp, rsum_zero',
    LawfulCommRing.add_zero]

/-- `Σ_{i < h} [bit i of q] b_(m + i)`: the part of a sum over the bits of `2^m q + u` that `q` adds. -/
def linG (b : List GF2_64) (m h q : Nat) : GF2_64 := rsum h fun i => if q.testBit i then b.getD (m + i) zero else zero

theorem bitSum_split (b : List GF2_64) (m h q u R : Nat) (hu : u < 2 ^ m) (hq : q < 2 ^ h) (hR : h ≤ R) :
    bitSum b (2 ^ m * q + u) (m + R) = add (bitSum b u (m + R)) (linG b m h q) := by
  unfold bitSum linG
  rw [rsum_append_range, rsum_append_range]
  have hlo : ∀ y, y < m → (2 ^ m * q + u).testBit y = u.testBit y := fun y hy => by
    rw [Nat.testBit_two_pow_mul_add q hu, ite_eq_left hy]
  have hhi : ∀ y, (2 ^ m * q + u).testBit (m + y) = q.testBit y := fun y => by
    rw [Nat.testBit_two_pow_mul_add q hu, ite_eq_right (show ¬ m + y < m by omega), Nat.add_sub_cancel_left]
  have h1 : (rsum m fun i => if (2 ^ m * q + u).testBit i then b.getD i zero else zero) =
      rsum m fun i => if u.testBit i then b.getD i zero else zero :=
    rsum_congr' _ fun y hy => by rw [hlo y hy]
  have h2 : (rsum R fun y => if u.testBit (m + y) then b.getD (m + y) zero else zero) = zero := by
    rw [rsum_congr' R (g := fun _ => zero) fun y _ => by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl,
      rsum_zero']
  have h3 : (rsum R fun y => if (2 ^ m * q + u).testBit (m + y) then b.getD (m + y) zero else zero) =
      rsum h fun i => if q.testBit i then b.getD (m + i) zero else zero := by
    obtain ⟨t, rfl⟩ : ∃ t, R = h + t := ⟨R - h, by omega⟩
    rw [rsum_append_range]
    have e3 : (rsum t fun y => if (2 ^ m * q + u).testBit (m + (h + y)) then b.getD (m + (h + y)) zero else zero) =
        zero := by
      rw [rsum_congr' t (g := fun _ => zero) fun y _ => by
        rw [hhi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl,
        rsum_zero']
    rw [e3, LawfulCommRing.add_zero]
    exact rsum_congr' _ fun y _ => by rw [hhi]
  rw [h1, h2, h3, LawfulCommRing.add_zero]

/-- **The `q` part of a sum over bits.** A map that is an offset plus `bitSum` over a basis `b`, at
the index `2^m q + u` with `u < 2^m`, `q < 2^h`, is its value at `u` plus `linG b m h q`. -/
theorem bitSum_shift (f : Nat → GF2_64) (o : GF2_64) (b : List GF2_64) (L : Nat)
    (hf : ∀ j, f j = add o (bitSum b j (b.length + L))) (m h q u : Nat) (hu : u < 2 ^ m) (hq : q < 2 ^ h) :
    f (2 ^ m * q + u) = add (f u) (linG b m h q) := by
  have hb : ∀ j, bitSum b j (b.length + L) = bitSum b j (m + (b.length + L + h)) := fun j => by
    rw [show m + (b.length + L + h) = b.length + (L + m + h) by omega, bitSum_ext, bitSum_ext]
  rw [hf, hf, hb, hb, bitSum_split b m h q u _ hu hq (by omega), LawfulCommRing.add_assoc]

theorem twiddle_shift (tws : Subspaces) (st m h q u : Nat) (hu : u < 2 ^ m) (hq : q < 2 ^ h) :
    twiddle tws st (2 ^ m * q + u) = add (twiddle tws st u) (linG (tws.getD st (zero, [])).2 m h q) :=
  bitSum_shift (twiddle tws st) _ _ 0 (fun j => by rw [Nat.add_zero]; exact twiddle_bitSum tws st j) m h q u hu hq

theorem ofNat_mod_two (j : Nat) : GF2_64.ofNat (j % 2) = if j.testBit 0 then one else zero := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h, ite_eq_right (by rw [← Nat.mod_two_eq_one_iff_testBit_zero]; omega)]; rfl
  · rw [h, ite_eq_left (Nat.mod_two_eq_one_iff_testBit_zero.mp h)]; rfl

theorem point_bitSum (tws : Subspaces) (st j : Nat) :
    point tws st j = add (tws.getD st (zero, [])).1
      (bitSum (one :: (tws.getD st (zero, [])).2) j ((one :: (tws.getD st (zero, [])).2).length + 0)) := by
  unfold point
  rw [twiddle_bitSum, ofNat_mod_two]
  unfold bitSum
  rw [Nat.add_zero, List.length_cons, rsum_shift]
  have e : (rsum (tws.getD st (zero, [])).2.length fun k =>
      if j.testBit (k + 1) then (one :: (tws.getD st (zero, [])).2).getD (k + 1) zero else zero) =
      rsum (tws.getD st (zero, [])).2.length fun i =>
        if (j / 2).testBit i then (tws.getD st (zero, [])).2.getD i zero else zero :=
    rsum_congr' _ fun y _ => by rw [Nat.testBit_succ]; rfl
  rw [e]
  simp only [List.getD_cons_zero]
  generalize (tws.getD st (zero, [])).1 = o
  generalize (rsum (tws.getD st (zero, [])).2.length fun i =>
    if (j / 2).testBit i then (tws.getD st (zero, [])).2.getD i zero else zero) = s
  split <;> field_alg

theorem point_shift (tws : Subspaces) (st m h q u : Nat) (hu : u < 2 ^ m) (hq : q < 2 ^ h) :
    point tws st (2 ^ m * q + u) = add (point tws st u) (linG (one :: (tws.getD st (zero, [])).2) m h q) :=
  bitSum_shift (point tws st) _ _ 0 (point_bitSum tws st) m h q u hu hq

/-! ## The program's linear forms -/

open PanZk.Zkvm.SpTri (linVal)
open PanZk.Zkvm.SemVmQueryPhase (gfE)
open PanZk.Zkvm.TransparentOpeningW (linVal_esum gfE_eq)
open Dsig.Spine.BinPcsVerifyEval (esum_filterMap_range ofLimb0_rsum ofLimb0_add ofLimb0_mul mulG_eq)

/-- Bit `i` of `q` as a field value. -/
def bitE (q i : Nat) : BinExt320 := if q.testBit i then one else zero

/-- `foldSP`'s linear form over the bits of `q` (`lin m basis`). -/
def linTerms (bs : List Nat) (h m : Nat) (basis : List GF2_64) : List (Nat × Nat × BinExt320) :=
  (List.range h).filterMap fun i =>
    let c := basis.getD (i + m) (GF2_64.ofNat 0)
    if c.val = 0 then none else some (bs.getD i 0, 0, gfE c)

theorem gf_ofNat_zero : GF2_64.ofNat 0 = zero := rfl

theorem gf_eq_zero (c : GF2_64) (h : c.val = 0) : c = zero := GF2_64.ext h

/-- **The linear form over the bits of `q`**: when the values at `bs` are the bits of `q`, it is
`linG basis m h q`. -/
theorem linVal_linTerms (x : Nat → BinExt320) (c0 : BinExt320) (bs : List Nat) (h m q : Nat) (basis : List GF2_64)
    (hbs : ∀ i < h, x (bs.getD i 0) = bitE q i) :
    linVal x c0 (linTerms bs h m basis) = add c0 (ofLimb0 (linG basis m h q)) := by
  rw [linVal_esum, linTerms, List.map_filterMap]
  have e : (fun i => Option.map (fun t : Nat × Nat × BinExt320 => mul t.2.2 (PanZk.Zkvm.BinExtRecursion.frob t.2.1 (x t.1)))
      (if (basis.getD (i + m) (GF2_64.ofNat 0)).val = 0 then none
        else some (bs.getD i 0, 0, gfE (basis.getD (i + m) (GF2_64.ofNat 0))))) =
      fun i => if !decide ((basis.getD (i + m) (GF2_64.ofNat 0)).val = 0) then
        some (mul (gfE (basis.getD (i + m) (GF2_64.ofNat 0))) (x (bs.getD i 0))) else none := by
    funext i
    by_cases hc : (basis.getD (i + m) (GF2_64.ofNat 0)).val = 0
    · rw [ite_eq_left hc, ite_eq_right (by simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true])]
      rfl
    · rw [ite_eq_right hc, ite_eq_left (by simp only [hc, decide_false, Bool.not_false])]
      rfl
  unfold linG
  rw [e, esum_filterMap_range, ofLimb0_rsum]
  congr 1
  refine rsum_congr' h fun i hi => ?_
  rw [Nat.add_comm m i, gf_ofNat_zero]
  by_cases hc : (basis.getD (i + m) zero).val = 0
  · rw [ite_eq_right (by simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true]),
      gf_eq_zero _ hc]
    split <;> rfl
  · rw [ite_eq_left (by simp only [hc, decide_false, Bool.not_false]), hbs i hi, gfE_eq]
    unfold bitE
    by_cases hb : q.testBit i
    · simp only [hb, ↓reduceIte]
      exact LawfulCommRing.mul_one _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact LawfulCommRing.mul_zero _

/-- **The coefficient of a fold pair**: `foldSP`'s `coef` at `u` is `x + alpha + beta y` of
`foldPair` at the index `2^m q + u`. -/
theorem coef_val (x : Nat → BinExt320) (bs : List Nat) (h m q a b byq : Nat) (tb pb : List GF2_64) (cx cy : GF2_64)
    (hbs : ∀ i < h, x (bs.getD i 0) = bitE q i) (hbyq : x byq = mul (x b) (ofLimb0 (linG pb m h q))) :
    linVal x (gfE cx) (linTerms bs h m tb ++ [(a, 0, 1), (byq, 0, 1), (b, 0, gfE cy)]) =
      add (add (ofLimb0 (add cx (linG tb m h q))) (x a)) (Dsig.Spine.BinPcsVerify.mulG (x b) (add cy (linG pb m h q))) := by
  unfold linVal
  rw [List.foldl_append]
  have h1 := linVal_linTerms x (gfE cx) bs h m q tb hbs
  unfold linVal at h1
  rw [h1]
  show add (add (add (add (gfE cx) (ofLimb0 (linG tb m h q))) (mul one (x a))) (mul one (x byq)))
    (mul (gfE cy) (x b)) = _
  rw [hbyq, gfE_eq, gfE_eq, mulG_eq, ofLimb0_add, ofLimb0_add]
  field_alg

#assert_std_axioms foldl_zipIdx twiddle_bitSum bitSum_ext bitSum_split bitSum_shift twiddle_shift ofNat_mod_two
  point_bitSum point_shift gf_ofNat_zero gf_eq_zero linVal_linTerms coef_val

/-! ## The model's fold rounds -/


/-- Round `loc` of `foldFiberGo` on the table `cur`. -/
def stepArr (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step loc : Nat) (cur : Array BinExt320) : Array BinExt320 :=
  let (a, b) := fc.getD (step + loc) (zero, zero)
  let baseJ := q <<< (k - 1 - loc)
  (List.range (cur.size / 2)).toArray.map fun u =>
    foldPair (cur.getD (2 * u) zero) (cur.getD (2 * u + 1) zero)
      (twiddle tws (step + loc) (baseJ + u)) (point tws (step + loc + 1) (baseJ + u)) a b

/-- The table after `l` rounds. -/
def iterA (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step : Nat) (S : Array BinExt320) : Nat → Array BinExt320
  | 0 => S
  | l + 1 => stepArr tws fc q k step l (iterA tws fc q k step S l)

theorem foldFiberGo_iterA (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step : Nat) (S : Array BinExt320) :
    ∀ n loc, foldFiberGo tws fc q k step n loc (iterA tws fc q k step S loc) = iterA tws fc q k step S (loc + n)
  | 0, loc => rfl
  | n + 1, loc => by
    rw [show loc + (n + 1) = loc + 1 + n by omega, ← foldFiberGo_iterA tws fc q k step S n (loc + 1)]
    rfl

theorem foldFiber_iterA (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step : Nat) (S : List BinExt320) :
    foldFiber tws fc q k step S = (iterA tws fc q k step S.toArray k).getD 0 zero := by
  unfold foldFiber
  rw [show foldFiberGo tws fc q k step k 0 S.toArray = foldFiberGo tws fc q k step k 0 (iterA tws fc q k step S.toArray 0)
    from rfl, foldFiberGo_iterA, Nat.zero_add]

theorem stepArr_size (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step loc : Nat) (cur : Array BinExt320) :
    (stepArr tws fc q k step loc cur).size = cur.size / 2 := by
  unfold stepArr
  generalize fc.getD (step + loc) (zero, zero) = p
  rcases p with ⟨a, b⟩
  simp

theorem iterA_size (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step : Nat) (S : Array BinExt320) (hS : S.size = 2 ^ k) :
    ∀ l, l ≤ k → (iterA tws fc q k step S l).size = 2 ^ (k - l)
  | 0, _ => by show S.size = _; simpa using hS
  | l + 1, hl => by
    show (stepArr tws fc q k step l _).size = _
    rw [stepArr_size, iterA_size tws fc q k step S hS l (by omega),
      show k - l = (k - (l + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

theorem stepArr_getD (tws : Subspaces) (fc : Array (BinExt320 × BinExt320)) (q k step loc : Nat) (cur : Array BinExt320) (u : Nat)
    (hu : u < cur.size / 2) :
    (stepArr tws fc q k step loc cur).getD u zero =
      foldPair (cur.getD (2 * u) zero) (cur.getD (2 * u + 1) zero)
        (twiddle tws (step + loc) ((q <<< (k - 1 - loc)) + u)) (point tws (step + loc + 1) ((q <<< (k - 1 - loc)) + u))
        (fc.getD (step + loc) (zero, zero)).1 (fc.getD (step + loc) (zero, zero)).2 := by
  unfold stepArr
  generalize fc.getD (step + loc) (zero, zero) = p
  rcases p with ⟨a, b⟩
  simp [Array.getD, hu]

#assert_std_axioms foldFiberGo_iterA foldFiber_iterA stepArr_size iterA_size stepArr_getD

/-! ## `foldSP` -/

open PanZk.Zkvm.SemVmRegionsEmit (SP)
open PanZk.Zkvm.SpTri (Env Tri Mono ofW tri_bind tri_ret tri_conseq tri_frame tri_const tri_shift tri_extFromWords
  tri_extLinC tri_extMul tri_forIn tri_ite)
open PanZk.Zkvm.TransparentOpeningFe (tri_and)
open PanZk.Zkvm.TransparentOpeningField (tri_extAdd)

/-- One of `foldSP`'s bits: bit `i` of the word `q` as a field value. -/
def bitSP (q one z i : Nat) : SP Nat :=
  let jp := fun sh => do
    let b ← SP.and sh one
    SP.extFromWords [b, z, z, z, z]
  if i = 0 then pure q >>= jp else SP.shr q i.toUInt8 >>= jp

theorem ofW_bit (w : BitVec 64) (i : Nat) :
    ofW [(w >>> i) &&& 1#64, 0#64, 0#64, 0#64, 0#64] = bitE w.toNat i := by
  unfold ofW bitE
  have ht : ((w >>> i) &&& 1#64).toNat = if w.toNat.testBit i then 1 else 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hb : (w.toNat >>> i) % 2 = 1 ↔ w.toNat.testBit i := by
      rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
    split <;> rename_i h
    · exact hb.mpr h
    · have : ¬ (w.toNat >>> i) % 2 = 1 := fun h' => h (hb.mp h')
      omega
  simp only [List.getD_cons_zero, List.getD_cons_succ, ht]
  split <;> rfl

/-- **`foldSP`'s bits.** For indices `i ∈ l` below `64`, the field values made are the bits of the
word at `q`. -/
theorem tri_bitsSP (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (q one z : Nat)
    (hP : ∀ n e, R n e → q < n ∧ one < n ∧ z < n ∧ E.w one = 1#64 ∧ E.w z = 0#64) :
    ∀ l : List Nat, (∀ i ∈ l, i < 64) →
    Tri E R (l.mapM (bitSP q one z))
      (fun bs n e => R n e ∧ bs.length = l.length ∧ (∀ y ∈ bs, y < e) ∧
        ∀ k (hk : k < l.length), E.x (bs.getD k 0) = bitE (E.w q).toNat l[k])
  | [], _ => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | i :: l, hl => by
    rw [List.mapM_cons]
    have hi : i < 64 := hl i List.mem_cons_self
    -- the shifted word, then its low bit as a field value
    have hjp : ∀ sh : Nat, Tri E (fun n e => R n e ∧ sh < n ∧ E.w sh = E.w q >>> i)
        (SP.and sh one >>= fun b => SP.extFromWords [b, z, z, z, z])
        (fun x n e => R n e ∧ x < e ∧ E.x x = bitE (E.w q).toNat i) := fun sh => by
      refine tri_bind E (tri_and E _ sh one) fun b => ?_
      refine tri_conseq E (tri_extFromWords E _ _) (fun _ _ h => h)
        fun x n e ⟨⟨⟨hRb, hsh, hshv⟩, hn, hbv⟩, he, hx⟩ => ?_
      obtain ⟨hq, ho, hz, hov, hzv⟩ := hP _ _ hRb
      refine ⟨hR _ _ _ _ (by omega) (by omega) hRb, by omega, ?_⟩
      rw [hx (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
      simp only [List.map_cons, List.map_nil, hbv hsh ho, hshv, hov, hzv]
      exact ofW_bit _ i
    refine tri_bind E (P := R) (?_ : Tri E R (bitSP q one z i) fun x n e => R n e ∧ x < e ∧ E.x x = bitE (E.w q).toNat i)
      fun x => ?_
    · unfold bitSP
      dsimp only
      refine tri_ite E _ (fun h0 => ?_) fun h0 => ?_
      · subst h0
        refine tri_bind E (tri_ret E q fun n e h => (⟨h, (hP n e h).1, by rw [BitVec.ushiftRight_zero]⟩ :
          R n e ∧ q < n ∧ E.w q = E.w q >>> 0)) hjp
      · refine tri_bind E (tri_shift E _ q _) fun sh => tri_conseq E (hjp sh)
          (fun n e ⟨hRs, hn, hv⟩ => ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hRs, by omega, ?_⟩) fun _ _ _ h => h
        rw [hv (hP _ _ hRs).1]
        have hu : i.toUInt8.toNat = i := by
          rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ (i ≥ 64) by omega, ↓reduceIte]
    · let R' : Nat → Nat → Prop := fun n e => R n e ∧ x < e ∧ E.x x = bitE (E.w q).toNat i
      have hR' : Mono R' := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩
      refine tri_bind E (tri_conseq E (tri_bitsSP E R' hR' q one z (fun n e h => hP n e h.1) l
        fun j hj => hl j (List.mem_cons_of_mem _ hj)) (fun _ _ h => h) fun _ _ _ h => h) fun bs => ?_
      refine tri_ret E _ fun n e ⟨⟨hRn, hx, hxv⟩, hl', hbs, hk⟩ => ⟨hRn, by simp [hl'], fun y hy => ?_, fun k hk' => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hbs y hy
      · cases k with
        | zero => exact hxv
        | succ k => exact hk k (by simp at hk'; omega)

#assert_std_axioms ofW_bit tri_bitsSP

theorem getD_mem' {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- **`foldSP` is `foldFiber`.** With the word at `q` a fiber index below `2 ^ h` (`h < 64`), the
challenges at `ab` the fold rounds `step ..` of `fc`, and the `2 ^ k` symbols at `syms` the values
`S`, `foldSP` folds them to `foldFiber tws fc q k step S`. -/
theorem tri_foldSP (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (tws : Subspaces) (step k h q : Nat)
    (ab : List (Nat × Nat)) (syms : List Nat) (fc : Array (BinExt320 × BinExt320)) (S : List BinExt320)
    (hq : (E.w q).toNat < 2 ^ h) (hh : h < 64)
    (hab : ∀ l < k, E.x (ab.getD l (0, 0)).1 = (fc.getD (step + l) (zero, zero)).1 ∧
      E.x (ab.getD l (0, 0)).2 = (fc.getD (step + l) (zero, zero)).2)
    (hsl : syms.length = 2 ^ k) (hSl : S.length = 2 ^ k) (hsv : ∀ t < 2 ^ k, E.x (syms.getD t 0) = S.getD t zero) :
    Tri E (fun n e => R n e ∧ q < n ∧ (∀ l < k, (ab.getD l (0, 0)).1 < e ∧ (ab.getD l (0, 0)).2 < e) ∧
        ∀ y ∈ syms, y < e)
      (SemVmQueryPhase.foldSP tws step k h q ab syms)
      (fun f n e => R n e ∧ f < e ∧ E.x f = foldFiber tws fc (E.w q).toNat k step S) := by
  generalize hQ : (E.w q).toNat = Q at hq
  unfold SemVmQueryPhase.foldSP
  dsimp only
  refine tri_bind E (tri_const E _ 1#64) fun cOne => ?_
  refine tri_bind E (tri_const E _ 0#64) fun cZ => ?_
  let R0 : Nat → Nat → Prop := fun n e => R n e ∧ q < n ∧
    (∀ l < k, (ab.getD l (0, 0)).1 < e ∧ (ab.getD l (0, 0)).2 < e) ∧ (∀ y ∈ syms, y < e) ∧
    cOne < n ∧ cZ < n ∧ E.w cOne = 1#64 ∧ E.w cZ = 0#64
  have hR0 : Mono R0 := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨hR n e n' e' hn he h1, by omega, fun l hl => ⟨by have := (h3 l hl).1; omega, by have := (h3 l hl).2; omega⟩,
      fun y hy => by have := h4 y hy; omega, by omega, by omega, h7, h8⟩
  refine tri_bind E (tri_conseq E (tri_bitsSP E R0 hR0 q cOne cZ (fun n e h => ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩) (List.range h) fun i hi => by simp at hi; omega)
    (fun n e ⟨⟨⟨hR1, hq1, hab1, hsy1⟩, hz1, hone⟩, hn, hzv⟩ =>
      ⟨hR cOne e n e (by omega) (Nat.le_refl _) hR1, by omega, hab1, hsy1, by omega, by omega, hone, hzv⟩)
    fun _ _ _ h => h) fun bs => ?_
  let R1 : Nat → Nat → Prop := fun n e => R0 n e ∧ bs.length = h ∧ (∀ y ∈ bs, y < e) ∧
    ∀ i < h, E.x (bs.getD i 0) = bitE Q i
  have hR1 : Mono R1 := fun n e n' e' hn he ⟨h1, h0, h2, h3⟩ =>
    ⟨hR0 n e n' e' hn he h1, h0, fun y hy => by have := h2 y hy; omega, h3⟩
  let A := iterA tws fc Q k step S.toArray
  let FInv : Nat → List Nat → Nat → Nat → Prop := fun loc cur n e => R1 n e ∧ (∀ y ∈ cur, y < e) ∧
    cur.length = 2 ^ (k - loc) ∧ ∀ t < cur.length, E.x (cur.getD t 0) = (A loc).getD t zero
  have hF : ∀ loc cur, Mono (FInv loc cur) := fun loc cur n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hR1 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, h4⟩
  have hAs : ∀ l, l ≤ k → (A l).size = 2 ^ (k - l) := iterA_size tws fc Q k step S.toArray (by simp [hSl])
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range k) _ FInv ?_ syms)
    (fun n e ⟨hR0n, hl, hbs⟩ => ⟨⟨hR0n, by simpa using hl, hbs.1, fun i hi => by
        have := hbs.2 i (by simpa using hi); simpa [hQ] using this⟩,
      hR0n.2.2.2.1, by simp [hsl], fun t ht => by
        rw [hsv t (by omega)]
        show _ = S.toArray.getD t zero
        simp [Array.getD, List.getD_eq_getElem?_getD, show t < S.length by omega]⟩)
    fun _ _ _ h => h) fun cur => ?_
  · intro loc hloc cur
    simp only [List.length_range] at hloc
    simp only [List.getElem_range]
    generalize hp : ab.getD loc (0, 0) = p
    rcases p with ⟨a, b⟩
    dsimp only
    obtain ⟨hxa, hxb⟩ := hab loc hloc
    rw [hp] at hxa hxb
    let m := k - 1 - loc
    have hkm : k - loc = m + 1 := by omega
    -- `yq`, the linear form of the points' basis, and `byq = b yq`
    refine tri_bind E (tri_extLinC E _ 0 _) fun yq => ?_
    refine tri_bind E (tri_extMul E _ b yq) fun byq => ?_
    let IInv : Nat → List Nat → Nat → Nat → Prop := fun u nxt n e => FInv loc cur n e ∧ a < e ∧ b < e ∧ byq < e ∧
      E.x byq = mul (E.x b) (ofLimb0 (linG (one :: (tws.getD (step + loc + 1) (zero, [])).2) m h Q)) ∧
      (∀ y ∈ nxt, y < e) ∧ nxt.length = u ∧ ∀ t < u, E.x (nxt.getD t 0) = (A (loc + 1)).getD t zero
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range (cur.length / 2)) _ IInv ?_ [])
      (fun n e ⟨⟨hFI, he0, hyq⟩, he1, hbyq⟩ => ?_) fun _ _ _ h => h) fun nxt => ?_
    · intro u hu nxt
      simp only [List.length_range] at hu
      simp only [List.getElem_range]
      refine tri_bind E (tri_extLinC E _ _ _) fun coef => ?_
      refine tri_bind E (tri_extAdd E _ _ _) fun sm => ?_
      refine tri_bind E (tri_extMul E _ coef sm) fun pr => ?_
      refine tri_bind E (tri_extAdd E _ _ _) fun v => ?_
      refine tri_ret E _ fun n e ⟨⟨⟨⟨hI, he1, hcoef⟩, he2, hsm⟩, he3, hpr⟩, he4, hv⟩ => ⟨_, rfl, ?_⟩
      obtain ⟨⟨hR1n, hcur, hcl, hcv⟩, ha, hb, hbyqb, hbyqv, hnxt, hnl, hnv⟩ := hI
      have hcl2 : cur.length / 2 = 2 ^ m := by rw [hcl, hkm, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have h2u : 2 * u + 1 < cur.length := by rw [hcl, hkm, Nat.pow_succ]; rw [hcl2] at hu; omega
      have hlo := hcur _ (getD_mem' (show 2 * u < cur.length by omega))
      have hhi := hcur _ (getD_mem' h2u)
      have hbsl := hR1n.2.1
      have hbsb := hR1n.2.2.1
      have hbsv := hR1n.2.2.2
      have hcoefv : E.x coef = add (add (ofLimb0 (add (twiddle tws (step + loc) u)
          (linG (tws.getD (step + loc) (zero, [])).2 m h Q))) (E.x a))
          (Dsig.Spine.BinPcsVerify.mulG (E.x b) (add (point tws (step + loc + 1) u)
            (linG (one :: (tws.getD (step + loc + 1) (zero, [])).2) m h Q))) := by
        rw [hcoef fun t ht => ?_]
        · exact coef_val E.x bs h m Q a b byq _ _ _ _ hbsv hbyqv
        · rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨i, hi, hti⟩ := List.mem_filterMap.mp ht
            split at hti
            · cases hti
            · cases hti
              exact hbsb _ (getD_mem' (by rw [hbsl]; simpa using hi))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
      refine ⟨⟨hR1 _ _ _ _ (by omega) (by omega) hR1n, fun y hy => by have := hcur y hy; omega, hcl, hcv⟩,
        by omega, by omega, by omega, hbyqv, fun y hy => ?_, by simp [hnl], fun t ht => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · have := hnxt y hy; omega
        · rw [List.mem_singleton.mp hy]; omega
      · by_cases htu : t < u
        · rw [SpTri.getD_append_lt _ _ _ _ (by omega)]
          exact hnv t htu
        · have ht' : t = u := by omega
          subst ht'
          rw [SpTri.getD_append_ge _ _ _ _ (by omega), hnl, Nat.sub_self]
          show E.x v = _
          rw [hv (by omega) (by omega), hpr (by omega) (by omega), hsm (by omega) (by omega), hcoefv,
            hcv _ (by omega), hcv _ h2u]
          show _ = (stepArr tws fc Q k step loc (A loc)).getD t zero
          rw [stepArr_getD _ _ _ _ _ _ _ _ (by rw [hAs loc (by omega), ← hcl]; exact hu),
            Nat.shiftLeft_eq, Nat.mul_comm Q, show k - 1 - loc = m from rfl,
            twiddle_shift tws _ m h Q t (by rw [hcl2] at hu; exact hu) hq,
            point_shift tws _ m h Q t (by rw [hcl2] at hu; exact hu) hq, ← hxa, ← hxb]
          rfl
    · have hab0 := hFI.1.1.2.2.1 loc hloc
      rw [hp] at hab0
      have hbsl := hFI.1.2.1
      have hbsb := hFI.1.2.2.1
      have hyqv : E.x yq = ofLimb0 (linG (one :: (tws.getD (step + loc + 1) (zero, [])).2) m h Q) := by
        rw [hyq fun t ht => ?_]
        · exact (linVal_linTerms E.x 0 bs h m Q _ hFI.1.2.2.2).trans (LawfulCommRing.zero_add _)
        · obtain ⟨i, hi, hti⟩ := List.mem_filterMap.mp ht
          split at hti
          · cases hti
          · cases hti
            exact hbsb _ (getD_mem' (by rw [hbsl]; simpa using hi))
      refine ⟨hF loc cur n yq n e (Nat.le_refl _) (by omega) hFI, by simp at hab0; omega, by simp at hab0; omega,
        by omega, ?_, fun _ hy => absurd hy List.not_mem_nil, rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
      rw [hbyq (by simp at hab0; omega) (by omega), hyqv]
      rfl
    · refine tri_ret E _ fun n e ⟨hFI, _, _, _, _, hnxt, hnl, hnv⟩ => ⟨_, rfl, hFI.1, hnxt, ?_, fun t ht => ?_⟩
      · rw [hnl, List.length_range, hFI.2.2.1, hkm, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        congr 1
        omega
      · exact hnv t (by rw [hnl] at ht; simpa using ht)
  · refine tri_ret E _ fun n e ⟨hR1n, hcur, hcl, hcv⟩ => ?_
    rw [List.length_range, Nat.sub_self, Nat.pow_zero] at hcl
    have hh0 : cur.headD 0 = cur.getD 0 0 := by
      cases cur with
      | nil => simp at hcl
      | cons a l => rfl
    refine ⟨hR1n.1.1, by rw [hh0]; exact hcur _ (getD_mem' (by omega)), ?_⟩
    rw [hh0, hcv 0 (by omega), List.length_range, foldFiber_iterA]

#assert_std_axioms getD_mem' tri_foldSP

/-! ## The reads around the fold -/

open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningField (tri_streamExt1 tri_valBad valBad_grows streamExt_grows)
open PanZk.Zkvm.SpTri (tri_assume)

/-- **One run, every instance.** A triple for each `c` is a triple for all of them (the operations a
run adds do not depend on `c`). -/
theorem tri_forall {α γ : Type} [Inhabited γ] (E : Env) {P : Nat → Nat → Prop} {m : SP α}
    {Q : γ → α → Nat → Nat → Prop} (h : ∀ c, Tri E P m (Q c)) : Tri E P m (fun a n e => ∀ c, Q c a n e) := by
  intro s
  obtain ⟨X, hX, nX, eX, sX, _⟩ := h default s
  refine ⟨X, hX, nX, eX, sX, fun hsat hp c => ?_⟩
  obtain ⟨Y, hY, -, -, -, qY⟩ := h c s
  rw [hX] at hY
  have hXY := List.append_cancel_right hY
  subst hXY
  exact qY hsat hp

/-- `idx3 b i` is `b + 3 i` in 64-bit words. -/
theorem tri_idx3V (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (b i : Nat) :
    Tri E (fun n e => R n e ∧ b < n ∧ i < n) (SemVmQueryPhase.idx3 b i)
      (fun a n e => R n e ∧ a < n ∧ E.w a = E.w b + ((E.w i <<< 1) + E.w i)) := by
  unfold SemVmQueryPhase.idx3
  refine tri_bind E (tri_shift E _ i _) fun i2 => ?_
  refine tri_bind E (PanZk.Zkvm.SpTri.tri_add E _ i2 i) fun i3 => ?_
  refine tri_conseq E (PanZk.Zkvm.SpTri.tri_add E _ b i3) (fun _ _ h => h)
    fun a n e ⟨⟨⟨⟨hR', hb, hi⟩, hn2, hw2⟩, hn3, hw3⟩, hn, hw⟩ => ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', by omega, ?_⟩
  rw [hw (by omega) (by omega), hw3 (by omega) (by omega), hw2 (by omega)]
  rfl

/-- **`foldBad`**: a clear result means the cell `pF + 3 i` holds `f`'s value. -/
theorem tri_foldBad (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (pF i f : Nat) :
    Tri E (fun n e => R n e ∧ pF < n ∧ i < n ∧ f < e) (SemVmQueryPhase.foldBad pF i f)
      (fun b n e => R n e ∧ b < n ∧
        ((E.w b).getLsbD 0 = false → advVal E.heap (E.w pF + ((E.w i <<< 1) + E.w i)) = E.x f)) := by
  show Tri E _ (SP.const 1#64 >>= fun one => SemVmQueryPhase.idx3 pF i >>= fun fa =>
    SemVmQueryPhase.valBad one fa f) _
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let R' : Nat → Nat → Prop := fun n e => R n e ∧ f < e ∧ one < n ∧ E.w one = 1#64
  have hR' : Mono R' := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ => ⟨hR n e n' e' hn he h1, by omega, by omega, h4⟩
  refine tri_bind E (tri_conseq E (tri_idx3V E R' hR' pF i)
    (fun n e ⟨⟨hRo, hp, hi, hf⟩, hn, hv⟩ => ⟨⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hRo, hf, by omega, hv⟩,
      by omega, by omega⟩) fun _ _ _ h => h) fun fa => ?_
  let R'' : Nat → Nat → Prop := fun n e => R n e ∧ E.w fa = E.w pF + ((E.w i <<< 1) + E.w i)
  have hR'' : Mono R'' := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, h2⟩
  refine tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (valBad_grows ..) fun hen =>
    tri_valBad E R'' hR'' one fa f hen)
    (fun n e ⟨⟨hRn, hf, ho, hov⟩, hfa, hfav⟩ => ⟨by rw [hov]; rfl, ⟨hRn, hfav⟩, ho, hfa, hf⟩)
    fun b n e ⟨⟨hRn, hfav⟩, hb, hv⟩ => ⟨hRn, hb, fun h0 => by rw [← hfav]; exact hv h0⟩

/-- **The stage's fold challenges** (`stageChals` under the constant `1`): the field values of the
arena's five words at each pair of offsets. -/
theorem tri_stageChals (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (one : Nat)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64) (st : SemVmQueryPhase.QpStage) :
    Tri E R (SemVmQueryPhase.stageChals one st)
      (fun chs n e => R n e ∧ chs.length = st.ab.length ∧ (∀ p ∈ chs, p.1 < e ∧ p.2 < e) ∧
        ∀ l < st.ab.length, E.x (chs.getD l (0, 0)).1 = extW (heapStream E.heap 0#64) (st.ab.getD l (0, 0)).1 ∧
          E.x (chs.getD l (0, 0)).2 = extW (heapStream E.heap 0#64) (st.ab.getD l (0, 0)).2) := by
  unfold SemVmQueryPhase.stageChals
  generalize st.ab = ab
  induction ab generalizing R with
  | nil => exact tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hp => absurd hp List.not_mem_nil,
      fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | cons p ab ih =>
    rcases p with ⟨pa, pb⟩
    rw [List.mapM_cons]
    dsimp only
    let W := heapStream E.heap 0#64
    have hpair : Tri E R (SemVmQueryPhase.streamExt one pa >>= fun a => SemVmQueryPhase.streamExt one pb >>= fun b =>
        pure (a, b)) (fun x n e => R n e ∧ x.1 < e ∧ x.2 < e ∧ E.x x.1 = extW W pa ∧ E.x x.2 = extW W pb) := by
      refine tri_bind E (tri_streamExt1 E R hR one pa hone) fun a => ?_
      let Ra : Nat → Nat → Prop := fun n e => R n e ∧ a < e ∧ E.x a = extW W pa
      have hRa : Mono Ra := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩
      refine tri_bind E (tri_streamExt1 E Ra hRa one pb fun n e h => hone n e h.1) fun b => ?_
      exact tri_ret E (a, b) fun n e ⟨⟨hRn, ha, hav⟩, hb, hbv⟩ => ⟨hRn, by omega, hb, hav, hbv⟩
    refine tri_bind E hpair fun x => ?_
    let Rx : Nat → Nat → Prop := fun n e => R n e ∧ x.1 < e ∧ x.2 < e ∧ E.x x.1 = extW W pa ∧ E.x x.2 = extW W pb
    have hRx : Mono Rx := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ => ⟨hR n e n' e' hn he h1, by omega, by omega, h4⟩
    refine tri_bind E (ih Rx hRx fun n e h => hone n e h.1) fun chs => ?_
    refine tri_ret E _ fun n e ⟨⟨hRn, ha, hb, hav, hbv⟩, hl, hchs, hv⟩ => ⟨hRn, by simp [hl], fun q hq => ?_,
      fun l hl' => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨ha, hb⟩
      · exact hchs q hq
    · cases l with
      | zero => exact ⟨hav, hbv⟩
      | succ l => exact hv l (by simp at hl'; omega)

theorem ofW_limb0 (w : BitVec 64) : ofW [w, 0#64, 0#64, 0#64, 0#64] = ofLimb0 (GF2_64.ofNat w.toNat) := rfl

/-- **Base symbols as field values** (`extFromWords [w, 0, 0, 0, 0]` with the constant `0` at
`z`). -/
theorem tri_symsMap (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (z : Nat) (hz : E.w z = 0#64) :
    ∀ fib : List Nat, Tri E (fun n e => R n e ∧ z < n ∧ ∀ x ∈ fib, x < n)
      (fib.mapM fun w => SP.extFromWords [w, z, z, z, z])
      (fun syms n e => (R n e ∧ z < n ∧ ∀ x ∈ fib, x < n) ∧ syms.length = fib.length ∧ (∀ y ∈ syms, y < e) ∧
        ∀ t < fib.length, E.x (syms.getD t 0) = ofLimb0 (GF2_64.ofNat (E.w (fib.getD t 0)).toNat))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | w :: fib => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_extFromWords E _ _) fun x => ?_
    let Rx : Nat → Nat → Prop := fun n e => R n e ∧ w < n ∧ x < e ∧ E.x x = ofLimb0 (GF2_64.ofNat (E.w w).toNat)
    have hRx : Mono Rx := fun n e n' e' hn he ⟨h1, h0, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, by omega, h3⟩
    refine tri_bind E (tri_conseq E (tri_symsMap E Rx hRx z hz fib) (fun n e ⟨⟨hRn, hzn, hws⟩, he, hxv⟩ => ?_)
      fun _ _ _ h => h) fun syms => ?_
    · have hw := hws w List.mem_cons_self
      refine ⟨⟨hR _ _ _ _ (Nat.le_refl _) (by omega) hRn, hw, by omega, ?_⟩, by omega, fun y hy => hws y (List.mem_cons_of_mem _ hy)⟩
      rw [hxv fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega]
      simp only [List.map_cons, List.map_nil, hz]
      exact ofW_limb0 _
    refine tri_ret E _ fun n e ⟨⟨⟨hRn, hw, hx, hxv⟩, hzn, hws⟩, hl, hsy, hv⟩ => ⟨⟨hRn, hzn, fun y hy => ?_⟩, by simp [hl],
      fun y hy => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hw
      · exact hws y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hsy y hy
    · cases t with
      | zero => exact hxv
      | succ t => exact hv t (by simp at ht; omega)

#assert_std_axioms tri_forall tri_idx3V tri_foldBad tri_stageChals ofW_limb0 tri_symsMap

/-! ## Fold rounds read from the arena -/

/-- The fold challenges a stage reads, as the fold rounds `step ..` of a table: zero before them,
then the arena's field values at each pair of offsets. -/
def chalArr (W : Nat → BitVec 64) (st : SemVmQueryPhase.QpStage) : Array (BinExt320 × BinExt320) :=
  ((List.range st.step).map (fun _ => ((zero : BinExt320), (zero : BinExt320))) ++
    (List.range st.k).map fun l => (extW W (st.ab.getD l (0, 0)).1, extW W (st.ab.getD l (0, 0)).2)).toArray

theorem chalArr_getD (W : Nat → BitVec 64) (st : SemVmQueryPhase.QpStage) (l : Nat) (hl : l < st.k) :
    (chalArr W st).getD (st.step + l) (zero, zero) =
      (extW W (st.ab.getD l (0, 0)).1, extW W (st.ab.getD l (0, 0)).2) := by
  unfold chalArr
  simp [Array.getD, List.getElem_append_right, hl]

theorem foldFiberGo_congr (tws : Subspaces) (fc fc' : Array (BinExt320 × BinExt320)) (q k step : Nat)
    (h : ∀ l < k, fc.getD (step + l) (zero, zero) = fc'.getD (step + l) (zero, zero)) :
    ∀ n loc (cur : Array BinExt320), loc + n ≤ k →
      foldFiberGo tws fc q k step n loc cur = foldFiberGo tws fc' q k step n loc cur
  | 0, _, _, _ => rfl
  | n + 1, loc, cur, hn => by
    unfold foldFiberGo
    rw [h loc (by omega)]
    exact foldFiberGo_congr tws fc fc' q k step h n (loc + 1) _ (by omega)

/-- `foldFiber` reads the fold rounds `step .. step + k - 1` only. -/
theorem foldFiber_congr (tws : Subspaces) (fc fc' : Array (BinExt320 × BinExt320)) (q k step : Nat)
    (S : List BinExt320) (h : ∀ l < k, fc.getD (step + l) (zero, zero) = fc'.getD (step + l) (zero, zero)) :
    foldFiber tws fc q k step S = foldFiber tws fc' q k step S := by
  unfold foldFiber
  rw [foldFiberGo_congr tws fc fc' q k step h k 0 _ (by omega)]

#assert_std_axioms chalArr_getD foldFiberGo_congr foldFiber_congr

/-! ## The fold check of a leaf lane -/

open PanZk.Zkvm.TransparentOpeningClimb (Ids)
open PanZk.Zkvm.SpTri (tri_grows)

theorem stageChals_grows (en : Nat) (st : SemVmQueryPhase.QpStage) : SpGrows.Grows (SemVmQueryPhase.stageChals en st) := by
  unfold SemVmQueryPhase.stageChals
  exact SpGrows.grows_mapM _ (fun _ => SpGrows.grows_bind (streamExt_grows ..) fun _ =>
    SpGrows.grows_bind (streamExt_grows ..) fun _ => SpGrows.grows_pure _) _

theorem foldSP_grows (tws : Subspaces) (step k h q : Nat) (ab : List (Nat × Nat)) (syms : List Nat) :
    SpGrows.Grows (SemVmQueryPhase.foldSP tws step k h q ab syms) := by
  unfold SemVmQueryPhase.foldSP; grows

theorem tri_foldBad_lt (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (pF i f : Nat) :
    Tri E R (SemVmQueryPhase.foldBad pF i f) (fun b n e => R n e ∧ b < n) := by
  show Tri E _ (SP.const 1#64 >>= fun one => SemVmQueryPhase.idx3 pF i >>= fun fa =>
    SemVmQueryPhase.valBad one fa f) _
  refine PanZk.Zkvm.SpTri.tri_seq E (SpGrows.grows_const _) hR fun _ => ?_
  refine PanZk.Zkvm.SpTri.tri_seq E (TransparentOpeningField.idx3_grows ..) hR fun _ => ?_
  exact TransparentOpeningField.tri_valBad_lt E R hR _ _ _

/-- What a leaf lane's fold check establishes, with `W` the heap's words: under the constants `1` and
`0` at `one`, `z`, a fiber index at `q` below `2 ^ h` and `2 ^ k` symbols, a clear result `badF` means the cell
`pF + 3 idx` holds the fold of the base fiber `fib` (`foldFiber` on the stage's challenges read from
the arena, `chalArr`). -/
def Fold0Fact (E : Env) (tws : Subspaces) (st : SemVmQueryPhase.QpStage) (one z q pF idx : Nat) (fib : List Nat)
    (badF : Nat) : Prop :=
  E.w one = 1#64 → E.w z = 0#64 → (E.w q).toNat < 2 ^ st.h → fib.length = 2 ^ st.k → (E.w badF).getLsbD 0 = false →
    advVal E.heap (E.w pF + ((E.w idx <<< 1) + E.w idx)) =
      foldFiber tws (chalArr (heapStream E.heap 0#64) st) (E.w q).toNat st.k st.step
        (fib.map fun w => ofLimb0 (GF2_64.ofNat (E.w w).toNat))

/-- **The fold check of stage `0`'s leaf lane** (`stageChals`, the base symbols as field values,
`foldSP`, `foldBad`), its fact deferred to the end of the lane as `tri_thenK` does. -/
theorem tri_fold0K {β : Type} (E : Env) (tws : Subspaces) (st : SemVmQueryPhase.QpStage) (I : List Nat)
    (one z q pF idx : Nat) (fib : List Nat) (hone : one ∈ I) (hz : z ∈ I) (hq : q ∈ I) (hpF : pF ∈ I)
    (hidx : idx ∈ I) (hfib : ∀ x ∈ fib, x ∈ I) (hab : st.ab.length = st.k) (hh : st.h < 64)
    (rest : Nat → SP β) (Q : β → Nat → Nat → Prop)
    (hk : ∀ badF, Tri E (fun n _ => Ids (badF :: I) n) (rest badF)
      (fun b n e => Fold0Fact E tws st one z q pF idx fib badF → Q b n e)) :
    Tri E (fun n _ => Ids I n) (SemVmQueryPhase.stageChals one st >>= fun chs =>
      fib.mapM (fun w => SP.extFromWords [w, z, z, z, z]) >>= fun syms =>
      SemVmQueryPhase.foldSP tws st.step st.k st.h q chs syms >>= fun f =>
      SemVmQueryPhase.foldBad pF idx f >>= rest) Q := by
  have hI : Mono fun n (_ : Nat) => Ids I n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  -- the rest, from the fold's fact
  have hrest : ∀ badF (G : Prop), G → (G → Fold0Fact E tws st one z q pF idx fib badF) →
      Tri E (fun n _ => Ids (badF :: I) n) (rest badF) Q := fun badF G hG hGF =>
    tri_conseq E (hk badF) (fun _ _ h => h) fun _ _ _ h => h (hGF hG)
  by_cases hF : E.w one = 1#64 ∧ E.w z = 0#64 ∧ (E.w q).toNat < 2 ^ st.h ∧ fib.length = 2 ^ st.k
  · obtain ⟨h1, h0, hql, hfl⟩ := hF
    let W := heapStream E.heap 0#64
    refine tri_bind E (tri_stageChals E _ hI one (fun n _ h => ⟨h one hone, h1⟩) st) fun chs => ?_
    let CH : Prop := chs.length = st.ab.length ∧ ∀ l < st.ab.length,
      E.x (chs.getD l (0, 0)).1 = extW W (st.ab.getD l (0, 0)).1 ∧ E.x (chs.getD l (0, 0)).2 = extW W (st.ab.getD l (0, 0)).2
    let R1 : Nat → Nat → Prop := fun n e => Ids I n ∧ (∀ p ∈ chs, p.1 < e ∧ p.2 < e) ∧ CH
    have hR1 : Mono R1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      ⟨hI n e n' e' hn he h1, fun p hp => ⟨by have := (h2 p hp).1; omega, by have := (h2 p hp).2; omega⟩, h3⟩
    refine tri_bind E (tri_conseq E (tri_symsMap E R1 hR1 z h0 fib)
      (fun n e ⟨hIn, hl, hb, hv⟩ => ⟨⟨hIn, hb, hl, hv⟩, hIn z hz, fun x hx => hIn x (hfib x hx)⟩)
      fun _ _ _ h => h) fun syms => ?_
    let SY : Prop := syms.length = fib.length ∧
      ∀ t < fib.length, E.x (syms.getD t 0) = ofLimb0 (GF2_64.ofNat (E.w (fib.getD t 0)).toNat)
    let R2 : Nat → Nat → Prop := fun n e => R1 n e ∧ ∀ y ∈ syms, y < e
    have hR2 : Mono R2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR1 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega⟩
    let S : List BinExt320 := fib.map fun w => ofLimb0 (GF2_64.ofNat (E.w w).toNat)
    have hfold : CH → SY → Tri E (fun n e => R2 n e ∧ q < n ∧
        (∀ l < st.k, (chs.getD l (0, 0)).1 < e ∧ (chs.getD l (0, 0)).2 < e) ∧ ∀ y ∈ syms, y < e)
        (SemVmQueryPhase.foldSP tws st.step st.k st.h q chs syms)
        (fun f n e => R2 n e ∧ f < e ∧ E.x f = foldFiber tws (chalArr W st) (E.w q).toNat st.k st.step S) := by
      rintro ⟨hcl, hcv⟩ ⟨hsl, hsv⟩
      refine tri_foldSP E R2 hR2 tws st.step st.k st.h q chs syms (chalArr W st) S hql hh (fun l hl => ?_)
        (by rw [hsl, hfl]) (by simp [S, hfl]) fun t ht => ?_
      · rw [chalArr_getD W st l hl]
        exact hcv l (by omega)
      · rw [hsv t (by omega)]
        simp only [S, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
    refine tri_bind E (tri_conseq E (tri_assume E (CH ∧ SY) (foldSP_grows ..) fun h => hfold h.1 h.2)
      (fun n e ⟨⟨⟨hIn, hb, hch⟩, _, _⟩, hsl, hsb, hsv⟩ => ⟨⟨hch, hsl, hsv⟩, ⟨⟨hIn, hb, hch⟩, hsb⟩, hIn q hq,
        fun l hl => by
          have hl' : l < chs.length := by rw [hch.1, hab]; exact hl
          exact hb _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; exact List.getElem_mem hl'),
        hsb⟩)
      fun _ _ _ h => h) fun f => ?_
    let FV : Prop := E.x f = foldFiber tws (chalArr W st) (E.w q).toNat st.k st.step S
    let R3 : Nat → Nat → Prop := fun n e => Ids I n ∧ FV
    have hR3 : Mono R3 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hI n e n' e' hn he h1, h2⟩
    refine tri_bind E (tri_conseq E (tri_foldBad E R3 hR3 pF idx f)
      (fun n e ⟨⟨⟨hIn, _⟩, _⟩, hf, hfv⟩ => ⟨⟨hIn, hfv⟩, hIn pF hpF, hIn idx hidx, hf⟩) fun _ _ _ h => h) fun badF => ?_
    let G : Prop := FV ∧ ((E.w badF).getLsbD 0 = false → advVal E.heap (E.w pF + ((E.w idx <<< 1) + E.w idx)) = E.x f)
    refine tri_conseq E (tri_frame E (hk badF) (fun _ _ => G) fun _ _ _ _ _ _ h => h)
      (fun n e ⟨⟨hIn, hfv⟩, hb, hv⟩ => ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hIn x hx, hfv, hv⟩) fun r n e ⟨hQ, hfv, hv⟩ => hQ fun _ _ _ _ hb => (hv hb).trans hfv
  · refine PanZk.Zkvm.SpTri.tri_seq E (stageChals_grows ..) hI fun chs => ?_
    refine PanZk.Zkvm.SpTri.tri_seq E (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_extFromWords _) _) hI fun syms => ?_
    refine PanZk.Zkvm.SpTri.tri_seq E (foldSP_grows ..) hI fun f => ?_
    refine tri_bind E (tri_foldBad_lt E _ hI pF idx f) fun badF => ?_
    refine tri_conseq E (hk badF) (fun n e ⟨hIn, hb⟩ x hx => ?_) fun _ _ _ h => h fun h1 h0 hql hfl _ => absurd ⟨h1, h0, hql, hfl⟩ hF
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hIn x hx

#assert_std_axioms stageChals_grows foldSP_grows tri_foldBad_lt tri_fold0K

end PanZk.Zkvm.TransparentOpeningFold
