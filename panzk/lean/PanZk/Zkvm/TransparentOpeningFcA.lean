import PanZk.Zkvm.TransparentOpeningFcLane

/-! # A lane of the first final-codeword region

`SemVmQueryPhase.fcaProg`, lane `λ = β 2^B + g` (`g < 2^B`, `β < 2^C`): it reads the final
polynomial's coefficients `rev A l 2^B + g` into slots `l < 2^A` (`coef_even`, `coef_one`,
`coef_odd`: the model's layer `0` at position `l + 2^A rev B g` of coset `β`, `f0_fcIdx`), runs the
first `A` layers of `finalCodeword` on them (each a butterfly of slots `l` and `l + 2^L`, the model's
`fcS_step` at that position), and traps unless the advice table `i1` holds slot `l`'s value at
`β 2^V + rev A l 2^B + g`. `tri_fcaProg` proves what a lane's run establishes (`FcaLane`). -/

namespace PanZk.Zkvm.TransparentOpeningFcA

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningFc
open PanZk.Zkvm.TransparentOpeningFcLane
open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (Subspaces twiddle mulG esum)

set_option autoImplicit false

/-- **What a lane of the first region establishes**, on its lane `E.w 0`, lane count `E.w 1` and
codeword cell `E.w 2`: the advice table `i1` (cells `3 nfc` on from the codeword cell) holds, at
`β 2^V + rev A l 2^B + g` for each slot `l < 2^A`, the model's layer `A` at position
`l + 2^A rev B g` of coset `β`; and the next lane is called while there is one. -/
def FcaLane (E : Env) (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) : Prop :=
  (∀ l < 2 ^ fs.la, advVal E.heap (E.w 2 + BitVec.ofNat 64 (3 * la.nfc + 3 * ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ fs.vars +
      rev fs.la l * 2 ^ fs.lb + (E.w 0).toNat % 2 ^ fs.lb))) =
    fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) fs.la
      (fcIdx fs.cb fs.la ((E.w 0).toNat / 2 ^ fs.lb) (l + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb)))) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 rid) (E.w 0 + 1#64) (E.w 1) [E.w 2])

/-- The facts the lane's loops use, from its first steps. -/
structure FcaPre (E : Env) (rid : Nat) (fs : FcShape) (one z selfId g beta g5 gz zeroE : Nat) (bbits : List Nat) :
    Prop where
  one : E.w one = 1#64
  z : E.w z = 0#64
  self : E.w selfId = BitVec.ofNat 64 rid
  g : (E.w g).toNat = (E.w 0).toNat % 2 ^ fs.lb
  beta : (E.w beta).toNat = (E.w 0).toNat / 2 ^ fs.lb
  g5 : (E.w g5).toNat = 5 * ((E.w 0).toNat % 2 ^ fs.lb)
  gz : (E.w gz).getLsbD 0 = decide ((E.w 0).toNat % 2 ^ fs.lb = 0)
  zeroE : E.x zeroE = CommRingOps.zero
  blen : bbits.length = fs.cb
  bits : ∀ c < fs.cb, E.x (bbits.getD c 0) =
    if ((E.w 0).toNat / 2 ^ fs.lb).testBit c then CommRingOps.one else CommRingOps.zero
  lane : (E.w 0).toNat < 2 ^ (fs.cb + fs.lb)

theorem five_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    ((PanZk.Zkvm.WordCompile.ShiftOp.sll 2).eval x + x).toNat = 5 * x.toNat := by
  have e : (PanZk.Zkvm.WordCompile.ShiftOp.sll 2).eval x = x <<< 2 := rfl
  rw [e, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl]
  omega

theorem maskOf_zero_bit (x : BitVec 64) : (maskOf (decide (x = 0#64))).getLsbD 0 = decide (x.toNat = 0) := by
  rw [PanZk.Zkvm.TransparentReplay.maskOf_bit]
  congr 1
  apply propext
  constructor
  · rintro rfl; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

theorem aIds_set_succ (a : Array Nat) (i v : Nat) (hi : i < a.size) :
    ∀ z ∈ aIds (a.set! i v) (i + 1), z = v ∨ z ∈ aIds a i := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  rw [getD_set a i v j hi]
  split
  · exact Or.inl rfl
  · exact Or.inr (mem_aIds a (by have := List.mem_range.mp hj; omega))

theorem ids_set (cur : Array Nat) (i x : Nat) (J : List Nat) (hi : i < cur.size) :
    ∀ z ∈ aIds (cur.set! i x) (i + 1) ++ J, z ∈ x :: (aIds cur i ++ J) := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases aIds_set_succ cur i x hi z hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)

/-- The even slots' arena address: `5 g + finPos + 5 R` in 64-bit words is `finPos + 5 (R + g)`. -/
theorem wa_toNat (x : BitVec 64) (gv f R : Nat) (hx : x.toNat = 5 * gv) (h : f + 5 * (R + gv) < 2 ^ 64) :
    (x + BitVec.ofNat 64 (f + 5 * R)).toNat = f + 5 * (R + gv) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx, Nat.mod_eq_of_lt (show f + 5 * R < 2 ^ 64 by omega)]
  omega

theorem fcList_lt (W : Nat → BitVec 64) (fs : FcShape) (k : Nat) (hk : k < 2 ^ fs.fv + 1) :
    (fcList W fs).toArray.getD k CommRingOps.zero = extW W (fs.finPos + 5 * k) := by
  rw [fcList_getD]; simp only [hk, ↓reduceIte]

theorem fcList_ge (W : Nat → BitVec 64) (fs : FcShape) (k : Nat) (hk : 2 ^ fs.fv + 1 ≤ k) :
    (fcList W fs).toArray.getD k CommRingOps.zero = CommRingOps.zero := by
  rw [fcList_getD]; simp only [show ¬ k < 2 ^ fs.fv + 1 by omega, ↓reduceIte]

theorem lane_bound (β gv C V B : Nat) (hβ : β < 2 ^ C) (hg : gv < 2 ^ B) (hBV : B ≤ V) (h : C + V < 64) :
    β * 2 ^ V + gv < 2 ^ 64 := by
  have h1 : (β + 1) * 2 ^ V ≤ 2 ^ C * 2 ^ V := Nat.mul_le_mul_right _ hβ
  have h2 : 2 ^ B ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hBV
  have h3 : 2 ^ C * 2 ^ V ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- **An adjacent call**, its operands' ids below the counter: logged with status `0` when enabled. -/
theorem tri_callNextX (E : Env) (I J : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I)
    (h0 : a0 ∈ I) (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (IdsX I J) (SP.callNext c k a0 a1 cs) (fun _ n e => IdsX I J n e ∧
      ((E.w c).getLsbD 0 = true → Called E (E.w k) (E.w a0) (E.w a1) (cs.map E.w))) :=
  tri_conseq E (tri_calledNext E _ (idsX_mono I J) c k a0 a1 cs)
    (fun _ _ h => ⟨h, h.1 c hc, h.1 k hk, h.1 a0 h0, h.1 a1 h1, fun x hx => h.1 x (hcs x hx)⟩) fun _ _ _ h => h

#assert_std_axioms five_toNat maskOf_zero_bit aIds_set_succ ids_set wa_toNat fcList_lt fcList_ge lane_bound
  tri_callNextX

/-! ## The butterflies' pairs -/

/-- `j` with bit `L` cleared: the slot of `j`'s butterfly that holds the low half. -/
def pb (L j : Nat) : Nat := j - j / 2 ^ L % 2 * 2 ^ L

theorem pb_facts (L j : Nat) : pb L j ≤ j ∧ pb L j / 2 ^ L % 2 = 0 ∧ (j / 2 ^ L % 2 = 0 → pb L j = j) ∧
    (j / 2 ^ L % 2 = 1 → pb L j + 2 ^ L = j) := by
  have hp := Nat.two_pow_pos L
  have hj : j / 2 ^ L % 2 = 1 → 2 ^ L ≤ j := fun h => by
    have h1 : 1 ≤ j / 2 ^ L := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact absurd h (by decide)
    have := (Nat.le_div_iff_mul_le hp).mp h1
    omega
  unfold pb
  refine ⟨Nat.sub_le _ _, ?_, fun h0 => by rw [h0, Nat.zero_mul, Nat.sub_zero],
    fun h1 => by rw [h1, Nat.one_mul]; have := hj h1; omega⟩
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ L) with h | h
  · rw [h, Nat.zero_mul, Nat.sub_zero, h]
  · rw [h, Nat.one_mul]
    have hj' := hj h
    have hd : j / 2 ^ L = (j - 2 ^ L) / 2 ^ L + 1 := by
      conv => lhs; rw [show j = (j - 2 ^ L) + 2 ^ L by omega]
      rw [Nat.add_div_right _ hp]
    omega

theorem pb_pair (L u : Nat) (hu : u / 2 ^ L % 2 = 0) : pb L (u + 2 ^ L) = u := by
  have h1 : (u + 2 ^ L) / 2 ^ L % 2 = 1 := by rw [Nat.add_div_right _ (Nat.two_pow_pos L)]; omega
  have := (pb_facts L (u + 2 ^ L)).2.2.2 h1
  omega

theorem pb_eq (L u j : Nat) (h : pb L j = u) : j = u ∨ j = u + 2 ^ L := by
  obtain ⟨_, _, h0, h1⟩ := pb_facts L j
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ L) with hj | hj
  · exact Or.inl ((h0 hj).symm.trans h)
  · exact Or.inr (by have := h1 hj; omega)

/-- With bit `L` of `u` clear, `u + 2^L` stays below `2^A`. -/
theorem pair_lt (A L u : Nat) (hL : L < A) (hu : u < 2 ^ A) (hb : u / 2 ^ L % 2 = 0) : u + 2 ^ L < 2 ^ A := by
  have hp := Nat.two_pow_pos L
  have e : 2 ^ A = 2 ^ (A - L) * 2 ^ L := by rw [← Nat.pow_add]; congr 1; omega
  have hq : u / 2 ^ L < 2 ^ (A - L) := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← e]; exact hu)
  have hev : 2 ^ (A - L) % 2 = 0 := by
    rw [show A - L = (A - L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  have hq2 : u / 2 ^ L + 2 ≤ 2 ^ (A - L) := by omega
  have := Nat.div_add_mod u (2 ^ L)
  have hr := Nat.mod_lt u hp
  have : (u / 2 ^ L + 2) * 2 ^ L ≤ 2 ^ (A - L) * 2 ^ L := Nat.mul_le_mul_right _ hq2
  rw [Nat.add_mul, Nat.mul_comm (u / 2 ^ L)] at this
  omega

/-- Adding a multiple of `2^A` leaves bit `L < A`. -/
theorem bit_add_high (u L A r : Nat) (hL : L < A) : (u + 2 ^ A * r) / 2 ^ L % 2 = u / 2 ^ L % 2 := by
  rw [show 2 ^ A * r = 2 ^ L * (2 * (2 ^ (A - L - 1) * r)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 2; omega,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.add_mul_mod_self_left]

/-- Adding a multiple of `2^A` leaves the low `L ≤ A` bits reversed. -/
theorem rev_add_high (u L A r : Nat) (hL : L ≤ A) : rev L (u + 2 ^ A * r) = rev L u := by
  rw [← rev_mod (u + 2 ^ A * r), ← rev_mod u, show 2 ^ A * r = 2 ^ L * (2 ^ (A - L) * r) by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega, Nat.add_mul_mod_self_left]

#assert_std_axioms pb_facts pb_pair pb_eq pair_lt bit_add_high rev_add_high

/-- **The first region's twiddle part**: `twLin` over the bits of `β` at basis positions `L + c` is
`twShift`. -/
theorem fca_twVal (x : Nat → BinExt320) (bbits : List Nat) (basis : List GF2_64) (L cb βv : Nat)
    (hbits : ∀ c < cb, x (bbits.getD c 0) = if βv.testBit c then CommRingOps.one else CommRingOps.zero) :
    linVal x 0 (twTs basis ((List.range cb).map fun c => (bbits.getD c 0, L + c))) =
      ofLimb0 (twShift basis L cb βv) := by
  rw [linVal_twTs]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add, List.map_map, Dsig.Spine.BinPcsVerifyEval.esum_map_range, twShift_rsum,
    Dsig.Spine.BinPcsVerifyEval.ofLimb0_rsum]
  refine Dsig.Spine.BinPcsVerifyEval.rsum_congr' cb fun c hc => ?_
  simp only [Function.comp_apply]
  rw [hbits c hc]
  split
  · exact LawfulCommRing.mul_one _
  · exact LawfulCommRing.mul_zero _

#assert_std_axioms fca_twVal

theorem twLin_grows (basis : List GF2_64) (bits : List (Nat × Nat)) : SpGrows.Grows (twLin basis bits) := by
  unfold twLin; grows

theorem bfly_grows (a o : Nat) (c : GF2_64) (y : Option Nat) : SpGrows.Grows (bfly a o c y) := by
  unfold bfly; grows

#assert_std_axioms twLin_grows bfly_grows

set_option maxHeartbeats 4000000 in
theorem tri_fcaProg (E : Env) (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (hlir : 1 ≤ fs.lir) (hdF : fs.fv + fs.lir < 64) (hfin : fs.finPos + 5 * 2 ^ fs.fv < 2 ^ 64) :
    Tri E (fun n _ => 3 ≤ n ∧ (E.w 0).toNat < 2 ^ (fs.cb + fs.lb)) (fcaProg rid tws fs la {})
      (fun _ _ _ => FcaLane E rid tws fs la) := by
  have hV : fs.vars = fs.fv + 1 := rfl
  have hC : fs.cb = fs.lir - 1 := rfl
  have hA : fs.la = fs.vars / 2 := rfl
  have hB : fs.lb = fs.vars - fs.la := rfl
  have hAB : fs.vars = fs.la + fs.lb := by omega
  have hBA : fs.lb ≤ fs.la + 1 := by omega
  have hdF' : fs.vars + fs.cb < 64 := by omega
  unfold fcaProg
  refine tri_conseq E (P := fun n e => IdsX [2, 1, 0] [] n e ∧ (E.w 0).toNat < 2 ^ (fs.cb + fs.lb)) ?_
    (fun n e ⟨h3, hl⟩ => ⟨⟨fun x hx => by simp at hx; omega, fun _ h => absurd h List.not_mem_nil⟩, hl⟩)
    fun _ _ _ h => h
  refine tri_thenX E (tri_constX E _ _ 1#64) fun one => ?_
  refine tri_thenX E (tri_constX E _ _ 0#64) fun z => ?_
  refine tri_thenX E (tri_constX E _ _ (BitVec.ofNat 64 rid)) fun selfId => ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_thenX E (tri_constX E _ _ _) fun mG => ?_
  refine tri_thenX E (tri_andX E _ _ 0 mG (by simp) (by simp)) fun g => ?_
  refine tri_thenX E (tri_shiftX E _ _ 0 _ (by simp)) fun beta => ?_
  refine tri_thenX E (tri_bitsX E _ _ beta (by simp) (fun c => c) (List.range fs.cb)
    (fun c hc => by simp at hc; omega)) fun bbits => ?_
  refine tri_thenX E (tri_shiftX E _ _ g _ (by simp)) fun g4 => ?_
  refine tri_thenX E (tri_addX E _ _ g4 g (by simp) (by simp)) fun g5 => ?_
  refine tri_thenX E (tri_isZeroX E _ _ g (by simp)) fun gz => ?_
  refine tri_thenX E (tri_extLinCX E _ _ 0 [] (by simp)) fun zeroE => ?_
  have hB64 : fs.lb < 64 := by omega
  have hBp : 2 ^ fs.lb ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  -- the facts the loops use
  let I : List Nat := [gz, g5, g, beta, selfId, z, one, 2, 1, 0]
  let J : List Nat := zeroE :: bbits
  let P : Prop := FcaPre E rid fs one z selfId g beta g5 gz zeroE bbits
  refine tri_conseq E (P := fun n e => IdsX I J n e ∧ P) ?_
    (fun n e ⟨hI, hz, hgz, hg5, hg4, ⟨hbl, hbv⟩, hbeta, hg, hmG, hself, hzw, hone, hlane⟩ => ⟨idsX_sub
      (fun x hx => by simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
      (fun x hx => by simpa [J] using hx) hI, ?_⟩) fun _ _ _ h => h
  rotate_left
  · have hgv : (E.w g).toNat = (E.w 0).toNat % 2 ^ fs.lb := by rw [hg, hmG, and_mask_toNat _ _ hB64]
    have hbv' : (E.w beta).toNat = (E.w 0).toNat / 2 ^ fs.lb := by rw [hbeta, srl_toNat _ _ hB64]
    refine ⟨hone, hzw, hself, hgv, hbv', ?_, ?_, hz, by simpa using hbl, fun c hc => ?_, hlane⟩
    · rw [hg5, hg4, five_toNat _ (by rw [hgv]; have := Nat.mod_lt (E.w 0).toNat (Nat.two_pow_pos fs.lb); omega),
        hgv]
    · rw [hgz, maskOf_zero_bit, hgv]
    · rw [hbv c (by simpa using hc), List.getElem_range, ← BitVec.testBit_toNat, hbv']
  have hgv : (E.w 0).toNat % 2 ^ fs.lb < 2 ^ fs.lb := Nat.mod_lt _ (Nat.two_pow_pos _)
  -- the coefficients, slot by slot
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.la)) _
    (fun i cur n e => IdsX I (aIds cur i ++ J) n e ∧ (P ∧ cur.size = 2 ^ fs.la ∧ ∀ l < i, E.x (cur.getD l 0) =
      (fcList (heapStream E.heap 0#64) fs).toArray.getD (rev fs.la l * 2 ^ fs.lb + (E.w 0).toNat % 2 ^ fs.lb)
        CommRingOps.zero)) ?_ _)
    (fun n e ⟨hI, hP⟩ => ⟨by simpa [aIds] using hI, hP, by simp, fun l hl => absurd hl (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun cur => ?_
  · intro i hi cur
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    refine tri_ite E _ (fun he => ?_) fun he => ?_
    · refine tri_thenX E (tri_addCX E _ _ g5 _ (by simp [I])) fun wa => ?_
      refine tri_thenXA E (TransparentOpeningField.arenaWordsDyn_grows ..) (fun hR => tri_arenaWordsDynX E _ _ one wa 5
        (by rw [hR.2.1.one]; rfl) (by simp [I]) (by simp)) fun v => ?_
      refine tri_thenX E (tri_extFromWordsX E _ _ v (fun w hw => List.mem_append_left _ hw)) fun x => ?_
      refine tri_retX E _ fun n e hI ⟨hx, ⟨hvl, hvv⟩, hwa, hP, hsz, hval⟩ => ⟨_, rfl,
        idsX_sub (fun z hz => List.mem_append_right _ (List.mem_cons_of_mem _ hz))
          (ids_set cur i x J (by omega)) hI, hP, by rw [size_set, hsz], fun l hl => ?_⟩
      rw [getD_set cur i x l (by omega)]
      split
      · rename_i hli
        subst hli
        have hk := coef_even fs.la fs.lb fs.fv l _ (by omega) hBA hi hgv he
        rw [hx, ofW_words E v _ _ hvl hvv, fcList_lt _ _ _ hk, hwa, bitRev_eq_rev,
          Nat.mul_assoc 5, wa_toNat _ _ _ _ hP.g5 (by
            have : fs.finPos + 5 * (rev fs.la l * 2 ^ fs.lb + (E.w 0).toNat % 2 ^ fs.lb) ≤ fs.finPos + 5 * 2 ^ fs.fv := by
              omega
            omega)]
      · exact hval l (by omega)
    · refine tri_ite E _ (fun h1 => ?_) fun h1 => ?_
      · subst h1
        have hA1 : 1 ≤ fs.la := by
          rcases Nat.eq_zero_or_pos fs.la with h0 | h0
          · rw [h0] at hi; simp at hi
          · exact h0
        refine tri_thenX E (tri_arenaWordsAtX E _ _ gz _ 5 (by simp [I])) fun v => ?_
        refine tri_thenX E (tri_extFromWordsX E _ _ v (fun w hw => List.mem_append_left _ hw)) fun x => ?_
        refine tri_retX E _ fun n e hI ⟨hx, ⟨hvl, hvon, hvoff⟩, hP, hsz, hval⟩ => ⟨_, rfl,
          idsX_sub (fun z hz => List.mem_append_right _ hz) (ids_set cur 1 x J (by omega)) hI, hP,
          by rw [size_set, hsz], fun l hl => ?_⟩
        rw [getD_set cur 1 x l (by omega)]
        split
        · rename_i hli
          subst hli
          rw [hx, coef_one fs.la fs.lb fs.fv _ (by omega) hA1]
          by_cases hg0 : (E.w 0).toNat % 2 ^ fs.lb = 0
          · rw [ofW_words E v _ _ hvl (hvon (by rw [hP.gz, hg0]; rfl)), fcList_lt _ _ _ (by omega), hg0, Nat.add_zero]
          · rw [ofW_zero E v hvl (hvoff (by rw [hP.gz]; simp [hg0])), fcList_ge _ _ _ (by omega)]
        · exact hval l (by omega)
      · refine tri_retX E _ fun n e hI ⟨hP, hsz, hval⟩ => ⟨_, rfl, idsX_sub (fun z hz => hz) (fun z hz => by
          rcases List.mem_cons.mp (ids_set cur i zeroE J (by omega) z hz) with rfl | hz
          · exact List.mem_append_right _ List.mem_cons_self
          · exact hz) hI, hP, by rw [size_set, hsz], fun l hl => ?_⟩
        rw [getD_set cur i zeroE l (by omega)]
        split
        · rename_i hli
          subst hli
          rw [hP.zeroE, fcList_ge _ _ _
            (coef_odd fs.la fs.lb fs.fv l ((E.w 0).toNat % 2 ^ fs.lb) (by omega) hi (by omega) h1)]
        · exact hval l (by omega)
  -- the first `A` layers
  have hβP : P → (E.w 0).toNat / 2 ^ fs.lb < 2 ^ fs.cb := fun hP =>
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← Nat.pow_add]; exact hP.lane)
  have hgetD : ∀ st, tws.getD st (GF2_64.ofNat 0, []) = tws.getD st (CommRingOps.zero, []) := fun _ => rfl
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range fs.la) _
    (fun L cur n e => IdsX I (aIds cur (2 ^ fs.la) ++ J) n e ∧ (P ∧ cur.size = 2 ^ fs.la ∧ ∀ l < 2 ^ fs.la,
      E.x (cur.getD l 0) = fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) L
        (fcIdx fs.cb L ((E.w 0).toNat / 2 ^ fs.lb) (l + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb))))) ?_ _)
    (fun n e ⟨hI, hP, hsz, hval⟩ => ⟨by simpa using hI, hP, hsz, fun l hl => by
      rw [hval l (by simpa using hl)]
      exact (f0_fcIdx _ fs _ l _ (hβP hP) hl hgv hAB).symm⟩) fun _ _ _ h => h) fun cur => ?_
  · intro L hL cur
    simp only [List.length_range] at hL
    simp only [List.getElem_range]
    refine tri_thenXA E (twLin_grows ..) (fun hR => tri_twLinX E _ _ _ _ fun p hp => ?_) fun y => ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (TransparentOpeningField.getD_mem (by
        rw [hR.1.blen]; simpa using hc)))
    let basis := (tws.getD (fs.tf + (fs.vars - 1 - L)) (GF2_64.ofNat 0, [])).2
    let S := twShift basis L fs.cb ((E.w 0).toNat / 2 ^ fs.lb)
    let V0 : Nat → BinExt320 := fun j => fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) L
      (fcIdx fs.cb L ((E.w 0).toNat / 2 ^ fs.lb) (j + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb)))
    let V1 : Nat → BinExt320 := fun j => fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) (L + 1)
      (fcIdx fs.cb (L + 1) ((E.w 0).toNat / 2 ^ fs.lb) (j + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb)))
    let K : List Nat := y.toList ++ (aIds cur (2 ^ fs.la) ++ J)
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.la)) _
      (fun u nxt n e => IdsX I (aIds nxt (2 ^ fs.la) ++ K) n e ∧
        ((oval E.x y = ofLimb0 S ∧ P ∧ cur.size = 2 ^ fs.la ∧ ∀ l < 2 ^ fs.la, E.x (cur.getD l 0) = V0 l) ∧
          nxt.size = 2 ^ fs.la ∧ ∀ j < 2 ^ fs.la, E.x (nxt.getD j 0) = if pb L j < u then V1 j else V0 j)) ?_ _)
      (fun n e ⟨hI, hy, hP, hsz, hval⟩ => ⟨idsX_sub (fun z hz => hz) (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_right _ (List.mem_append_left _ hz)
          · exact hz) hI,
        ⟨by rw [hy]; exact fca_twVal E.x bbits basis L fs.cb _ hP.bits, hP, hsz, hval⟩, hsz,
        fun j hj => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hval j hj⟩) fun _ _ _ h => h) fun nxt => ?_
    · intro u hu nxt
      simp only [List.length_range] at hu
      simp only [List.getElem_range]
      refine tri_ite E _ (fun hb => ?_) fun hb => ?_
      · have hb' : u / 2 ^ L % 2 = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact hb
        have hu2 : u + 2 ^ L < 2 ^ fs.la := pair_lt fs.la L u hL hu hb'
        refine tri_thenXA E (bfly_grows ..) (fun hR => tri_bflyX E _ _ (cur.getD u 0) (cur.getD (u + 2 ^ L) 0) _ y S
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_aIds cur hu))))
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_aIds cur hu2))))
          (fun v hv => List.mem_append_right _ (List.mem_append_left _ hv)) hR.1.1) fun lh => ?_
        obtain ⟨lo, hi⟩ := lh
        refine tri_retX E _ fun n e hI ⟨⟨hlo, hhi⟩, ⟨hy, hP, hcsz, hcv⟩, hsz, hnv⟩ => ⟨_, rfl, ?_, ⟨hy, hP, hcsz, hcv⟩,
          by rw [size_set, size_set, hsz], fun j hj => ?_⟩
        · refine idsX_sub (fun z hz => hz) (fun z hz => ?_) hI
          rcases List.mem_append.mp hz with hz | hz
          · rcases aIds_set _ (u + 2 ^ L) hi _ (by rw [size_set, hsz]; exact hu2) z hz with rfl | hz
            · exact List.mem_cons_self
            rcases aIds_set _ u lo _ (by rw [hsz]; exact hu) z hz with rfl | hz
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
        · simp only at hlo hhi
          have hβ := hβP hP
          have hc : (u + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb)) / 2 ^ L % 2 = 0 := by
            rw [bit_add_high _ _ _ _ hL]; exact hb'
          obtain ⟨st1, st2⟩ := fcS_step tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) L _ _ hβ hc
          rw [show u + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb) + 2 ^ L =
            u + 2 ^ L + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb) by omega,
            rev_add_high _ _ _ _ (Nat.le_of_lt hL)] at st1 st2
          have htw : CommRingOps.add (twiddle tws (fs.tf + (fs.vars - 1 - L))
              (List.foldl (fun acc k => if u >>> k % 2 = 1 then acc + 2 ^ (L - 1 - k) else acc) 0 (List.range L))) S =
              twiddle tws (fs.tf + (fs.vars - 1 - L)) ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ L + rev L u) := by
            rw [jcFold_eq u L L (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one,
              twiddle_split tws _ L fs.cb _ (rev L u) (rev_lt u L) hβ]
            rfl
          have s1 : V1 u = CommRingOps.add (V0 u) (mulG (V0 (u + 2 ^ L))
              (twiddle tws (fs.tf + (fs.vars - 1 - L)) ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ L + rev L u))) := st1
          have s2 : V1 (u + 2 ^ L) = CommRingOps.add (CommRingOps.add (V0 u) (mulG (V0 (u + 2 ^ L))
              (twiddle tws (fs.tf + (fs.vars - 1 - L)) ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ L + rev L u))))
              (V0 (u + 2 ^ L)) := st2
          have hlo' : E.x lo = V1 u := by rw [hlo, hcv u hu, hcv _ hu2, htw, s1]
          rw [getD_set _ _ _ _ (by rw [size_set, hsz]; exact hu2), getD_set _ _ _ _ (by rw [hsz]; exact hu)]
          by_cases hj2 : j = u + 2 ^ L
          · subst hj2
            simp only [↓reduceIte, pb_pair L u hb', Nat.lt_add_one]
            rw [hhi, hlo', hcv _ hu2, s2, s1]
          · by_cases hj1 : j = u
            · subst hj1
              simp only [hj2, ↓reduceIte, (pb_facts L j).2.2.1 hb', Nat.lt_add_one]
              exact hlo'
            · simp only [hj2, hj1, ↓reduceIte]
              have hne : pb L j ≠ u := fun h => by rcases pb_eq L u j h with h | h <;> contradiction
              rw [hnv j hj]
              by_cases hpj : pb L j < u
              · simp only [hpj, show pb L j < u + 1 by omega, ↓reduceIte]
              · simp only [hpj, show ¬ pb L j < u + 1 by omega, ↓reduceIte]
      · refine tri_retX E _ fun n e hI ⟨hR, hsz, hnv⟩ => ⟨_, rfl, hI, hR, hsz, fun j hj => ?_⟩
        have hb1 : u / 2 ^ L % 2 = 1 := by
          rw [← Nat.shiftRight_eq_div_pow]; rcases Nat.mod_two_eq_zero_or_one (u >>> L) with h | h
          · exact absurd h hb
          · exact h
        have hne : pb L j ≠ u := fun h => by have := (pb_facts L j).2.1; rw [h] at this; omega
        rw [hnv j hj]
        by_cases hpj : pb L j < u
        · simp only [hpj, show pb L j < u + 1 by omega, ↓reduceIte]
        · simp only [hpj, show ¬ pb L j < u + 1 by omega, ↓reduceIte]
    refine tri_retX E _ fun n e hI ⟨⟨hy, hP, hcsz, hcv⟩, hsz, hnv⟩ => ⟨_, rfl, idsX_sub (fun z hz => hz) (fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hz))) hI, hP, hsz,
      fun j hj => ?_⟩
    rw [hnv j hj, List.length_range]
    simp only [show pb L j < 2 ^ fs.la by have := (pb_facts L j).1; omega, ↓reduceIte]
    rfl
  -- the check against the advice table `i1`
  let VA : Nat → BinExt320 := fun l => fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) fs.la
    (fcIdx fs.cb fs.la ((E.w 0).toNat / 2 ^ fs.lb) (l + 2 ^ fs.la * rev fs.lb ((E.w 0).toNat % 2 ^ fs.lb)))
  refine tri_conseq E (P := fun n e => IdsX I (aIds cur (2 ^ fs.la) ++ J) n e ∧
    (P ∧ cur.size = 2 ^ fs.la ∧ ∀ l < 2 ^ fs.la, E.x (cur.getD l 0) = VA l)) ?_
    (fun n e ⟨hI, hP, hsz, hv⟩ => ⟨hI, hP, hsz, by simpa using hv⟩) fun _ _ _ h => h
  refine tri_thenX E (tri_shiftX E _ _ beta _ (by simp [I])) fun bv => ?_
  refine tri_thenX E (tri_addX E _ _ bv g (by simp) (by simp [I])) fun base0 => ?_
  refine tri_thenX E (tri_addCX E _ _ (2 + 0) la.i1 (by simp [I])) fun ib => ?_
  refine tri_thenX E (tri_idx3X E _ _ ib base0 (by simp) (by simp)) fun base => ?_
  let Ic : List Nat := base :: ib :: base0 :: bv :: I
  let Fb : Prop := E.w base = E.w 2 + BitVec.ofNat 64 (la.i1 + 3 * ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ fs.vars +
    (E.w 0).toNat % 2 ^ fs.lb))
  refine tri_conseq E (P := fun n e => IdsX Ic (aIds cur (2 ^ fs.la) ++ J) n e ∧
    ((P ∧ Fb ∧ ∀ l < 2 ^ fs.la, E.x (cur.getD l 0) = VA l) ∧ True)) ?_
    (fun n e ⟨hI, hbase, hib, hbase0, hbv, hP, _, hv⟩ => ⟨hI, ⟨hP, ?_, hv⟩, trivial⟩) fun _ _ _ h => h
  rotate_left
  · have hβ := hβP hP
    have hbnd := lane_bound _ _ fs.cb fs.vars fs.lb hβ hgv (by omega) (by omega)
    have h0 : (E.w base0).toNat = (E.w 0).toNat / 2 ^ fs.lb * 2 ^ fs.vars + (E.w 0).toNat % 2 ^ fs.lb := by
      rw [hbase0, BitVec.toNat_add, hbv, sll_toNat _ _ (by omega) (by rw [hP.beta]; omega), hP.beta, hP.g]
      exact Nat.mod_eq_of_lt hbnd
    show E.w base = _
    rw [hbase, hib, h0, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.la)) _
    (fun i bads n e => IdsX (bads ++ Ic) (aIds cur (2 ^ fs.la) ++ J) n e ∧
      ((P ∧ Fb ∧ ∀ l < 2 ^ fs.la, E.x (cur.getD l 0) = VA l) ∧ bads.length = i ∧
        ∀ l < i, (E.w (bads.getD l 0)).getLsbD 0 = false →
          advVal E.heap (E.w base + BitVec.ofNat 64 (3 * (Dsig.Spine.BinPcsVerify.bitRev l fs.la * 2 ^ fs.lb))) =
            E.x (cur.getD l 0))) ?_ _)
    (fun n e ⟨hI, hR, _⟩ => ⟨by simpa using hI, hR, rfl, fun l hl => absurd hl (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun bads => ?_
  · intro i hi bads
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    refine tri_thenX E (tri_addCX E _ _ base _ (List.mem_append_right _ List.mem_cons_self)) fun c => ?_
    refine tri_thenX E (tri_valBadX E _ _ one c (cur.getD i 0) (by simp [Ic, I]) List.mem_cons_self
      (List.mem_append_left _ (mem_aIds cur hi))) fun b => ?_
    refine tri_retX E _ fun n e hI ⟨hb, hc, hR, hlen, hbv⟩ => ⟨_, rfl, idsX_sub (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
          · rw [List.mem_singleton.mp hz]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) (fun _ h => h) hI,
      hR, by simp [hlen], fun l hl hbit => ?_⟩
    by_cases hli : l < i
    · rw [SpTri.getD_append_lt _ _ _ _ (by omega)] at hbit
      exact hbv l hli hbit
    · have : l = i := by omega
      subst this
      rw [SpTri.getD_append_ge _ _ _ _ (by omega), hlen, Nat.sub_self] at hbit
      rw [← hc]
      exact hb (by rw [hR.1.one]; rfl) hbit
  refine tri_thenX E (tri_orAllX E _ _ bads (fun x hx => List.mem_append_left _ hx)) fun bad => ?_
  refine tri_thenX E (tri_trapIfX E _ _ _ (by simp)) fun _ => ?_
  refine tri_thenX E (tri_addKX E _ _ 0 1#64 (by simp [Ic, I])) fun l1 => ?_
  refine tri_thenX E (tri_ltuX E _ _ l1 1 List.mem_cons_self (by simp [Ic, I])) fun more => ?_
  refine tri_thenX E (tri_callNextX E _ _ more selfId l1 1 [2 + 0] List.mem_cons_self (by simp [Ic, I])
    (by simp) (by simp [Ic, I]) (by simp [Ic, I])) fun r => ?_
  refine tri_conseq E (tri_mux E _ more r l1) (fun _ _ h => h) fun _ _ _ ⟨⟨_, hcall, hmore, hl1, htrap, hbad,
    ⟨hP, hFb, hcv⟩, hlen, hbv⟩, _⟩ => ?_
  refine ⟨fun l hl => ?_, fun hlt => ?_⟩
  · have hclr := hbad (by simpa using htrap)
    have h1 := hbv l (by rw [List.length_range]; exact hl) (hclr _ (TransparentOpeningField.getD_mem (by
      rw [hlen, List.length_range]; exact hl)))
    rw [hcv l hl, hFb, BitVec.add_assoc, BitVec.ofNat_add_ofNat, bitRev_eq_rev] at h1
    have hi1 : la.i1 = 3 * la.nfc := rfl
    rw [show 3 * la.nfc + 3 * ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ fs.vars + rev fs.la l * 2 ^ fs.lb +
      (E.w 0).toNat % 2 ^ fs.lb) = la.i1 + 3 * ((E.w 0).toNat / 2 ^ fs.lb * 2 ^ fs.vars +
        (E.w 0).toNat % 2 ^ fs.lb) + 3 * (rev fs.la l * 2 ^ fs.lb) by omega]
    exact h1
  · have hm : (E.w more).getLsbD 0 = true := by
      rw [hmore, PanZk.Zkvm.TransparentReplay.maskOf_bit, hl1]; exact decide_eq_true hlt
    have := hcall hm
    rw [hP.self, hl1] at this
    exact this

#assert_std_axioms tri_fcaProg

end PanZk.Zkvm.TransparentOpeningFcA
