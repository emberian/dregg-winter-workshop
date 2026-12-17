import PanZk.Zkvm.TransparentOpeningFcA

/-! # A lane of the second final-codeword region

`SemVmQueryPhase.fcbProg`, lane `μ = β 2^A + t` (`t < 2^A`, `β < 2^C`): it reads slot `m < 2^B` from
the advice table `i1` at `μ 2^B + rev B m`, which the first region's lane `β 2^B + rev B m`, slot
`rev A t`, checked to hold the model's layer `A` at position `rev A t + 2^A m` of coset `β`
(`i1_pos`); it runs the last `B` layers on them (layer `A + q` pairs slots `m` and `m + 2^q`, the
model's `fcS_step` at that position, its twiddle `μ 2^q + rev q m`, whose linear part `twLin` adds
over `t`'s bits reversed and `β`'s bits, `fcb_twVal`), and traps unless the codeword table at the
codeword cell holds slot `m` at `μ 2^B + rev B m`, which is the model's layer `V` there
(`idx_fcb`). `tri_fcbProg` proves what a lane's run establishes (`FcbLane`). -/

namespace PanZk.Zkvm.TransparentOpeningFcB

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningFc
open PanZk.Zkvm.TransparentOpeningFcLane
open PanZk.Zkvm.TransparentOpeningFcA
open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (Subspaces twiddle mulG esum)

set_option autoImplicit false

/-! ## Positions of the last layers -/

theorem mu_split (μ A B : Nat) : μ * 2 ^ B = μ / 2 ^ A * 2 ^ (A + B) + μ % 2 ^ A * 2 ^ B := by
  conv => lhs; rw [← Nat.div_add_mod μ (2 ^ A)]
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ A), Nat.mul_assoc]

theorem posB_mod (A t m : Nat) : (rev A t + 2 ^ A * m) % 2 ^ A = rev A t := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (rev_lt t A)]

theorem posB_div (A t m : Nat) : (rev A t + 2 ^ A * m) / 2 ^ A = m := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos A), Nat.div_eq_of_lt (rev_lt t A), Nat.zero_add]

/-- Bit `A + q` of position `rev A t + 2^A m` is bit `q` of `m`. -/
theorem posB_bit (A q t m : Nat) : (rev A t + 2 ^ A * m) / 2 ^ (A + q) % 2 = m / 2 ^ q % 2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, posB_div]

/-- The low `A + q` bits of position `rev A t + 2^A m` reversed: `t` above `m`'s low `q` reversed. -/
theorem posB_rev (A q t m : Nat) (ht : t < 2 ^ A) : rev (A + q) (rev A t + 2 ^ A * m) = t * 2 ^ q + rev q m := by
  rw [rev_add, ← rev_mod (rev A t + 2 ^ A * m) A, posB_mod A t m, rev_rev A t ht, posB_div]

/-- **The second region's twiddle part**: `twLin` over `t`'s bits reversed (at positions
`L - 1 - k`) and `β`'s bits (at `L + c`), `L = A + q`, is `twShift` of `μ = β 2^A + t` at `q`. -/
theorem fcb_twVal (x : Nat → BinExt320) (tbits bbits : List Nat) (basis : List GF2_64) (A q cb μ : Nat)
    (htb : ∀ k < A, x (tbits.getD k 0) = if μ.testBit (A - 1 - k) then CommRingOps.one else CommRingOps.zero)
    (hbb : ∀ c < cb, x (bbits.getD c 0) = if (μ / 2 ^ A).testBit c then CommRingOps.one else CommRingOps.zero) :
    linVal x 0 (twTs basis ((List.range A).map (fun k => (tbits.getD k 0, A + q - 1 - k)) ++
      (List.range cb).map fun c => (bbits.getD c 0, A + q + c))) = ofLimb0 (twShift basis q (A + cb) μ) := by
  rw [linVal_twTs]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add, List.map_append, Dsig.Spine.BinPcsVerifyEval.esum_append, List.map_map, List.map_map,
    Dsig.Spine.BinPcsVerifyEval.esum_map_range, Dsig.Spine.BinPcsVerifyEval.esum_map_range, twShift_rsum,
    Dsig.Spine.BinPcsVerifyEval.rsum_append_range, Dsig.Spine.BinPcsVerifyEval.ofLimb0_add,
    ← rsum_rev (fun c => if μ.testBit c then basis.getD (q + c) CommRingOps.zero else CommRingOps.zero) A]
  have hterm : ∀ (pos : Nat) (bit : Bool) (xv : BinExt320), (xv = if bit then CommRingOps.one else CommRingOps.zero) →
      CommRingOps.mul (ofLimb0 (basis.getD pos (GF2_64.ofNat 0))) xv =
        ofLimb0 (if bit then basis.getD pos CommRingOps.zero else CommRingOps.zero) := fun pos bit xv h => by
    rw [h]
    cases bit
    · exact LawfulCommRing.mul_zero _
    · exact LawfulCommRing.mul_one _
  rw [Dsig.Spine.BinPcsVerifyEval.ofLimb0_rsum, Dsig.Spine.BinPcsVerifyEval.ofLimb0_rsum]
  congr 1
  · refine Dsig.Spine.BinPcsVerifyEval.rsum_congr' A fun k hk => ?_
    simp only [Function.comp_apply]
    rw [hterm _ _ _ (htb k hk), show A + q - 1 - k = q + (A - 1 - k) by omega]
  · refine Dsig.Spine.BinPcsVerifyEval.rsum_congr' cb fun c hc => ?_
    simp only [Function.comp_apply]
    rw [hterm _ _ _ (hbb c hc), Nat.testBit_div_two_pow, show A + q + c = q + (A + c) by omega, Nat.add_comm c A]

#assert_std_axioms mu_split posB_mod posB_div posB_bit posB_rev fcb_twVal

/-! ## The lane -/

/-- The advice table `i1` as the first region's lanes leave it (`FcaLane` of every lane, slot
`rev A t`): at `β 2^V + t 2^B + g` the model's layer `A` at position `rev A t + 2^A rev B g` of coset
`β`. -/
def I1Table (heap : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (fs : FcShape) (la : AdvLay)
    (p0 : BitVec 64) : Prop :=
  ∀ β < 2 ^ fs.cb, ∀ t < 2 ^ fs.la, ∀ g < 2 ^ fs.lb,
    advVal heap (p0 + BitVec.ofNat 64 (3 * la.nfc + 3 * (β * 2 ^ fs.vars + t * 2 ^ fs.lb + g))) =
      fcS tws fs.tf fs.vars fs.cb (f0 (heapStream heap 0#64) fs) fs.la
        (fcIdx fs.cb fs.la β (rev fs.la t + 2 ^ fs.la * rev fs.lb g))

/-- **What a lane of the second region establishes**, on its lane `μ = E.w 0`, lane count `E.w 1`
and codeword cell `p0`: the codeword table at `p0` holds, at `μ 2^B + rev B m` for each slot
`m < 2^B`, the model's layer `V` there; and the next lane is called while there is one. -/
def FcbLane (E : Env) (rid : Nat) (tws : Subspaces) (fs : FcShape) (p0 : BitVec 64) : Prop :=
  (∀ m < 2 ^ fs.lb, advVal E.heap (p0 + BitVec.ofNat 64 (3 * ((E.w 0).toNat * 2 ^ fs.lb + rev fs.lb m))) =
    fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) fs.vars ((E.w 0).toNat * 2 ^ fs.lb + rev fs.lb m)) ∧
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 rid) (E.w 0 + 1#64) (E.w 1) [p0])

/-- The facts the lane's loops use, from its first steps. -/
structure FcbPre (E : Env) (rid : Nat) (fs : FcShape) (la : AdvLay) (p0 : BitVec 64)
    (one selfId mb ibase : Nat) (tbits bbits : List Nat) : Prop where
  one : E.w one = 1#64
  self : E.w selfId = BitVec.ofNat 64 rid
  p2 : E.w 2 = p0
  blen : bbits.length = fs.cb
  bits : ∀ c < fs.cb, E.x (bbits.getD c 0) =
    if ((E.w 0).toNat / 2 ^ fs.la).testBit c then CommRingOps.one else CommRingOps.zero
  tlen : tbits.length = fs.la
  tbits : ∀ k < fs.la, E.x (tbits.getD k 0) =
    if (E.w 0).toNat.testBit (fs.la - 1 - k) then CommRingOps.one else CommRingOps.zero
  mb : (E.w mb).toNat = (E.w 0).toNat * 2 ^ fs.lb
  ibase : E.w ibase = p0 + BitVec.ofNat 64 (la.i1 + 3 * ((E.w 0).toNat * 2 ^ fs.lb))
  lane : (E.w 0).toNat < 2 ^ (fs.cb + fs.la)

set_option maxHeartbeats 4000000 in
theorem tri_fcbProg (E : Env) (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (p0 : BitVec 64)
    (hlir : 1 ≤ fs.lir) (hdF : fs.fv + fs.lir < 64) (hI1 : I1Table E.heap tws fs la p0) :
    Tri E (fun n _ => 3 ≤ n ∧ (E.w 0).toNat < 2 ^ (fs.cb + fs.la) ∧ E.w 2 = p0) (fcbProg rid tws fs la {})
      (fun _ _ _ => FcbLane E rid tws fs p0) := by
  have hV : fs.vars = fs.fv + 1 := rfl
  have hC : fs.cb = fs.lir - 1 := rfl
  have hA : fs.la = fs.vars / 2 := rfl
  have hB : fs.lb = fs.vars - fs.la := rfl
  have hAB : fs.vars = fs.la + fs.lb := by omega
  have hdF' : fs.vars + fs.cb < 64 := by omega
  have hmub : ∀ μ, μ < 2 ^ (fs.cb + fs.la) → μ * 2 ^ fs.lb < 2 ^ 64 := fun μ h => by
    have h1 : (μ + 1) * 2 ^ fs.lb ≤ 2 ^ (fs.cb + fs.la) * 2 ^ fs.lb := Nat.mul_le_mul_right _ h
    have h3 : 2 ^ (fs.cb + fs.la) * 2 ^ fs.lb ≤ 2 ^ 64 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := Nat.two_pow_pos fs.lb
    omega
  unfold fcbProg
  refine tri_conseq E (P := fun n e => IdsX [2, 1, 0] [] n e ∧ ((E.w 0).toNat < 2 ^ (fs.cb + fs.la) ∧ E.w 2 = p0))
    ?_ (fun n e ⟨h3, hl, hp⟩ => ⟨⟨fun x hx => by simp at hx; omega, fun _ h => absurd h List.not_mem_nil⟩, hl, hp⟩)
    fun _ _ _ h => h
  refine tri_thenX E (tri_constX E _ _ 1#64) fun one => ?_
  refine tri_thenX E (tri_constX E _ _ 0#64) fun z => ?_
  refine tri_thenX E (tri_constX E _ _ (BitVec.ofNat 64 rid)) fun selfId => ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_thenX E (tri_shiftX E _ _ 0 _ (by simp)) fun beta => ?_
  refine tri_thenX E (tri_bitsX E _ _ beta (by simp) (fun c => c) (List.range fs.cb)
    (fun c hc => by simp at hc; omega)) fun bbits => ?_
  refine tri_thenX E (tri_bitsX E _ _ 0 (by simp) (fun k => fs.la - 1 - k) (List.range fs.la)
    (fun k hk => by omega)) fun tbits => ?_
  refine tri_thenX E (tri_shiftX E _ _ 0 _ (by simp)) fun mb => ?_
  refine tri_thenX E (tri_addCX E _ _ (2 + 0) la.i1 (by simp)) fun ib => ?_
  refine tri_thenX E (tri_idx3X E _ _ ib mb (by simp) (by simp)) fun ibase => ?_
  -- the facts the loops use
  let I : List Nat := [ibase, mb, selfId, one, z, 2, 1, 0]
  let J : List Nat := tbits ++ bbits
  let P : Prop := FcbPre E rid fs la p0 one selfId mb ibase tbits bbits
  refine tri_conseq E (P := fun n e => IdsX I J n e ∧ P) ?_
    (fun n e ⟨hI, hibase, hib, hmb, ⟨htl, htv⟩, ⟨hbl, hbv⟩, hbeta, hself, _, hone, hlane, hp2⟩ => ⟨idsX_sub
      (fun x hx => by simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)
      (fun x hx => by simpa [J] using hx) hI, ?_⟩) fun _ _ _ h => h
  rotate_left
  · have hmbv : (E.w mb).toNat = (E.w 0).toNat * 2 ^ fs.lb := by
      rw [hmb, sll_toNat _ _ (by omega) (hmub _ hlane)]
    refine ⟨hone, hself, hp2, by simpa using hbl, fun c hc => ?_, by simpa using htl, fun k hk => ?_, hmbv, ?_, hlane⟩
    · rw [hbv c (by simpa using hc), List.getElem_range, ← BitVec.testBit_toNat, hbeta, srl_toNat _ _ (by omega)]
    · rw [htv k (by simpa using hk), List.getElem_range, ← BitVec.testBit_toNat]
    · rw [hibase, hib, hmbv, show (2 + 0 : Nat) = 2 from rfl, hp2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hβP : P → (E.w 0).toNat / 2 ^ fs.la < 2 ^ fs.cb := fun hP =>
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← Nat.pow_add]; exact hP.lane)
  have ht : (E.w 0).toNat % 2 ^ fs.la < 2 ^ fs.la := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsplit : (E.w 0).toNat * 2 ^ fs.lb =
      (E.w 0).toNat / 2 ^ fs.la * 2 ^ fs.vars + (E.w 0).toNat % 2 ^ fs.la * 2 ^ fs.lb := by
    rw [hAB]; exact mu_split _ _ _
  let VB : Nat → Nat → BinExt320 := fun L m => fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) L
    (fcIdx fs.cb L ((E.w 0).toNat / 2 ^ fs.la) (rev fs.la ((E.w 0).toNat % 2 ^ fs.la) + 2 ^ fs.la * m))
  -- the first `A` layers' values, from the advice table
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.lb)) _
    (fun i cur n e => IdsX I (aIds cur i ++ J) n e ∧ (P ∧ cur.size = 2 ^ fs.lb ∧ ∀ m < i,
      E.x (cur.getD m 0) = VB fs.la m)) ?_ _)
    (fun n e ⟨hI, hP⟩ => ⟨by simpa [aIds] using hI, hP, by simp, fun m hm => absurd hm (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun cur => ?_
  · intro i hi cur
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    refine tri_thenX E (tri_addCX E _ _ ibase _ (by simp [I])) fun c => ?_
    refine tri_thenXA E (TransparentOpeningField.readVal_grows ..) (fun hR => tri_readValX E _ _ one c
      (by rw [hR.2.1.one]; rfl) (by simp [I]) List.mem_cons_self) fun x => ?_
    refine tri_retX E _ fun n e hI ⟨hx, hc, hP, hsz, hval⟩ => ⟨_, rfl, idsX_sub
      (fun z hz => List.mem_cons_of_mem _ hz) (ids_set cur i x J (by omega)) hI, hP, by rw [size_set, hsz],
      fun m hm => ?_⟩
    rw [getD_set cur i x m (by omega)]
    split
    · rename_i hmi
      subst hmi
      have h1 := hI1 _ (hβP hP) _ ht (rev fs.lb m) (rev_lt m fs.lb)
      rw [rev_rev fs.lb m hi] at h1
      rw [hx, hc, hP.ibase, BitVec.add_assoc, BitVec.ofNat_add_ofNat, bitRev_eq_rev]
      have hi1 : la.i1 = 3 * la.nfc := rfl
      rw [show la.i1 + 3 * ((E.w 0).toNat * 2 ^ fs.lb) + 3 * rev fs.lb m = 3 * la.nfc + 3 *
        ((E.w 0).toNat / 2 ^ fs.la * 2 ^ fs.vars + (E.w 0).toNat % 2 ^ fs.la * 2 ^ fs.lb + rev fs.lb m) by
          rw [hsplit]; omega]
      exact h1
    · exact hval m (by omega)
  -- the last `B` layers
  refine tri_bind E (tri_conseq E (tri_forIn E (List.drop fs.la (List.range fs.vars)) _
    (fun i cur n e => IdsX I (aIds cur (2 ^ fs.lb) ++ J) n e ∧ (P ∧ cur.size = 2 ^ fs.lb ∧ ∀ m < 2 ^ fs.lb,
      E.x (cur.getD m 0) = VB (fs.la + i) m)) ?_ _)
    (fun n e ⟨hI, hP, hsz, hval⟩ => ⟨by simpa using hI, hP, hsz, fun m hm => hval m (by simpa using hm)⟩)
    fun _ _ _ h => h) fun cur => ?_
  · intro i hi cur
    simp only [List.length_drop, List.length_range] at hi
    simp only [List.getElem_drop, List.getElem_range, Nat.add_sub_cancel_left]
    refine tri_thenXA E (twLin_grows ..) (fun hR => tri_twLinX E _ _ _ _ fun p hp => ?_) fun y => ?_
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        exact List.mem_append_right _ (List.mem_append_left _ (TransparentOpeningField.getD_mem (by
          rw [hR.1.tlen]; simpa using hk)))
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact List.mem_append_right _ (List.mem_append_right _ (TransparentOpeningField.getD_mem (by
          rw [hR.1.blen]; simpa using hc)))
    let basis := (tws.getD (fs.tf + (fs.vars - 1 - (fs.la + i))) (GF2_64.ofNat 0, [])).2
    let S := twShift basis i (fs.la + fs.cb) (E.w 0).toNat
    let V0 : Nat → BinExt320 := VB (fs.la + i)
    let V1 : Nat → BinExt320 := VB (fs.la + i + 1)
    let K : List Nat := y.toList ++ (aIds cur (2 ^ fs.lb) ++ J)
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.lb)) _
      (fun u nxt n e => IdsX I (aIds nxt (2 ^ fs.lb) ++ K) n e ∧
        ((oval E.x y = ofLimb0 S ∧ P ∧ cur.size = 2 ^ fs.lb ∧ ∀ l < 2 ^ fs.lb, E.x (cur.getD l 0) = V0 l) ∧
          nxt.size = 2 ^ fs.lb ∧ ∀ j < 2 ^ fs.lb, E.x (nxt.getD j 0) = if pb i j < u then V1 j else V0 j)) ?_ _)
      (fun n e ⟨hI, hy, hP, hsz, hval⟩ => ⟨idsX_sub (fun z hz => hz) (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_right _ (List.mem_append_left _ hz)
          · exact hz) hI,
        ⟨by rw [hy]; exact fcb_twVal E.x tbits bbits basis fs.la i fs.cb _ hP.tbits hP.bits, hP, hsz, hval⟩, hsz,
        fun j hj => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hval j hj⟩) fun _ _ _ h => h) fun nxt => ?_
    · intro u hu nxt
      simp only [List.length_range] at hu
      simp only [List.getElem_range]
      refine tri_ite E _ (fun hb => ?_) fun hb => ?_
      · have hb' : u / 2 ^ i % 2 = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact hb
        have hu2 : u + 2 ^ i < 2 ^ fs.lb := pair_lt fs.lb i u hi hu hb'
        refine tri_thenXA E (bfly_grows ..) (fun hR => tri_bflyX E _ _ (cur.getD u 0) (cur.getD (u + 2 ^ i) 0) _ y S
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_aIds cur hu))))
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_aIds cur hu2))))
          (fun v hv => List.mem_append_right _ (List.mem_append_left _ hv)) hR.1.1) fun lh => ?_
        obtain ⟨lo, hi'⟩ := lh
        refine tri_retX E _ fun n e hI ⟨⟨hlo, hhi⟩, ⟨hy, hP, hcsz, hcv⟩, hsz, hnv⟩ => ⟨_, rfl, ?_, ⟨hy, hP, hcsz, hcv⟩,
          by rw [size_set, size_set, hsz], fun j hj => ?_⟩
        · refine idsX_sub (fun z hz => hz) (fun z hz => ?_) hI
          rcases List.mem_append.mp hz with hz | hz
          · rcases aIds_set _ (u + 2 ^ i) hi' _ (by rw [size_set, hsz]; exact hu2) z hz with rfl | hz
            · exact List.mem_cons_self
            rcases aIds_set _ u lo _ (by rw [hsz]; exact hu) z hz with rfl | hz
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
        · simp only at hlo hhi
          have hβ := hβP hP
          have hc : (rev fs.la ((E.w 0).toNat % 2 ^ fs.la) + 2 ^ fs.la * u) / 2 ^ (fs.la + i) % 2 = 0 := by
            rw [posB_bit]; exact hb'
          obtain ⟨st1, st2⟩ := fcS_step tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) (fs.la + i) _ _ hβ hc
          rw [show rev fs.la ((E.w 0).toNat % 2 ^ fs.la) + 2 ^ fs.la * u + 2 ^ (fs.la + i) =
            rev fs.la ((E.w 0).toNat % 2 ^ fs.la) + 2 ^ fs.la * (u + 2 ^ i) by rw [Nat.mul_add, ← Nat.pow_add]; omega,
            posB_rev _ _ _ _ ht] at st1 st2
          have hidx : (E.w 0).toNat / 2 ^ fs.la * 2 ^ (fs.la + i) + ((E.w 0).toNat % 2 ^ fs.la * 2 ^ i + rev i u) =
              (E.w 0).toNat * 2 ^ i + rev i u := by
            rw [mu_split (E.w 0).toNat fs.la i]; omega
          rw [hidx] at st1 st2
          have hμ : (E.w 0).toNat < 2 ^ (fs.la + fs.cb) := by rw [Nat.add_comm]; exact hP.lane
          have hjc : List.foldl (fun acc k => if u >>> k % 2 = 1 then acc + 2 ^ (fs.la + i - 1 - (fs.la + k)) else acc)
              0 (List.range i) = rev i u := by
            rw [show (fun acc k => if u >>> k % 2 = 1 then acc + 2 ^ (fs.la + i - 1 - (fs.la + k)) else acc) =
              (fun acc k => if u >>> k % 2 = 1 then acc + 2 ^ (i - 1 - k) else acc) by
                funext acc k; rw [show fs.la + i - 1 - (fs.la + k) = i - 1 - k by omega],
              jcFold_eq u i i (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          have htw : CommRingOps.add (twiddle tws (fs.tf + (fs.vars - 1 - (fs.la + i)))
              (List.foldl (fun acc k => if u >>> k % 2 = 1 then acc + 2 ^ (fs.la + i - 1 - (fs.la + k)) else acc) 0
                (List.range i))) S =
              twiddle tws (fs.tf + (fs.vars - 1 - (fs.la + i))) ((E.w 0).toNat * 2 ^ i + rev i u) := by
            rw [hjc, twiddle_split tws _ i (fs.la + fs.cb) _ (rev i u) (rev_lt u i) hμ]
            rfl
          have s1 : V1 u = CommRingOps.add (V0 u) (mulG (V0 (u + 2 ^ i))
              (twiddle tws (fs.tf + (fs.vars - 1 - (fs.la + i))) ((E.w 0).toNat * 2 ^ i + rev i u))) := st1
          have s2 : V1 (u + 2 ^ i) = CommRingOps.add (CommRingOps.add (V0 u) (mulG (V0 (u + 2 ^ i))
              (twiddle tws (fs.tf + (fs.vars - 1 - (fs.la + i))) ((E.w 0).toNat * 2 ^ i + rev i u))))
              (V0 (u + 2 ^ i)) := st2
          have hlo' : E.x lo = V1 u := by rw [hlo, hcv u hu, hcv _ hu2, htw, s1]
          rw [getD_set _ _ _ _ (by rw [size_set, hsz]; exact hu2), getD_set _ _ _ _ (by rw [hsz]; exact hu)]
          by_cases hj2 : j = u + 2 ^ i
          · subst hj2
            simp only [↓reduceIte, pb_pair i u hb', Nat.lt_add_one]
            rw [hhi, hlo', hcv _ hu2, s2, s1]
          · by_cases hj1 : j = u
            · subst hj1
              simp only [hj2, ↓reduceIte, (pb_facts i j).2.2.1 hb', Nat.lt_add_one]
              exact hlo'
            · simp only [hj2, hj1, ↓reduceIte]
              have hne : pb i j ≠ u := fun h => by rcases pb_eq i u j h with h | h <;> contradiction
              rw [hnv j hj]
              by_cases hpj : pb i j < u
              · simp only [hpj, show pb i j < u + 1 by omega, ↓reduceIte]
              · simp only [hpj, show ¬ pb i j < u + 1 by omega, ↓reduceIte]
      · refine tri_retX E _ fun n e hI ⟨hR, hsz, hnv⟩ => ⟨_, rfl, hI, hR, hsz, fun j hj => ?_⟩
        have hb1 : u / 2 ^ i % 2 = 1 := by
          rw [← Nat.shiftRight_eq_div_pow]; rcases Nat.mod_two_eq_zero_or_one (u >>> i) with h | h
          · exact absurd h hb
          · exact h
        have hne : pb i j ≠ u := fun h => by have := (pb_facts i j).2.1; rw [h] at this; omega
        rw [hnv j hj]
        by_cases hpj : pb i j < u
        · simp only [hpj, show pb i j < u + 1 by omega, ↓reduceIte]
        · simp only [hpj, show ¬ pb i j < u + 1 by omega, ↓reduceIte]
    refine tri_retX E _ fun n e hI ⟨⟨hy, hP, hcsz, hcv⟩, hsz, hnv⟩ => ⟨_, rfl, idsX_sub (fun z hz => hz) (fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hz))) hI, hP, hsz,
      fun j hj => ?_⟩
    rw [hnv j hj, List.length_range]
    simp only [show pb i j < 2 ^ fs.lb by have := (pb_facts i j).1; omega, ↓reduceIte]
    rfl
  -- the check against the codeword table
  have hlen : fs.la + (List.drop fs.la (List.range fs.vars)).length = fs.vars := by simp; omega
  refine tri_conseq E (P := fun n e => IdsX I (aIds cur (2 ^ fs.lb) ++ J) n e ∧
    (P ∧ cur.size = 2 ^ fs.lb ∧ ∀ m < 2 ^ fs.lb, E.x (cur.getD m 0) = VB fs.vars m)) ?_
    (fun n e ⟨hI, hP, hsz, hv⟩ => ⟨hI, hP, hsz, fun m hm => by rw [hv m hm, hlen]⟩) fun _ _ _ h => h
  refine tri_thenX E (tri_idx3X E _ _ (2 + 0) mb (by simp [I]) (by simp [I])) fun fbase => ?_
  let Ic : List Nat := fbase :: I
  let Fb : Prop := E.w fbase = p0 + BitVec.ofNat 64 (3 * ((E.w 0).toNat * 2 ^ fs.lb))
  refine tri_conseq E (P := fun n e => IdsX Ic (aIds cur (2 ^ fs.lb) ++ J) n e ∧
    ((P ∧ Fb ∧ ∀ m < 2 ^ fs.lb, E.x (cur.getD m 0) = VB fs.vars m) ∧ True)) ?_
    (fun n e ⟨hI, hfb, hP, _, hv⟩ => ⟨hI, ⟨hP, ?_, hv⟩, trivial⟩) fun _ _ _ h => h
  rotate_left
  · show E.w fbase = _
    rw [hfb, hP.mb, show (2 + 0 : Nat) = 2 from rfl, hP.p2]
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range (2 ^ fs.lb)) _
    (fun i bads n e => IdsX (bads ++ Ic) (aIds cur (2 ^ fs.lb) ++ J) n e ∧
      ((P ∧ Fb ∧ ∀ m < 2 ^ fs.lb, E.x (cur.getD m 0) = VB fs.vars m) ∧ bads.length = i ∧
        ∀ m < i, (E.w (bads.getD m 0)).getLsbD 0 = false →
          advVal E.heap (E.w fbase + BitVec.ofNat 64 (3 * Dsig.Spine.BinPcsVerify.bitRev m fs.lb)) =
            E.x (cur.getD m 0))) ?_ _)
    (fun n e ⟨hI, hR, _⟩ => ⟨by simpa using hI, hR, rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun bads => ?_
  · intro i hi bads
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    refine tri_thenX E (tri_addCX E _ _ fbase _ (List.mem_append_right _ List.mem_cons_self)) fun c => ?_
    refine tri_thenX E (tri_valBadX E _ _ one c (cur.getD i 0) (by simp [Ic, I]) List.mem_cons_self
      (List.mem_append_left _ (mem_aIds cur hi))) fun b => ?_
    refine tri_retX E _ fun n e hI ⟨hb, hc, hR, hlen', hbv⟩ => ⟨_, rfl, idsX_sub (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
          · rw [List.mem_singleton.mp hz]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) (fun _ h => h) hI,
      hR, by simp [hlen'], fun m hm hbit => ?_⟩
    by_cases hmi : m < i
    · rw [SpTri.getD_append_lt _ _ _ _ (by omega)] at hbit
      exact hbv m hmi hbit
    · have : m = i := by omega
      subst this
      rw [SpTri.getD_append_ge _ _ _ _ (by omega), hlen', Nat.sub_self] at hbit
      rw [← hc]
      exact hb (by rw [hR.1.one]; rfl) hbit
  refine tri_thenX E (tri_orAllX E _ _ bads (fun x hx => List.mem_append_left _ hx)) fun bad => ?_
  refine tri_thenX E (tri_trapIfX E _ _ _ (by simp)) fun _ => ?_
  refine tri_thenX E (tri_addKX E _ _ 0 1#64 (by simp [Ic, I])) fun m1 => ?_
  refine tri_thenX E (tri_ltuX E _ _ m1 1 List.mem_cons_self (by simp [Ic, I])) fun more => ?_
  refine tri_thenX E (tri_callNextX E _ _ more selfId m1 1 [2 + 0] List.mem_cons_self (by simp [Ic, I])
    (by simp) (by simp [Ic, I]) (by simp [Ic, I])) fun r => ?_
  refine tri_conseq E (tri_mux E _ more r m1) (fun _ _ h => h) fun _ _ _ ⟨⟨_, hcall, hmore, hm1, htrap, hbad,
    ⟨hP, hFb, hcv⟩, hlen', hbv⟩, _⟩ => ?_
  refine ⟨fun m hm => ?_, fun hlt => ?_⟩
  · have hclr := hbad (by simpa using htrap)
    have h1 := hbv m (by rw [List.length_range]; exact hm) (hclr _ (TransparentOpeningField.getD_mem (by
      rw [hlen', List.length_range]; exact hm)))
    rw [hcv m hm, hFb, BitVec.add_assoc, BitVec.ofNat_add_ofNat, bitRev_eq_rev, ← Nat.mul_add] at h1
    have hidx : fcIdx fs.cb fs.vars ((E.w 0).toNat / 2 ^ fs.la) (rev fs.la ((E.w 0).toNat % 2 ^ fs.la) + 2 ^ fs.la * m) =
        (E.w 0).toNat * 2 ^ fs.lb + rev fs.lb m := by
      rw [hAB, idx_fcb _ _ _ _ _ _ ht hm, mu_split (E.w 0).toNat fs.la fs.lb]
      omega
    exact h1.trans (congrArg (fcS tws fs.tf fs.vars fs.cb (f0 (heapStream E.heap 0#64) fs) fs.vars) hidx)
  · have hm : (E.w more).getLsbD 0 = true := by
      rw [hmore, PanZk.Zkvm.TransparentReplay.maskOf_bit, hm1]; exact decide_eq_true hlt
    have := hcall hm
    rw [hP.self, hm1] at this
    simp only [List.map_cons, List.map_nil, show (2 + 0 : Nat) = 2 from rfl, hP.p2] at this
    exact this

#assert_std_axioms tri_fcbProg

end PanZk.Zkvm.TransparentOpeningFcB
