import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ZkLeanInductiveSound` — `R_17 .. R_23` Regional `SemBookWP` Evaluation Contracts

Direct `evalSrc` / `SemBookWP` soundness theorems and adversarial `#tooth` refuters for all seven
custom-inductive circuit regions of `zkLeanSemBook`:

* `R_17: zlIndSwarLvlSrc` (`zlIndSwarLvlSrc_eval_sound`): 2-word 128-bit `Swar128` universe normal-form
  synthesis (`Zero`, `Succ` with `< 63` overflow guard, `Max`, `Imax`, `Param < 3`), connecting the
  circuit directly to the bit-exact `swar128{Succ,Max,Imax}Bitwise` theorems in `InductiveKernelCheck`;
* `R_18: zlIndExprPosSrc` (`zlIndExprPosSrc_eval_sound`, `tooth_r18_opaque_or_self_const_traps`):
  `IND_FREE` (rejecting `OpaqueSubterm` and any `Const`/`Proj ≥ indId` while permitting prior verified
  custom blocks `< indId`), `VALID_IND_APP`, and `STRICT_POS_FIELD`;
* `R_19: zlIndCheckCtorSrc` (`zlIndCheckCtorSrc_eval_sound`, `tooth_r19_skipped_ctx_step_traps`):
  constructor parameter telescope, strict positivity (`R_18`), field sort typing (`R_13`), 2-word SWAR
  universe bound (`R_17`), and the context step that declares each field before the next is checked;
* `R_20: zlIndCheckMinorRhsSrc` (`zlIndCheckMinorRhsSrc_eval_sound`): minor premise & `RecRuleSchema`
  `ι`-reduction RHS verification (`nYs = 0, ni = 0` + canonical `minor_r` head & `recId` IH calls);
* `R_21: zlIndCheckRecInstSrc` (`zlIndCheckRecInstSrc_eval_sound`, `tooth_r21_smallOnly_nonzero_motive_traps`):
  HARD `Prop` large-elimination guard (`smallOnly ≠ 0 → mot ≡ 0`) and `Rec`/`RecRuleSchema` leaf synthesis;
* `R_22: zlIndMerkleFoldSrc` (`zlIndMerkleFoldSrc_eval_sound`): binary `TurboShake12` delta Merkle fold
  (`mode = 0`) and zero-subtree canonical depth lift (`mode = 1`);
* `R_23: zlCustomIndRootSrc` (`zlCustomIndRootSrc_eval_sound`, `tooth_r23_low_indId_or_bad_recId_traps`):
  48B `baseEnvRoot` authentication, `customIndConstIdBase ≤ indId < recId`, `smallOnly` enforcement,
  `nRecInsts ≤ 4`, `extMerkle` binding, and `R_0: zklean_root` handoff!
-/

namespace PanZk.ZkLean.InductiveKernelCheck

open PanZk.ZkLean
open PanZk.ZkLean.ClosureNbeAndPropErasure
open PanZk.ZkLean.SemVmBookSound
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

/-- Direct 8-word-in / 4-word-out `TurboShake12` sponge hash relation matching `SP.hash64`. -/
def SpongeHash8 (sponge : SpongeRel) (w0 w1 w2 w3 w4 w5 w6 w7 o0 o1 o2 o3 : BitVec 64) : Prop :=
  ∃ rep, sponge (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rep) ∧
    o0 = rep[0]?.getD 0#64 ∧ o1 = rep[1]?.getD 0#64 ∧ o2 = rep[2]?.getD 0#64 ∧ o3 = rep[3]?.getD 0#64

/-- Read a 4-word (`256`-bit) aligned heap block `(mem p, mem (p ^^^ 1))`. -/
def readHash4Ind (mem : Heap) (p : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let (w0, w1) := mem p
  let (w2, w3) := mem (p ^^^ 1#64)
  (w0, w1, w2, w3)

private theorem toNat_le_of_eq_bv_ind2 {x c : BitVec 64} {bound : Nat}
    (hx : x = c) (hc : c.toNat ≤ bound) : x.toNat ≤ bound := by
  rw [hx]; exact hc

private theorem muxVal64_neZero_mask (v m : BitVec 64) :
    muxVal64 (neZeroMask64 v) m 0#64 = if (v != 0#64) then m else 0#64 := by
  by_cases h : v = 0#64 <;> simp [h, neZeroMask64, muxVal64, maskOf]

private theorem srl_eval_0 (x : BitVec 64) : (ShiftOp.srl 0).eval x = x := by
  simp [ShiftOp.eval]

private theorem srl_eval_6 (x : BitVec 64) : (ShiftOp.srl 6).eval x = x >>> 6 := rfl
private theorem srl_eval_18 (x : BitVec 64) : (ShiftOp.srl 18).eval x = x >>> 18 := rfl
private theorem srl_eval_30 (x : BitVec 64) : (ShiftOp.srl 30).eval x = x >>> 30 := rfl
private theorem srl_eval_36 (x : BitVec 64) : (ShiftOp.srl 36).eval x = x >>> 36 := rfl
private theorem srl_eval_42 (x : BitVec 64) : (ShiftOp.srl 42).eval x = x >>> 42 := rfl

private theorem allOnes_bit0 : (18446744073709551615#64)[0] = true := by decide

private theorem decide_0_lt_64 : decide (0 < 64) = true := rfl

private theorem bv64_add_shl (x y : BitVec 64) (k : Nat) : (x + y) <<< k = (x <<< k) + (y <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

private theorem r18_pi_arg_eq (w a0 : BitVec 64) :
    (((w >>> 32 ||| 2#64 <<< 32) ||| 1#64 <<< 36) ||| (((a0 >>> 40) &&& 0xFFF#64) + 1#64) <<< 40) =
    (w >>> 32 &&& 4294967295#64 ||| 8589934592#64 ||| 68719476736#64 |||
      (a0 >>> 40 &&& 4095#64) <<< 40 + 1099511627776#64) := by
  have hw : w >>> 32 = w >>> 32 &&& 4294967295#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have hlt : w.toNat >>> 32 < 2 ^ 32 := by
      have := w.isLt; rw [Nat.shiftRight_eq_div_pow]; omega
    have hmod := Nat.and_two_pow_sub_one_eq_mod (w.toNat >>> 32) 32
    have hmask : (4294967295 : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [hmask, hmod, Nat.mod_eq_of_lt hlt]
  have hc1 : (2#64 <<< 32 : BitVec 64) = 8589934592#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hc2 : (1#64 <<< 36 : BitVec 64) = 68719476736#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hc3 : (1#64 <<< 40 : BitVec 64) = 1099511627776#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [← hw, bv64_add_shl, hc1, hc2, hc3]

private theorem r18_app_arg_eq (a0 mword : BitVec 64) :
    (a0 &&& 4294967295#64 ||| 1#64 <<< 32 ||| (a0 >>> 40 &&& 4095#64) <<< 40 |||
      (((mword >>> 40 &&& 255#64) + (mword >>> 48 &&& 255#64)) <<< 52)) =
    (a0 &&& 4294967295#64 ||| 4294967296#64 ||| (a0 >>> 40 &&& 4095#64) <<< 40 |||
      ((mword >>> 40 &&& 255#64) <<< 52 + (mword >>> 48 &&& 255#64) <<< 52)) := by
  have hc : (1#64 <<< 32 : BitVec 64) = 4294967296#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [bv64_add_shl, hc]

private theorem swar128Leq_of_decides {aLo aHi v71 v80 v90 v99 : BitVec 64}
    (h71 : v71 = ((all62Mask60 &&& evenMask60 ||| borrowGuard60) - (aLo &&& evenMask60)) &&& borrowGuard60)
    (h80 : v80 = (((all62Mask60 >>> 6) &&& evenMask60 ||| borrowGuard60) - ((aLo >>> 6) &&& evenMask60)) &&& borrowGuard60)
    (h90 : v90 = ((all62Mask60 &&& evenMask60 ||| borrowGuard60) - (aHi &&& evenMask60)) &&& borrowGuard60)
    (h99 : v99 = (((all62Mask60 >>> 6) &&& evenMask60 ||| borrowGuard60) - ((aHi >>> 6) &&& evenMask60)) &&& borrowGuard60)
    (hf : (decide (v71 = borrowGuard60) && decide (v80 = borrowGuard60) &&
      (decide (v90 = borrowGuard60) && decide (v99 = borrowGuard60))) = true) :
    swar128Leq (aLo, aHi) (all62Mask60, all62Mask60) = true := by
  subst h71; subst h80; subst h90; subst h99
  simpa only [swar128Leq, swar60Leq, swarEvenLeq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hf

open Lean Meta Elab Tactic in
private partial def collectStxIdents (stx : Syntax) (acc : Array Name) : Array Name :=
  match stx with
  | .ident _ _ val _ => acc.push val
  | .node _ _ args => args.foldl (fun a s => collectStxIdents s a) acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- Like `sop_simp_hyps`, but skips rewriting any hypothesis whose name appears in `hs`, iterates
in reverse order (so newly fired `hf*` hypotheses are simplified first), AND also simplifies the
goal (so `muxVal64` return expressions collapse cleanly). -/
local elab "sop_simp_all" "[" hs:Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let mut skip : Array Name := #[]
  for stx in hs.getElems do
    skip := collectStxIdents stx.raw skip
  let lctx ← getLCtx
  let mut hyps : Array Ident := #[]
  for decl in lctx do
    if !decl.isImplementationDetail && !decl.isLet && !decl.userName.hasMacroScopes then
      let nm := decl.userName
      if nm != `mem && nm != `sponge && nm != `CallOk && nm != `hok && nm != `hlog && !skip.contains nm then
        hyps := hyps.push (mkIdent nm)
  for h in hyps.reverse do
    evalTactic (← `(tactic| try simp [$hs,*, maskOf, muxVal64, isZeroMask64, neZeroMask64, ltuMask64, maskOf_getLsbD_zero] at $h:ident))

/-- Semantic evaluation contract of `R_17: zlIndSwarLvlSrc` (2-word 128-bit `Swar128` level
normal-form evaluator with `< 63` `Succ` overflow guard and `< 3` `Param` guard). -/
def ValidIndSwarLvlStep (mem : Heap) (lvlIdx bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  ∃ f0 dPtr f1,
    CallOk ⟨12#64, lvlIdx ||| 0x100000000#64, bundlePtr, f0, dPtr, f1, 0#64, []⟩ ∧
    let (mword, _, kids, _) := readHash4Ind mem dPtr
    let ltag := (mword &&& 0xFF#64).toNat
    let ch1 := kids &&& 0xFFFFFFFF#64
    let ch2 := kids >>> 32
    let out : Swar128 := mem ret
    ltag < 5 ∧
    (ltag = 0 → out = (0#64, 0#64)) ∧
    (ltag = 1 →
      ∃ fa p1 fb, CallOk ⟨17#64, ch1, bundlePtr, fa, p1, fb, 0#64, []⟩ ∧
        swar128Leq (mem p1) (all62Mask60, all62Mask60) = true ∧
        out = swar128SuccBitwise (mem p1)) ∧
    (ltag = 2 →
      ∃ fa p1 fb fc p2 fd,
        CallOk ⟨17#64, ch1, bundlePtr, fa, p1, fb, 0#64, []⟩ ∧
        CallOk ⟨17#64, ch2, bundlePtr, fc, p2, fd, 0#64, []⟩ ∧
        out = swar128MaxBitwise (mem p1) (mem p2)) ∧
    (ltag = 3 →
      ∃ fa p1 fb fc p2 fd,
        CallOk ⟨17#64, ch1, bundlePtr, fa, p1, fb, 0#64, []⟩ ∧
        CallOk ⟨17#64, ch2, bundlePtr, fc, p2, fd, 0#64, []⟩ ∧
        out = swar128ImaxBitwise (mem p1) (mem p2)) ∧
    (ltag = 4 →
      ch1.toNat < 3 ∧
      out = (if ch1 = 0#64 then swarParam0 else if ch1 = 1#64 then swarParam1 else swarParam2))

/-- **Regional `SemWP` Soundness Theorem for `R_17: zlIndSwarLvlSrc`:** -/
theorem zlIndSwarLvlSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (lvlIdx bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndSwarLvlSrc lvlIdx bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndSwarLvlSrc lvlIdx bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndSwarLvlStep mem lvlIdx bundlePtr
      (evalSrc zlIndSwarLvlSrc lvlIdx bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndSwarLvlSrc (by decide +kernel) mem sponge CallOk
    lvlIdx bundlePtr fuelIn rs
    (fun ret => ValidIndSwarLvlStep mem lvlIdx bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  have hRet := halloc246.1
  clear halloc246
  dsimp only [ValidIndSwarLvlStep, readHash4Ind]
  refine ⟨_, _, _, ‹CallOk ⟨12#64, lvlIdx ||| 0x100000000#64, bundlePtr, _, _, _, 0#64, []⟩›,
    by simpa +zetaDelta using hn1, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht0
    have htb : v15 = 0#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using ht0)
    have hv22 : v22 = BitVec.allOnes 64 := by
      dsimp only [v22]; rw [htb]; decide
    dsimp only [v249, v253, v3] at hRet
    rw [hv22] at hRet
    simpa [muxVal64] using hRet
  · intro ht1
    have htb : v15 = 1#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using ht1)
    sop_fire
    have hv22 : v22 = 0#64 := by dsimp only [v22]; rw [htb]; decide
    have hv24 : v24 = BitVec.allOnes 64 := by dsimp only [v24, v23, v2]; rw [htb]; decide
    have hv35 : v35 = BitVec.allOnes 64 := by
      dsimp only [v35, v34]; rw [hv24]; simp only [BitVec.allOnes_or]
    have hV39 : v39 = (mem v37).1 := by dsimp only [v39]; rw [hv35]; rfl
    have hV40 : v40 = (mem v37).2 := by dsimp only [v40]; rw [hv35]; rfl
    dsimp only [v249, v253, v248, v252] at hRet
    rw [hv22, hv24] at hRet
    simp only [muxVal64, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, decide_0_lt_64, ↓reduceIte, Bool.false_eq_true] at hRet
    refine ⟨_, v37, _, by simpa +zetaDelta [shiftOp_srl] using hf1, ?_, ?_⟩
    · have hV67 : v67 = (mem v37).1 &&& evenMask60 := by dsimp only [v67, v65]; rw [hV39]
      have hV75 : v75 = ((mem v37).1 >>> 6) &&& evenMask60 := by
        dsimp only [v75, v74, v65]; rw [srl_eval_6, hV39]
      have hV86 : v86 = (mem v37).2 &&& evenMask60 := by dsimp only [v86, v84]; rw [hV40]
      have hV94 : v94 = ((mem v37).2 >>> 6) &&& evenMask60 := by
        dsimp only [v94, v93, v84]; rw [srl_eval_6, hV40]
      refine swar128Leq_of_decides
        (by dsimp only [v71, v70, v69, v68, v66, v65, v64]; exact congrArg (fun x => ((all62Mask60 &&& evenMask60 ||| borrowGuard60) - x) &&& borrowGuard60) hV67)
        (by dsimp only [v80, v79, v78, v77, v76, v66, v65, v64]; rw [srl_eval_6]; exact congrArg (fun x => (((all62Mask60 >>> 6) &&& evenMask60 ||| borrowGuard60) - x) &&& borrowGuard60) hV75)
        (by dsimp only [v90, v89, v88, v87, v85, v84, v64]; exact congrArg (fun x => ((all62Mask60 &&& evenMask60 ||| borrowGuard60) - x) &&& borrowGuard60) hV86)
        (by dsimp only [v99, v98, v97, v96, v95, v85, v84, v64]; rw [srl_eval_6]; exact congrArg (fun x => (((all62Mask60 >>> 6) &&& evenMask60 ||| borrowGuard60) - x) &&& borrowGuard60) hV94)
        hf3
    · rw [hRet]
      have hSLo : v123 = swar60Succ cHatOneLo kMaskLo (mem v37).1 := by
        dsimp only [v123, v122, v121, v120, v119, v118, v117, v116, v115, v114, v113, v112,
          v111, v110, v109, v108, v107, v106, shiftOp_srl, shiftOp_sll]
        rw [hV39]; rfl
      have hSHi : v141 = swar60Succ cHatOneHi kMaskHi (mem v37).2 := by
        dsimp only [v141, v140, v139, v138, v137, v136, v135, v134, v133, v132, v131, v130,
          v129, v128, v127, v126, v125, v124, shiftOp_srl, shiftOp_sll]
        rw [hV40]; rfl
      rw [hSLo, hSHi]; rfl
  · intro ht2
    have htb : v15 = 2#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using ht2)
    sop_fire
    have hv22 : v22 = 0#64 := by dsimp only [v22]; rw [htb]; decide
    have hv24 : v24 = 0#64 := by dsimp only [v24, v23, v2]; rw [htb]; decide
    have hv27 : v27 = BitVec.allOnes 64 := by dsimp only [v27, v26, v25]; rw [htb]; decide
    have hv35 : v35 = BitVec.allOnes 64 := by
      dsimp only [v35, v34]; rw [hv27]; simp only [BitVec.allOnes_or, BitVec.or_allOnes]
    have hv36 : v36 = BitVec.allOnes 64 := by
      dsimp only [v36]; rw [hv27]; simp only [BitVec.allOnes_or, BitVec.or_allOnes]
    dsimp only [v249, v253, v248, v252, v247, v251] at hRet
    rw [hv22, hv24, hv27] at hRet
    simp only [muxVal64, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, decide_0_lt_64, ↓reduceIte, Bool.false_eq_true] at hRet
    refine ⟨_, v37, _, _, v38, _,
      by simpa +zetaDelta [shiftOp_srl] using hf1,
      by simpa +zetaDelta [shiftOp_srl] using hf2, ?_⟩
    rw [hRet]
    have hV39 : v39 = (mem v37).1 := by dsimp only [v39]; rw [hv35]; rfl
    have hV40 : v40 = (mem v37).2 := by dsimp only [v40]; rw [hv35]; rfl
    have hV43 : v43 = (mem v38).1 := by dsimp only [v43]; rw [hv36]; rfl
    have hV44 : v44 = (mem v38).2 := by dsimp only [v44]; rw [hv36]; rfl
    have hMLo : v169 = swar60Max (mem v37).1 (mem v38).1 := by
      change ((v169 : BitVec 64) = _)
      dsimp only [v169, v168, v167, v166, v165, v164, v163, v162, v161, v160, v159, v158, v157,
        v156, v155, v154, v153, v152, v151, v150, v149, v148, v147, v146, v145, v144, v143, v142,
        shiftOp_srl, shiftOp_sll]
      rw [hV39, hV43]; rfl
    have hMHi : v197 = swar60Max (mem v37).2 (mem v38).2 := by
      change ((v197 : BitVec 64) = _)
      dsimp only [v197, v196, v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185,
        v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170,
        shiftOp_srl, shiftOp_sll]
      rw [hV40, hV44]; rfl
    rw [hMLo, hMHi]; rfl
  · intro ht3
    have htb : v15 = 3#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using ht3)
    sop_fire
    have hv22 : v22 = 0#64 := by dsimp only [v22]; rw [htb]; decide
    have hv24 : v24 = 0#64 := by dsimp only [v24, v23, v2]; rw [htb]; decide
    have hv27 : v27 = 0#64 := by dsimp only [v27, v26, v25]; rw [htb]; decide
    have hv30 : v30 = BitVec.allOnes 64 := by dsimp only [v30, v29, v28]; rw [htb]; decide
    have hv35 : v35 = BitVec.allOnes 64 := by
      dsimp only [v35]; rw [hv30]; simp only [BitVec.allOnes_or, BitVec.or_allOnes]
    have hv36 : v36 = BitVec.allOnes 64 := by
      dsimp only [v36]; rw [hv30]; simp only [BitVec.allOnes_or, BitVec.or_allOnes]
    dsimp only [v249, v253, v248, v252, v247, v251, v246, v250, v244, v245] at hRet
    rw [hv22, hv24, hv27, hv30] at hRet
    simp only [muxVal64, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, decide_0_lt_64, ↓reduceIte, Bool.false_eq_true] at hRet
    refine ⟨_, v37, _, _, v38, _,
      by simpa +zetaDelta [shiftOp_srl] using hf1,
      by simpa +zetaDelta [shiftOp_srl] using hf2, ?_⟩
    rw [hRet]
    have hV39 : v39 = (mem v37).1 := by dsimp only [v39]; rw [hv35]; rfl
    have hV40 : v40 = (mem v37).2 := by dsimp only [v40]; rw [hv35]; rfl
    have hV43 : v43 = (mem v38).1 := by dsimp only [v43]; rw [hv36]; rfl
    have hV44 : v44 = (mem v38).2 := by dsimp only [v44]; rw [hv36]; rfl
    have hMLo : v169 = swar60Max (mem v37).1 (mem v38).1 := by
      dsimp only [v169, v168, v167, v166, v165, v164, v163, v162, v161, v160, v159, v158, v157,
        v156, v155, v154, v153, v152, v151, v150, v149, v148, v147, v146, v145, v144, v143, v142,
        shiftOp_srl, shiftOp_sll]
      rw [hV39, hV43]; rfl
    have hMHi : v197 = swar60Max (mem v37).2 (mem v38).2 := by
      dsimp only [v197, v196, v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185,
        v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170,
        shiftOp_srl, shiftOp_sll]
      rw [hV40, hV44]; rfl
    rw [hMLo, hMHi]
    dsimp only [swar128ImaxBitwise, swar128MaxBitwise]
    refine Prod.ext ?_ ?_
    · generalize swar60Max (mem v37).1 (mem v38).1 = mLo
      dsimp only [v226, v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v215, v214,
        v213, v212, v211, v210, v209, v208, v207, v206, v205, v204, v203, v202, v201, v200, v199, v198,
        v8, v3]
      simp only [srl_eval_0, srl_eval_6, srl_eval_18, srl_eval_30, srl_eval_42, hV43,
        muxVal64_neZero_mask, BitVec.or_assoc]
    · generalize swar60Max (mem v37).2 (mem v38).2 = mHi
      dsimp only [v243, v242, v241, v240, v239, v238, v237, v236, v235, v234, v233, v232, v231,
        v230, v229, v228, v227, v8, v3]
      simp only [srl_eval_0, srl_eval_18, srl_eval_36, hV44,
        muxVal64_neZero_mask, BitVec.or_assoc]
  · intro ht4
    have htb : v15 = 4#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using ht4)
    sop_fire
    have hv22 : v22 = 0#64 := by dsimp only [v22]; rw [htb]; decide
    have hv24 : v24 = 0#64 := by dsimp only [v24, v23, v2]; rw [htb]; decide
    have hv27 : v27 = 0#64 := by dsimp only [v27, v26, v25]; rw [htb]; decide
    have hv30 : v30 = 0#64 := by dsimp only [v30, v29, v28]; rw [htb]; decide
    dsimp only [v249, v253, v248, v252, v247, v251, v246, v250] at hRet
    rw [hv22, hv24, hv27, hv30] at hRet
    simp only [muxVal64, BitVec.getLsbD_zero, ↓reduceIte, Bool.false_eq_true] at hRet
    refine ⟨by simpa +zetaDelta [BitVec.toNat_and, BitVec.toNat_ofNat] using hf3, ?_⟩
    rw [hRet]
    have hV17 : v17 = (mem (v10 ^^^ 1#64)).1 &&& 0xFFFFFFFF#64 := by dsimp only [v17, v16, v13]
    dsimp only [v58, v63, v57, v62, v56, v61, v55, v60, v54, v59, v53, v52, v51, v50, v2]
    rw [hV17]
    by_cases h0 : ((mem (v10 ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = 0#64
    · simp [h0, muxVal64, isZeroMask64, maskOf]
    · by_cases h1 : ((mem (v10 ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = 1#64
      · simp [h1, muxVal64, isZeroMask64, maskOf]
      · simp [h0, h1, muxVal64, isZeroMask64, maskOf]

/-- Semantic evaluation contract of `R_18: zlIndExprPosSrc` (`IND_FREE`, `VALID_IND_APP`,
and `STRICT_POS_FIELD`, enforcing `d1 < indId` so prior verified custom blocks compose while
forbidding the current block's own IDs and `OpaqueSubterm`). -/
def ValidIndExprPosStep (mem : Heap) (a0 ctxPtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let exprIdx := a0 &&& 0xFFFFFFFF#64
  let mode := ((a0 >>> 32) &&& 0xF#64).toNat
  let hint := ((a0 >>> 36) &&& 0xF#64).toNat
  let depth := (a0 >>> 40) &&& 0xFFF#64
  let remArgs := (a0 >>> 52) &&& 0xFFF#64
  let (bundlePtr, indMetaPtr) := mem ctxPtr
  let (indId, _, metaWord, _) := readHash4Ind mem indMetaPtr
  let np := (metaWord >>> 40) &&& 0xFF#64
  let ni := (metaWord >>> 48) &&& 0xFF#64
  mode ≤ 2 ∧
  ∃ f0 ePtr f1,
    CallOk ⟨12#64, exprIdx, bundlePtr, f0, ePtr, f1, 0#64, []⟩ ∧
    let (ew, d1, kids, _) := readHash4Ind mem ePtr
    let tag := (ew &&& 0xFF#64).toNat
    let ch1 := kids &&& 0xFFFFFFFF#64
    let ch2 := kids >>> 32
    (mode = 0 →
      ret = 0#64 ∧
      tag < 10 ∧
      ((tag = 3 ∨ tag = 9) → d1.toNat < indId.toNat)) ∧
    (mode = 1 ∧ remArgs = 0#64 → ret = 1#64 ∧ tag = 3 ∧ d1 = indId) ∧
    (mode = 1 ∧ remArgs ≠ 0#64 → ret = 1#64 ∧ tag = 4) ∧
    (mode = 2 →
      hint < 2 ∧
      (hint = 0 → ret = 0#64 ∧ ∃ fa ra fb, CallOk ⟨18#64, exprIdx, ctxPtr, fa, ra, fb, 0#64, []⟩) ∧
      (hint = 1 ∧ tag = 6 →
        depth.toNat < 4095 ∧
        (∃ fa ra fb, CallOk ⟨18#64, ch1, ctxPtr, fa, ra, fb, 0#64, []⟩) ∧
        (∃ fc subRet fd,
          CallOk ⟨18#64,
            (((ch2 ||| (2#64 <<< 32)) ||| (1#64 <<< 36)) ||| ((depth + 1#64) <<< 40)),
            ctxPtr, fc, subRet, fd, 0#64, []⟩ ∧
          ret = subRet + 0x10000#64)) ∧
      (hint = 1 ∧ tag ≠ 6 →
        ret = 1#64 ∧
        ∃ fa ra fb, CallOk ⟨18#64,
          (((exprIdx ||| (1#64 <<< 32)) ||| (depth <<< 40)) ||| ((np + ni) <<< 52)),
          ctxPtr, fa, ra, fb, 0#64, []⟩))

/-- **Regional `SemWP` Soundness Theorem for `R_18: zlIndExprPosSrc`:** -/
theorem zlIndExprPosSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 ctxPtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndExprPosSrc a0 ctxPtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndExprPosSrc a0 ctxPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndExprPosStep mem a0 ctxPtr
      (evalSrc zlIndExprPosSrc a0 ctxPtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndExprPosSrc (by decide +kernel) mem sponge CallOk
    a0 ctxPtr fuelIn rs
    (fun ret => ValidIndExprPosStep mem a0 ctxPtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidIndExprPosStep, readHash4Ind]
  refine ⟨?_, _, _, _, ‹CallOk ⟨12#64, a0 &&& 0xFFFFFFFF#64, (mem ctxPtr).1, _, _, _, 0#64, []⟩›,
    ?_, ?_, ?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · intro hm0
    have hmb : ((a0 >>> 32) &&& 0xF#64) = 0#64 := BitVec.eq_of_toNat_eq hm0
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb]
    refine ⟨by simp [hmb, maskOf, muxVal64, isZeroMask64, neZeroMask64],
      by simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; omega, ?_⟩
    rintro (ht3 | ht9)
    · have htb : ((mem _).1 &&& 0xFF#64) = 3#64 := BitVec.eq_of_toNat_eq ht3
      sop_simp_all [htb]; omega
    · have htb : ((mem _).1 &&& 0xFF#64) = 9#64 := BitVec.eq_of_toNat_eq ht9
      sop_simp_all [htb]; omega
  · rintro ⟨hm1, hrz⟩
    have hmb : ((a0 >>> 32) &&& 0xF#64) = 1#64 := BitVec.eq_of_toNat_eq hm1
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb, hrz]
    exact ⟨by simp [hmb, maskOf, muxVal64, isZeroMask64, neZeroMask64, BitVec.xor_eq_zero_iff],
      by have ht := ‹(mem _).1 &&& 255#64 = 3#64›; rw [ht]; rfl, by sop_close⟩
  · rintro ⟨hm1, hrnz⟩
    have hmb : ((a0 >>> 32) &&& 0xF#64) = 1#64 := BitVec.eq_of_toNat_eq hm1
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb, hrnz]
    exact ⟨by simp [hmb, maskOf, muxVal64, isZeroMask64, neZeroMask64, BitVec.xor_eq_zero_iff],
      by have ht := ‹(mem _).1 &&& 255#64 = 4#64›; rw [ht]; rfl⟩
  · intro hm2
    have hmb : ((a0 >>> 32) &&& 0xF#64) = 2#64 := BitVec.eq_of_toNat_eq hm2
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb]
    refine ⟨by simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega, ?_, ?_, ?_⟩
    · intro hh0
      have hhb : ((a0 >>> 36) &&& 0xF#64) = 0#64 := BitVec.eq_of_toNat_eq hh0
      sop_fire; sop_simp_all [hhb, BitVec.and_assoc, BitVec.and_self]
      exact ⟨by simp [hmb, hhb, maskOf, muxVal64, isZeroMask64, neZeroMask64, BitVec.xor_eq_zero_iff],
        _, _, _, ‹CallOk ⟨18#64, a0 &&& 4294967295#64, ctxPtr, _, _, _, 0#64, []⟩›⟩
    · rintro ⟨hh1, ht6⟩
      have hhb : ((a0 >>> 36) &&& 0xF#64) = 1#64 := BitVec.eq_of_toNat_eq hh1
      have htb : ((mem _).1 &&& 0xFF#64) = 6#64 := BitVec.eq_of_toNat_eq ht6
      sop_fire; sop_simp_all [hhb, htb, BitVec.and_assoc, BitVec.and_self]
      refine ⟨by simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega,
        ⟨_, _, _, ‹CallOk ⟨18#64, (mem (_ ^^^ 1#64)).1 &&& 4294967295#64, ctxPtr, _, _, _, 0#64, []⟩›⟩,
        ⟨fuel212, v232, fuel230, ?_, by
          simp [hmb, hhb, htb, maskOf, muxVal64, isZeroMask64, BitVec.getLsbD_and,
            BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]⟩⟩
      rw [r18_pi_arg_eq (mem (v40 ^^^ 1#64)).1 a0]
      exact he29
    · rintro ⟨hh1, hnt6⟩
      have hhb : ((a0 >>> 36) &&& 0xF#64) = 1#64 := BitVec.eq_of_toNat_eq hh1
      have htnb : ((mem _).1 &&& 0xFF#64) ≠ 6#64 := fun heq => hnt6 (by rw [heq]; rfl)
      sop_fire; sop_simp_all [hhb, htnb, BitVec.and_assoc, BitVec.and_self]
      refine ⟨by simp [hmb, hhb, htnb, maskOf, muxVal64, isZeroMask64, neZeroMask64, BitVec.xor_eq_zero_iff],
        fuel230, v245, fuel243, ?_⟩
      rw [r18_app_arg_eq a0 (mem ((mem ctxPtr).2 ^^^ 1#64)).1]
      exact he31

/-- **In-Circuit Negative Tooth (`tooth_r18_opaque_or_self_const_traps`):**
In `mode = 0` (`IND_FREE`), `R_18: zlIndExprPosSrc` provably traps on any `OpaqueSubterm` (`tag ≥ 10`)
or any `Const`/`Proj` with `d1 ≥ indId` (blocking negative self-references like `Bad → False`)! -/
theorem tooth_r18_opaque_or_self_const_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (exprIdx ctxPtr fuelIn : BitVec 64) (rs : List Reply)
    (hSmallIdx : (exprIdx &&& 0xFFFFFFFF#64) = exprIdx)
    (hBad : ∀ ePtr : BitVec 64,
      (∃ f0 f1, CallOk ⟨12#64, exprIdx, (mem ctxPtr).1, f0, ePtr, f1, 0#64, []⟩) →
      let tag := ((mem ePtr).1 &&& 0xFF#64).toNat
      10 ≤ tag ∨ ((tag = 3 ∨ tag = 9) ∧ (mem (mem ctxPtr).2).1.toNat ≤ (mem ePtr).2.toNat))
    (hlog : ∀ qr ∈ (evalSrc zlIndExprPosSrc exprIdx ctxPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlIndExprPosSrc exprIdx ctxPtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlIndExprPosSrc_eval_sound mem sponge CallOk exprIdx ctxPtr fuelIn rs hok hlog
  dsimp only [ValidIndExprPosStep, readHash4Ind] at hv
  have hmode0 : ((exprIdx >>> 32) &&& 0xF#64).toNat = 0 := by
    have hhi : exprIdx >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : exprIdx.toNat < 2 ^ 32 := by
        have h1 := congrArg BitVec.toNat hSmallIdx
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
        rw [← h1]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hlt
    rw [hhi]; rfl
  obtain ⟨_, f0, ePtr, f1, hcall, hm0, _⟩ := hv
  rw [hSmallIdx] at hcall
  obtain ⟨_, hlt10, hltInd⟩ := hm0 hmode0
  rcases hBad ePtr ⟨f0, f1, hcall⟩ with hge10 | ⟨ht, hgeInd⟩
  · omega
  · have := hltInd ht; omega

/-- Semantic evaluation contract of `R_22: zlIndMerkleFoldSrc` (`mode = 0`: binary `TurboShake12`
delta tree with zero-hash padding; `mode = 1`: canonical zero-subtree depth lifting). -/
def ValidIndMerkleFoldStep (mem : Heap) (sponge : SpongeRel) (a0 stPtr ret : BitVec 64)
    (CallOk : SRec → Prop) : Prop :=
  let mode := (a0 &&& 0xFF#64).toNat
  let d0 := (a0 >>> 8) &&& 0xFF#64
  let base0 := a0 >>> 16
  let curI := (a0 >>> 8) &&& 0xFF#64
  let srcD := (a0 >>> 16) &&& 0xFF#64
  let tgtD := (a0 >>> 24) &&& 0xFF#64
  mode ≤ 1 ∧
  (mode = 0 →
    d0.toNat < 16 ∧
    (d0 ≠ 0#64 →
      ∃ f1 lPtr f2 rArg f3 rPtr f4,
        CallOk ⟨22#64, (((d0 - 1#64) <<< 8) ||| (base0 <<< 16)), stPtr, f1, lPtr, f2, 0#64, []⟩ ∧
        CallOk ⟨22#64, rArg, stPtr, f3, rPtr, f4, 0#64, []⟩ ∧
        let (l0, l1, l2, l3) := readHash4Ind mem lPtr
        let (r0, r1, r2, r3) := readHash4Ind mem rPtr
        let (p0, p1, p2, p3) := readHash4Ind mem ret
        SpongeHash8 sponge l0 l1 l2 l3 r0 r1 r2 r3 p0 p1 p2 p3) ∧
    (d0 = 0#64 →
      let (leavesArr, cnt0) := mem stPtr
      (base0.toNat < cnt0.toNat → ret = (mem (leavesArr + base0)).2) ∧
      (¬ (base0.toNat < cnt0.toNat) → readHash4Ind mem ret = (0#64, 0#64, 0#64, 0#64)))) ∧
  (mode = 1 →
    let (curRootPtr, zSubPtr) := mem stPtr
    (curI.toNat < tgtD.toNat →
      let (zs0, zs1, zs2, zs3) := readHash4Ind mem zSubPtr
      ∃ nextZPtr,
        let (nz0, nz1, nz2, nz3) := readHash4Ind mem nextZPtr
        SpongeHash8 sponge zs0 zs1 zs2 zs3 zs0 zs1 zs2 zs3 nz0 nz1 nz2 nz3 ∧
        (¬ (curI.toNat < srcD.toNat) →
          let (cr0, cr1, cr2, cr3) := readHash4Ind mem curRootPtr
          ∃ liftedPtr,
            let (nr0, nr1, nr2, nr3) := readHash4Ind mem liftedPtr
            SpongeHash8 sponge cr0 cr1 cr2 cr3 zs0 zs1 zs2 zs3 nr0 nr1 nr2 nr3)) ∧
    (¬ (curI.toNat < tgtD.toNat) → ret = curRootPtr))

/-- **Regional `SemWP` Soundness Theorem for `R_22: zlIndMerkleFoldSrc`:** -/
theorem zlIndMerkleFoldSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndMerkleFoldSrc a0 stPtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndMerkleFoldSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndMerkleFoldStep mem sponge a0 stPtr
      (evalSrc zlIndMerkleFoldSrc a0 stPtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndMerkleFoldSrc (by decide +kernel) mem sponge CallOk
    a0 stPtr fuelIn rs
    (fun ret => ValidIndMerkleFoldStep mem sponge a0 stPtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidIndMerkleFoldStep, readHash4Ind, SpongeHash8]
  refine ⟨?_, ?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · intro hm0
    have hmb : (a0 &&& 0xFF#64) = 0#64 := BitVec.eq_of_toNat_eq hm0
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb]
    refine ⟨by simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega, ?_, ?_⟩
    · intro hdnz
      sop_fire; sop_simp_all [hdnz]
      refine ⟨_, v48, fuel48, _, fuel48, v49, fuel49,
        ‹CallOk ⟨22#64, (((((a0 >>> 8) &&& 0xFF#64) - 1#64) <<< 8) ||| ((a0 >>> 16) <<< 16)), stPtr, _, v48, fuel48, 0#64, []⟩›,
        he5, ?_⟩
      simp [hmb, hdnz, maskOf, muxVal64, isZeroMask64, neZeroMask64,
        BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
      rcases he9 with ⟨hA, hB⟩
      rw [hA, hB]
      exact ⟨_, he7, rfl, rfl, rfl, rfl⟩
    · intro hdz
      sop_fire; sop_simp_all [hdz]
      refine ⟨?_, ?_⟩
      · intro hlt
        have hltN : (a0.toNat >>> 16) < (mem stPtr).2.toNat := by
          simpa [BitVec.toNat_ushiftRight] using hlt
        sop_simp_all [hlt, hltN]
        simp [hmb, hdz, hlt, hltN, maskOf, muxVal64, isZeroMask64, neZeroMask64, ltuMask64,
          BitVec.xor_eq_zero_iff, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
      · intro hge
        have hNotLt : ¬ ((a0.toNat >>> 16) < (mem stPtr).2.toNat) := by
          simpa [BitVec.toNat_ushiftRight] using hge
        have hgeN : (mem stPtr).2.toNat ≤ (a0.toNat >>> 16) := by omega
        sop_simp_all [hge, hgeN, hNotLt]
        simp [hmb, hdz, hge, hgeN, hNotLt, maskOf, muxVal64, isZeroMask64, neZeroMask64, ltuMask64,
          BitVec.xor_eq_zero_iff, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
          BitVec.toNat_ushiftRight]
        rcases ‹mem _ = (0#64, 0#64) ∧ mem (_ ^^^ 1#64) = (0#64, 0#64)› with ⟨ha, hb⟩
        rw [ha, hb]
        exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hm1
    have hmb : (a0 &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hm1
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hmb]
    refine ⟨?_, ?_⟩
    · intro hlt
      have hltN : (a0.toNat >>> 8 &&& 255) < (a0.toNat >>> 24 &&& 255) := by
        simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hlt
      sop_fire; sop_simp_all [hlt, hltN]
      refine ⟨v106, ?_, ?_⟩
      · rcases he19 with ⟨hA, hB⟩
        rw [hA, hB]
        exact ⟨_, he17, rfl, rfl, rfl, rfl⟩
      · intro hge
        have hNotLt : ¬ ((a0.toNat >>> 8 &&& 255) < (a0.toNat >>> 16 &&& 255)) := by
          simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hge
        have hgeN : (a0.toNat >>> 16 &&& 255) ≤ (a0.toNat >>> 8 &&& 255) := by omega
        refine ⟨v100, ?_⟩
        rcases he15 hgeN with ⟨hA, hB⟩
        rw [hA, hB]
        have hS := he13 hgeN
        simp [hNotLt] at hS
        exact ⟨_, hS, rfl, rfl, rfl, rfl⟩
    · intro hge
      have hNotLt : ¬ ((a0.toNat >>> 8 &&& 255) < (a0.toNat >>> 24 &&& 255)) := by
        simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hge
      have hgeN : (a0.toNat >>> 24 &&& 255) ≤ (a0.toNat >>> 8 &&& 255) := by omega
      sop_simp_all [hge, hgeN, hNotLt]
      simp [hmb, hge, hgeN, hNotLt, maskOf, muxVal64, isZeroMask64, neZeroMask64, ltuMask64,
        BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
        BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]

/-- Semantic evaluation contract of `R_19: zlIndCheckCtorSrc` (constructor telescope, strict
positivity, field sort typing, 2-word SWAR universe bound `u_j ≤ u_res`, and the context step).

The step to field `j + 1`: every field but the last names a premise `nextCtxSpec ≠ 0`, which is a
`CtxDecl` record (class 2, one declaration) with the cut `nextCtxCut`, whose declared type is the
opened type just sorted (`domOpen`) and whose parent is the current context. The next iteration runs
in that context, on the body of the binder. -/
def ValidIndCheckCtorStep (mem : Heap) (a0 stPtr _ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let curExpr := a0 &&& 0xFFFFFFFF#64
  let j := (a0 >>> 32) &&& 0xFFFF#64
  let phase := ((a0 >>> 48) &&& 0xFF#64).toNat
  let (ctxPtr, ctorRecPtr, curCtxCutId, recOrLink) := readHash4Ind mem stPtr
  let (bundlePtr, indMetaPtr) := mem ctxPtr
  let (_, _, metaWord, _) := readHash4Ind mem indMetaPtr
  let (resLo, resHi, _, _) := readHash4Ind mem (indMetaPtr + 2#64)
  let np := (metaWord >>> 40) &&& 0xFF#64
  let (_, cMeta, fieldsArr, _) := readHash4Ind mem ctorRecPtr
  let (_, _, _, ctorResExprIdx) := readHash4Ind mem (ctorRecPtr + 2#64)
  let mR := (cMeta >>> 32) &&& 0xFFFF#64
  let numRecs := cMeta >>> 48
  let premArg1 := (bundlePtr &&& 0xFFFFFFFF#64) ||| (emptyCtxBv <<< 32)
  phase ≤ 2 ∧
  (phase ≤ 1 → mR.toNat < 4096) ∧
  (phase = 0 ∧ j.toNat < np.toNat →
    ∃ f1 eP0 f2, CallOk ⟨12#64, curExpr, bundlePtr, f1, eP0, f2, 0#64, []⟩ ∧
      ((mem eP0).1 &&& 0xFF#64) = 6#64) ∧
  (phase = 1 ∧ j.toNat < mR.toNat →
    ∃ f1 eP1 f2, CallOk ⟨12#64, curExpr, bundlePtr, f1, eP1, f2, 0#64, []⟩ ∧
      ((mem eP1).1 &&& 0xFF#64) = 6#64 ∧
      let (storedDom, fAdvPtr) := mem (fieldsArr + j)
      storedDom = ((mem (eP1 ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) ∧
      let (fw0, fw1, fSortSpec, _) := readHash4Ind mem fAdvPtr
      let (nextCtxSpec, nextCtxCut, _, _) := readHash4Ind mem (fAdvPtr + 2#64)
      let uJLvlIdx := fw1 &&& 0xFFFFFFFF#64
      (fw1 >>> 32) = curCtxCutId ∧
      (∃ fP1 posRet fP2, CallOk ⟨18#64,
        (((storedDom ||| (2#64 <<< 32)) ||| ((fw0 &&& 1#64) <<< 36)) ||| (j <<< 40)),
        ctxPtr, fP1, posRet, fP2, 0#64, []⟩ ∧
        (posRet &&& 1#64) = (fw0 &&& 1#64) ∧
        (posRet >>> 16) = ((fw0 >>> 16) &&& 0xFFFF#64)) ∧
      (∃ fS1 fsPtr fS2, CallOk ⟨13#64, fSortSpec, premArg1, fS1, fsPtr, fS2, 0#64, []⟩ ∧
        ((mem fsPtr).1 &&& 0xFF#64) = 1#64 ∧
        ((mem fsPtr).2 &&& 0xFFFFFFFF#64) = curCtxCutId ∧
        (j.toNat + 1 < mR.toNat → nextCtxSpec ≠ 0#64) ∧
        (nextCtxSpec ≠ 0#64 →
          (∃ fC1 ncPtr fC2, CallOk ⟨13#64, nextCtxSpec, premArg1, fC1, ncPtr, fC2, 0#64, []⟩ ∧
            ((mem ncPtr).1 &&& 0xFF#64) = 2#64 ∧
            (((mem ncPtr).1 >>> 8) &&& 0xFFFF#64) = 1#64 ∧
            ((mem ncPtr).2 >>> 32) = nextCtxCut ∧
            (curCtxCutId ≠ emptyCtxBv → ((mem ncPtr).2 &&& 0xFFFFFFFF#64) = curCtxCutId) ∧
            ((mem (ncPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) =
              ((mem (fsPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64)) ∧
          (∃ allProp nextSt fN1 rN fN2 : BitVec 64, CallOk ⟨19#64,
              ((((mem (eP1 ^^^ 1#64)).1 >>> 32) &&& 0xFFFFFFFF#64 ||| ((j + 1#64) <<< 32)) |||
                (1#64 <<< 48)) ||| (allProp <<< 56), nextSt, fN1, rN, fN2, 0#64, []⟩ ∧
            readHash4Ind mem nextSt = (ctxPtr, ctorRecPtr, nextCtxCut, recOrLink + (fw0 &&& 1#64))))) ∧
      (∃ fW1 swPtr fW2, CallOk ⟨17#64, uJLvlIdx, bundlePtr, fW1, swPtr, fW2, 0#64, []⟩ ∧
        (swar128IsZero (resLo, resHi) = false →
          swar128Leq ((mem swPtr).1, (mem swPtr).2) (resLo, resHi) = true))) ∧
  (phase = 1 ∧ ¬ (j.toNat < mR.toNat) →
    curExpr = ctorResExprIdx ∧ recOrLink = numRecs)

/-- **Regional `SemWP` Soundness Theorem for `R_19: zlIndCheckCtorSrc`:** -/
theorem zlIndCheckCtorSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndCheckCtorStep mem a0 stPtr
      (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndCheckCtorSrc (by decide +kernel) mem sponge CallOk
    a0 stPtr fuelIn rs
    (fun ret => ValidIndCheckCtorStep mem a0 stPtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidIndCheckCtorStep, readHash4Ind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · intro hp
    have hp' : ((a0 >>> 48) &&& 0xFF#64) = 0#64 ∨ ((a0 >>> 48) &&& 0xFF#64) = 1#64 := by
      have : ((a0 >>> 48) &&& 0xFF#64).toNat = 0 ∨ ((a0 >>> 48) &&& 0xFF#64).toNat = 1 := by omega
      exact this.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
    rcases hp' with hpb | hpb <;>
      (sop_fire; sop_prune_lets; sop_fire
       sop_simp_all [hpb]
       simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
       assumption)
  · rintro ⟨hp0, hlt⟩
    have hpb : ((a0 >>> 48) &&& 0xFF#64) = 0#64 := BitVec.eq_of_toNat_eq hp0
    sop_fire; sop_prune_lets; sop_fire
    have hltN : (a0.toNat >>> 32 &&& 65535) < ((mem ((mem (mem stPtr).1).2 ^^^ 1#64)).1.toNat >>> 40 &&& 255) := by
      simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hlt
    sop_simp_all [hpb, hlt, hltN]
    exact ⟨_, _, _, ‹CallOk ⟨12#64, a0 &&& 0xFFFFFFFF#64, _, _, _, _, 0#64, []⟩›, by sop_close⟩
  · rintro ⟨hp1, hlt⟩
    have hpb : ((a0 >>> 48) &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hp1
    sop_fire; sop_prune_lets; sop_fire
    have hltN : (a0.toNat >>> 32 &&& 65535) < ((mem (mem stPtr).2).2.toNat >>> 32 &&& 65535) := by
      simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hlt
    sop_simp_all [hpb, hlt, hltN]
    refine ⟨_, _, _, ‹CallOk ⟨12#64, a0 &&& 0xFFFFFFFF#64, _, _, _, _, 0#64, []⟩›,
      by sop_close, by sop_close, by sop_close,
      ⟨_, _, _, by
        rw [‹(mem ((mem ((mem stPtr).2 ^^^ 1#64)).1 + (a0 >>> 32 &&& 65535#64))).1 = (mem (_ ^^^ 1#64)).1 &&& 4294967295#64›]
        exact ‹CallOk ⟨18#64, _, _, _, _, _, 0#64, []⟩›, by sop_close, by sop_close⟩,
      ⟨_, _, _, ‹CallOk ⟨13#64, _, _, _, _, _, 0#64, []⟩›, by sop_close, by sop_close, ?_, ?_⟩,
      ⟨_, _, _, ‹CallOk ⟨17#64, _, _, _, _, _, 0#64, []⟩›, ?_⟩⟩
    · intro hmore
      have hm : (a0.toNat >>> 32 &&& 65535) + 1 < (mem (mem stPtr).2).2.toNat >>> 32 &&& 65535 := by
        simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hmore
      have hj : a0.toNat >>> 32 &&& 65535 ≤ 65535 := Nat.and_le_right
      exact hn66 (by rw [Nat.mod_eq_of_lt (by omega)]; exact hm)
    · intro hS
      simp only [hS, not_false_eq_true, forall_const, ↓reduceIte, allOnes_bit0] at he67 hn69 hn70 hn71 hn72 hn73 he77
      have hc : ((a0 >>> 32 &&& 0xFFFF#64) + 1#64) <<< 32 =
          (a0 >>> 32 &&& 65535#64) <<< 32 + 4294967296#64 := by rw [bv64_add_shl]; rfl
      have h48 : (1#64 <<< 48 : BitVec 64) = 281474976710656#64 := rfl
      rw [← hc, ← h48] at he79
      exact ⟨⟨_, _, _, he67, hn69, hn70, hn72, hn71, hn73⟩,
        ⟨_, _, _, _, _, he79, by rw [he77.1, he77.2]⟩⟩
    intro hNz
    have hOrNe : ¬ (mem ((mem (mem stPtr).1).2 + 2#64)).1 = 0#64 ∨ ¬ (mem ((mem (mem stPtr).1).2 + 2#64)).2 = 0#64 := by
      by_cases h1 : (mem ((mem (mem stPtr).1).2 + 2#64)).1 = 0#64
      · right; intro h2; simp [swar128IsZero, h1, h2] at hNz
      · exact Or.inl h1
    simp only [swar128Leq, swar60Leq, swarEvenLeq, Bool.and_eq_true, beq_iff_eq]
    exact hn60 hOrNe
  · rintro ⟨hp1, hge⟩
    have hpb : ((a0 >>> 48) &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hp1
    sop_fire; sop_prune_lets; sop_fire
    have hgeN : ((mem (mem stPtr).2).2.toNat >>> 32 &&& 65535) ≤ (a0.toNat >>> 32 &&& 65535) := by
      have : ¬ ((a0.toNat >>> 32 &&& 65535) < ((mem (mem stPtr).2).2.toNat >>> 32 &&& 65535)) := by
        simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hge
      omega
    sop_simp_all [hpb, hge, hgeN]
    exact ⟨by sop_close, by sop_close⟩

/-- `R_19` traps when a field that is not the last (`phase = 1`, `j + 1 < mR`) names no context step
(`nextCtxSpec = 0`): the next field would be checked in the context of this one, where `bvar 0` is
not this field. -/
theorem tooth_r19_skipped_ctx_step_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hPh1 : ((a0 >>> 48) &&& 0xFF#64) = 1#64)
    (hMore : ((a0 >>> 32) &&& 0xFFFF#64).toNat + 1 <
      (((mem (mem stPtr).2).2 >>> 32) &&& 0xFFFF#64).toNat)
    (hSkip : (mem ((mem ((mem ((mem stPtr).2 ^^^ 1#64)).1 + ((a0 >>> 32) &&& 0xFFFF#64))).2 + 2#64)).1
      = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlIndCheckCtorSrc_eval_sound mem sponge CallOk a0 stPtr fuelIn rs hok hlog
  dsimp only [ValidIndCheckCtorStep, readHash4Ind] at hv
  obtain ⟨_, _, _, h1, _⟩ := hv
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, hstep, _⟩, _⟩ :=
    h1 ⟨by rw [hPh1]; rfl, by omega⟩
  exact hstep hMore hSkip

/-- `R_19` traps on a constructor with 4096 fields or more: the count would not fit the 12-bit depth
and argument count of `R_18`. -/
theorem tooth_r19_field_count_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hPh : ((a0 >>> 48) &&& 0xFF#64).toNat ≤ 1)
    (hBig : 4096 ≤ (((mem (mem stPtr).2).2 >>> 32) &&& 0xFFFF#64).toNat)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlIndCheckCtorSrc a0 stPtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlIndCheckCtorSrc_eval_sound mem sponge CallOk a0 stPtr fuelIn rs hok hlog
  dsimp only [ValidIndCheckCtorStep, readHash4Ind] at hv
  have := hv.2.1 hPh
  omega

/-- Semantic evaluation contract of `R_20: zlIndCheckMinorRhsSrc` (minor premise & `RecRuleSchema` RHS). -/
def ValidIndCheckMinorRhsStep (mem : Heap) (a0 stPtr _ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let curExpr := a0 &&& 0xFFFFFFFF#64
  let idx := (a0 >>> 32) &&& 0xFFFF#64
  let sub := ((a0 >>> 48) &&& 0xFF#64).toNat
  let aux8 := a0 >>> 56
  let (ctxPtr, ctorRecPtr, rAndAux, _) := readHash4Ind mem stPtr
  let (bundlePtr, indMetaPtr) := mem ctxPtr
  let (_, recId, metaWord, _) := readHash4Ind mem indMetaPtr
  let ni := (metaWord >>> 48) &&& 0xFF#64
  let numCtors := metaWord >>> 56
  let (_, cMeta, _, _) := readHash4Ind mem ctorRecPtr
  let (_, _, recFieldsArr, _) := readHash4Ind mem (ctorRecPtr + 2#64)
  let mR := (cMeta >>> 32) &&& 0xFFFF#64
  let numRecs := cMeta >>> 48
  let rIdx := rAndAux &&& 0xFFFF#64
  sub ≤ 3 ∧
  (sub = 1 ∧ idx.toNat < numRecs.toNat →
    let rfPack1 := (mem (recFieldsArr + idx)).1
    ((rfPack1 >>> 16) &&& 0xFFFF#64) = 0#64 ∧ ni = 0#64) ∧
  (sub = 1 ∧ ¬ (idx.toNat < numRecs.toNat) → ni = 0#64) ∧
  (sub = 2 ∧ aux8 = 0#64 ∧ idx ≠ 0#64 →
    ∃ f1 eL2 f2, CallOk ⟨12#64, curExpr, bundlePtr, f1, eL2, f2, 0#64, []⟩ ∧
      ((mem eL2).1 &&& 0xFF#64) = 5#64) ∧
  (sub = 2 ∧ aux8 = 1#64 ∧ idx ≠ 0#64 →
    let rfPack2 := (mem (recFieldsArr + (idx - 1#64))).1
    ((rfPack2 >>> 16) &&& 0xFFFF#64) = 0#64 ∧
    ∃ rhArg f1 eRH f2, CallOk ⟨12#64, rhArg, bundlePtr, f1, eRH, f2, 0#64, []⟩ ∧
      ((mem eRH).1 &&& 0xFF#64) = 3#64 ∧ (mem eRH).2 = recId) ∧
  (sub = 2 ∧ aux8 = 1#64 ∧ idx = 0#64 →
    ∃ mhArg f1 eMH f2, CallOk ⟨12#64, mhArg, bundlePtr, f1, eMH, f2, 0#64, []⟩ ∧
      ((mem eMH).1 &&& 0xFF#64) = 0#64 ∧
      (mem eMH).2 = ((mR + numCtors) - 1#64) - rIdx) ∧
  (sub = 3 ∧ idx ≠ 0#64 →
    ∃ f1 eS3 f2, CallOk ⟨12#64, curExpr, bundlePtr, f1, eS3, f2, 0#64, []⟩ ∧
      ((mem eS3).1 &&& 0xFF#64) = 4#64)

/-- **Regional `SemWP` Soundness Theorem for `R_20: zlIndCheckMinorRhsSrc`:** -/
theorem zlIndCheckMinorRhsSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndCheckMinorRhsSrc a0 stPtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckMinorRhsSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndCheckMinorRhsStep mem a0 stPtr
      (evalSrc zlIndCheckMinorRhsSrc a0 stPtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndCheckMinorRhsSrc (by decide +kernel) mem sponge CallOk
    a0 stPtr fuelIn rs
    (fun ret => ValidIndCheckMinorRhsStep mem a0 stPtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidIndCheckMinorRhsStep, readHash4Ind]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | (h | h) <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · rintro ⟨hs1, hlt⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hs1
    sop_fire; sop_prune_lets; sop_fire
    have hltN : (a0.toNat >>> 32 &&& 65535) < ((mem (mem stPtr).2).2.toNat >>> 48) := by
      simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hlt
    sop_simp_all [hsb, hlt, hltN]
    exact ⟨by sop_close, by sop_close⟩
  · rintro ⟨hs1, hge⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 1#64 := BitVec.eq_of_toNat_eq hs1
    sop_fire; sop_prune_lets; sop_fire
    have hgeN : ((mem (mem stPtr).2).2.toNat >>> 48) ≤ (a0.toNat >>> 32 &&& 65535) := by
      have : ¬ ((a0.toNat >>> 32 &&& 65535) < ((mem (mem stPtr).2).2.toNat >>> 48)) := by
        simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hge
      omega
    sop_simp_all [hsb, hge, hgeN]
    sop_close
  · rintro ⟨hs2, ha0, hnz⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 2#64 := BitVec.eq_of_toNat_eq hs2
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hsb, ha0, hnz]
    exact ⟨_, _, _, ‹CallOk ⟨12#64, a0 &&& 0xFFFFFFFF#64, _, _, _, _, 0#64, []⟩›, by sop_close⟩
  · rintro ⟨hs2, ha1, hnz⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 2#64 := BitVec.eq_of_toNat_eq hs2
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hsb, ha1, hnz]
    have hTag3 : ((mem _).1 &&& 255#64) = 3#64 := ‹(mem _).1 &&& 255#64 = 3#64›
    refine ⟨by sop_close, _, _, _, _, ‹CallOk ⟨12#64, _, (mem (mem stPtr).1).1, _, _, _, 0#64, []⟩›, hTag3, by sop_close⟩
  · rintro ⟨hs2, ha1, hz⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 2#64 := BitVec.eq_of_toNat_eq hs2
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hsb, ha1, hz, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    exact ⟨_, _, _, _, ‹CallOk ⟨12#64, _, _, _, _, _, 0#64, []⟩›, by sop_close, by sop_close⟩
  · rintro ⟨hs3, hnz⟩
    have hsb : ((a0 >>> 48) &&& 0xFF#64) = 3#64 := BitVec.eq_of_toNat_eq hs3
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hsb, hnz, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    exact ⟨_, _, _, ‹CallOk ⟨12#64, a0 &&& 0xFFFFFFFF#64, _, _, _, _, 0#64, []⟩›, by sop_close⟩

/-- Semantic evaluation contract of `R_21: zlIndCheckRecInstSrc` (recursor instantiation, HARD
`Prop` large-elimination guard, and `Rec` / `RecRuleSchema` `DOM_ENV_LEAF` synthesis). -/
def ValidIndCheckRecInstStep (mem : Heap) (a0 stPtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let idx := (a0 >>> 32) &&& 0xFFFF#64
  let phase := (a0 >>> 48).toNat
  let (ctxPtr, recInstPtr, _, _) := readHash4Ind mem stPtr
  let (bundlePtr, indMetaPtr) := mem ctxPtr
  let (_, _, metaWord, _) := readHash4Ind mem indMetaPtr
  let (_, _, _, smallOnly) := readHash4Ind mem (indMetaPtr + 2#64)
  let indUlst := metaWord &&& 0xFFFFFFFF#64
  let indNumLParams := (metaWord >>> 32) &&& 0xFF#64
  let numCtors := metaWord >>> 56
  let (motAndUlst, tyAndNumUs, _, _) := readHash4Ind mem recInstPtr
  let motiveLvlIdx := motAndUlst &&& 0xFFFFFFFF#64
  let recUlstIdx := motAndUlst >>> 32
  let recNumUs := tyAndNumUs >>> 32
  phase ≤ 2 ∧
  ret = 1#64 ∧
  (phase = 0 →
    ∃ fW1 swMot fW2, CallOk ⟨17#64, motiveLvlIdx, bundlePtr, fW1, swMot, fW2, 0#64, []⟩ ∧
      (smallOnly ≠ 0#64 →
        swar128IsZero ((mem swMot).1, (mem swMot).2) = true ∧
        recNumUs = indNumLParams ∧
        recUlstIdx = indUlst) ∧
      (smallOnly = 0#64 → recNumUs = indNumLParams + 1#64)) ∧
  (phase = 2 ∧ idx.toNat < numCtors.toNat →
    ∃ a1 b1 f1 r1 f2 a2 b2 f3 r2 f4,
      CallOk ⟨20#64, a1, b1, f1, r1, f2, 0#64, []⟩ ∧
      CallOk ⟨20#64, a2, b2, f3, r2, f4, 0#64, []⟩)

/-- **Regional `SemWP` Soundness Theorem for `R_21: zlIndCheckRecInstSrc`:** -/
theorem zlIndCheckRecInstSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlIndCheckRecInstSrc a0 stPtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckRecInstSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidIndCheckRecInstStep mem a0 stPtr
      (evalSrc zlIndCheckRecInstSrc a0 stPtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlIndCheckRecInstSrc (by decide +kernel) mem sponge CallOk
    a0 stPtr fuelIn rs
    (fun ret => ValidIndCheckRecInstStep mem a0 stPtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidIndCheckRecInstStep, readHash4Ind]
  refine ⟨?_, rfl, ?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · intro hp0
    have hpb : (a0 >>> 48) = 0#64 := BitVec.eq_of_toNat_eq hp0
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hpb, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    refine ⟨_, _, _, ‹CallOk ⟨17#64, _, _, _, _, _, 0#64, []⟩›, ?_, ?_⟩
    · intro hSm
      sop_simp_all [hSm]
      refine ⟨?_, by sop_close, by sop_close⟩
      simp only [swar128IsZero, beq_iff_eq, BitVec.or_eq_zero_iff]
      exact ‹(mem _).1 = 0#64 ∧ (mem _).2 = 0#64›
    · intro hLg
      sop_simp_all [hLg]
      sop_close
  · rintro ⟨hp2, hlt⟩
    have hpb : (a0 >>> 48) = 2#64 := BitVec.eq_of_toNat_eq hp2
    sop_fire; sop_prune_lets; sop_fire
    have hltN : (a0.toNat >>> 32 &&& 65535) < ((mem ((mem (mem stPtr).1).2 ^^^ 1#64)).1.toNat >>> 56) := by
      simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] using hlt
    sop_simp_all [hpb, hlt, hltN]
    exact ⟨_, _, _, _, _, _, _, _, _, _,
      ‹CallOk ⟨20#64, _, _, _, _, _, 0#64, []⟩›,
      ‹CallOk ⟨20#64, _, _, _, _, _, 0#64, []⟩›⟩

/-- **In-Circuit Negative Tooth (`tooth_r21_smallOnly_nonzero_motive_traps`):**
When `smallOnly ≠ 0` (e.g., 2-constructor `PropBool : Prop`), `R_21` provably traps on any
nonzero motive universe (`swar128IsZero (motLo, motHi) = false`)! -/
theorem tooth_r21_smallOnly_nonzero_motive_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 stPtr fuelIn : BitVec 64) (rs : List Reply)
    (hPh0 : (a0 >>> 48) = 0#64)
    (hSmall : (mem (((mem (mem stPtr).1).2 + 2#64) ^^^ 1#64)).2 ≠ 0#64)
    (hMotNz : ∀ swMot : BitVec 64,
      (∃ f1 f2, CallOk ⟨17#64, (mem (mem stPtr).2).1 &&& 0xFFFFFFFF#64, (mem (mem stPtr).1).1, f1, swMot, f2, 0#64, []⟩) →
      swar128IsZero ((mem swMot).1, (mem swMot).2) = false)
    (hlog : ∀ qr ∈ (evalSrc zlIndCheckRecInstSrc a0 stPtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlIndCheckRecInstSrc a0 stPtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlIndCheckRecInstSrc_eval_sound mem sponge CallOk a0 stPtr fuelIn rs hok hlog
  dsimp only [ValidIndCheckRecInstStep, readHash4Ind] at hv
  obtain ⟨_, _, hp0, _⟩ := hv
  obtain ⟨f1, swMot, f2, hcMot, hSmSpec, _⟩ := hp0 (by rw [hPh0]; rfl)
  have hZ := (hSmSpec hSmall).1
  have hF := hMotNz swMot ⟨f1, f2, hcMot⟩
  rw [hZ] at hF
  exact absurd hF (by decide)

/-- Semantic evaluation contract of `R_23: zlCustomIndRootSrc` (end-to-end custom inductive root). -/
def ValidCustomIndRootStep (mem : Heap) (sponge : SpongeRel) (hdrPtr modeArg _ret : BitVec 64)
    (CallOk : SRec → Prop) : Prop :=
  let loopKind := (modeArg &&& 0xFF#64).toNat
  let (_, _, _, baseDepth) := readHash4Ind mem (hdrPtr + 2#64)
  let (_, _, tmpBundlePtr, extHdrPtr) := readHash4Ind mem (hdrPtr + 8#64)
  let (indMetaPtr, indTyAndURes, indSortSpec, recInfoWord) := readHash4Ind mem (hdrPtr + 10#64)
  let (indId, recId, metaWord, _) := readHash4Ind mem indMetaPtr
  let (resLo, resHi, _, smallOnly) := readHash4Ind mem (indMetaPtr + 2#64)
  let indNumLParams := (metaWord >>> 32) &&& 0xFF#64
  let numCtors := metaWord >>> 56
  let indTypeIdx := indTyAndURes &&& 0xFFFFFFFF#64
  let uResLvlIdx := indTyAndURes >>> 32
  let nRecInsts := recInfoWord &&& 0xFFFFFFFF#64
  loopKind ≤ 3 ∧
  (loopKind = 0 →
    baseDepth.toNat < 29 ∧
    customIndConstIdBase ≤ indId.toNat ∧
    indId.toNat < recId.toNat ∧
    indNumLParams.toNat ≤ 3 ∧
    nRecInsts.toNat ≤ 4 ∧
    (∃ ctxP fP1 rP1 fP2, CallOk ⟨18#64, indTypeIdx, ctxP, fP1, rP1, fP2, 0#64, []⟩) ∧
    (∃ fS1 isfPtr fS2, CallOk ⟨13#64, indSortSpec, (tmpBundlePtr &&& 0xFFFFFFFF#64) ||| (emptyCtxBv <<< 32), fS1, isfPtr, fS2, 0#64, []⟩ ∧
      ((mem isfPtr).1 &&& 0xFF#64) = 1#64 ∧
      ((mem isfPtr).2 &&& 0xFFFFFFFF#64) = emptyCtxBv ∧
      ((mem (isfPtr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = indTypeIdx) ∧
    (∃ fW1 swRes fW2, CallOk ⟨17#64, uResLvlIdx, tmpBundlePtr, fW1, swRes, fW2, 0#64, []⟩ ∧
      (mem swRes).1 = resLo ∧ (mem swRes).2 = resHi) ∧
    (∃ clSt fC1 allProp fC2, CallOk ⟨23#64, 1#64 <<< 32, clSt, fC1, allProp, fC2, 0#64, []⟩ ∧
      (smallOnly = 0#64 →
        (resLo &&& 0x3F#64) ≠ 0#64 ∨ numCtors = 0#64 ∨ (numCtors = 1#64 ∧ allProp ≠ 0#64))) ∧
    (∃ fR1 rR1 fR2, CallOk ⟨0#64, extHdrPtr, 2#64, fR1, rR1, fR2, 0#64, []⟩) ∧
    let (br0, br1, br2, br3) := readHash4Ind mem hdrPtr
    let (bm0, bm1, bm2, bm3) := readHash4Ind mem (hdrPtr + 4#64)
    let (_, _, baseCount, _) := readHash4Ind mem (hdrPtr + 2#64)
    SpongeHash8 sponge domEnvRootBv baseDepth baseCount bm0 bm1 bm2 bm3 0#64 br0 br1 br2 br3)

/-- **Regional `SemWP` Soundness Theorem for `R_23: zlCustomIndRootSrc`:** -/
theorem zlCustomIndRootSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hdrPtr modeArg fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCustomIndRootSrc hdrPtr modeArg fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCustomIndRootSrc hdrPtr modeArg fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidCustomIndRootStep mem sponge hdrPtr modeArg
      (evalSrc zlCustomIndRootSrc hdrPtr modeArg fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCustomIndRootSrc (by decide +kernel) mem sponge CallOk
    hdrPtr modeArg fuelIn rs
    (fun ret => ValidCustomIndRootStep mem sponge hdrPtr modeArg ret CallOk) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  dsimp only [ValidCustomIndRootStep, readHash4Ind, SpongeHash8]
  refine ⟨?_, ?_⟩
  · have h := hn1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | (h | h) <;> exact toNat_le_of_eq_bv_ind2 h (by decide)
  · intro hk0
    have hkb : (modeArg &&& 0xFF#64) = 0#64 := BitVec.eq_of_toNat_eq hk0
    sop_fire; sop_prune_lets; sop_fire
    sop_simp_all [hkb]
    refine ⟨by omega,
      by
        have hc : customIndConstIdBaseBv.toNat = customIndConstIdBase := by decide
        have hBase : customIndConstIdBaseBv.toNat ≤ (mem (mem (hdrPtr + 10#64)).1).1.toNat := ‹_›
        rw [hc] at hBase
        exact hBase,
      by omega,
      by simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega,
      by simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; omega,
      ⟨_, _, _, _, ‹CallOk ⟨18#64, _, _, _, _, _, 0#64, []⟩›⟩,
      ⟨_, _, _, ‹CallOk ⟨13#64, _, _, _, _, _, 0#64, []⟩›, by sop_close, by sop_close, by sop_close⟩,
      ⟨_, _, _, ‹CallOk ⟨17#64, _, _, _, _, _, 0#64, []⟩›, by sop_close, by sop_close⟩,
      ⟨_, _, v604, _, hf55, ?_⟩,
      ⟨_, _, _, ‹CallOk ⟨0#64, _, 2#64, _, _, _, 0#64, []⟩›⟩, ?_⟩
    · intro hSm0
      have hExp := hSm0.symm.trans hf56
      by_cases h1 : ((mem ((mem (hdrPtr + 10#64)).1 + 2#64)).1 &&& 0x3F#64) ≠ 0#64
      · exact Or.inl h1
      · by_cases h2 : ((mem ((mem (hdrPtr + 10#64)).1 ^^^ 1#64)).1 >>> 56) = 0#64
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : ((mem ((mem (hdrPtr + 10#64)).1 ^^^ 1#64)).1 >>> 56) = 1#64 ∧ v604 ≠ 0#64
          · exact Or.inr (Or.inr h3)
          · exfalso
            have h1' : ((mem ((mem (hdrPtr + 10#64)).1 + 2#64)).1 &&& 63#64) = 0#64 :=
              Classical.byContradiction h1
            by_cases h3a : ((mem ((mem (hdrPtr + 10#64)).1 ^^^ 1#64)).1 >>> 56) = 1#64
            · have h3b : v604 = 0#64 := Classical.byContradiction fun hne => h3 ⟨h3a, hne⟩
              simp [h1', h2, h3a, h3b] at hExp
            · simp [h1', h2, h3a] at hExp
    · rcases hf17 with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3] at hf16
      exact ⟨_, hf16, rfl, rfl, rfl, rfl⟩

/-- **In-Circuit Negative Tooth (`tooth_r23_low_indId_or_bad_recId_traps`):**
At top-level entry (`modeArg = 0#64`), `R_23: zlCustomIndRootSrc` provably traps whenever
`indId < customIndConstIdBase` (base-environment shadowing) OR `recId ≤ indId`! -/
theorem tooth_r23_low_indId_or_bad_recId_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (hdrPtr fuelIn : BitVec 64) (rs : List Reply)
    (hBad : (mem (mem (hdrPtr + 10#64)).1).1.toNat < customIndConstIdBase ∨
            (mem (mem (hdrPtr + 10#64)).1).2.toNat ≤ (mem (mem (hdrPtr + 10#64)).1).1.toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCustomIndRootSrc hdrPtr 0#64 fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCustomIndRootSrc hdrPtr 0#64 fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCustomIndRootSrc_eval_sound mem sponge CallOk hdrPtr 0#64 fuelIn rs hok hlog
  dsimp only [ValidCustomIndRootStep, readHash4Ind] at hv
  obtain ⟨_, h0⟩ := hv
  obtain ⟨_, hGeBase, hLtRec, _⟩ := h0 rfl
  rcases hBad with hLow | hBadRec <;> omega

end PanZk.ZkLean.InductiveKernelCheck

#assert_std_axioms
  PanZk.ZkLean.InductiveKernelCheck.zlIndSwarLvlSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndExprPosSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_r18_opaque_or_self_const_traps
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckCtorSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_r19_skipped_ctx_step_traps
  PanZk.ZkLean.InductiveKernelCheck.tooth_r19_field_count_traps
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckMinorRhsSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckRecInstSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_r21_smallOnly_nonzero_motive_traps
  PanZk.ZkLean.InductiveKernelCheck.zlIndMerkleFoldSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlCustomIndRootSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.tooth_r23_low_indId_or_bad_recId_traps
