/-
# PanZk.ZkLean.UpgradePolicyProgram — a public predicate as a `SemDsl` region

`CompiledSemPred P encodePub` is a region that decides the public predicate `P`: an assignment of its
compiled circuit on an enabled lane with status 0 and return word 1 gives `P`, and every `x` with
`P x` has a run with that outcome. `CompiledSemPred.ofSemM` builds one from the two facts about
`evalSrc`.

The instance is an upgrade policy. A packed word names the four entries of an `UpgradeFloor` step
table and a batch cap; the region accepts exactly the tables that satisfy
`UpgradeFloor.FloorStatement` with a positive cap (`upgradePolicy_eval_sound`,
`upgradePolicy_eval_complete`, `upgradePolicy_implies_floorStatement`).
-/
import PanZk.ZkLean.UpgradeFloor
import PanZk.Zkvm.SemDsl
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## Regions deciding a public predicate -/

/-- A region deciding `P` on inputs encoded by `encodePub`. -/
structure CompiledSemPred {Pub : Type} (P : Pub → Prop) (encodePub : Pub → BitVec 64) where
  src : SemSrc
  hCostLo : 1 ≤ src.cost
  hCostHi : src.cost < 2 ^ 64
  circuit_sound :
    ∀ (x : Pub) (w : Nat → BitVec 64),
      (SemReg.compile src).circuit.Sat w →
      w wEn = BitVec.allOnes 64 →
      w (SemReg.compile src).statusWord = 0#64 →
      w (SemReg.compile src).ret0Word = 1#64 →
      w wArg0 = encodePub x →
      P x
  eval_complete :
    ∀ (x : Pub), P x →
      ∃ (wit fuelIn : BitVec 64),
        let out := evalSrc src (encodePub x) wit fuelIn [] []
        out.status = 0#64 ∧ out.ret = 1#64

/-- A `CompiledSemPred` from soundness and completeness of the region's evaluation: a satisfying
assignment of the compiled circuit is an evaluation (`compile_refines`). -/
def CompiledSemPred.ofSemM {Pub : Type} (P : Pub → Prop) (encodePub : Pub → BitVec 64)
    (regionId : Nat) (name : String) (cost : Nat)
    (hLo : 1 ≤ cost) (hHi : cost < 2 ^ 64)
    (prog : SemM (W .u64))
    (hEvalSound : ∀ (x : Pub) (wit fuelIn : BitVec 64) (rs : List Reply),
      let out := evalSrc (SemM.region regionId name cost prog) (encodePub x) wit fuelIn [] rs
      out.status = 0#64 → out.ret = 1#64 → P x)
    (hEvalComplete : ∀ (x : Pub), P x →
      ∃ (wit fuelIn : BitVec 64),
        let out := evalSrc (SemM.region regionId name cost prog) (encodePub x) wit fuelIn [] []
        out.status = 0#64 ∧ out.ret = 1#64) :
    CompiledSemPred P encodePub := by
  let src := SemM.region regionId name cost prog
  obtain ⟨hsrc, _, hns, hbx⟩ := semRegion_no_slots regionId name cost prog
  have hcostEq : src.cost = cost := by dsimp [src]; rw [hsrc]
  refine {
    src := src
    hCostLo := hcostEq ▸ hLo
    hCostHi := hcostEq ▸ hHi
    circuit_sound := fun x w hsat hen hok hret harg0 => ?_
    eval_complete := hEvalComplete
  }
  have hfield : (SemReg.compile src).FieldSat w :=
    fieldSat_of_empty (SemReg.compile src) w
      (by dsimp [src]; rw [hsrc]; exact hns)
      (by dsimp [src]; rw [hsrc]; exact hbx)
  have href := compile_refines src (hcostEq ▸ hLo) (hcostEq ▸ hHi) w hsat hfield hen
  have hcarry : carryOf src w = [] := by
    have hnc : src.ncarry = 0 := by dsimp [src]; rw [hsrc]
    simp [carryOf, hnc]
  rw [hcarry, harg0] at href
  have hst : (evalSrc src (encodePub x) (w wArg1) (w wFuelIn) []
      (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)).status = 0#64 :=
    (congrArg Outcome.status href).trans hok
  have hrt : (evalSrc src (encodePub x) (w wArg1) (w wFuelIn) []
      (((SemReg.compile src).effects.filterMap (portQR w)).map Prod.snd)).ret = 1#64 :=
    (congrArg Outcome.ret href).trans hret
  exact hEvalSound x (w wArg1) (w wFuelIn) _ hst hrt

/-! ## The upgrade policy -/

/-- Public policy word (`arg0`). An action is `0` refuse, `1` close, `2` spendOne, `3` spendBatch or
`4` spendIter; `maxBatch` is the batch cap; `reserved` is zero. -/
sem_packed UpgradePolicyPub where
  onSpend   : 8
  onExpire  : 8
  onSpendN  : 8
  onExpired : 8
  maxBatch  : 16
  reserved  : 16

/-- Private word (`arg1`): the sampled batch and budgets; `reserved` is zero. -/
sem_packed UpgradePolicyWit where
  sampleBudget : 16
  sampleBatch  : 16
  postBudget   : 16
  reserved     : 16

/-- Decode an `Act` tag (`0..4`) into `PanZk.ZkLean.UpgradeFloor.Act`. -/
def decodeUpgradeAct (tag : BitVec 64) : UpgradeFloor.Act :=
  if tag = 1#64 then .close
  else if tag = 2#64 then .spendOne
  else if tag = 3#64 then .spendBatch
  else if tag = 4#64 then .spendIter
  else .refuse

/-- The step table a policy word names. -/
def decodeUpgradeCode (p : UpgradePolicyPub) : UpgradeFloor.Code :=
  .mk (decodeUpgradeAct p.onSpend)
      (decodeUpgradeAct p.onExpire)
      (decodeUpgradeAct p.onSpendN)
      (decodeUpgradeAct p.onExpired)

/-- A well-formed policy whose table is live and refines the floor (`spendOne`, `close`, a batched
spend, `refuse`), with a positive batch cap. -/
def UpgradePolicyValid (p : UpgradePolicyPub) : Prop :=
  UpgradePolicyPub.WF p ∧
  p.onSpend = 2#64 ∧
  p.onExpire = 1#64 ∧
  (p.onSpendN = 3#64 ∨ p.onSpendN = 4#64) ∧
  p.onExpired = 0#64 ∧
  0 < p.maxBatch.toNat

theorem upgradePolicy_implies_floorStatement (p : UpgradePolicyPub)
    (hv : UpgradePolicyValid p) :
    UpgradeFloor.FloorStatement (decodeUpgradeCode p) := by
  obtain ⟨_, hS, hE, hN, hX, _⟩ := hv
  rcases hN with h3 | h4
  · have hCode : decodeUpgradeCode p =
        UpgradeFloor.Code.mk .spendOne .close .spendBatch .refuse := by
      simp [decodeUpgradeCode, decodeUpgradeAct, hS, hE, h3, hX]
    rw [hCode]; exact UpgradeFloor.floor_upgraded
  · have hCode : decodeUpgradeCode p =
        UpgradeFloor.Code.mk .spendOne .close .spendIter .refuse := by
      simp [decodeUpgradeCode, decodeUpgradeAct, hS, hE, h4, hX]
    rw [hCode]; exact UpgradeFloor.floor_self

/-- The region checking `UpgradePolicyValid`. -/
def upgradePolicyProg : SemM (W .u64) := do
  let pubWord ← arg0W
  let batch   ← arg1W
  let z       ← constW 0#64
  let one     ← constW 1#64
  let cClose  ← constW 1#64
  let cSpend1 ← constW 2#64
  let pub     ← UpgradePolicyPub.unpackW pubWord
  let dS      ← (pub.onSpend ^w cSpend1)
  let dE      ← (pub.onExpire ^w cClose)
  let diff0   ← (dS ||w dE)
  let diff    ← (diff0 ||w pub.onExpired)
  let okFixed ← isZeroW diff
  requireW okFixed
  requireLtW z batch
  requireLeW batch pub.maxBatch
  sem_match_tag pub.onSpendN with
  | 3#64 => return one
  | 4#64 => return one

def upgradePolicySrc : SemSrc :=
  SemM.region 0 "futamura_upgrade_policy" 2 upgradePolicyProg

/-- The one-region book of `upgradePolicySrc`. -/
def upgradePolicySemBook : SemBook :=
  { name := "futamura_upgrade_policy"
    hashKind := .turboShake12
    rootMode := .retWord
    srcs := [upgradePolicySrc] }

private theorem bv_or_eq_zero_left {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h1 := congrArg (fun w => w.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
  simp only [BitVec.getLsbD_zero]
  exact h1.1

private theorem bv_or_eq_zero_right {a b : BitVec 64} (h : (a ||| b) = 0#64) : b = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have h1 := congrArg (fun w => w.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
  simp only [BitVec.getLsbD_zero]
  exact h1.2

/-- An accepting run gives `UpgradePolicyValid` of the policy word. -/
theorem upgradePolicy_eval_sound (pubWord batchWord fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc upgradePolicySrc pubWord batchWord fuelIn [] rs).status = 0#64) :
    UpgradePolicyPub.padOk pubWord ∧
    UpgradePolicyValid (UpgradePolicyPub.unpack pubWord) ∧
    (evalSrc upgradePolicySrc pubWord batchWord fuelIn [] rs).ret = 1#64 := by
  refine (SemM.evalSrc_wp 0 "futamura_upgrade_policy" 2 upgradePolicyProg pubWord batchWord fuelIn rs
    (fun ret _ => UpgradePolicyPub.padOk pubWord ∧
      UpgradePolicyValid (UpgradePolicyPub.unpack pubWord) ∧ ret = 1#64)
    (fun V _ h0 h1 _ => ?_) hok).2
  dsimp only [upgradePolicyProg, UpgradePolicyPub.unpackW]
  sem_vcgen
  have hS := BitVec.xor_eq_zero_iff.mp (bv_or_eq_zero_left (bv_or_eq_zero_left ‹_ = 0#64›))
  have hE := BitVec.xor_eq_zero_iff.mp (bv_or_eq_zero_right (bv_or_eq_zero_left ‹_ = 0#64›))
  have hX := bv_or_eq_zero_right ‹_ = 0#64›
  refine ⟨by simp_all [UpgradePolicyPub.padOk],
    ⟨UpgradePolicyPub.unpack_wf pubWord, by simp_all [UpgradePolicyPub.unpack],
     by simp_all [UpgradePolicyPub.unpack], ?_, by simp_all [UpgradePolicyPub.unpack],
     by simp_all [UpgradePolicyPub.unpack]; omega⟩, ?_⟩
  · rcases ‹_ ∨ _› with h3 | h4
    · exact Or.inl h3
    · exact Or.inr h4
  · rcases ‹_ ∨ _› with h3 | h4
    · simp_all
    · have : extractField64 16 8 pubWord ≠ 3#64 := by rw [h4]; decide
      simp_all

private def upgradePolicyOps1 : List SOp :=
  [.const (BitVec.allOnes 64), .const 0#64, .const 1#64, .const 1#64, .const 2#64,
   .const 0xff#64, .and 0 7, .shift 0 (.srl 8), .const 0xff#64, .and 9 10,
   .shift 0 (.srl 16), .const 0xff#64, .and 12 13, .shift 0 (.srl 24), .const 0xff#64,
   .and 15 16, .shift 0 (.srl 32), .const 0xffff#64, .and 18 19, .shift 0 (.srl 48),
   .isZero 21, .not 22, .and 2 23, .trap 24]

private def upgradePolicyOps2 : List SOp :=
  [.xor 8 6, .xor 11 5, .or 25 26, .or 27 17,
   .isZero 28, .not 29, .and 2 30, .trap 31, .ltu 3 1, .not 32, .and 2 33, .trap 34,
   .ltu 20 1, .not 35, .not 36, .and 2 37, .trap 38, .const 3#64, .xor 14 39, .isZero 40,
   .const 4#64, .xor 14 42, .isZero 43, .or 41 44, .not 45, .and 2 46, .trap 47,
   .and 2 41, .and 2 44, .mux 41 4 4]

private theorem upgradePolicySrc_ops_eq :
    upgradePolicySrc.ops = upgradePolicyOps1 ++ upgradePolicyOps2 := rfl
private theorem upgradePolicySrc_ret_eq : upgradePolicySrc.ret = 50 := rfl
private theorem upgradePolicySrc_cost_eq : upgradePolicySrc.cost = 2 := rfl

private theorem maskOf_false_eq : maskOf false = 0#64 := rfl
private theorem maskOf_true_eq : maskOf true = BitVec.allOnes 64 := rfl
private theorem not_allOnes_64 : ~~~(BitVec.allOnes 64) = 0#64 := by decide
private theorem not_zero_64 : ~~~(0#64) = BitVec.allOnes 64 := by decide
private theorem lsb0_zero_64 : (0#64).getLsbD 0 = false := rfl
private theorem lsb0_allOnes_64 : (BitVec.allOnes 64).getLsbD 0 = true := by decide
private theorem lt_zero_one_64 : decide ((0#64).toNat < (1#64).toNat) = true := rfl
private theorem xor_3_4_eq : (3#64 ^^^ 4#64) = 7#64 := rfl
private theorem xor_4_3_eq : (4#64 ^^^ 3#64) = 7#64 := rfl
private theorem dec_7_eq_0 : decide (7#64 = 0#64) = false := rfl
private theorem srl8_eq (w : BitVec 64) : ShiftOp.eval (.srl 8) w = w >>> 8 := rfl
private theorem srl16_eq (w : BitVec 64) : ShiftOp.eval (.srl 16) w = w >>> 16 := rfl
private theorem srl24_eq (w : BitVec 64) : ShiftOp.eval (.srl 24) w = w >>> 24 := rfl
private theorem srl32_eq (w : BitVec 64) : ShiftOp.eval (.srl 32) w = w >>> 32 := rfl
private theorem srl48_eq (w : BitVec 64) : ShiftOp.eval (.srl 48) w = w >>> 48 := rfl

set_option maxRecDepth 20000 in
/-- Every valid policy has an accepting run, with witness word 1 and fuel 10. -/
theorem upgradePolicy_eval_complete (p : UpgradePolicyPub) (hv : UpgradePolicyValid p) :
    ∃ (wit fuelIn : BitVec 64),
      let out := evalSrc upgradePolicySrc (UpgradePolicyPub.pack p) wit fuelIn [] []
      out.status = 0#64 ∧ out.ret = 1#64 := by
  obtain ⟨hwf, hS, hE, hN, hX, hMaxPos⟩ := hv
  refine ⟨1#64, 10#64, ?_⟩
  obtain ⟨hsrc, hnof, _, _⟩ := semRegion_no_slots 0 "futamura_upgrade_policy" 2 upgradePolicyProg
  have hnof' : ∀ op ∈ upgradePolicySrc.ops, op.noField = true := by
    show ∀ op ∈ (SemM.region 0 "futamura_upgrade_policy" 2 upgradePolicyProg).ops, op.noField = true
    rw [hsrc]; exact hnof
  have hf := foldl_estepX_eq_evalSOps upgradePolicySrc.ops hnof'
    (einit upgradePolicySrc (UpgradePolicyPub.pack p) 1#64 10#64 [] [])
  have hUnp : UpgradePolicyPub.unpack (UpgradePolicyPub.pack p) = p :=
    UpgradePolicyPub.unpack_pack p hwf
  have hPad : UpgradePolicyPub.padOk (UpgradePolicyPub.pack p) :=
    UpgradePolicyPub.padOk_pack p
  unfold UpgradePolicyPub.unpack at hUnp
  unfold UpgradePolicyPub.padOk at hPad
  have hShift0 : (UpgradePolicyPub.pack p &&& 0xff#64) = 2#64 := by
    have := congrArg UpgradePolicyPub.onSpend hUnp; simpa [extractField64, bitMask64, hS] using this
  have hShift1 : ((UpgradePolicyPub.pack p >>> 8) &&& 0xff#64) = 1#64 := by
    have := congrArg UpgradePolicyPub.onExpire hUnp; simpa [extractField64, bitMask64, hE] using this
  have hShift2 : ((UpgradePolicyPub.pack p >>> 16) &&& 0xff#64) = p.onSpendN := by
    have := congrArg UpgradePolicyPub.onSpendN hUnp; simpa [extractField64, bitMask64] using this
  have hShift3 : ((UpgradePolicyPub.pack p >>> 24) &&& 0xff#64) = 0#64 := by
    have := congrArg UpgradePolicyPub.onExpired hUnp; simpa [extractField64, bitMask64, hX] using this
  have hShift4 : ((UpgradePolicyPub.pack p >>> 32) &&& 0xffff#64) = p.maxBatch := by
    have := congrArg UpgradePolicyPub.maxBatch hUnp; simpa [extractField64, bitMask64] using this
  have hShift5 : (UpgradePolicyPub.pack p >>> 48) = 0#64 := hPad
  have hNotLt : decide (p.maxBatch.toNat < (1#64).toNat) = false := decide_eq_false (by simp; omega)
  dsimp only [evalSrc]
  rw [hf, upgradePolicySrc_ops_eq, upgradePolicySrc_ret_eq]
  have hc0 : (10#64 - 2#64) = 8#64 := by decide
  have hInit : einit upgradePolicySrc (UpgradePolicyPub.pack p) 1#64 10#64 [] [] =
      { vals := [UpgradePolicyPub.pack p, 1#64], status := 0#64, fuel := 8#64, rs := [], log := [] } := by
    unfold einit; rw [upgradePolicySrc_cost_eq]; simp [hc0]
  rw [hInit]
  have hStep1 : evalSOps upgradePolicyOps1
      { vals := [UpgradePolicyPub.pack p, 1#64], status := 0#64, fuel := 8#64, rs := [], log := [] } =
      { vals := [UpgradePolicyPub.pack p, 1#64, BitVec.allOnes 64, 0#64, 1#64, 1#64, 2#64, 0xff#64,
          2#64, UpgradePolicyPub.pack p >>> 8, 0xff#64, 1#64,
          UpgradePolicyPub.pack p >>> 16, 0xff#64, p.onSpendN,
          UpgradePolicyPub.pack p >>> 24, 0xff#64, 0#64,
          UpgradePolicyPub.pack p >>> 32, 0xffff#64, p.maxBatch,
          0#64, BitVec.allOnes 64, 0#64, 0#64],
        status := 0#64, fuel := 8#64, rs := [], log := [] } := by
    dsimp only [evalSOps, upgradePolicyOps1, List.foldl, estep, ESt.push, ESt.pushAll, ESt.v]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      srl8_eq, srl16_eq, srl24_eq, srl32_eq, srl48_eq,
      hShift0, hShift1, hShift2, hShift3, hShift4, hShift5,
      BitVec.allOnes_and, maskOf_true_eq, not_allOnes_64, lsb0_zero_64, ESt.runs, trapOp,
      decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold evalSOps at hStep1 ⊢
  rw [List.foldl_append, hStep1]
  rcases hN with h3 | h4
  · rw [h3]
    dsimp only [upgradePolicyOps2, List.foldl, estep, ESt.push, ESt.pushAll, ESt.v]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      lt_zero_one_64, hNotLt, BitVec.allOnes_and, BitVec.xor_self, xor_3_4_eq, dec_7_eq_0,
      BitVec.or_zero,
      maskOf_false_eq, maskOf_true_eq, not_allOnes_64, not_zero_64,
      lsb0_zero_64, lsb0_allOnes_64, ESt.runs, trapOp,
      decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · rw [h4]
    dsimp only [upgradePolicyOps2, List.foldl, estep, ESt.push, ESt.pushAll, ESt.v]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      lt_zero_one_64, hNotLt, BitVec.allOnes_and, BitVec.xor_self, xor_4_3_eq, dec_7_eq_0,
      BitVec.zero_or,
      maskOf_false_eq, maskOf_true_eq, not_allOnes_64, not_zero_64,
      lsb0_zero_64, ESt.runs, trapOp,
      decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩

/-- Well-formed policy records, on which packing is injective. -/
abbrev WellFormedUpgradePolicy := { p : UpgradePolicyPub // UpgradePolicyPub.WF p }

def encodeUpgradePolicy (x : WellFormedUpgradePolicy) : BitVec 64 :=
  UpgradePolicyPub.pack x.1

def UpgradePolicySpec (x : WellFormedUpgradePolicy) : Prop :=
  UpgradePolicyValid x.1

/-- The upgrade policy as a `CompiledSemPred`. -/
def upgradePolicyCompiledPred : CompiledSemPred UpgradePolicySpec encodeUpgradePolicy :=
  CompiledSemPred.ofSemM UpgradePolicySpec encodeUpgradePolicy
    0 "futamura_upgrade_policy" 2 (by decide) (by decide) upgradePolicyProg
    (fun x wit fuelIn rs hst _ => by
      obtain ⟨_, hval, _⟩ := upgradePolicy_eval_sound (encodeUpgradePolicy x) wit fuelIn rs hst
      unfold encodeUpgradePolicy at hval
      rw [UpgradePolicyPub.unpack_pack x.1 x.2] at hval
      exact hval)
    (fun x hx => upgradePolicy_eval_complete x.1 hx)

/-- The compiled circuit has fewer than 50 `WordAnd` rows and no `IntMul` row. -/
theorem upgradePolicy_circuit_under_50_rows :
    (SemReg.compile upgradePolicySrc).circuit.andRows.length < 50 ∧
    (SemReg.compile upgradePolicySrc).circuit.mulRows.length = 0 := by
  rw [show upgradePolicySrc = ⟨0, "futamura_upgrade_policy", 2, upgradePolicyOps1 ++ upgradePolicyOps2, 50, 0, 0⟩
    from by rw [← upgradePolicySrc_ops_eq]; rfl]
  decide +kernel

/-! ## Refusals -/

/-- The table that refuses every call has no accepting run. -/
theorem tooth_upgradePolicy_deadCode_traps (maxB : BitVec 64) (wit fuelIn : BitVec 64)
    (rs : List Reply) :
    let deadPub := UpgradePolicyPub.pack
      { onSpend := 0#64, onExpire := 0#64, onSpendN := 0#64, onExpired := 0#64, maxBatch := maxB }
    (evalSrc upgradePolicySrc deadPub wit fuelIn [] rs).status ≠ 0#64 := by
  intro deadPub hok
  obtain ⟨_, hval, _⟩ := upgradePolicy_eval_sound deadPub wit fuelIn rs hok
  have hs : (UpgradePolicyPub.unpack deadPub).onSpend = 0#64 := by
    simp [deadPub, UpgradePolicyPub.unpack_pack_masked, bitMask64]
  have hs2 := hval.2.1
  rw [hs] at hs2
  exact absurd hs2 (by decide)

/-- The table that spends after expiry has no accepting run. -/
theorem tooth_upgradePolicy_badCode_traps (maxB : BitVec 64) (wit fuelIn : BitVec 64)
    (rs : List Reply) :
    let badPub := UpgradePolicyPub.pack
      { onSpend := 2#64, onExpire := 1#64, onSpendN := 3#64, onExpired := 2#64, maxBatch := maxB }
    (evalSrc upgradePolicySrc badPub wit fuelIn [] rs).status ≠ 0#64 := by
  intro badPub hok
  obtain ⟨_, hval, _⟩ := upgradePolicy_eval_sound badPub wit fuelIn rs hok
  have hx : (UpgradePolicyPub.unpack badPub).onExpired = 2#64 := by
    simp [badPub, UpgradePolicyPub.unpack_pack_masked, bitMask64]
  have hx0 := hval.2.2.2.2.1
  rw [hx] at hx0
  exact absurd hx0 (by decide)

/-- A policy word with a nonzero reserved bit has no accepting run. -/
theorem tooth_upgradePolicy_bad_padding_traps (wit fuelIn : BitVec 64) (rs : List Reply) :
    let validPacked := UpgradePolicyPub.pack
      { onSpend := 2#64, onExpire := 1#64, onSpendN := 3#64, onExpired := 0#64, maxBatch := 64#64 }
    let corrupted := validPacked ||| (1#64 <<< 48)
    (evalSrc upgradePolicySrc corrupted wit fuelIn [] rs).status ≠ 0#64 := by
  intro validPacked corrupted hok
  obtain ⟨hpad, _, _⟩ := upgradePolicy_eval_sound corrupted wit fuelIn rs hok
  unfold UpgradePolicyPub.padOk at hpad
  exact absurd hpad (by decide)

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.CompiledSemPred.ofSemM
  PanZk.ZkLean.ProofCompiler.upgradePolicy_implies_floorStatement
  PanZk.ZkLean.ProofCompiler.upgradePolicy_eval_sound
  PanZk.ZkLean.ProofCompiler.upgradePolicy_eval_complete
  PanZk.ZkLean.ProofCompiler.upgradePolicyCompiledPred
  PanZk.ZkLean.ProofCompiler.upgradePolicy_circuit_under_50_rows
  PanZk.ZkLean.ProofCompiler.tooth_upgradePolicy_deadCode_traps
  PanZk.ZkLean.ProofCompiler.tooth_upgradePolicy_badCode_traps
  PanZk.ZkLean.ProofCompiler.tooth_upgradePolicy_bad_padding_traps
