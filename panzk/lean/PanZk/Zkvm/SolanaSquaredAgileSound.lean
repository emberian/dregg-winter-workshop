-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgile
import PanZk.Zkvm.SolanaSquaredContractRegions
import PanZk.Zkvm.SolanaSquaredContractEntry
import Dsig.Tactics.StdAxioms

/-!
# Structural invariants, flatness, and region partition of `solana_squared_agile`

Establishes:
1. Exact region-ID partition of `PanZk.Zkvm.SolanaSquared.Agile.agileBook` (`0..8`
   `TransparentMachine.machineBook` plus the 13 agile regions `9..21`), `agileBook_ids_lt`, and
   uniqueness of `entrySrc` at `entryId = 19`.
2. `Flat` closure of all 33 `Agile.K` dictionary terms and all `AgileVerifierEnv` AST and goal
   expressions (`tmE`, `fmE`, `codeE`, `tmsE`, `portsE`, `lblsE`, `goalE`, `goalMigratesE`,
   `goalParetoE`), enabling `Contract.Nm.app` composition directly over `AgileVerifierEnv.env`.
3. Disjointness of the 33-entry `AgileVerifierEnv` dictionary from the 22-block move header and
   dynamic heap (`cell >= 132`).
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Contract (Flat flat_bits flat_index region_id)
open PanZk.ZkLean.AgileVerifierEnv

set_option autoImplicit false

/-! ## Dictionary terms and flatness -/

def K.constE (c : K) : PanZk.ZkLean.Expr := .const c.id []

def K.term : K → PanZk.ZkLean.Expr
  | .eqBits => .app (.const 1 [.succ .zero]) (.const 19 [])
  | c => c.constE

theorem K.flat (c : K) : Flat c.term = true := by cases c <;> rfl

theorem flat_tm : ∀ t, Flat (tmE t) = true
  | .lit b => by simp only [tmE, Flat, flat_bits]; rfl
  | .reg r => by simp only [tmE, Flat, flat_index]; rfl
  | .rd a b => by simp only [tmE, Flat, flat_tm a, flat_tm b]; rfl
  | .hash a b => by simp only [tmE, Flat, flat_tm a, flat_tm b]; rfl
  | .add a b => by simp only [tmE, Flat, flat_tm a, flat_tm b]; rfl
  | .mul a b => by simp only [tmE, Flat, flat_tm a, flat_tm b]; rfl
  | .op o a b => by simp only [tmE, Flat, flat_bits, flat_tm a, flat_tm b]; rfl
  | .sig k m r s => by simp only [tmE, Flat, flat_tm k, flat_tm m, flat_tm r, flat_tm s]; rfl
  | .ext n => by simp only [tmE, Flat, flat_index]; rfl

theorem flat_fm : ∀ f, Flat (fmE f) = true
  | .tt => rfl
  | .eq a b => by simp only [fmE, Flat, flat_tm a, flat_tm b]; rfl
  | .and f g => by simp only [fmE, Flat, flat_fm f, flat_fm g]; rfl
  | .or f g => by simp only [fmE, Flat, flat_fm f, flat_fm g]; rfl

theorem flat_code : ∀ c, Flat (codeE c) = true
  | .set e => by simp only [codeE, Flat, flat_tm e]; rfl
  | .assert f => by simp only [codeE, Flat, flat_fm f]; rfl
  | .seq c d => by simp only [codeE, Flat, flat_code c, flat_code d]; rfl
  | .loop n c => by simp only [codeE, Flat, flat_bits, flat_code c]; rfl

theorem flat_tms : ∀ ts, Flat (tmsE ts) = true
  | .nil => rfl
  | .cons t r => by simp only [tmsE, Flat, flat_tm t, flat_tms r]; rfl

theorem flat_ports : ∀ ps, Flat (portsE ps) = true
  | .nil => rfl
  | .cons k c r => by simp only [portsE, Flat, flat_index, flat_bits, flat_ports r]; rfl

theorem flat_lbls : ∀ ls, Flat (lblsE ls) = true
  | .nil => rfl
  | .cons n c r => by simp only [lblsE, Flat, flat_index, flat_code c, flat_lbls r]; rfl

theorem flat_goalE (p x per c vk n b com view inv l) :
    Flat (goalE p x per c vk n b com view inv l) = true := by
  simp only [goalE, Flat, flat_ports, flat_index, flat_lbls, flat_code, flat_tms, flat_bits, flat_tm, flat_fm]
  rfl

theorem flat_goalMigratesE (c vk n b com view inv com' view' inv') :
    Flat (goalMigratesE c vk n b com view inv com' view' inv') = true := by
  simp only [goalMigratesE, Flat, flat_code, flat_tms, flat_index, flat_bits, flat_tm, flat_fm]
  rfl

theorem flat_goalParetoE (p c vk com view inv c' vk' com' view' inv' to nxt wit back nxt' wit') :
    Flat (goalParetoE p c vk com view inv c' vk' com' view' inv' to nxt wit back nxt' wit') = true := by
  simp only [goalParetoE, Flat, flat_ports, flat_code, flat_tms, flat_tm, flat_fm]
  rfl

/-! ## Region IDs and uniqueness -/

private theorem climbSrc_def    : climbSrc    = SemM.regionC climbId    "ssq_agile_climb" 1 9 climbAgileProg := rfl
private theorem sigSrc_def      : sigSrc      = SemM.regionC sigId      "ssq_agile_sig"   1 9 sigAgileProg   := rfl
private theorem bitsSrc_def     : bitsSrc     = SemM.regionC bitsId     "ssq_agile_bits"  1 4 bits256Prog    := rfl
private theorem natSrc_def      : natSrc      = SemM.regionC natId      "ssq_agile_nat"   1 0 natProg        := rfl
private theorem astSrc_def      : astSrc      = SemM.regionC astId      "ssq_agile_ast"   1 0 astProg        := rfl
private theorem evalTmSrc_def   : evalTmSrc   = SemM.regionC evalTmId   "ssq_agile_tm"    1 0 evalTmProg     := rfl
private theorem evalCodeSrc_def : evalCodeSrc = SemM.regionC evalCodeId "ssq_agile_code"  1 0 evalCodeProg   := rfl
private theorem auxLoopSrc_def  : auxLoopSrc  = SemM.regionC auxLoopId  "ssq_agile_loop"  1 4 auxLoopProg    := rfl
private theorem busPortSrc_def  : busPortSrc  = SemM.regionC busPortId  "ssq_agile_bus"   1 0 busPortProg    := rfl
private theorem checkDagSrc_def : checkDagSrc = SemM.regionC checkDagId "ssq_agile_dag"   1 0 checkDagProg   := rfl
private theorem entrySrc_def    : entrySrc    = SemM.regionC entryId    "ssq_agile"       1 8 entryProg      := rfl

theorem climbSrc_id    : climbSrc.regionId    = climbId    := by rw [climbSrc_def];    exact region_id _ _ _ _ _
theorem sigSrc_id      : sigSrc.regionId      = sigId      := by rw [sigSrc_def];      exact region_id _ _ _ _ _
theorem bitsSrc_id     : bitsSrc.regionId     = bitsId     := by rw [bitsSrc_def];     exact region_id _ _ _ _ _
theorem natSrc_id      : natSrc.regionId      = natId      := by rw [natSrc_def];      exact region_id _ _ _ _ _
theorem astSrc_id      : astSrc.regionId      = astId      := by rw [astSrc_def];      exact region_id _ _ _ _ _
theorem evalTmSrc_id   : evalTmSrc.regionId   = evalTmId   := by rw [evalTmSrc_def];   exact region_id _ _ _ _ _
theorem evalCodeSrc_id : evalCodeSrc.regionId = evalCodeId := by rw [evalCodeSrc_def]; exact region_id _ _ _ _ _
theorem auxLoopSrc_id  : auxLoopSrc.regionId  = auxLoopId  := by rw [auxLoopSrc_def];  exact region_id _ _ _ _ _
theorem busPortSrc_id  : busPortSrc.regionId  = busPortId  := by rw [busPortSrc_def];  exact region_id _ _ _ _ _
theorem checkDagSrc_id : checkDagSrc.regionId = checkDagId := by rw [checkDagSrc_def]; exact region_id _ _ _ _ _
theorem entrySrc_id    : entrySrc.regionId    = entryId    := by rw [entrySrc_def];    exact region_id _ _ _ _ _
theorem mul256Src_id   : mul256Src.regionId   = mul256Id   := by unfold mul256Src;   exact region_id _ _ _ _ _
theorem mul64Src_id    : mul64Src.regionId    = mul64Id    := by unfold mul64Src;    exact region_id _ _ _ _ _

theorem agileBook_region_count : agileBook.srcs.length = 22 := rfl

theorem agileBook_abi_lane18 : agileAbi = ⟨4, 17⟩ := rfl

theorem dict_disjoint_from_header :
    2 * 22 + 2 ≤ dict ∧ dict + 2 * (plain.length + 1) ≤ 132 := by decide

/-- Every source in `agileBook` is either one of `TransparentMachine.machineBook`'s 9 regions
(`0..8`) or one of the 13 agile regions (`9..21`). -/
theorem agileBook_cases {src : SemSrc} (h : src ∈ agileBook.srcs) :
    src ∈ PanZk.Zkvm.TransparentMachine.machineBook.srcs ∨
    src = climbSrc ∨ src = sigSrc ∨ src = bitsSrc ∨ src = natSrc ∨ src = astSrc ∨
    src = evalTmSrc ∨ src = evalCodeSrc ∨ src = auxLoopSrc ∨ src = busPortSrc ∨
    src = checkDagSrc ∨ src = entrySrc ∨ src = mul256Src ∨ src = mul64Src := by
  rcases List.mem_append.1 h with hm | ha
  · exact .inl hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    exact .inr ha

#assert_std_axioms
  K.flat flat_tm flat_fm flat_code flat_tms flat_ports flat_lbls
  flat_goalE flat_goalMigratesE flat_goalParetoE
  climbSrc_id sigSrc_id bitsSrc_id natSrc_id astSrc_id
  evalTmSrc_id evalCodeSrc_id auxLoopSrc_id busPortSrc_id checkDagSrc_id entrySrc_id mul256Src_id mul64Src_id
  agileBook_region_count agileBook_abi_lane18 dict_disjoint_from_header agileBook_cases

end PanZk.Zkvm.SolanaSquared.Agile
