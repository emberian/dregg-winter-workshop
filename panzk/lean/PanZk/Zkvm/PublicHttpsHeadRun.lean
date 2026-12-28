-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsHeadStep
import PanZk.Zkvm.PublicHttpsHeadMatch

/-! # Executing one lane of the installed HTTP head reader

The only call is the adjacent lane of the same region. Its contract covers
arbitrary carries so it applies at the next byte, including mid-field. -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Head

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (bwp_loopW vs)
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (ascii isPrint isTchar)

set_option autoImplicit false
set_option maxRecDepth 32768

private theorem notBit (x : Word) : (~~~x).getLsbD 0 = !x.getLsbD 0 := by simp

private theorem token (b : Word) :
    ((48 ≤ b.toNat ∧ b.toNat ≤ 57 ∨ 65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
     (94 ≤ b.toNat ∧ b.toNat ≤ 122 ∨
      (((b = 33#64 ∨ 35 ≤ b.toNat ∧ b.toNat ≤ 39) ∨ (b = 42#64 ∨ b = 43#64)) ∨
       ((b = 45#64 ∨ b = 46#64) ∨ (b = 124#64 ∨ b = 126#64))))) ↔ isTchar b.toNat = true := by
  simp only [isTchar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, or_assoc]

/- Each simple operation contributes an output bound and a proof that
the wire count did not decrease. Chain those local inequalities directly
instead of asking omega to reprocess all the word equalities at each use. -/
open Lean Meta Elab Tactic in
local elab "head_wire" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``LT.lt 4 do throwError "expected a wire bound"
  let lhs := goal.appFn!.appArg!.consumeMData
  let rhs := goal.appArg!.consumeMData
  let mut bound := lhs
  let mut proof : Option Expr := none
  for d in ← getLCtx do
    let t := d.type.consumeMData
    let strict := t.isAppOfArity ``LT.lt 4
    unless strict || t.isAppOfArity ``LE.le 4 do continue
    unless t.appFn!.appArg!.consumeMData == bound do continue
    let up := t.appArg!.consumeMData
    if let some h := proof then
      let rule := if strict then ``Nat.lt_trans else ``Nat.lt_of_lt_of_le
      proof := some (mkApp5 (mkConst rule) lhs bound up h d.toExpr)
    else
      unless strict do continue
      proof := some d.toExpr
    bound := up
    if bound == rhs then
      closeMainGoalUsing `head_wire fun _ _ => pure proof.get!
      return
  throwError "missing bound for {lhs} below {rhs}"

open Lean Meta Elab Tactic in
local elab "head_op" o:ident h:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let m := tgt.getAppArgs[9]!.consumeMData.headBeta
  let op := m.getAppArgs[4]!.consumeMData.getAppFn.constName?
  let term : TSyntax `term ← match op with
    | some ``constW => `(wp_constW _)
    | some ``leW => `(wp_leW (by head_wire) (by head_wire))
    | some ``eqW => `(wp_eqW (by head_wire) (by head_wire))
    | some ``andW => `(wp_andW (by head_wire) (by head_wire))
    | some ``orW => `(wp_orW (by head_wire) (by head_wire))
    | some ``notW => `(wp_notW (by head_wire))
    | some ``neZeroW => `(wp_neZeroW (by head_wire))
    | some ``addKW => `(wp_addKW (by head_wire))
    | some ``addW => `(wp_addW (by head_wire) (by head_wire))
    | some ``subW => `(wp_subW (by head_wire) (by head_wire))
    | some ``shlW => `(wp_shlW (by head_wire))
    | some ``muxW => `(wp_muxW (by head_wire) (by head_wire) (by head_wire))
    | _ => throwError "unexpected head operation {op}"
  evalTactic (← `(tactic| refine (SemBWP.of_semWP $term).step ?_))
  evalTactic (← `(tactic| intro $o _ _ _ ⟨_, _, _, $h⟩))

set_option maxHeartbeats 16000000 in
theorem run_satisfies {big : SemBook} {sp : SpongeRel} {K : BookContracts big}
    (hk : K ridHttpHead = runC) :
    RegionSatisfiesContract big sp K (SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg) := by
  refine regionSatisfiesContract_of_bwp big sp K ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg ?_
  intro mem pos len cs _ V es hpos hlen hc
  rw [hk]
  unfold httpHeadProg lit
  mstep posW h_posW
  mstep lenW h_lenW
  mstep base h_base
  mstep phase h_phase
  mstep col h_col
  mstep cl h_cl
  mstep val h_val
  mstep saw h_saw
  mstep te h_te
  head_op zero h_zero
  head_op one h_one
  head_op two h_two
  head_op three h_three
  head_op four h_four
  head_op five h_five
  head_op six h_six
  head_op seven h_seven
  head_op eight h_eight
  mstep check hroom
  refine (readStreamByte_bwp (by head_wire) (by head_wire)).step ?_
  intro b _ _ _ ⟨_, _, hb⟩
  replace hb := hb rfl
  head_op inc h_inc
  head_op kA h_kA
  head_op geA h_geA
  head_op kZ h_kZ
  head_op leZ h_leZ
  head_op upper h_upper
  head_op plus h_plus
  head_op lower h_lower
  head_op kCR h_kCR
  head_op cr h_cr
  head_op kLF h_kLF
  head_op lf h_lf
  head_op kColon h_kColon
  head_op colon h_colon
  head_op kSp h_kSp
  head_op space h_space
  head_op k32 h_k32
  head_op prLo h_prLo
  head_op k126 h_k126
  head_op prHi h_prHi
  head_op pr h_pr
  head_op k48 h_k48
  head_op digLo h_digLo
  head_op k57 h_k57
  head_op digHi h_digHi
  head_op dig h_dig
  head_op kz h_kz
  head_op zd h_zd
  head_op k94 h_k94
  head_op lo94 h_lo94
  head_op k122 h_k122
  head_op hi122 h_hi122
  head_op letters h_letters
  head_op k35 h_k35
  head_op lo35 h_lo35
  head_op k39 h_k39
  head_op hi39 h_hi39
  head_op sym h_sym
  head_op k33 h_k33
  head_op eq33 h_eq33
  head_op or33 h_or33
  head_op k42 h_k42
  head_op eq42 h_eq42
  head_op k43 h_k43
  head_op eq43 h_eq43
  head_op or42 h_or42
  head_op firstSym h_firstSym
  head_op k45 h_k45
  head_op eq45 h_eq45
  head_op k46 h_k46
  head_op eq46 h_eq46
  head_op or45 h_or45
  head_op k124 h_k124
  head_op eq124 h_eq124
  head_op kt h_kt
  head_op eq126 h_eq126
  head_op or124 h_or124
  head_op lastSym h_lastSym
  head_op other h_other
  head_op digitUpper h_digitUpper
  head_op lowerOther h_lowerOther
  head_op tchar h_tchar
  head_op p0 h_p0
  head_op p1 h_p1
  head_op p2 h_p2
  head_op p3 h_p3
  head_op p4 h_p4
  head_op p5 h_p5
  head_op p6 h_p6
  head_op p7 h_p7
  head_op p8 h_p8
  refine (byteMatchesStr_bwp (by head_wire) (by head_wire) (by decide +kernel) (by decide +kernel)).step ?_
  intro pref _ _ _ ⟨_, _, h_pref⟩
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gPref⟩
  head_op k12 h_k12
  head_op at12 h_at12
  head_op next0 h_next0
  head_op ok1 h_ok1
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gReason⟩
  head_op next1 h_next1
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gLf⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by head_wire))).step ?_
  intro col0 _ _ _ ⟨_, _, _, h_col0⟩
  head_op lastLine h_lastLine
  head_op nonlast h_nonlast
  head_op body h_body
  head_op valid h_valid
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gName⟩
  refine (byteMatchesStr_bwp (by head_wire) (by head_wire) (by decide +kernel) (by decide +kernel)).step ?_
  intro clByte _ _ _ ⟨_, _, h_clByte⟩
  refine (byteMatchesStr_bwp (by head_wire) (by head_wire) (by decide +kernel) (by decide +kernel)).step ?_
  intro teByte _ _ _ ⟨_, _, h_teByte⟩
  head_op clOn h_clOn
  head_op teOn h_teOn
  head_op k14 h_k14
  head_op at14 h_at14
  head_op clHit h_clHit
  head_op k17 h_k17
  head_op at17 h_at17
  head_op teHit h_teHit
  head_op atColon h_atColon
  head_op nonempty h_nonempty
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gNonempty⟩
  head_op bad h_bad
  refine (SemBWP.of_semWP (wp_trapWhenW (by head_wire))).step ?_
  intro _ _ _ _ ⟨_, _, trap⟩
  have gNoTE := Bool.eq_false_iff.mp (trap rfl)
  head_op found h_found
  refine (SemBWP.of_semWP (wp_isZeroW (by head_wire))).step ?_
  intro saw0 _ _ _ ⟨_, _, _, h_saw0⟩
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gFresh⟩
  head_op clNext h_clNext
  head_op teNext h_teNext
  head_op colonPhase h_colonPhase
  head_op inName h_inName
  head_op next3 h_next3
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gSpace7⟩
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gSpace8⟩
  head_op sawOne h_sawOne
  head_op sawZero h_sawZero
  head_op sawPos h_sawPos
  head_op sawDone h_sawDone
  head_op digitCR h_digitCR
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gDigits⟩
  head_op addDigit h_addDigit
  head_op canDig h_canDig
  head_op digOk h_digOk
  head_op valid4 h_valid4
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gCanonical⟩
  head_op cl2 h_cl2
  head_op cl8 h_cl8
  head_op cl10 h_cl10
  head_op sub48 h_sub48
  head_op d h_d
  head_op newVal h_newVal
  head_op limit h_limit
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by head_wire) (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gSmall⟩
  head_op next4 h_next4
  head_op ok5 h_ok5
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gValue⟩
  head_op next5 h_next5
  refine bwp_withGuard_bind (by head_wire) fun _ _ _ _ _ => ?_
  mstep checkLF gLast
  mstep checkDone gSaw
  head_op total h_total
  refine (SemBWP.of_semWP (wp_requireEqW (by head_wire) (by head_wire))).weaken ?_
  intro _ _ _ _ ⟨_, _, gTotal⟩
  head_op q4 h_q4
  head_op q8 h_q8
  head_op q7 h_q7
  head_op q3 h_q3
  head_op q2 h_q2
  head_op q1 h_q1
  head_op phaseNext h_phaseNext
  head_op col1 h_col1
  head_op col3 h_col3
  head_op colM h_colM
  head_op colNext h_colNext
  head_op mc h_mc
  head_op mc3 h_mc3
  head_op clOut h_clOut
  head_op mt h_mt
  head_op mt3 h_mt3
  head_op teOut h_teOut
  head_op vd h_vd
  head_op valOut h_valOut
  head_op firstTag h_firstTag
  head_op tag h_tag
  head_op sd h_sd
  head_op sawOut h_sawOut
  head_op more h_more
  refine (bwp_loopW (region := 27#64) (by head_wire) (by head_wire) (by head_wire) (by head_wire)
    (by
      repeat first
      | exact fun _ h => absurd h List.not_mem_nil
      | refine List.forall_mem_cons.2 ⟨by head_wire, ?_⟩) rfl).weaken ?_
  intro out _ _ _ ⟨stop, next⟩
  have hbase : V base.id = cs.getD 0 0#64 := h_base.trans (hc 0 (by decide))
  have hp : V posW.id = pos := h_posW.trans hpos
  have hl : V lenW.id = len := h_lenW.trans hlen
  have ph : V phase.id = cs.getD 1 0#64 := h_phase.trans (hc 1 (by decide))
  -- The index equations for carryInW reduce the reads to V (2 + i).
  have c0 := hc 0 (by decide)
  have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide)
  have c3 := hc 3 (by decide)
  have c4 := hc 4 (by decide)
  have c5 := hc 5 (by decide)
  have c6 := hc 6 (by decide)
  rw [hbase, hp] at hb
  have moreBit : (V more.id).getLsbD 0 = !decide ((unpack cs).phase = 6#64) := by
    rw [h_more, notBit, h_p6, ph, h_six, maskOf_getLsbD_zero]
    rfl
  rw [moreBit, h_inc, hp, h_one] at stop
  rw [moreBit, h_inc, hp, h_one, hl] at next
  refine Run.step hb ?_ ?_ (fun h => stop (by simp [h]))
  · clear hb h_posW h_lenW h_phase h_base h_col h_cl h_te h_val h_saw hc
    simp only [*, BitVec.getLsbD_and, BitVec.getLsbD_or, notBit, maskOf_getLsbD_zero,
      Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, token]
      at hroom gPref gReason gLf gName gNonempty gNoTE gFresh gSpace7 gSpace8 gDigits
         gCanonical gSmall gValue gLast gSaw gTotal
    refine ⟨hroom, gPref, ?_, gLf, gName, gNonempty, gNoTE, gFresh, gSpace7, gSpace8,
      gDigits, gCanonical, gSmall, ?_, gLast, gSaw, gTotal⟩
    · simp only [isPrint, Bool.and_eq_true, decide_eq_true_eq]
      exact gReason
    · simp only [isPrint, Bool.and_eq_true, decide_eq_true_eq]
      exact gValue
  · intro more'
    obtain ⟨_, _, call⟩ := next (by simp [more'])
    have child := call rfl
    change K ridHttpHead mem (pos + 1#64) len _ (V out.id) at child
    rw [hk] at child
    clear hb h_posW h_lenW h_phase h_base h_col h_cl h_te h_val h_saw hc
    simp only [vs, List.map_cons, List.map_nil, *, BitVec.getLsbD_and, notBit,
      maskOf_getLsbD_zero, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, decide_eq_true_eq] at child
    exact child

#assert_std_axioms run_satisfies

/-- Only calls to the installed head region are needed for the induction. -/
theorem book_run {big : SemBook} {cell : Nat} {sp : SpongeRel}
    (hb : HasPublicHttps big cell) {mem : Heap} {r : SRec}
    (hd : BookSem big mem sp r) (hr : r.region = 27#64) (ok : r.status = 0#64) :
    runC mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts big := fun i =>
    if i = ridHttpHead then runC else fun _ _ _ _ _ => True
  have sat := run_satisfies (big := big) (sp := sp) (K := K) rfl
  revert hr ok
  induction hd with
  | mk r calls runs children ih =>
    intro hr ok
    obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
    have eq := hb.onlyHttpHead src hm (by rw [← BitVec.toNat_ofNat (w := 64), hi, hr]; rfl)
    subst src
    rw [← ret]
    have reg := sat mem r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans ok)
    rw [regionC_id] at reg
    apply reg
    intro qr hqr
    refine ⟨env _ hqr, fun child he status => ?_⟩
    by_cases c : child.region.toNat = ridHttpHead
    · rw [c]
      exact ih child (by rw [← hf]; exact List.mem_filterMap.mpr ⟨qr, hqr, he⟩)
        (BitVec.eq_of_toNat_eq c) status
    · simp [K, c]

#assert_std_axioms book_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Head
