import PanZk.ZkLean.ReflectiveTacticLratFarkas
import PanZk.ZkLean.ReflectiveTacticPacCc

/-!
# `PanZk.ZkLean.ReflectiveTacticReceipt`: what a receipt of the tactic book says

A receiver holds a problem (`TacticProblem`): a CNF, a linear system, polynomials, or a term DAG with
hypotheses. `TacticProblem.statement` lays it out as header words and cells, and
`TacticStatement.digest` hashes them. The two theorems about the emitted book are

* `reflectiveReceipt_sound`: an accepted run from the entry region (`R_0`) whose public request
  header is the problem's and whose settled root is the problem's digest establishes the problem's
  conclusion (`TacticProblem.Holds`);
* `reflectiveExport_sound`: the same for a run with export, when the settled root is the one of a
  port commitment that opens to the proposition carrying the problem's digest,

each up to a collision between two distinct blocks among those the run queried and those the
receiver hashed. `lratReceipt_unsat`, `farkasReceipt_unsat`, `pacReceipt_mem`, `crtReceipt_point` and
`ccReceipt_equiv` spell the conclusion out per family.

The steps: `stmtFold_sound` (`R_12`), `stmtDigest_sound` (`R_15`), `busExport_sound` (`R_11`) and
`reflectiveRoot_sound` (`R_0`) say what each region computes; `stmtDigest_binds` and `predHash_inj`
that the hashes determine their inputs; `checker_holds` connects the decoded problem to the theorem
of its checking region. `PanZk.ZkLean.ReflectiveTacticReceiptExamples` evaluates concrete runs.
-/

namespace PanZk.ZkLean.ReflectiveTacticBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP (Heap SpongeRel SemBWP EnvLogOk)
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false

/-! ## 1. A region of the book under any invariant of its calls -/

/-- `SemBWP` over a region gives a statement about `evalSrc` of the region, for any call invariant. -/
theorem evalSrc_bwpC {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (hcs : cs.length = ncarry) (rs : List Reply)
    (Spec : BitVec 64 → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge CallOk V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun w _ _ => Spec (V w.id)))
    (hst : (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).log,
      EnvLogOk mem sponge CallOk qr) :
    Spec (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).ret :=
  (SemM.evalSrcC_wp regionId name cost ncarry prog a0 a1 fuelIn cs hcs rs
    (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge CallOk qr) → Spec ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF =>
      (hwp V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
    hst).2 hlog

theorem envLogOk_of_book {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {log : List (Query × Reply)} (hrep : ∀ q ∈ log, ReplyOk mem sponge q)
    (hcall : ∀ c ∈ log.filterMap callRec, CallOk c) :
    ∀ qr ∈ log, EnvLogOk mem sponge CallOk qr :=
  fun qr hqr => ⟨hrep qr hqr, fun c hc => hcall c (List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩

/-- What the replies say to `SemBWP` includes what they say to `SemWPLog`. -/
theorem SemBWP.ofLog {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {α : Type} {m : SemM α} {Post : α → Nat → ESt → Prop}
    (h : SemWPLog mem CallOk V g gVal n es m Post) : SemBWP mem sponge CallOk V g gVal n es m Post :=
  ⟨fun hlen hg hgVal hAg hSt hLog => h.hold hlen hg hgVal hAg hSt
    (logOk_of_book (sponge := sponge) (fun q hq => (hLog q hq).1)
      (fun c hc => by obtain ⟨qr, hqr, hcr⟩ := List.mem_filterMap.mp hc; exact (hLog qr hqr).2 c hcr))⟩

/-- Split a rule's conjunction into anonymous hypotheses. -/
macro "sem_hash_open " h:ident : tactic =>
  `(tactic| repeat' (first
    | obtain ⟨_, _, _, _, _, _, _⟩ := $h | obtain ⟨_, _, _, _, _, _⟩ := $h | obtain ⟨_, _, _, _, _⟩ := $h
    | obtain ⟨_, _, _, _⟩ := $h | obtain ⟨_, _, _⟩ := $h | obtain ⟨_, _⟩ := $h))

section HashVcgen
open Lean Meta Elab Tactic

/-- One symbolic step of a `SemBWP` goal for the operations of `R_11`, `R_12` and `R_15`: the
`SemWPLog` rules through `SemBWP.ofLog`, and the hash rules, which read the sponge. -/
elab "sem_hash_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "sem_hash_step: goal is not SemBWP"
  let m := ((tgt.getAppArgs)[9]!).consumeMData
  let w ← `(term| (by sem_wire_lt))
  let carry ← `(term| (by repeat (first | exact forall_mem_nil_lt | refine forall_mem_cons_lt (by sem_wire_lt) ?_)))
  let rule? (n : Name) : TacticM (Option (TSyntax `term)) := do
    if n == ``arg0W then return some (← `(term| SemBWP.of_semWP (wp_arg0W _ $w)))
    else if n == ``arg1W then return some (← `(term| SemBWP.of_semWP (wp_arg1W _ $w)))
    else if n == ``carryInW then return some (← `(term| SemBWP.of_semWP (wp_carryInW _ _ $w)))
    else if n == ``constW then return some (← `(term| SemBWP.of_semWP (wp_constW _)))
    else if n == ``xorW then return some (← `(term| SemBWP.of_semWP (wp_xorW $w $w)))
    else if n == ``orW then return some (← `(term| SemBWP.of_semWP (wp_orW $w $w)))
    else if n == ``notW then return some (← `(term| SemBWP.of_semWP (wp_notW $w)))
    else if n == ``shlW then return some (← `(term| SemBWP.of_semWP (wp_shlW $w)))
    else if n == ``addW then return some (← `(term| SemBWP.of_semWP (wp_addW $w $w)))
    else if n == ``addKW then return some (← `(term| SemBWP.of_semWP (wp_addKW $w)))
    else if n == ``ltW then return some (← `(term| SemBWP.of_semWP (wp_ltW $w $w)))
    else if n == ``muxW then return some (← `(term| SemBWP.of_semWP (wp_muxW $w $w $w)))
    else if n == ``requireEqW then return some (← `(term| SemBWP.of_semWP (wp_requireEqW $w $w)))
    else if n == ``requireLtW then return some (← `(term| SemBWP.of_semWP (wp_requireLtW $w $w)))
    else if n == ``pack32W then return some (← `(term| SemBWP.ofLog (wpL_pack32W $w $w)))
    else if n == ``split32W then return some (← `(term| SemBWP.ofLog (wpL_split32W $w)))
    else if n == ``consReadW then return some (← `(term| SemBWP.ofLog (wpL_consReadW $w)))
    else if n == ``callW then return some (← `(term| SemBWP.ofLog (wpL_call_generic (adj := false) $w $w $w $carry)))
    else if n == ``callNextW then return some (← `(term| SemBWP.ofLog (wpL_call_generic (adj := true) $w $w $w $carry)))
    else if n == ``hash8W then return some (← `(term| PanZk.Zkvm.SemBookWP.bwp_hash8W $w $w $w $w $w $w $w $w))
    else if n == ``hashReadW then return some (← `(term| PanZk.Zkvm.SemBookWP.bwp_hashReadW $w))
    else if n == ``hashAllocW then return some (← `(term| PanZk.Zkvm.SemBookWP.bwp_hashAllocW $w $w $w $w))
    else return none
  if m.isLet then evalTactic (← `(tactic| dsimp only)); return
  if m.isAppOfArity ``Bind.bind 6 then
    let hd := ((m.getAppArgs)[4]!).consumeMData
    if hd.isLet then evalTactic (← `(tactic| dsimp only)); return
    let some n := hd.getAppFn.constName? | throwError "sem_hash_step: head"
    if n == ``Bind.bind then evalTactic (← `(tactic| rw [sem_bind_assoc]))
    else if n == ``Pure.pure then evalTactic (← `(tactic| (rw [sem_pure_bind]; try dsimp only)))
    else if n == ``withGuard then
      evalTactic (← `(tactic| refine PanZk.Zkvm.SemBookWP.bwp_withGuard_bind $w (fun _ _ _ _ _ => ?_)))
    else
      let some r ← rule? n | throwError "sem_hash_step: no rule for {n}"
      if n == ``hash8W || n == ``hashReadW then
        evalTactic (← `(tactic| (refine ($r).step ?_; intro ⟨_, _, _, _⟩ _ _ _ __h; dsimp only at __h ⊢; sem_hash_open __h)))
      else if n == ``split32W || n == ``consReadW then
        evalTactic (← `(tactic| (refine ($r).step ?_; intro ⟨_, _⟩ _ _ _ __h; dsimp only at __h ⊢; sem_hash_open __h)))
      else
        evalTactic (← `(tactic| (refine ($r).step ?_; intro _ _ _ _ __h; sem_hash_open __h)))
  else
    let some n := m.getAppFn.constName? | throwError "sem_hash_step: tail"
    if n == ``Pure.pure then
      evalTactic (← `(tactic| refine PanZk.Zkvm.SemBookWP.SemBWP.pure (fun _ _ _ => ?_)))
    else if n == ``withGuard then
      evalTactic (← `(tactic| refine PanZk.Zkvm.SemBookWP.bwp_withGuard_tail $w (fun _ _ _ _ _ => ?_)))
    else
      let some r ← rule? n | throwError "sem_hash_step: no rule for {n}"
      evalTactic (← `(tactic| (refine ($r).weaken (fun _ _ _ _ __h => ?_); sem_hash_open __h)))

end HashVcgen

/-! ## 2. `R_12: stmt_fold` -/

/-- The block `R_12` absorbs for cell `k` of `N` cells `c` after the running value `a`. -/
def foldBlock (N : BitVec 64) (c : Nat → BitVec 64 × BitVec 64) (a : Hash256) (k : Nat) : Block64 :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2, (c k).1, (c k).2, BitVec.ofNat 64 k, N)

/-- The running value after the first `k` of `N` cells. -/
def foldCells (H : Sponge64) (N : BitVec 64) (c : Nat → BitVec 64 × BitVec 64) (a : Hash256) : Nat → Hash256
  | 0 => a
  | k + 1 => H (foldBlock N c (foldCells H N c a k) k)

set_option maxHeartbeats 1600000 in
theorem stmtFold_sound {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook mem (ScopedSemSponge H QRun) r)
    (hreg : r.region = 12#64) (hst : r.status = 0#64) :
    let base := extractField64 0 32 r.arg1
    let N := extractField64 32 32 r.arg1
    let c : Nat → BitVec 64 × BitVec 64 := fun k => mem (base + BitVec.ofNat 64 k)
    r.arg0.toNat < N.toNat → ∀ a : Hash256,
      (r.carry.getD 0 0#64, r.carry.getD 1 0#64, r.carry.getD 2 0#64, r.carry.getD 3 0#64) =
        foldCells H N c a r.arg0.toNat →
      readHash4 mem r.ret = foldCells H N c a N.toNat ∧
      ∀ k, r.arg0.toNat ≤ k → k < N.toNat → QRun (foldBlock N c (foldCells H N c a k) k) := by
  induction hbook with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨src, hsrc, hreg', hcl, rs, hret, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = stmtFoldSrc :=
      (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    intro hlt a ha
    let CallOk : SRec → Prop := fun c0 => c0.region = 12#64 → c0.status = 0#64 →
      let base := extractField64 0 32 c0.arg1
      let N := extractField64 32 32 c0.arg1
      let c : Nat → BitVec 64 × BitVec 64 := fun k => mem (base + BitVec.ofNat 64 k)
      c0.arg0.toNat < N.toNat → ∀ a : Hash256,
        (c0.carry.getD 0 0#64, c0.carry.getD 1 0#64, c0.carry.getD 2 0#64, c0.carry.getD 3 0#64) =
          foldCells H N c a c0.arg0.toNat →
        readHash4 mem c0.ret = foldCells H N c a N.toNat ∧
        ∀ k, c0.arg0.toNat ≤ k → k < N.toNat → QRun (foldBlock N c (foldCells H N c a k) k)
    let base := extractField64 0 32 r0.arg1
    let N := extractField64 32 32 r0.arg1
    let c : Nat → BitVec 64 × BitVec 64 := fun k => mem (base + BitVec.ofNat 64 k)
    let Spec : BitVec 64 → Prop := fun ret =>
      readHash4 mem ret = foldCells H N c a N.toNat ∧
      ∀ k, r0.arg0.toNat ≤ k → k < N.toNat → QRun (foldBlock N c (foldCells H N c a k) k)
    suffices hS : Spec (evalSrc stmtFoldSrc r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).ret from hret ▸ hS
    refine evalSrc_bwpC 12 "stmt_fold" 1 4 stmtFoldProg mem (ScopedSemSponge H QRun) CallOk
      r0.arg0 r0.arg1 r0.fuelIn r0.carry hcl rs Spec
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst)
      (envLogOk_of_book hrep (fun c hc => ih c (hcalls ▸ hc)))
    dsimp only [stmtFoldProg]
    try dsimp only [ifW, whenW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]
    repeat sem_hash_step
    have hc0 := hVc 0 (by decide)
    have hc1 := hVc 1 (by decide)
    have hc2 := hVc 2 (by decide)
    have hc3 := hVc 3 (by decide)
    sem_elim_wires
    have hcell : mem (extractField64 0 32 r0.arg1 + r0.arg0) = c r0.arg0.toNat := by
      show _ = mem (_ + BitVec.ofNat 64 r0.arg0.toNat)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hread := ‹true = true → _ = (mem (extractField64 0 32 r0.arg1 + r0.arg0)).1 ∧ _› rfl
    obtain ⟨hq, hh⟩ := scopedSemSponge_hash8 (‹true = true → ScopedSemSponge H QRun _› rfl)
    rw [hread.1, hread.2, hcell] at hq hh
    have hidx : BitVec.ofNat 64 r0.arg0.toNat = r0.arg0 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have ha' : (r0.carry.getD 0 0#64, r0.carry.getD 1 0#64, r0.carry.getD 2 0#64, r0.carry.getD 3 0#64) =
        foldCells H N c a r0.arg0.toNat := ha
    have hblk : foldBlock N c (foldCells H N c a r0.arg0.toNat) r0.arg0.toNat =
        (r0.carry.getD 0 0#64, r0.carry.getD 1 0#64, r0.carry.getD 2 0#64, r0.carry.getD 3 0#64,
          (c r0.arg0.toNat).1, (c r0.arg0.toNat).2, r0.arg0, N) := by
      rw [← ha', foldBlock, hidx]
    have hstep : _ = foldCells H N c a (r0.arg0.toNat + 1) := hh.trans (congrArg H hblk.symm)
    have hqk : QRun (foldBlock N c (foldCells H N c a r0.arg0.toNat) r0.arg0.toNat) := hblk ▸ hq
    have hN := N.isLt
    have hlt' : r0.arg0.toNat < N.toNat := hlt
    have hnext : (r0.arg0 + 1#64).toNat = r0.arg0.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : (r0.arg0 + 1#64).toNat < N.toNat
    · have hcall := ‹(r0.arg0 + 1#64).toNat < _ → ∃ _ _, CallOk _› hmore
      obtain ⟨_, _, hcall⟩ := hcall
      have hih := hcall rfl rfl hmore a (by
        show _ = foldCells H N c a (r0.arg0 + 1#64).toNat
        rw [hnext]; exact hstep)
      have hm : (r0.arg0 + 1#64).toNat < (extractField64 32 32 r0.arg1).toNat := hmore
      simp only [hm, ↓reduceIte]
      refine ⟨hih.1, fun k hk1 hk2 => ?_⟩
      by_cases hk : k = r0.arg0.toNat
      · exact hk ▸ hqk
      · exact hih.2 k (by show (r0.arg0 + 1#64).toNat ≤ k; omega) hk2
    · have hm : ¬ (r0.arg0 + 1#64).toNat < (extractField64 32 32 r0.arg1).toNat := hmore
      obtain ⟨hp0, hp1⟩ := ‹¬ (r0.arg0 + 1#64).toNat < _ → mem _ = _ ∧ mem _ = _› hm
      simp only [hm, ↓reduceIte]
      have hlast : N.toNat = r0.arg0.toNat + 1 := by omega
      refine ⟨(readHash4_of_alloc hp0 hp1).trans (hlast ▸ hstep), fun k hk1 hk2 => ?_⟩
      have hk : k = r0.arg0.toNat := by omega
      exact hk ▸ hqk

/-! ## 3. `R_15: stmt_digest` -/

/-- The first block of a statement digest. -/
def stmtInitBlock (mode sub N : BitVec 64) (hdr : Hash256) : Block64 :=
  (domReflStmt, mode, sub, N, hdr.1, hdr.2.1, hdr.2.2.1, hdr.2.2.2)

set_option maxHeartbeats 1600000 in
theorem stmtDigest_sound {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook mem (ScopedSemSponge H QRun) r)
    (hreg : r.region = 15#64) (hst : r.status = 0#64) :
    let N := (mem r.arg1).2
    let c : Nat → BitVec 64 × BitVec 64 := fun k => mem (2#64 + BitVec.ofNat 64 k)
    let b := stmtInitBlock (extractField64 0 32 r.arg0) (extractField64 32 32 r.arg0) N
      (r.carry.getD 0 0#64, r.carry.getD 1 0#64, r.carry.getD 2 0#64, r.carry.getD 3 0#64)
    (mem r.arg1).1 = 2#64 ∧ 0 < N.toNat ∧ QRun b ∧
      (∀ k < N.toNat, QRun (foldBlock N c (foldCells H N c (H b) k) k)) ∧
      readHash4 mem r.ret = foldCells H N c (H b) N.toNat := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, hret, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = stmtDigestSrc :=
      (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    let N := (mem r.arg1).2
    let c : Nat → BitVec 64 × BitVec 64 := fun k => mem (2#64 + BitVec.ofNat 64 k)
    let b := stmtInitBlock (extractField64 0 32 r.arg0) (extractField64 32 32 r.arg0) N
      (r.carry.getD 0 0#64, r.carry.getD 1 0#64, r.carry.getD 2 0#64, r.carry.getD 3 0#64)
    let Spec : BitVec 64 → Prop := fun ret =>
      (mem r.arg1).1 = 2#64 ∧ 0 < N.toNat ∧ QRun b ∧
      (∀ k < N.toNat, QRun (foldBlock N c (foldCells H N c (H b) k) k)) ∧
      readHash4 mem ret = foldCells H N c (H b) N.toNat
    let CallOk : SRec → Prop := fun c0 => BookSem reflectiveTacticsSemBook mem (ScopedSemSponge H QRun) c0
    suffices hS : Spec (evalSrc stmtDigestSrc r.arg0 r.arg1 r.fuelIn r.carry rs).ret from hret ▸ hS
    refine evalSrc_bwpC 15 "stmt_digest" 1 4 stmtDigestProg mem (ScopedSemSponge H QRun) CallOk
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs Spec
      (fun V _ hV0 hV1 hVc => ?_) (hst'.trans hst)
      (envLogOk_of_book hrep (fun c hc => hsub c (hcalls ▸ hc)))
    dsimp only [stmtDigestProg]
    repeat sem_hash_step
    have hc0 := hVc 0 (by decide)
    have hc1 := hVc 1 (by decide)
    have hc2 := hVc 2 (by decide)
    have hc3 := hVc 3 (by decide)
    sem_elim_wires
    obtain ⟨hrd1, hrd2⟩ := ‹true = true → _ = (mem r.arg1).1 ∧ _› rfl
    have hbase := ‹true = true → _ = 2#64› rfl
    have hpos := ‹true = true → 0 < _› rfl
    obtain ⟨_, hcells⟩ := ‹true = true → _ ∧ _ < 2 ^ 32› rfl
    obtain ⟨hq, hh⟩ := scopedSemSponge_hash8 (‹true = true → ScopedSemSponge H QRun _› rfl)
    obtain ⟨_, _, hcall⟩ := ‹true = true → ∃ _ _, CallOk _› rfl
    rw [hrd2] at hq hh hpos hcells
    rw [hbase, hrd2] at hcall
    have hf := stmtFold_sound hcall rfl rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hf
    rw [bv64_pack32_lo (by decide), bv64_pack32_hi (by decide) hcells] at hf
    have hf := hf hpos (H b) hh
    exact ⟨hrd1.symm.trans hbase, hpos, hq, fun k hk => hf.2 k (Nat.zero_le k) hk, hf.1⟩

/-! ## 4. `R_11: bus_export` -/

/-- `exprHash` block of the literal `d`. -/
def litBlock (d : BitVec 64) : Block64 := (domExprNode, 8#64, d, 0#64, 0#64, 0#64, 0#64, 0#64)

/-- `exprHash` block of an application, from the hash of the pair of its parts. -/
def appBlock (p : Hash256) : Block64 := (domExprNode, 4#64, p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64)

/-- `exprHash` of `f (lit d)` from the hash `f` of the function. -/
def appLitHash (H : Sponge64) (f : Hash256) (d : BitVec 64) : Hash256 :=
  H (appBlock (hashPair H f (H (litBlock d))))

/-- The three blocks `appLitHash` hashes. -/
def appLitBlocks (H : Sponge64) (f : Hash256) (d : BitVec 64) : List Block64 :=
  [litBlock d, hashPairBlock f (H (litBlock d)), appBlock (hashPair H f (H (litBlock d)))]

def lvlNilBlock : Block64 := (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)

/-- `exprHash` block of the level-free constant `id`. -/
def constBlock (H : Sponge64) (id : BitVec 64) : Block64 :=
  let n := H lvlNilBlock
  (domExprNode, 3#64, id, 0#64, n.1, n.2.1, n.2.2.1, n.2.2.2)

/-- `exprHash` of `App⁴(Const(id, []), Lit d0, Lit d1, Lit d2, Lit d3)`. -/
def predHash (H : Sponge64) (id : BitVec 64) (d : Hash256) : Hash256 :=
  appLitHash H (appLitHash H (appLitHash H (appLitHash H (H (constBlock H id)) d.1) d.2.1) d.2.2.1) d.2.2.2

def predBlocks (H : Sponge64) (id : BitVec 64) (d : Hash256) : List Block64 :=
  let e0 := H (constBlock H id)
  let e1 := appLitHash H e0 d.1
  let e2 := appLitHash H e1 d.2.1
  let e3 := appLitHash H e2 d.2.2.1
  lvlNilBlock :: constBlock H id ::
    (appLitBlocks H e0 d.1 ++ appLitBlocks H e1 d.2.1 ++ appLitBlocks H e2 d.2.2.1 ++ appLitBlocks H e3 d.2.2.2)

/-- The block `R_11` settles for a port commitment. -/
def busSettleBlock (mode sub : BitVec 64) (c : Digest48) : Block64 :=
  (domReflSettle, mode ||| (sub <<< 8), c.lo.1, c.lo.2.1, c.lo.2.2.1, c.lo.2.2.2, c.w4, c.w5)

theorem appLit_step {H : Sponge64} {Q : Block64 → Prop}
    {d l0 l1 l2 l3 f0 f1 f2 f3 p0 p1 p2 p3 o0 o1 o2 o3 : BitVec 64} {F : Hash256}
    (hL : ScopedSemSponge H Q ([domExprNode, 8#64, d, 0#64, 0#64, 0#64, 0#64, 0#64] ++ [l0, l1, l2, l3]))
    (hO : ScopedSemSponge H Q ([domExprNode, 4#64, p0, p1, p2, p3, 0#64, 0#64] ++ [o0, o1, o2, o3]))
    (hF : (f0, f1, f2, f3) = F)
    (hP : ScopedSemSponge H Q ([f0, f1, f2, f3, l0, l1, l2, l3] ++ [p0, p1, p2, p3])) :
    (∀ b ∈ appLitBlocks H F d, Q b) ∧ (o0, o1, o2, o3) = appLitHash H F d := by
  obtain ⟨qL, eL⟩ := scopedSemSponge_hash8 hL
  obtain ⟨qP, eP⟩ := scopedSemSponge_hash8 hP
  obtain ⟨qO, eO⟩ := scopedSemSponge_hash8 hO
  subst hF
  have eL' : (l0, l1, l2, l3) = H (litBlock d) := eL
  have hpb : hashPairBlock (f0, f1, f2, f3) (H (litBlock d)) = (f0, f1, f2, f3, l0, l1, l2, l3) := by
    rw [← eL']; rfl
  have eP' : (p0, p1, p2, p3) = hashPair H (f0, f1, f2, f3) (H (litBlock d)) := by
    rw [← eL']; exact eP
  have hab : appBlock (hashPair H (f0, f1, f2, f3) (H (litBlock d))) =
      (domExprNode, 4#64, p0, p1, p2, p3, 0#64, 0#64) := by rw [← eP']; rfl
  refine ⟨fun b hb => ?_, eO.trans (by rw [appLitHash, hab])⟩
  simp only [appLitBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact qL
  · rw [hpb]; exact qP
  · rw [hab]; exact qO

theorem const_step {H : Sponge64} {Q : Block64 → Prop} {id n0 n1 n2 n3 o0 o1 o2 o3 : BitVec 64}
    (hN : ScopedSemSponge H Q ([domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++ [n0, n1, n2, n3]))
    (hC : ScopedSemSponge H Q ([domExprNode, 3#64, id, 0#64, n0, n1, n2, n3] ++ [o0, o1, o2, o3])) :
    Q lvlNilBlock ∧ Q (constBlock H id) ∧ (o0, o1, o2, o3) = H (constBlock H id) := by
  obtain ⟨qN, eN⟩ := scopedSemSponge_hash8 hN
  obtain ⟨qC, eC⟩ := scopedSemSponge_hash8 hC
  have eN' : (n0, n1, n2, n3) = H lvlNilBlock := eN
  have hb : constBlock H id = (domExprNode, 3#64, id, 0#64, n0, n1, n2, n3) := by
    unfold constBlock; rw [← eN']
  rw [hb]; exact ⟨qN, qC, eC⟩

/-- The three sponge calls of the port commitment, and the settling call. -/
theorem bus_step {H : Sponge64} {Q : Block64 → Prop} {W : Hash256}
    {schema s0 s1 s2 s3 h0 h1 h2 h3 e0 e1 e2 e3 l0 l1 l2 l3 c0 c1 c2 c3 mode sub t0 t1 t2 t3 : BitVec 64}
    (hSh : ScopedSemSponge H Q ([domDrglinkA, domDrglinkB, schema, s0, s1, s2, s3, 6#64] ++ [h0, h1, h2, h3]))
    (hW : (e0, e1, e2, e3) = W)
    (hCh : ScopedSemSponge H Q ([domDrglinkA ^^^ 1#64, schema, e0 ^^^ s0, e1 ^^^ s1, e2 ^^^ s2, e3 ^^^ s3,
      l0, l1] ++ [c0, c1, c2, c3]))
    (hSet : ScopedSemSponge H Q ([domReflSettle, mode ||| sub <<< UInt8.toNat 8, l0, l1, l2, l3, c0, c1] ++
      [t0, t1, t2, t3]))
    (hCl : ScopedSemSponge H Q ([h0, h1, h2, h3, e0, e1, e2, e3] ++ [l0, l1, l2, l3])) :
    let c := drglinkBusCommit48 H schema W (s0, s1, s2, s3)
    (∀ b ∈ drglinkBusCommit48Blocks H schema W (s0, s1, s2, s3), Q b) ∧
      Q (busSettleBlock mode sub c) ∧ (t0, t1, t2, t3) = H (busSettleBlock mode sub c) := by
  obtain ⟨qSh, eSh⟩ := scopedSemSponge_hash8 hSh
  obtain ⟨qCl, eCl⟩ := scopedSemSponge_hash8 hCl
  obtain ⟨_, eCh⟩ := scopedSemSponge_hash8 hCh
  obtain ⟨qSet, eSet⟩ := scopedSemSponge_hash8 hSet
  subst hW
  have hlo : (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).lo = (l0, l1, l2, l3) := by
    show hashPair H (H (domDrglinkA, domDrglinkB, schema, s0, s1, s2, s3, 6#64)) (e0, e1, e2, e3) = _
    rw [← eSh]; exact eCl.symm
  have hhi : ((drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).w4,
      (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).w5) = (c0, c1) := by
    show ((H (domDrglinkA ^^^ 1#64, schema, e0 ^^^ s0, e1 ^^^ s1, e2 ^^^ s2, e3 ^^^ s3,
        (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).lo.1,
        (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).lo.2.1)).1,
      (H (domDrglinkA ^^^ 1#64, schema, e0 ^^^ s0, e1 ^^^ s1, e2 ^^^ s2, e3 ^^^ s3,
        (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).lo.1,
        (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)).lo.2.1)).2.1) = _
    rw [hlo, ← eCh]
  have hb : busSettleBlock mode sub (drglinkBusCommit48 H schema (e0, e1, e2, e3) (s0, s1, s2, s3)) =
      (domReflSettle, mode ||| sub <<< UInt8.toNat 8, l0, l1, l2, l3, c0, c1) := by
    have h4 := congrArg Prod.fst hhi
    have h5 := congrArg Prod.snd hhi
    dsimp only at h4 h5
    unfold busSettleBlock
    rw [hlo, h4, h5]; rfl
  refine ⟨fun b hb' => ?_, by rw [hb]; exact qSet, by rw [hb]; exact eSet⟩
  simp only [drglinkBusCommit48Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl
  · exact qSh
  · have : hashPairBlock (H (domDrgLinkA, domDrgLinkB, schema, s0, s1, s2, s3, 6#64)) (e0, e1, e2, e3) =
        (h0, h1, h2, h3, e0, e1, e2, e3) := by
      rw [show H (domDrgLinkA, domDrgLinkB, schema, s0, s1, s2, s3, 6#64) = _ from eSh.symm]; rfl
    rw [this]; exact qCl

set_option maxHeartbeats 3200000 in
theorem busExport_sound {H : Sponge64} {QRun : Block64 → Prop} {mem : Heap} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook mem (ScopedSemSponge H QRun) r)
    (hreg : r.region = 11#64) (hst : r.status = 0#64) :
    let mode := extractField64 0 32 r.arg0
    let sub := extractField64 32 32 r.arg0
    let d := readHash4 mem (extractField64 0 32 r.arg1)
    ∃ (schema id : BitVec 64) (salt : Hash256),
      let c := drglinkBusCommit48 H schema (predHash H id d) salt
      (∀ b ∈ predBlocks H id d, QRun b) ∧
      (∀ b ∈ drglinkBusCommit48Blocks H schema (predHash H id d) salt, QRun b) ∧
      QRun (busSettleBlock mode sub c) ∧ readHash4 mem r.ret = H (busSettleBlock mode sub c) := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, hret, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = busExportSrc :=
      (src_of_regionId hsrc).2.2.2.2.2.2.2.2.2.2.2.1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    let bp := extractField64 32 32 r.arg1
    let d := readHash4 mem (extractField64 0 32 r.arg1)
    let schema := (mem bp).1
    let id := (mem bp).2
    let salt : Hash256 := ((mem (bp + 1#64)).1, (mem (bp + 1#64)).2, (mem (bp + 2#64)).1, (mem (bp + 2#64)).2)
    let c := drglinkBusCommit48 H schema (predHash H id d) salt
    let Spec : BitVec 64 → Prop := fun ret =>
      (∀ b ∈ predBlocks H id d, QRun b) ∧
      (∀ b ∈ drglinkBusCommit48Blocks H schema (predHash H id d) salt, QRun b) ∧
      QRun (busSettleBlock (extractField64 0 32 r.arg0) (extractField64 32 32 r.arg0) c) ∧
      readHash4 mem ret = H (busSettleBlock (extractField64 0 32 r.arg0) (extractField64 32 32 r.arg0) c)
    suffices hS : Spec (evalSrc busExportSrc r.arg0 r.arg1 r.fuelIn r.carry rs).ret from ⟨schema, id, salt, hret ▸ hS⟩
    refine evalSrc_bwpC 11 "bus_export" 1 0 busExportProg mem (ScopedSemSponge H QRun) (fun _ => True)
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs Spec
      (fun V _ hV0 hV1 _ => ?_) (hst'.trans hst)
      (envLogOk_of_book hrep (fun _ _ => trivial))
    dsimp only [busExportProg]
    repeat sem_hash_step
    sem_elim_wires
    rename_i hRd hB0 hB1 hB2 hNil hConst hL0 hO0 hL1 hO1 hL2 hO2 hL3 hO3 hSh hCh hSet
    obtain ⟨r0, r1, r2, r3⟩ := hRd rfl
    obtain ⟨b0, b1⟩ := hB0 rfl
    obtain ⟨b2, b3⟩ := hB1 rfl
    obtain ⟨b4, b5⟩ := hB2 rfl
    obtain ⟨qNil, qConst, e0⟩ := const_step (hNil rfl) (hConst rfl)
    obtain ⟨q1, e1⟩ := appLit_step (hL0 rfl) (hO0 rfl) e0 ((by assumption : true = true → _) rfl)
    obtain ⟨q2, e2⟩ := appLit_step (hL1 rfl) (hO1 rfl) e1 ((by assumption : true = true → _) rfl)
    obtain ⟨q3, e3⟩ := appLit_step (hL2 rfl) (hO2 rfl) e2 ((by assumption : true = true → _) rfl)
    obtain ⟨q4, e4⟩ := appLit_step (hL3 rfl) (hO3 rfl) e3 ((by assumption : true = true → _) rfl)
    obtain ⟨qBus, qSet, eSet⟩ := bus_step (hSh rfl) e4 (hCh rfl) (hSet rfl) ((by assumption : true = true → _) rfl)
    obtain ⟨hp0, hp1⟩ := ‹true = true → mem _ = _ ∧ mem _ = _› rfl
    have hret := (readHash4_of_alloc hp0 hp1).trans eSet
    rw [r0] at q1
    rw [r1, r0] at q2
    rw [r2, r1, r0] at q3
    rw [r3, r2, r1, r0] at q4
    rw [b1] at qConst q1 q2 q3 q4
    rw [r0, r1, r2, r3, b0, b1, b2, b3, b4, b5] at qBus qSet hret
    refine ⟨fun b hb => ?_, qBus, qSet, hret⟩
    simp only [predBlocks, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | rfl | ((h | h) | h) | h
    · exact qNil
    · exact qConst
    · exact q1 b h
    · exact q2 b h
    · exact q3 b h
    · exact q4 b h

/-! ## 5. `R_0: reflective_root` -/

/-- Some accepted run of region `k` on these arguments. -/
def RanOk (mem : Heap) (sponge : SpongeRel) (k a0 a1 ret : BitVec 64) (cs : List (BitVec 64)) : Prop :=
  ∃ fIn fOut, BookSem reflectiveTacticsSemBook mem sponge ⟨k, a0, a1, fIn, ret, fOut, 0#64, cs⟩

/-- The checker `R_0` ran for `mode`, and the header words it hands to `R_15`. -/
def CheckerRan (mem : Heap) (sponge : SpongeRel) (mode sub tp : BitVec 64) (h : Hash256) : Prop :=
  let a := (mem (tp + 1#64)).1
  let b := (mem (tp + 1#64)).2
  let lo := extractField64 0 32
  let hi := extractField64 32 32
  (mode = 0#64 ∧ sub = 0#64 ∧ RanOk mem sponge 1#64 tp 0#64 1#64 [] ∧ h = (lo a, lo b, 0#64, 0#64)) ∨
  (mode = 1#64 ∧ sub = 0#64 ∧ RanOk mem sponge 5#64 0#64 tp 1#64 [0#64, a] ∧ h = (lo a, hi a, 0#64, 0#64)) ∨
  (mode = 2#64 ∧ RanOk mem sponge 7#64 sub tp 1#64 [] ∧
    h = (lo a, hi a - 2#64, lo b, if sub = 1#64 then (mem (mem (tp + 2#64)).2).1 else 0#64)) ∨
  (mode = 3#64 ∧ sub = 0#64 ∧
    (∃ cs, RanOk mem sponge 10#64 0#64 tp 1#64 cs) ∧ h = (lo a, hi a, 0#64, 0#64))

set_option maxHeartbeats 3200000 in
theorem reflectiveRoot_sound {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    let hdr := ReflReqHdr.unpack r.arg1
    let ms := hdr.mode ||| (hdr.subMode <<< 32)
    ∃ (h : Hash256) (dig : BitVec 64),
      CheckerRan mem sponge hdr.mode hdr.subMode (mem r.arg0).1 h ∧
      RanOk mem sponge 15#64 ms (mem r.arg0).1 dig [h.1, h.2.1, h.2.2.1, h.2.2.2] ∧
      (hdr.useBus ≠ 1#64 → r.ret = dig) ∧
      (hdr.useBus = 1#64 → dig.toNat < 2 ^ 32 ∧ RanOk mem sponge 11#64 ms (dig ||| ((mem r.arg0).2 <<< 32)) r.ret []) := by
  cases hbook with
  | mk _ calls hruns hsub =>
    obtain ⟨src, hsrc, hreg', hcl, rs, hret, _, hst', hcalls, hrep⟩ := hruns
    have heqSrc : src = reflectiveRootSrc := (src_of_regionId hsrc).1 (hreg'.trans hreg)
    subst heqSrc
    dsimp only
    let hdr := ReflReqHdr.unpack r.arg1
    let ms := hdr.mode ||| (hdr.subMode <<< 32)
    let Spec : BitVec 64 → Prop := fun ret => ∃ (h : Hash256) (dig : BitVec 64),
      CheckerRan mem sponge hdr.mode hdr.subMode (mem r.arg0).1 h ∧
      RanOk mem sponge 15#64 ms (mem r.arg0).1 dig [h.1, h.2.1, h.2.2.1, h.2.2.2] ∧
      (hdr.useBus ≠ 1#64 → ret = dig) ∧
      (hdr.useBus = 1#64 → dig.toNat < 2 ^ 32 ∧ RanOk mem sponge 11#64 ms (dig ||| ((mem r.arg0).2 <<< 32)) ret [])
    let Pcall : SRec → Prop := fun c => BookSem reflectiveTacticsSemBook mem sponge c
    suffices hS : Spec (evalSrc reflectiveRootSrc r.arg0 r.arg1 r.fuelIn r.carry rs).ret from hret ▸ hS
    refine evalSrc_wpLogC 0 "reflective_root" 1 0 reflectiveRootProg mem Pcall
      r.arg0 r.arg1 r.fuelIn r.carry hcl rs Spec (fun V _ hV0 hV1 _ => ?_) (hst'.trans hst)
      (logOk_of_book hrep (fun c hc => hsub c (hcalls ▸ hc)))
    dsimp only [reflectiveRootProg, ReflReqHdr.unpackW]
    sem_vcgen_log
    sem_elim_wires
    rename_i hTag s0 c0 v0 s1 c1 v1 c2 v2 rdA rdB s3 _ _ c3 v3 _ cDig hDig _ cBus
    obtain ⟨_, _, hD⟩ := cDig
    have pack : ∀ {w0 w1 w2 w3 dig ret : BitVec 64},
        RanOk mem sponge 15#64 ms (mem r.arg0).1 dig [w0, w1, w2, w3] →
        CheckerRan mem sponge hdr.mode hdr.subMode (mem r.arg0).1 (w0, w1, w2, w3) →
        (hdr.useBus ≠ 1#64 → ret = dig) →
        (hdr.useBus = 1#64 → dig.toNat < 2 ^ 32 ∧
          RanOk mem sponge 11#64 ms (dig ||| ((mem r.arg0).2 <<< 32)) ret []) → Spec ret :=
      fun h1 h2 h3 h4 => ⟨(_, _, _, _), _, h2, h1, h3, h4⟩
    refine pack ⟨_, _, hD⟩ ?_ (fun hu => ?_) (fun hu => ?_)
    · show CheckerRan mem sponge (extractField64 0 8 r.arg1) (extractField64 9 7 r.arg1) _ _
      dsimp only [CheckerRan]
      rcases hTag with ((h | h) | h) | h
      · obtain ⟨_, _, hc⟩ := c0 h
        rw [v0 h] at hc
        exact Or.inl ⟨h, s0 h, ⟨_, _, hc⟩, by simp [h]⟩
      · obtain ⟨_, _, hc⟩ := c1 h
        rw [v1 h] at hc
        exact Or.inr (Or.inl ⟨h, s1 h, ⟨_, _, hc⟩, by simp [h]⟩)
      · obtain ⟨_, _, hc⟩ := c2 h
        rw [v2 h] at hc
        refine Or.inr (Or.inr (Or.inl ⟨h, ⟨_, _, hc⟩, ?_⟩))
        by_cases hs : extractField64 9 7 r.arg1 = 1#64
        · have hA := (rdA ⟨h, hs⟩).2
          have hB := (rdB ⟨h, hs⟩).1
          rw [hA] at hB
          simp [h, hs, hB]
        · simp [h, hs]
      · obtain ⟨_, _, hc⟩ := c3 h
        rw [v3 h] at hc
        exact Or.inr (Or.inr (Or.inr ⟨h, s3 h, ⟨_, _, _, hc⟩, by simp [h]⟩))
    · have hu' : ¬ extractField64 8 1 r.arg1 = 1#64 := hu
      simp only [hu', ↓reduceIte]
    · have hu' : extractField64 8 1 r.arg1 = 1#64 := hu
      simp only [hu', ↓reduceIte]
      exact ⟨(hDig hu').1, cBus hu'⟩

/-! ## 6. The digest determines the statement -/

/-- What a statement digest commits to: the checker and its mode, the header words that say how the
cells are read, and the cells (`2, 3, …` of the arena). -/
structure TacticStatement where
  mode : BitVec 64
  sub : BitVec 64
  hdr : Hash256
  cells : List (BitVec 64 × BitVec 64)

namespace TacticStatement

variable (H : Sponge64) (s : TacticStatement)

def count : BitVec 64 := BitVec.ofNat 64 s.cells.length

def cell (k : Nat) : BitVec 64 × BitVec 64 := s.cells.getD k (0#64, 0#64)

def initBlock : Block64 := stmtInitBlock s.mode s.sub s.count s.hdr

/-- The 256-bit problem digest (`R_15`, `R_12`; Rust `compute_reflective_stmt_digest`). -/
def digest : Hash256 := foldCells H s.count s.cell (H s.initBlock) s.cells.length

/-- The blocks a receiver hashes to compute `digest`. -/
def digestBlocks : List Block64 :=
  s.initBlock :: (List.range s.cells.length).map fun k =>
    foldBlock s.count s.cell (foldCells H s.count s.cell (H s.initBlock) k) k

/-- The packed request header, public word `arg1` of the root call. -/
def arg1 (useBus : Bool) : BitVec 64 :=
  s.mode ||| ((if useBus then 1#64 else 0#64) <<< 8) ||| (s.sub <<< 9)

end TacticStatement

theorem foldBlock_inj {N₁ N₂ : BitVec 64} {c₁ c₂ : Nat → BitVec 64 × BitVec 64} {a₁ a₂ : Hash256}
    {k₁ k₂ : Nat} (h : foldBlock N₁ c₁ a₁ k₁ = foldBlock N₂ c₂ a₂ k₂) :
    a₁ = a₂ ∧ c₁ k₁ = c₂ k₂ ∧ N₁ = N₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, _, h7⟩ := block64_eq h
  exact ⟨hash256_of_words h0 h1 h2 h3, Prod.ext h4 h5, h7⟩

theorem foldCells_inj {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q) {N : BitVec 64}
    {c₁ c₂ : Nat → BitVec 64 × BitVec 64} {a₁ a₂ : Hash256} :
    ∀ m : Nat, (∀ k < m, Q (foldBlock N c₁ (foldCells H N c₁ a₁ k) k)) →
      (∀ k < m, Q (foldBlock N c₂ (foldCells H N c₂ a₂ k) k)) →
      foldCells H N c₁ a₁ m = foldCells H N c₂ a₂ m → a₁ = a₂ ∧ ∀ k < m, c₁ k = c₂ k
  | 0, _, _, h => ⟨h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, h₁, h₂, h => by
    obtain ⟨hp, hc, _⟩ := foldBlock_inj (hInj _ _ (h₁ m (Nat.lt_succ_self m)) (h₂ m (Nat.lt_succ_self m)) h)
    obtain ⟨ha, hk⟩ := foldCells_inj hInj m (fun k hk => h₁ k (Nat.lt_succ_of_lt hk))
      (fun k hk => h₂ k (Nat.lt_succ_of_lt hk)) hp
    refine ⟨ha, fun k hkm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · exact hk k hlt
    · exact hc

/-- **The digest determines the problem.** If the digest a run of `R_15` returns is the digest of
`s`, and no two of the blocks hashed by the run and by the receiver collide, then the run's tactic
header, header words and statement cells are those of `s`. -/
theorem stmtDigest_binds {H : Sponge64} {QRun Q : Block64 → Prop} (hInj : SpongeInjOn H Q)
    (hRun : ∀ b, QRun b → Q b) {mem : Heap} {ms tp dig : BitVec 64} {h : Hash256}
    (hran : RanOk mem (ScopedSemSponge H QRun) 15#64 ms tp dig [h.1, h.2.1, h.2.2.1, h.2.2.2])
    (s : TacticStatement) (hs : ∀ b ∈ s.digestBlocks H, Q b)
    (hpos : 0 < s.cells.length) (hlen : s.cells.length < 2 ^ 64)
    (hdig : readHash4 mem dig = s.digest H) :
    extractField64 0 32 ms = s.mode ∧ extractField64 32 32 ms = s.sub ∧ h = s.hdr ∧
      (mem tp).1 = 2#64 ∧ ∀ k < s.cells.length, mem (2#64 + BitVec.ofNat 64 k) = s.cell k := by
  obtain ⟨_, _, hbook⟩ := hran
  obtain ⟨hb, hNpos, qi, qf, hret⟩ := stmtDigest_sound hbook rfl rfl
  dsimp only at hb hNpos qi qf hret
  simp only [List.getD_cons_zero, List.getD_cons_succ] at qi qf hret
  have hcount : s.count.toNat = s.cells.length := by
    simp [TacticStatement.count, Nat.mod_eq_of_lt hlen]
  have hsi : Q s.initBlock := hs _ List.mem_cons_self
  have hsf : ∀ k < s.cells.length,
      Q (foldBlock s.count s.cell (foldCells H s.count s.cell (H s.initBlock) k) k) := fun k hk =>
    hs _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
  have heq := hret.symm.trans hdig
  -- the last blocks agree, so the counts do
  have hN : (mem tp).2 = s.count := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    unfold TacticStatement.digest at heq
    rw [hm, hm'] at heq
    exact (foldBlock_inj (hInj _ _ (hRun _ (qf m (by omega))) (hsf m' (by omega)) heq)).2.2
  rw [hN] at qi qf heq
  rw [hcount] at qf heq
  obtain ⟨ha, hc⟩ := foldCells_inj hInj _ (fun k hk => hRun _ (qf k hk)) hsf heq
  obtain ⟨_, h1, h2, _, h4, h5, h6, h7⟩ := block64_eq (hInj _ _ (hRun _ qi) hsi ha)
  exact ⟨h1, h2, hash256_of_words h4 h5 h6 h7, hb, hc⟩

/-! ## 7. The exported commitment determines the digest -/

theorem appLitHash_inj {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q) {f₁ f₂ : Hash256}
    {d₁ d₂ : BitVec 64} (h₁ : ∀ b ∈ appLitBlocks H f₁ d₁, Q b) (h₂ : ∀ b ∈ appLitBlocks H f₂ d₂, Q b)
    (h : appLitHash H f₁ d₁ = appLitHash H f₂ d₂) : f₁ = f₂ ∧ d₁ = d₂ := by
  have m0 : ∀ f d, litBlock d ∈ appLitBlocks H f d := fun f d => by simp [appLitBlocks]
  have m1 : ∀ f d, hashPairBlock f (H (litBlock d)) ∈ appLitBlocks H f d := fun f d => by simp [appLitBlocks]
  have m2 : ∀ f d, appBlock (hashPair H f (H (litBlock d))) ∈ appLitBlocks H f d := fun f d => by
    simp [appLitBlocks]
  obtain ⟨_, _, p0, p1, p2, p3, _, _⟩ := block64_eq (hInj _ _ (h₁ _ (m2 _ _)) (h₂ _ (m2 _ _)) h)
  obtain ⟨hf, hl⟩ := hInj.hashPair_inj (h₁ _ (m1 _ _)) (h₂ _ (m1 _ _)) (hash256_of_words p0 p1 p2 p3)
  obtain ⟨_, _, hd, _⟩ := block64_eq (hInj _ _ (h₁ _ (m0 f₁ _)) (h₂ _ (m0 f₂ _)) hl)
  exact ⟨hf, hd⟩

theorem predHash_inj {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q) {id₁ id₂ : BitVec 64}
    {d₁ d₂ : Hash256} (h₁ : ∀ b ∈ predBlocks H id₁ d₁, Q b) (h₂ : ∀ b ∈ predBlocks H id₂ d₂, Q b)
    (h : predHash H id₁ d₁ = predHash H id₂ d₂) : id₁ = id₂ ∧ d₁ = d₂ := by
  simp only [predBlocks, List.mem_cons, List.mem_append] at h₁ h₂
  obtain ⟨h, e3⟩ := appLitHash_inj hInj (fun b hb => h₁ b (.inr (.inr (.inr hb))))
    (fun b hb => h₂ b (.inr (.inr (.inr hb)))) h
  obtain ⟨h, e2⟩ := appLitHash_inj hInj (fun b hb => h₁ b (.inr (.inr (.inl (.inr hb)))))
    (fun b hb => h₂ b (.inr (.inr (.inl (.inr hb))))) h
  obtain ⟨h, e1⟩ := appLitHash_inj hInj (fun b hb => h₁ b (.inr (.inr (.inl (.inl (.inr hb))))))
    (fun b hb => h₂ b (.inr (.inr (.inl (.inl (.inr hb)))))) h
  obtain ⟨h, e0⟩ := appLitHash_inj hInj (fun b hb => h₁ b (.inr (.inr (.inl (.inl (.inl hb))))))
    (fun b hb => h₂ b (.inr (.inr (.inl (.inl (.inl hb)))))) h
  obtain ⟨_, _, hid, _⟩ := block64_eq (hInj _ _ (h₁ _ (.inr (.inl rfl))) (h₂ _ (.inr (.inl rfl))) h)
  exact ⟨hid, hash256_of_words e0 e1 e2 e3⟩

/-- `predHash` is the kernel's `exprHash` of the exported proposition. -/
def reflPredExpr (id : Nat) (d : Hash256) : Expr :=
  .app (.app (.app (.app (.const id []) (.lit (.natVal d.1.toNat))) (.lit (.natVal d.2.1.toNat)))
    (.lit (.natVal d.2.2.1.toNat))) (.lit (.natVal d.2.2.2.toNat))

theorem exprHash_reflPredExpr (H : Sponge64) (env : Env) (id : Nat) (d : Hash256)
    (hc : isCtorConst env id = false) :
    exprHash H env (reflPredExpr id d) = predHash H (BitVec.ofNat 64 id) d := by
  simp [reflPredExpr, exprHash, exprSummaryWord, exprTag, isCtorNF, hc, Expr.hasFVar, Expr.levels,
    Expr.bvarRange, predHash, appLitHash, constBlock, lvlNilBlock, litBlock, appBlock, lvlListHash]
  rfl

/-! ## 8. The problems and their encodings -/

/-- `x.toNat / 2^off % 2^width`: what `extractField64` reads. -/
theorem extractField64_toNat (off width : Nat) (x : BitVec 64) (h : off + width ≤ 64) :
    (extractField64 off width x).toNat = x.toNat / 2 ^ off % 2 ^ width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 64
  · have := extractField64_getLsbD off width x h i hi
    rw [BitVec.getLsbD, BitVec.getLsbD] at this
    rw [this, Nat.add_comm]
  · have h1 : (extractField64 off width x).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (extractField64 off width x).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, decide_eq_false (by omega), Bool.false_and]

/-- The `SignedCoeff` word of an integer of magnitude below `2^31`. -/
def packCoeff (z : Int) : BitVec 64 := BitVec.ofNat 64 ((if z < 0 then 1 else 0) + 2 * z.natAbs)

theorem unpack_packCoeff {z : Int} (h : z.natAbs < 2 ^ 31) : (SignedCoeff.unpack (packCoeff z)).toInt = z := by
  have hn : (packCoeff z).toNat = (if z < 0 then 1 else 0) + 2 * z.natAbs := by
    rw [packCoeff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  have hs := extractField64_toNat 0 1 (packCoeff z) (by decide)
  have hm := extractField64_toNat 1 31 (packCoeff z) (by decide)
  rw [hn] at hs hm
  unfold SignedCoeff.toInt SignedCoeff.unpack
  dsimp only
  by_cases hz : z < 0
  · have hs1 : extractField64 0 1 (packCoeff z) ≠ 0#64 := fun h0 => by
      rw [h0] at hs; simp [hz] at hs
    simp only [hs1, ↓reduceIte]
    have : (extractField64 1 31 (packCoeff z)).toNat = z.natAbs := by
      rw [hm]; simp only [hz, ↓reduceIte]; omega
    rw [this]; show -(z.natAbs : Int) = z; omega
  · have hs0 : extractField64 0 1 (packCoeff z) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hs]; simp only [hz, ↓reduceIte]
      show _ = 0; omega
    simp only [hs0, ↓reduceIte]
    have : (extractField64 1 31 (packCoeff z)).toNat = z.natAbs := by
      rw [hm]; simp only [hz, ↓reduceIte]; omega
    rw [this]; show (z.natAbs : Int) = z; omega

/-- Where block `j` of a concatenation starts. -/
def flatOff {α : Type} (xss : List (List α)) (j : Nat) : Nat := ((xss.take j).map List.length).sum

theorem flatOff_all {α : Type} (xss : List (List α)) (j : Nat) (h : xss.length ≤ j) :
    flatOff xss j = xss.flatten.length := by
  rw [flatOff, List.take_of_length_le h, List.length_flatten]

theorem flatten_getD {α : Type} (d : α) : ∀ (xss : List (List α)) (j i : Nat), j < xss.length →
    i < (xss.getD j []).length → xss.flatten.getD (flatOff xss j + i) d = (xss.getD j []).getD i d ∧
      flatOff xss j + (xss.getD j []).length ≤ xss.flatten.length
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | xs :: xss, 0, i, _, hi => by
    simp only [List.getD_cons_zero] at hi ⊢
    simp only [flatOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.length_append]
    refine ⟨?_, by omega⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  | xs :: xss, j + 1, i, hj, hi => by
    simp only [List.getD_cons_succ] at hi ⊢
    obtain ⟨h1, h2⟩ := flatten_getD d xss j i (by simpa using hj) hi
    have ho : flatOff (xs :: xss) (j + 1) = xs.length + flatOff xss j := by simp [flatOff]
    rw [ho]
    refine ⟨?_, by simp only [List.flatten_cons, List.length_append]; omega⟩
    rw [← h1]
    simp only [List.getD_eq_getElem?_getD, List.flatten_cons]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega

theorem flatOff_add_le {α : Type} : ∀ (xss : List (List α)) {j : Nat}, j < xss.length →
    flatOff xss j + (xss.getD j []).length ≤ xss.flatten.length
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | xs :: xss, 0, _ => by simp [flatOff]
  | xs :: xss, j + 1, h => by
    have := flatOff_add_le xss (j := j) (by simpa using h)
    have ho : flatOff (xs :: xss) (j + 1) = xs.length + flatOff xss j := by simp [flatOff]
    rw [ho]; simp only [List.getD_cons_succ, List.flatten_cons, List.length_append]; omega

theorem getD_append_lt {α : Type} (xs ys : List α) (d : α) {k : Nat} (h : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_add {α : Type} (xs ys : List α) (d : α) (k : Nat) :
    (xs ++ ys).getD (xs.length + k) d = ys.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_map_range' {α : Type} (f : Nat → α) (d : α) {n k : Nat} (h : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_map_lt {α β : Type} (f : α → β) (xs : List α) (d : α) (e : β) {k : Nat} (h : k < xs.length) :
    (xs.map f).getD k e = f (xs.getD k d) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The heap holds `cells` from cell `2` on. -/
def HoldsCells (mem : Heap) (cells : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ k < cells.length, mem (2#64 + BitVec.ofNat 64 k) = cells.getD k (0#64, 0#64)

theorem ofNat_add64 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ### Clauses -/

/-- The cons cells of clause `c` laid from cell `b` on: `(literal, next)`, `0` after the last. -/
def clauseCells (b : Nat) (c : Clause) : List (BitVec 64 × BitVec 64) :=
  (List.range c.length).map fun i =>
    (BitVec.ofNat 64 (c.getD i 0), if i + 1 < c.length then BitVec.ofNat 64 (b + i + 1) else 0#64)

/-- All literal cells, clause after clause from cell `2`, then one pointer cell per clause. -/
def cnfCells (cnf : CNF) : List (BitVec 64 × BitVec 64) :=
  ((List.range cnf.length).map fun j => clauseCells (2 + flatOff cnf j) (cnf.getD j [])).flatten ++
    (List.range cnf.length).map fun j =>
      (if (cnf.getD j []).length = 0 then 0#64 else BitVec.ofNat 64 (2 + flatOff cnf j), 0#64)

theorem clauseAt_of_cells {mem : Heap} {b : Nat} {c : Clause} (hb : 0 < b) (hb' : b + c.length < 2 ^ 64)
    (hl : ∀ l ∈ c, l < 2 ^ 64)
    (h : ∀ i < c.length, mem (BitVec.ofNat 64 (b + i)) =
      (BitVec.ofNat 64 (c.getD i 0), if i + 1 < c.length then BitVec.ofNat 64 (b + i + 1) else 0#64)) :
    ∀ n i, i + n = c.length →
      ClauseAt mem (if i < c.length then BitVec.ofNat 64 (b + i) else 0#64) (c.drop i)
  | 0, i, hi => by
    simp only [show ¬ i < c.length by omega, ↓reduceIte]
    rw [List.drop_of_length_le (by omega)]; exact ClauseAt.nil
  | n + 1, i, hi => by
    have hlt : i < c.length := by omega
    have ih := clauseAt_of_cells hb hb' hl h n (i + 1) (by omega)
    have hc := h i hlt
    have hg : c.getD i 0 = c[i] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hlit : (BitVec.ofNat 64 (c.getD i 0)).toNat = c[i] := by
      rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl _ (List.getElem_mem hlt))]
    simp only [hlt, ↓reduceIte]
    rw [List.drop_eq_getElem_cons hlt, ← hlit]
    have hne : BitVec.ofNat 64 (b + i) ≠ 0#64 := fun h0 => by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have := ClauseAt.cons (heap := mem) (ptr := BitVec.ofNat 64 (b + i)) (tl := c.drop (i + 1)) hne
      (by rw [hc]; exact ih)
    rwa [hc] at this

theorem flatOff_map_length {α β : Type} {xss : List (List α)} {yss : List (List β)}
    (h : xss.map List.length = yss.map List.length) (j : Nat) : flatOff xss j = flatOff yss j := by
  unfold flatOff; rw [List.map_take, List.map_take, h]

theorem cnfCells_at {mem : Heap} {cnf : CNF} (hlen : (cnfCells cnf).length < 2 ^ 32)
    (hl : ∀ c ∈ cnf, ∀ l ∈ c, l < 2 ^ 64) (h : HoldsCells mem (cnfCells cnf)) :
    ∀ cid < cnf.length, ClauseAt mem
      (mem (2#64 + BitVec.ofNat 64 cnf.flatten.length + BitVec.ofNat 64 cid)).1 (cnf.getD cid []) := by
  let blocks := (List.range cnf.length).map fun j => clauseCells (2 + flatOff cnf j) (cnf.getD j [])
  have hbl : blocks.length = cnf.length := by simp [blocks]
  have hget : ∀ j < cnf.length, blocks.getD j [] = clauseCells (2 + flatOff cnf j) (cnf.getD j []) :=
    fun j hj => getD_map_range' _ _ hj
  have hlens : blocks.map List.length = cnf.map List.length := by
    apply List.ext_getElem (by simp [blocks])
    intro i h1 h2
    have hi : i < cnf.length := by simpa using h2
    simp [blocks, clauseCells, List.getD_eq_getElem?_getD, hi]
  have hoff := flatOff_map_length hlens
  have htot : blocks.flatten.length = cnf.flatten.length := by
    rw [List.length_flatten, List.length_flatten, hlens]
  have hcl : (cnfCells cnf).length = cnf.flatten.length + cnf.length := by
    show (blocks.flatten ++ _).length = _
    rw [List.length_append, htot]; simp
  intro cid hcid
  have hptr : mem (2#64 + BitVec.ofNat 64 cnf.flatten.length + BitVec.ofNat 64 cid) =
      (if (cnf.getD cid []).length = 0 then 0#64 else BitVec.ofNat 64 (2 + flatOff cnf cid), 0#64) := by
    rw [BitVec.add_assoc, ofNat_add64, h _ (by omega), ← htot]
    show (blocks.flatten ++ _).getD (blocks.flatten.length + cid) _ = _
    rw [getD_append_add, getD_map_range' _ _ hcid]
  rw [hptr]
  have hbnd := flatOff_add_le cnf hcid
  have hmemC : cnf.getD cid [] ∈ cnf := by
    have : cnf.getD cid [] = cnf[cid] := by simp [List.getD_eq_getElem?_getD, hcid]
    rw [this]; exact List.getElem_mem hcid
  have hcells : ∀ i < (cnf.getD cid []).length, mem (BitVec.ofNat 64 (2 + flatOff cnf cid + i)) =
      (BitVec.ofNat 64 ((cnf.getD cid []).getD i 0),
        if i + 1 < (cnf.getD cid []).length then BitVec.ofNat 64 (2 + flatOff cnf cid + i + 1) else 0#64) := by
    intro i hi
    have hbi : i < (blocks.getD cid []).length := by rw [hget cid hcid]; simpa [clauseCells] using hi
    have hf := flatten_getD (0#64, 0#64) blocks cid i (by omega) hbi
    rw [show 2 + flatOff cnf cid + i = 2 + (flatOff cnf cid + i) by omega, ← ofNat_add64, h _ (by omega)]
    show (blocks.flatten ++ _).getD _ _ = _
    rw [getD_append_lt _ _ _ (by omega), ← hoff cid, hf.1, hget cid hcid, clauseCells, getD_map_range' _ _ hi]
    simp only [Nat.add_assoc, hoff]
  have hAt := clauseAt_of_cells (mem := mem) (b := 2 + flatOff cnf cid) (by omega) (by omega) (hl _ hmemC)
    hcells (cnf.getD cid []).length 0 (by omega)
  simp only [List.drop_zero, Nat.add_zero] at hAt
  by_cases h0 : (cnf.getD cid []).length = 0
  · simp only [h0, Nat.lt_irrefl, ↓reduceIte] at hAt ⊢; exact hAt
  · simp only [h0, Nat.pos_of_ne_zero h0, ↓reduceIte] at hAt ⊢; exact hAt

theorem cnfCells_length (cnf : CNF) : (cnfCells cnf).length = cnf.flatten.length + cnf.length := by
  have hlens : ((List.range cnf.length).map fun j =>
      clauseCells (2 + flatOff cnf j) (cnf.getD j [])).map List.length = cnf.map List.length := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < cnf.length := by simpa using h2
    simp [clauseCells, List.getD_eq_getElem?_getD, hi]
  rw [cnfCells, List.length_append, List.length_flatten, hlens, ← List.length_flatten]
  simp

/-! ### Linear systems -/

/-- Column after column, then the right-hand sides. -/
def linCells (nVars : Nat) (sys : LinSystem) : List (BitVec 64 × BitVec 64) :=
  (List.range ((nVars + 1) * sys.length)).map fun t =>
    let ineq := sys.getD (t % sys.length) ⟨[], 0⟩
    (packCoeff (if t / sys.length < nVars then ineq.coeffs.getD (t / sys.length) 0 else ineq.rhs), 0#64)

theorem linCells_at {mem : Heap} {nVars : Nat} {sys : LinSystem} (hk : 0 < sys.length)
    (h : HoldsCells mem (linCells nVars sys)) {i j : Nat} (hi : i < sys.length) (hj : j ≤ nVars) :
    (mem (2#64 + BitVec.ofNat 64 (j * sys.length + i))).1 =
      packCoeff (if j < nVars then (sys.getD i ⟨[], 0⟩).coeffs.getD j 0 else (sys.getD i ⟨[], 0⟩).rhs) := by
  have hlt : j * sys.length + i < (nVars + 1) * sys.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
  have hdiv : (j * sys.length + i) / sys.length = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod : (j * sys.length + i) % sys.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [h _ (by simpa [linCells] using hlt), linCells, getD_map_range' _ _ hlt]
  simp only [hdiv, hmod]

/-! ### Polynomials -/

/-- One descriptor `(pointer, length)` per generator, the generators' cells, the goal's cells. -/
def polyCells {α : Type} (enc : α → BitVec 64 × BitVec 64) (gens : List (List α)) (goal : List α) :
    List (BitVec 64 × BitVec 64) :=
  ((List.range gens.length).map fun j =>
    (BitVec.ofNat 64 (2 + gens.length + flatOff gens j), BitVec.ofNat 64 (gens.getD j []).length)) ++
    (gens.flatten.map enc ++ goal.map enc)

theorem polyCells_length {α : Type} (enc : α → BitVec 64 × BitVec 64) (gens : List (List α)) (goal : List α) :
    (polyCells enc gens goal).length = gens.length + (gens.flatten.length + goal.length) := by
  simp only [polyCells, List.length_append, List.length_map, List.length_range]

theorem polyCells_desc {α : Type} {enc : α → BitVec 64 × BitVec 64} {gens : List (List α)} {goal : List α}
    {mem : Heap} (h : HoldsCells mem (polyCells enc gens goal)) {j : Nat} (hj : j < gens.length) :
    mem (2#64 + BitVec.ofNat 64 j) =
      (BitVec.ofNat 64 (2 + gens.length + flatOff gens j), BitVec.ofNat 64 (gens.getD j []).length) := by
  rw [h j (by rw [polyCells_length]; omega), polyCells, getD_append_lt _ _ _ (by simpa using hj),
    getD_map_range' _ _ hj]

theorem polyCells_gen {α : Type} (d : α) {enc : α → BitVec 64 × BitVec 64} {gens : List (List α)}
    {goal : List α} {mem : Heap} (h : HoldsCells mem (polyCells enc gens goal)) {i j : Nat}
    (hj : j < gens.length) (hi : i < (gens.getD j []).length) :
    mem (BitVec.ofNat 64 (2 + gens.length + flatOff gens j) + BitVec.ofNat 64 i) =
      enc ((gens.getD j []).getD i d) := by
  obtain ⟨hf, hb⟩ := flatten_getD d gens j i hj hi
  have hlt : flatOff gens j + i < gens.flatten.length := by omega
  rw [ofNat_add64, show 2 + gens.length + flatOff gens j + i = 2 + (gens.length + (flatOff gens j + i)) by omega,
    ← ofNat_add64, h _ (by rw [polyCells_length]; omega), polyCells]
  have hl : ((List.range gens.length).map fun j => (BitVec.ofNat 64 (2 + gens.length + flatOff gens j),
      BitVec.ofNat 64 (gens.getD j []).length)).length = gens.length := by simp
  conv => lhs; arg 2; rw [← hl]
  rw [getD_append_add, getD_append_lt _ _ _ (by rw [List.length_map]; exact hlt), getD_map_lt enc _ d _ hlt, hf]

theorem polyCells_goal {α : Type} (d : α) {enc : α → BitVec 64 × BitVec 64} {gens : List (List α)}
    {goal : List α} {mem : Heap} (h : HoldsCells mem (polyCells enc gens goal)) {i : Nat}
    (hi : i < goal.length) :
    mem (BitVec.ofNat 64 (2 + gens.length + gens.flatten.length) + BitVec.ofNat 64 i) = enc (goal.getD i d) := by
  rw [ofNat_add64, show 2 + gens.length + gens.flatten.length + i = 2 + (gens.length + (gens.flatten.length + i)) by omega,
    ← ofNat_add64, h _ (by rw [polyCells_length]; omega), polyCells]
  have hl : ((List.range gens.length).map fun j => (BitVec.ofNat 64 (2 + gens.length + flatOff gens j),
      BitVec.ofNat 64 (gens.getD j []).length)).length = gens.length := by simp
  have hl2 : (gens.flatten.map enc).length = gens.flatten.length := List.length_map _
  conv => lhs; arg 2; rw [← hl, ← hl2]
  rw [getD_append_add, getD_append_add, getD_map_lt enc _ d _ hi]

/-- A sparse term's cell: `(monomial, coefficient)`. -/
def termCell (t : BitVec 64 × Int) : BitVec 64 × BitVec 64 := (t.1, packCoeff t.2)

/-- A dense coefficient's cell. -/
def coeffCell (c : Int) : BitVec 64 × BitVec 64 := (packCoeff c, 0#64)

theorem sPolySlice_eq {mem : Heap} {ptr : BitVec 64} {p : SPoly} (hc : ∀ t ∈ p, t.2.natAbs < 2 ^ 31)
    (h : ∀ i < p.length, mem (ptr + BitVec.ofNat 64 i) = termCell (p.getD i (0#64, 0))) :
    SPolySlice mem ptr 0 p.length = p := by
  apply List.ext_getElem (by simp [SPolySlice])
  intro i h1 h2
  have hg : p.getD i (0#64, 0) = p[i] := by simp [List.getD_eq_getElem?_getD, h2]
  have := h i h2
  rw [hg] at this
  simp only [SPolySlice, List.getElem_map, List.getElem_range, Nat.zero_add, this, termCell]
  rw [unpack_packCoeff (hc _ (List.getElem_mem h2))]

theorem uniPolySlice_eq {mem : Heap} {ptr : BitVec 64} {p : List Int} (hc : ∀ c ∈ p, c.natAbs < 2 ^ 31)
    (h : ∀ i < p.length, mem (ptr + BitVec.ofNat 64 i) = coeffCell (p.getD i 0)) :
    UniPolySlice mem ptr 0 p.length = p := by
  apply List.ext_getElem (by simp [UniPolySlice])
  intro i h1 h2
  have hg : p.getD i 0 = p[i] := by simp [List.getD_eq_getElem?_getD, h2]
  have := h i h2
  rw [hg] at this
  simp only [UniPolySlice, List.getElem_map, List.getElem_range, Nat.zero_add, this, coeffCell]
  exact unpack_packCoeff (hc _ (List.getElem_mem h2))

/-! ### Congruence closure -/

def nodeCell : CcNode → BitVec 64 × BitVec 64
  | .atom sym => (BitVec.ofNat 64 sym <<< 32, 0#64)
  | .app f a => (1#64 ||| (BitVec.ofNat 64 f <<< 32), BitVec.ofNat 64 a)

/-- The nodes, the hypothesis pairs, the queried pair. -/
def ccCells (nodes : List CcNode) (hyps : List (Nat × Nat)) (s t : Nat) : List (BitVec 64 × BitVec 64) :=
  nodes.map nodeCell ++ ((hyps ++ [(s, t)]).map fun p => (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2))

/-! ### The five problems -/

/-- What a tactic receipt can be about. -/
inductive TacticProblem where
  /-- a CNF, literals `2 v + sign` -/
  | cnf (φ : CNF)
  /-- a system of inequalities `a · x ≤ b` in `nVars` integer unknowns -/
  | lin (nVars : Nat) (sys : LinSystem)
  /-- generators and a goal in `ℤ[x₀, x₁, x₂, x₃]` -/
  | pac (gens : List SPoly) (goal : SPoly)
  /-- univariate generators and goal (highest degree first) at one point -/
  | crt (point : Nat) (gens : List (List Int)) (goal : List Int)
  /-- a term DAG, hypothesis pairs and the queried pair -/
  | cc (nodes : List CcNode) (hyps : List (Nat × Nat)) (s t : Nat)

namespace TacticProblem

/-- The statement cells and header words of a problem: a function of the problem alone. -/
def statement : TacticProblem → TacticStatement
  | .cnf φ => ⟨0#64, 0#64, (BitVec.ofNat 64 φ.length, BitVec.ofNat 64 φ.flatten.length, 0#64, 0#64),
      cnfCells φ⟩
  | .lin nVars sys => ⟨1#64, 0#64, (BitVec.ofNat 64 nVars, BitVec.ofNat 64 sys.length, 0#64, 0#64),
      linCells nVars sys⟩
  | .pac gens goal => ⟨2#64, 0#64, (BitVec.ofNat 64 gens.length,
      BitVec.ofNat 64 (gens.length + gens.flatten.length), BitVec.ofNat 64 goal.length, 0#64),
      polyCells termCell gens goal⟩
  | .crt point gens goal => ⟨2#64, 1#64, (BitVec.ofNat 64 gens.length,
      BitVec.ofNat 64 (gens.length + gens.flatten.length), BitVec.ofNat 64 goal.length, BitVec.ofNat 64 point),
      polyCells coeffCell gens goal⟩
  | .cc nodes hyps s t => ⟨3#64, 0#64, (BitVec.ofNat 64 nodes.length, BitVec.ofNat 64 hyps.length, 0#64, 0#64),
      ccCells nodes hyps s t⟩

/-- The sizes the encoding represents exactly: a decidable check of the receiver's own problem. -/
def WF (p : TacticProblem) : Prop :=
  0 < p.statement.cells.length ∧ p.statement.cells.length < 2 ^ 32 ∧
  match p with
  | .cnf φ => ∀ c ∈ φ, ∀ l ∈ c, l < 2 ^ 64
  | .lin nVars sys => ∀ q ∈ sys, q.coeffs.length = nVars ∧ (∀ a ∈ q.coeffs, a.natAbs < 2 ^ 31) ∧
      q.rhs.natAbs < 2 ^ 31
  | .pac gens goal => (∀ g ∈ gens, ∀ t ∈ g, t.2.natAbs < 2 ^ 31) ∧ ∀ t ∈ goal, t.2.natAbs < 2 ^ 31
  | .crt point gens goal => point < 2 ^ 64 ∧ (∀ g ∈ gens, ∀ c ∈ g, c.natAbs < 2 ^ 31) ∧
      ∀ c ∈ goal, c.natAbs < 2 ^ 31
  | .cc nodes hyps s t => s < nodes.length ∧ t < nodes.length ∧
      (∀ n ∈ nodes, match n with | .atom _ => True | .app f a => f < 2 ^ 32 ∧ a < 2 ^ 64) ∧
      ∀ h ∈ hyps, h.1 < 2 ^ 64 ∧ h.2 < 2 ^ 64

/-- Receiver-side admission for the five encodings. Compare each unsigned field
with its word image and check coefficient magnitudes against the signed payload.
Check the cell count before building the statement, in particular before enumerating
the rectangular matrix of a linear problem. -/
def wordExact (w n : Nat) : Bool := (BitVec.ofNat w n).toNat == n

theorem wordExact_iff (w n : Nat) : wordExact w n = true ↔ n < 2 ^ w := by
  simp only [wordExact, beq_iff_eq]
  exact ⟨fun e => Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (BitVec.ofNat w n).isLt,
    fun h => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]⟩

def countCells : TacticProblem → Nat
  | .cnf φ => φ.flatten.length + φ.length
  | .lin n sys => (n + 1) * sys.length
  | .pac gs goal => gs.length + (gs.flatten.length + goal.length)
  | .crt _ gs goal => gs.length + (gs.flatten.length + goal.length)
  | .cc ns hs _ _ => ns.length + (hs.length + 1)

theorem countCells_eq (p : TacticProblem) : p.countCells = p.statement.cells.length := by
  cases p <;> simp only [countCells, statement, cnfCells_length, linCells, polyCells_length, ccCells,
    List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, Nat.zero_add]

def fieldsExact : TacticProblem → Bool
  | .cnf φ => φ.all fun c => c.all (wordExact 64)
  | .lin n sys => sys.all fun q => q.coeffs.length == n &&
      (q.coeffs.all (fun a => wordExact 31 a.natAbs) && wordExact 31 q.rhs.natAbs)
  | .pac gs goal => (gs.all fun g => g.all fun t => wordExact 31 t.2.natAbs) &&
      goal.all fun t => wordExact 31 t.2.natAbs
  | .crt point gs goal => wordExact 64 point &&
      ((gs.all fun g => g.all fun c => wordExact 31 c.natAbs) && goal.all fun c => wordExact 31 c.natAbs)
  | .cc ns hs s t => decide (s < ns.length) && (decide (t < ns.length) &&
      ((ns.all fun n => match n with
        | .atom _ => true
        | .app f a => wordExact 32 f && wordExact 64 a) &&
      hs.all fun h => wordExact 64 h.1 && wordExact 64 h.2))

def encode? (p : TacticProblem) : Option TacticStatement :=
  if 0 < p.countCells ∧ wordExact 32 p.countCells = true ∧ p.fieldsExact = true
  then some p.statement else none

theorem wf_of_encode {p : TacticProblem} {st : TacticStatement} (h : p.encode? = some st) :
    p.WF ∧ st = p.statement := by
  unfold encode? at h
  split at h
  · rename_i ok
    rw [countCells_eq, wordExact_iff] at ok
    refine ⟨⟨ok.1, ok.2.1, ?_⟩, (Option.some.inj h).symm⟩
    have e := ok.2.2
    cases p <;> simp only [fieldsExact, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, wordExact_iff] at e
    all_goals first | exact e | skip
    refine ⟨e.1, e.2.1, fun n hn => ?_, e.2.2.2⟩
    have a := e.2.2.1 n hn
    cases n with
    | atom => trivial
    | app => simpa only [Bool.and_eq_true, wordExact_iff] using a
  · cases h

#guard (TacticProblem.cnf [[0], [1]]).encode?.isSome
#guard (TacticProblem.cnf [[2 ^ 64]]).encode?.isNone
#guard (TacticProblem.lin 2 [⟨[1, -1], -2⟩]).encode?.isSome
#guard (TacticProblem.lin 2 [⟨[1], -2⟩]).encode?.isNone
#guard (TacticProblem.pac [[(1#64, 1)]] [(1#64, 2 ^ 31)]).encode?.isNone
#guard (TacticProblem.crt (2 ^ 64) [[1, 1]] [1, 2, 1]).encode?.isNone
#guard (TacticProblem.cc [.atom 0, .app (2 ^ 32) 0] [] 0 1).encode?.isNone

/-- What an accepted receipt establishes. -/
def Holds : TacticProblem → Prop
  | .cnf φ => CNF.Unsat φ
  | .lin _ sys => LinSystem.Unsat sys
  | .pac gens goal => PolyIdeal.Mem gens goal
  | .crt point gens goal => ∃ cs : List (List Int), cs.length = gens.length ∧
      hornerEvalZ point goal 0 = (List.range gens.length).foldl (fun acc j =>
        acc + hornerEvalZ point (cs.getD j []) 0 * hornerEvalZ point (gens.getD j []) 0) 0
  | .cc nodes hyps s t => EquivRel nodes hyps s t

end TacticProblem

/-- Low halves of a word whose low half is `ofNat n`. -/
theorem toNat_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem add_two_of_sub {x : BitVec 64} {n : Nat} (h : x - 2#64 = BitVec.ofNat 64 n) :
    x = BitVec.ofNat 64 (2 + n) := by
  rw [← ofNat_add64, ← h, BitVec.add_comm]; exact (BitVec.sub_add_cancel x _).symm

theorem getD_mem {α : Type} {xs : List α} {d : α} {k : Nat} (h : k < xs.length) : xs.getD k d ∈ xs := by
  have : xs.getD k d = xs[k] := by simp [List.getD_eq_getElem?_getD, h]
  rw [this]; exact List.getElem_mem h

/-- **A checker's acceptance is about the problem in the digest.** If the checker for a problem's
mode accepted, and the tactic header, header words and statement cells it read are those of the
problem, then the problem's conclusion holds. -/
theorem checker_holds {mem : Heap} {sponge : SpongeRel} {tp : BitVec 64} (p : TacticProblem) (hwf : p.WF)
    (hran : CheckerRan mem sponge p.statement.mode p.statement.sub tp p.statement.hdr)
    (hbase : (mem tp).1 = 2#64) (hcells : HoldsCells mem p.statement.cells) : p.Holds := by
  obtain ⟨hpos, hlen, hwf⟩ := hwf
  have b0 : ∀ {a b : BitVec 64}, a = b → a.toNat = b.toNat := fun h => congrArg _ h
  cases p with
  | cnf cnf =>
    simp only [TacticProblem.statement] at hran hcells hpos hlen
    rcases hran with ⟨_, _, ⟨_, _, hb⟩, hh⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · simp only [Prod.mk.injEq] at hh
      obtain ⟨h0, h1, _, _⟩ := hh
      have hl := cnfCells_length cnf
      refine lratRupBook_sound hb rfl rfl ⟨?_, ?_⟩
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]
      · dsimp only
        rw [← h0, toNat_ofNat32 (by omega), ← h1, hbase]
        exact cnfCells_at hlen hwf hcells
    all_goals exact absurd h (by decide)
  | lin nVars sys =>
    simp only [TacticProblem.statement] at hran hcells hpos hlen
    rcases hran with ⟨h, _⟩ | ⟨_, _, ⟨_, _, hb⟩, hh⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · simp only [Prod.mk.injEq] at hh
      obtain ⟨h0, h1, _, _⟩ := hh
      have hl : (linCells nVars sys).length = (nVars + 1) * sys.length := by simp [linCells]
      rw [hl] at hpos hlen
      have hk : 0 < sys.length := Nat.pos_of_mul_pos_left hpos
      have hk32 : sys.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hlen
      have hv32 : nVars < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hk)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ nVars)) hlen)
      refine farkasLiaBook_sound (nVars := nVars) (kIneqs := sys.length) hb rfl rfl rfl
        ⟨?_, ?_, rfl, fun q hq => (hwf q hq).1, ?_, ?_⟩
      · dsimp only; rw [← h0, toNat_ofNat32 hv32]
      · dsimp only; rw [← h1, toNat_ofNat32 hk32]
      · intro i hi j hj
        have hm := hwf _ (getD_mem (d := ⟨[], 0⟩) hi)
        rw [hbase, linCells_at hk hcells hi (Nat.le_of_lt hj)]
        simp only [hj, ↓reduceIte]
        exact (unpack_packCoeff (hm.2.1 _ (getD_mem (by rw [hm.1]; exact hj)))).symm
      · intro i hi
        have hm := hwf _ (getD_mem (d := ⟨[], 0⟩) hi)
        rw [hbase, linCells_at hk hcells hi (Nat.le_refl _)]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact (unpack_packCoeff hm.2.2).symm
    all_goals exact absurd h (by decide)
  | pac gens goal =>
    simp only [TacticProblem.statement] at hran hcells hpos hlen
    rcases hran with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, _, hb⟩, hh⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [Prod.mk.injEq] at hh
      obtain ⟨h0, h1, h2, _⟩ := hh
      have hptr := add_two_of_sub h1.symm
      have hl := polyCells_length termCell gens goal
      refine pacMergeBook_sound hb rfl rfl rfl ⟨?_, ?_, ?_⟩
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]
      · intro j hj
        dsimp only at hj ⊢
        rw [← h0, toNat_ofNat32 (by omega)] at hj
        have hg := getD_mem (d := []) hj
        have hglen : (gens.getD j []).length < 2 ^ 32 := by
          have := flatOff_add_le gens hj; omega
        rw [hbase, polyCells_desc hcells hj]
        dsimp only
        rw [toNat_ofNat32 hglen]
        exact (sPolySlice_eq (hwf.1 _ hg) (fun i hi => polyCells_gen _ hcells hj hi)).symm
      · dsimp only
        rw [hptr, ← h2, toNat_ofNat32 (by omega), ← Nat.add_assoc]
        exact (sPolySlice_eq hwf.2 (fun i hi => polyCells_goal _ hcells hi)).symm
    · exact absurd h (by decide)
  | crt point gens goal =>
    simp only [TacticProblem.statement] at hran hcells hpos hlen
    rcases hran with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, _, hb⟩, hh⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [↓reduceIte, Prod.mk.injEq] at hh
      obtain ⟨h0, h1, h2, h3⟩ := hh
      have hptr := add_two_of_sub h1.symm
      have hl := polyCells_length coeffCell gens goal
      have hgen : ∀ j < gens.length, gens.getD j [] =
          UniPolySlice mem (mem (2#64 + BitVec.ofNat 64 j)).1 0 (mem (2#64 + BitVec.ofNat 64 j)).2.toNat := by
        intro j hj
        have hg := getD_mem (d := []) hj
        have hglen : (gens.getD j []).length < 2 ^ 32 := by
          have := flatOff_add_le gens hj; omega
        rw [polyCells_desc hcells hj]
        dsimp only
        rw [toNat_ofNat32 hglen]
        exact (uniPolySlice_eq (hwf.2.1 _ hg) (fun i hi => polyCells_gen _ hcells hj hi)).symm
      have hs := (pacCrt4Book_sound (evalR := point) (gens := gens) (g := goal) hb rfl rfl rfl ⟨?_, ?_, ?_, ?_⟩).1
      · dsimp only at hs
        refine ⟨(List.range gens.length).map fun j =>
          UniPolySlice mem (mem ((mem ((mem (tp + 2#64)).2 + 2#64)).1 + BitVec.ofNat 64 j)).1 0
            (mem ((mem ((mem (tp + 2#64)).2 + 2#64)).1 + BitVec.ofNat 64 j)).2.toNat, by simp, ?_⟩
        refine hs.symm.trans ?_
        rw [hbase]
        unfold crt4TailSumZ
        simp only [Nat.sub_zero, Nat.zero_add]
        have hcongr : ∀ (ls : List Nat) (f g : Nat → Int) (a : Int), (∀ i ∈ ls, f i = g i) →
            ls.foldl (fun acc i => acc + f i) a = ls.foldl (fun acc i => acc + g i) a := by
          intro ls f g
          induction ls with
          | nil => intros; rfl
          | cons x xs ih =>
            intro a hfg
            simp only [List.foldl_cons]
            rw [hfg x List.mem_cons_self]
            exact ih _ (fun i hi => hfg i (List.mem_cons_of_mem _ hi))
        apply hcongr
        intro j hj
        have hj := List.mem_range.mp hj
        rw [getD_map_range' _ _ hj, hgen j hj]; rfl
      · dsimp only; rw [← h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.1]
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]
      · intro j hj
        dsimp only at hj ⊢
        rw [← h0, toNat_ofNat32 (by omega)] at hj
        rw [hbase]; exact hgen j hj
      · dsimp only
        rw [hptr, ← h2, toNat_ofNat32 (by omega), ← Nat.add_assoc]
        exact (uniPolySlice_eq hwf.2.2 (fun i hi => polyCells_goal _ hcells hi)).symm
    · exact absurd h (by decide)
  | cc nodes hyps s t =>
    simp only [TacticProblem.statement] at hran hcells hpos hlen
    rcases hran with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨_, _, _, hb⟩, hh⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [Prod.mk.injEq] at hh
      obtain ⟨h0, h1, _, _⟩ := hh
      obtain ⟨hsn, htn, hnodes, hhyps⟩ := hwf
      have hl : (ccCells nodes hyps s t).length = nodes.length + (hyps.length + 1) := by simp [ccCells]
      have hnl : (nodes.map nodeCell).length = nodes.length := by simp
      have htail : ∀ k < hyps.length + 1, mem (2#64 + BitVec.ofNat 64 nodes.length + BitVec.ofNat 64 k) =
          (BitVec.ofNat 64 ((hyps ++ [(s, t)]).getD k (0, 0)).1, BitVec.ofNat 64 ((hyps ++ [(s, t)]).getD k (0, 0)).2) := by
        intro k hk
        rw [BitVec.add_assoc, ofNat_add64, hcells _ (by omega), ccCells]
        conv => lhs; arg 2; rw [← hnl]
        rw [getD_append_add, getD_map_lt _ _ (0, 0) _ (by simpa using hk)]
      refine ccBook_sound hb rfl rfl rfl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]
      · dsimp only; rw [← h1, toNat_ofNat32 (by omega)]
      · intro u hu
        dsimp only at hu ⊢
        rw [← h0, toNat_ofNat32 (by omega)] at hu
        rw [hbase, hcells u (by omega), ccCells, getD_append_lt _ _ _ (by omega), getD_map_lt _ _ (.atom 0) _ hu]
        have hget : nodes[u]? = some (nodes.getD u (.atom 0)) := by
          simp [List.getD_eq_getElem?_getD, hu]
        have hn := hnodes _ (getD_mem (d := .atom 0) hu)
        rw [hget]
        cases hnode : nodes.getD u (.atom 0) with
        | atom sym =>
          intro htag
          exfalso
          have hz : extractField64 0 32 (0#64 ||| (BitVec.ofNat 64 sym <<< 32)) = 0#64 := bv64_pack32_lo (by decide)
          rw [BitVec.zero_or] at hz
          simp only [nodeCell] at htag
          rw [hz] at htag; exact absurd htag (by decide)
        | app f a =>
          intro _
          rw [hnode] at hn
          simp only [nodeCell]
          rw [bv64_pack32_hi (by decide) (by rw [toNat_ofNat32 hn.1]; exact hn.1), toNat_ofNat32 hn.1,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.2]
      · intro k hk
        dsimp only at hk ⊢
        rw [← h1, toNat_ofNat32 (by omega)] at hk
        have hkm := hhyps _ (getD_mem (d := (0, 0)) hk)
        rw [← h0, toNat_ofNat32 (by omega), hbase, htail k (by omega), getD_append_lt _ _ _ hk,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkm.1, Nat.mod_eq_of_lt hkm.2]
        simp [List.getD_eq_getElem?_getD, hk]
      · dsimp only
        rw [← h0, ← h1, toNat_ofNat32 (by omega), toNat_ofNat32 (by omega), hbase, htail _ (by omega)]
        have := getD_append_add hyps [(s, t)] (0, 0) 0
        rw [Nat.add_zero] at this
        rw [this]; rfl
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]; exact hsn
      · dsimp only; rw [← h0, toNat_ofNat32 (by omega)]; exact htn

/-! ## 9. Receipts -/

namespace TacticProblem

/-- The blocks a receiver of an export hashes: the digest, the proposition, the port, the root. -/
def exportBlocks (H : Sponge64) (p : TacticProblem) (schema id : BitVec 64) (salt : Hash256) : List Block64 :=
  let P := predHash H id (p.statement.digest H)
  p.statement.digestBlocks H ++ predBlocks H id (p.statement.digest H) ++
    drglinkBusCommit48Blocks H schema P salt ++
    [busSettleBlock p.statement.mode p.statement.sub (drglinkBusCommit48 H schema P salt)]

/-- The root `R_11` settles for the port commitment to `App⁴(Const id, d0, d1, d2, d3)`, `d` the
digest of the problem. -/
def exportRoot (H : Sponge64) (p : TacticProblem) (schema id : BitVec 64) (salt : Hash256) : Hash256 :=
  H (busSettleBlock p.statement.mode p.statement.sub
    (drglinkBusCommit48 H schema (predHash H id (p.statement.digest H)) salt))

end TacticProblem

theorem arg1_unpack (p : TacticProblem) (b : Bool) :
    (ReflReqHdr.unpack (p.statement.arg1 b)).mode = p.statement.mode ∧
    (ReflReqHdr.unpack (p.statement.arg1 b)).subMode = p.statement.sub ∧
    ((ReflReqHdr.unpack (p.statement.arg1 b)).useBus = 1#64 ↔ b = true) ∧
    extractField64 0 32 (p.statement.mode ||| (p.statement.sub <<< 32)) = p.statement.mode ∧
    extractField64 32 32 (p.statement.mode ||| (p.statement.sub <<< 32)) = p.statement.sub := by
  cases p <;> cases b <;> (dsimp only [TacticProblem.statement, TacticStatement.arg1]; decide)

/-- **A standalone receipt names its problem.** Take any accepted run of the emitted book
`reflectiveTacticsSemBook` from its entry region, with the public words a receiver checks: the
request header of the problem's mode without export, and the settled root equal to the digest the
receiver computes from its own problem `p`. Then `p`'s conclusion holds, or two distinct blocks
collide among those the run queried and those the receiver hashed.

`hsem` is what `book_sound` and the proof system give; `hwf` is a decidable size check on `p`. -/
theorem reflectiveReceipt_sound (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem reflectiveTacticsSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    (p : TacticProblem) (hwf : p.WF)
    (harg : rec.arg1 = p.statement.arg1 false)
    (hroot : readHash4 mem rec.ret = p.statement.digest H) :
    ∃ traceBlocks : List Block64,
      (∀ b ∈ traceBlocks, TraceQueriedSponge reflectiveTacticsSemBook mem H b rec) ∧
      (CollisionAmong H (fun b => b ∈ traceBlocks ∨ b ∈ p.statement.digestBlocks H) ∨ p.Holds) := by
  obtain ⟨tr, htr, hbook⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨tr, htr, ?_⟩
  rcases collisionAmong_or_injOn H (fun b => b ∈ tr ∨ b ∈ p.statement.digestBlocks H) with hc | hInj
  · exact Or.inl hc
  refine Or.inr ?_
  obtain ⟨h, dig, hran, hdig, hret, _⟩ := reflectiveRoot_sound hbook hentry hok
  obtain ⟨hm, hs, hb, he1, he2⟩ := arg1_unpack p false
  rw [harg, hm, hs] at hran hdig
  rw [harg] at hret
  rw [hret (fun h => by simpa using hb.mp h)] at hroot
  obtain ⟨_, _, hh, hbase, hcells⟩ := stmtDigest_binds hInj (fun _ hb => Or.inl hb) hdig p.statement
    (fun _ hb => Or.inr hb) hwf.1 (Nat.lt_trans hwf.2.1 (by decide)) hroot
  rw [hh] at hran
  exact checker_holds p hwf hran hbase hcells

/-- **An exported commitment names its problem.** As `reflectiveReceipt_sound`, for a run with
export: whenever the settled root is the one of a port commitment that opens (under some schema,
constant and salt) to the proposition carrying `p`'s digest, `p`'s conclusion holds, or two distinct
blocks collide among those the run queried and those the opening hashes. -/
theorem reflectiveExport_sound (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem reflectiveTacticsSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    (p : TacticProblem) (hwf : p.WF) (schema id : BitVec 64) (salt : Hash256)
    (harg : rec.arg1 = p.statement.arg1 true)
    (hroot : readHash4 mem rec.ret = p.exportRoot H schema id salt) :
    ∃ traceBlocks : List Block64,
      (∀ b ∈ traceBlocks, TraceQueriedSponge reflectiveTacticsSemBook mem H b rec) ∧
      (CollisionAmong H (fun b => b ∈ traceBlocks ∨ b ∈ p.exportBlocks H schema id salt) ∨ p.Holds) := by
  obtain ⟨tr, htr, hbook⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨tr, htr, ?_⟩
  rcases collisionAmong_or_injOn H (fun b => b ∈ tr ∨ b ∈ p.exportBlocks H schema id salt) with hc | hInj
  · exact Or.inl hc
  refine Or.inr ?_
  have hst : ∀ b, b ∈ p.statement.digestBlocks H ∨ b ∈ predBlocks H id (p.statement.digest H) ∨
      b ∈ drglinkBusCommit48Blocks H schema (predHash H id (p.statement.digest H)) salt ∨
      b = busSettleBlock p.statement.mode p.statement.sub
        (drglinkBusCommit48 H schema (predHash H id (p.statement.digest H)) salt) →
      b ∈ tr ∨ b ∈ p.exportBlocks H schema id salt := fun b hb => Or.inr (by
    simp only [TacticProblem.exportBlocks, List.mem_append, List.mem_singleton]
    rcases hb with h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h)
  obtain ⟨h, dig, hran, hdig, _, hbus⟩ := reflectiveRoot_sound hbook hentry hok
  obtain ⟨hm, hs, hb, he1, he2⟩ := arg1_unpack p true
  rw [harg, hm, hs] at hran hdig hbus
  obtain ⟨hdig32, _, _, hbus⟩ := hbus (hb.mpr rfl)
  obtain ⟨schema', id', salt', qP, qB, qS, hret⟩ := busExport_sound hbus rfl rfl
  dsimp only at qP qB qS hret
  rw [he1, he2] at qS hret
  rw [bv64_pack32_lo hdig32] at qP qB qS hret
  obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := block64_eq
    (hInj _ _ (Or.inl qS) (hst _ (.inr (.inr (.inr rfl)))) (hret.symm.trans hroot))
  have hc : drglinkBusCommit48 H schema' (predHash H id' (readHash4 mem dig)) salt' =
      drglinkBusCommit48 H schema (predHash H id (p.statement.digest H)) salt := by
    cases h1 : drglinkBusCommit48 H schema' (predHash H id' (readHash4 mem dig)) salt'
    cases h2 : drglinkBusCommit48 H schema (predHash H id (p.statement.digest H)) salt
    rw [h1, h2] at c0 c1 c2 c3 c4 c5
    exact (Digest48.mk.injEq ..).mpr ⟨hash256_of_words c0 c1 c2 c3, c4, c5⟩
  obtain ⟨_, hP, _⟩ := drglinkBusCommit48_inj_on hInj (fun b hb => Or.inl (qB b hb))
    (fun b hb => hst b (.inr (.inr (.inl hb)))) hc
  obtain ⟨_, hD⟩ := predHash_inj hInj (fun b hb => Or.inl (qP b hb)) (fun b hb => hst b (.inr (.inl hb))) hP
  obtain ⟨_, _, hh, hbase, hcells⟩ := stmtDigest_binds hInj (fun _ hb => Or.inl hb) hdig p.statement
    (fun b hb => hst b (.inl hb)) hwf.1 (Nat.lt_trans hwf.2.1 (by decide)) hD
  rw [hh] at hran
  exact checker_holds p hwf hran hbase hcells

/-! ### The five readings of a standalone receipt -/

section Families

variable (H : Sponge64) (mem : Heap) (rec : SRec)
  (hsem : BookSem reflectiveTacticsSemBook mem (SemSponge H) rec)
  (hentry : rec.region = 0#64) (hok : rec.status = 0#64)

/-- The two public words of a standalone receipt for `p`, and `p`'s size check. -/
def ReceiptFor (p : TacticProblem) : Prop :=
  p.WF ∧ rec.arg1 = p.statement.arg1 false ∧ readHash4 mem rec.ret = p.statement.digest H

/-- A collision among the blocks the run queried and the receiver hashed for `p`. -/
def ReceiptCollision (p : TacticProblem) : Prop :=
  ∃ traceBlocks : List Block64,
    (∀ b ∈ traceBlocks, TraceQueriedSponge reflectiveTacticsSemBook mem H b rec) ∧
    CollisionAmong H (fun b => b ∈ traceBlocks ∨ b ∈ p.statement.digestBlocks H)

include hsem hentry hok

theorem receipt_or_collision {p : TacticProblem} (h : ReceiptFor H mem rec p) :
    ReceiptCollision H mem rec p ∨ p.Holds := by
  obtain ⟨tr, htr, hc | hp⟩ := reflectiveReceipt_sound H mem rec hsem hentry hok p h.1 h.2.1 h.2.2
  · exact Or.inl ⟨tr, htr, hc⟩
  · exact Or.inr hp

/-- Compare the standalone receipt to the admitted encoding. The caller supplies
the receiver's original problem and the public words, with no separate size proof. -/
theorem admitted_receipt_or_collision {p : TacticProblem} {st : TacticStatement}
    (enc : p.encode? = some st) (arg : rec.arg1 = st.arg1 false)
    (root : readHash4 mem rec.ret = st.digest H) : ReceiptCollision H mem rec p ∨ p.Holds := by
  obtain ⟨wf, rfl⟩ := TacticProblem.wf_of_encode enc
  exact receipt_or_collision H mem rec hsem hentry hok ⟨wf, arg, root⟩

/-- LRAT: every assignment falsifies the receiver's CNF. -/
theorem lratReceipt_unsat {φ : CNF} (h : ReceiptFor H mem rec (.cnf φ)) :
    ReceiptCollision H mem rec (.cnf φ) ∨ ∀ α : Nat → Bool, evalCNF α φ = false :=
  receipt_or_collision H mem rec hsem hentry hok h

/-- Farkas: the receiver's system has no integer solution. -/
theorem farkasReceipt_unsat {nVars : Nat} {sys : LinSystem} (h : ReceiptFor H mem rec (.lin nVars sys)) :
    ReceiptCollision H mem rec (.lin nVars sys) ∨
      ∀ x : Nat → Int, ¬ ∀ ineq ∈ sys, dotInt ineq.coeffs x ≤ ineq.rhs :=
  receipt_or_collision H mem rec hsem hentry hok h

/-- Sparse polynomial mode: the receiver's goal is in the ideal its generators generate. -/
theorem pacReceipt_mem {gens : List SPoly} {goal : SPoly} (h : ReceiptFor H mem rec (.pac gens goal)) :
    ReceiptCollision H mem rec (.pac gens goal) ∨ ∃ cs : List SPoly, cs.length = gens.length ∧
      ∀ env : Fin 4 → Int, goal.eval env = SPoly.linComb env cs gens :=
  receipt_or_collision H mem rec hsem hentry hok h

/-- CRT mode: at the receiver's point `r`, `goal(r)` is an integer combination of the `gens(r)`.
This is a statement about one point, not ideal membership. -/
theorem crtReceipt_point {point : Nat} {gens : List (List Int)} {goal : List Int}
    (h : ReceiptFor H mem rec (.crt point gens goal)) :
    ReceiptCollision H mem rec (.crt point gens goal) ∨ (TacticProblem.crt point gens goal).Holds :=
  receipt_or_collision H mem rec hsem hentry hok h

/-- Congruence closure: the queried equality follows from the receiver's hypotheses. -/
theorem ccReceipt_equiv {nodes : List CcNode} {hyps : List (Nat × Nat)} {s t : Nat}
    (h : ReceiptFor H mem rec (.cc nodes hyps s t)) :
    ReceiptCollision H mem rec (.cc nodes hyps s t) ∨ EquivRel nodes hyps s t :=
  receipt_or_collision H mem rec hsem hentry hok h

end Families

#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveReceipt_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.reflectiveExport_sound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.lratReceipt_unsat
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.farkasReceipt_unsat
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.pacReceipt_mem
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.crtReceipt_point
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.ccReceipt_equiv
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.exprHash_reflPredExpr

end PanZk.ZkLean.ReflectiveTacticBooks
