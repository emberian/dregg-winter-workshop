-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairBook
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SemBookFuel

/-! Replay only the closed family of children used by the net account
pass. Every possible call in these sources has a constant callee in the
same family. In particular none can reach dispatch or position. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

namespace Replay

def ids : List Word := [27#64,28#64,30#64,31#64,33#64,34#64,39#64,40#64]

private def learn (n : Nat) (known : List Nat) : SOp → List Nat
  | .const v => if v ∈ ids then n :: known else known
  | _ => known

private def allowed (known : List Nat) : SOp → Bool
  | .call _ k _ _ _ _ => known.contains k
  | .callRow0 .. | .look .. | .peek .. => false
  | _ => true

private def scan (n : Nat) (known : List Nat) : List SOp → Bool
  | [] => true
  | op :: ops => op.noField && allowed known op &&
      scan (n + op.outs) (learn n known op) ops

private def closed (s : SemSrc) := scan (2 + s.ncarry) [] s.ops

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

private theorem head_closed : closed dataHeadSrc = true := by decide +kernel
private theorem block_closed : closed dataBlockSrc = true := by decide +kernel
private theorem text_closed : closed textSrc = true := by decide +kernel
private theorem account_closed : closed accountSrc = true := by decide +kernel
private theorem distinct_closed : closed distinctSrc = true := by decide +kernel
private theorem program_closed : closed programSrc = true := by decide +kernel
private theorem curve_closed : closed curveSrc = true := by decide +kernel
private theorem reduces_closed : closed reducesSrc = true := by decide +kernel

theorem runPair_noLook :
    (SemM.regionC 45 "run_pair" 1 4 runPair).ops.all SemBookLookFree.sopNoLook = true := by
  decide +kernel

/-- A dynamic callee, dispatch, and the replacement position walk
are outside the checked family, even under a guard. -/
theorem boundaries :
    scan 2 [] [.const 31#64, .call 0 2 0 1 [] false] = true ∧
    scan 2 [] [.const 31#64, .call 0 1 0 1 [] false] = false ∧
    scan 2 [] [.const 25#64, .call 0 2 0 1 [] false] = false ∧
    scan 2 [] [.const 32#64, .call 0 2 0 1 [] true] = false := by decide +kernel

set_option maxHeartbeats 320000
set_option maxRecDepth 2200

private def Known (es : ESt) (ks : List Nat) : Prop :=
  ∀ i ∈ ks, i < es.vals.length ∧ es.v i ∈ ids

private def Safe (es : ESt) : Prop :=
  ∀ c ∈ es.log.filterMap callRec, c.region ∈ ids

private theorem learn_ok {es : ESt} {ks : List Nat} (ok : Known es ks)
    (op : SOp) (nf : op.noField = true) :
    Known (estep es op) (learn es.vals.length ks op) := by
  obtain ⟨len,ext⟩ := estep_vals_len_and_extends es op nf
  have keep : Known (estep es op) ks := by
    intro i hi
    obtain ⟨lt,h⟩ := ok i hi
    have agree : Agree (estep es op).v es := Agree.of_extends ext (fun _ _ => rfl)
    exact ⟨by omega,by rw [agree i lt]; exact h⟩
  cases op <;> try exact keep
  case const v =>
    rw [learn]
    split
    · rename_i target
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simpa [estep,ESt.push,ESt.pushAll,ESt.v,List.getD_eq_getElem?_getD] using target
      · exact keep i hi
    · exact keep

private theorem allowed_ok {es : ESt} {ks : List Nat} (ok : Known es ks)
    (safe : Safe es) (op : SOp) (h : allowed ks op = true) :
    Safe (estep es op) := by
  cases op <;> simp only [allowed,Bool.false_eq_true] at h
  case call _ k _ _ _ _ =>
    have valid := (ok k (List.contains_iff_mem.mp h)).2
    simp only [estep,callOp]
    split
    · intro c hc
      simp only [ESt.push,ESt.pushAll,ESt.ask,List.filterMap_append,List.mem_append,
        List.filterMap_cons,callRec,List.filterMap_nil,List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact safe c hc
      · exact valid
    · exact safe
  all_goals
    first
    | exact safe
    | (simp only [estep,trapOp,readOp,hashReadOp,allocOp,hashOp,hashAlOp,treadOp,
        blockOp,twistRdOp,twistWrOp]
       try split
       all_goals
         simpa only [Safe,ESt.push,ESt.pushAll,ESt.ask,List.filterMap_append,
           List.filterMap_cons,callRec,List.filterMap_nil,List.append_nil] using safe)

private theorem scan_ok {es : ESt} {ks : List Nat} {ops : List SOp}
    (ok : Known es ks) (safe : Safe es) (h : scan es.vals.length ks ops = true) :
    Safe (ops.foldl estepX (es, [])).1 := by
  induction ops generalizing es ks with
  | nil => exact safe
  | cons op ops ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [List.foldl_cons,estepX_of_noField op h.1.1]
    apply ih (learn_ok ok op h.1.1) (allowed_ok ok safe op h.1.2)
    rw [(estep_vals_len_and_extends es op h.1.1).1]
    exact h.2

private theorem old_closed (s : SemSrc) (h : s ∈ sbpfEvidenceBook.srcs)
    (inSet : w64 s.regionId ∈ ids) : closed s = true := by
  have atId {t : SemSrc} {i : Nat} (mem : t ∈ outerSrcs) (id : t.regionId = i)
      (ok : closed t = true) (eq : w64 s.regionId = w64 i) : closed s = true := by
    rw [outer_unique mem s h (by rw [id]; exact eq)]
    exact ok
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at inSet
  rcases inSet with e | e | e | e | e | e | e | e
  · exact atId (by simp [outerSrcs]) dataHeadSrc_meta.1 head_closed e
  · exact atId (by simp [outerSrcs]) dataBlockSrc_meta.1 block_closed e
  · exact atId (by simp [outerSrcs]) textSrc_meta.1 text_closed e
  · exact atId (by simp [outerSrcs]) accountSrc_meta.1 account_closed e
  · exact atId (by simp [outerSrcs]) distinctSrc_meta.1 distinct_closed e
  · exact atId (by simp [outerSrcs]) programSrc_meta.1 program_closed e
  · exact atId (by simp [outerSrcs]) curveSrc_meta.1 curve_closed e
  · exact atId (by simp [outerSrcs]) reducesSrc_meta.1 reduces_closed e

private def Extra (s : SemSrc) : Prop :=
  s.cost = 1 ∧ w64 s.regionId ∉ ids ∧
    (w64 s.regionId = 45#64 → s = SemM.regionC 45 "run_pair" 1 4 runPair)

private theorem extra (r nc : Nat) (name : String) (body : SemM Wire)
    (out : w64 r ∉ ids) (ne : w64 r ≠ 45#64) : Extra (SemM.regionC r name 1 nc body) := by
  have facts := (semRegionC_no_slots r name 1 nc body).1
  unfold Extra
  rw [facts]
  exact ⟨rfl,out,fun e => absurd e ne⟩

private theorem classifyAux {s d p a b c e : SemSrc} {xs : List SemSrc}
    (hd : Extra d) (hp : Extra p) (ha : Extra a) (hb : Extra b) (hc : Extra c) (he : Extra e)
    (h : s ∈ ((xs.set 25 d).set 32 p) ++ [a,b,c,e]) : s ∈ xs ∨ Extra s := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_or_eq_of_mem_set h with h | rfl
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact .inl h
      · exact .inr hd
    · exact .inr hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    right
    rcases h with rfl | rfl | rfl | rfl <;> assumption

private theorem classify (s : SemSrc) (h : s ∈ book.srcs) :
    s ∈ sbpfEvidenceBook.srcs ∨ Extra s := by
  have pair : Extra (SemM.regionC 45 "run_pair" 1 4 runPair) := by
    have eq : (SemM.regionC 45 "run_pair" 1 4 runPair).cost = 1 ∧
        (SemM.regionC 45 "run_pair" 1 4 runPair).regionId = 45 := by
      rw [(semRegionC_no_slots 45 "run_pair" 1 4 runPair).1]
      exact ⟨rfl,rfl⟩
    exact ⟨eq.1,by rw [eq.2]; decide,fun _ => rfl⟩
  exact classifyAux (extra 25 4 "dispatch" dispatch (by decide) (by decide))
    (extra 32 2 "position" positionForMessage (by decide) (by decide)) pair
    (extra 46 2 "invoke" invoke (by decide) (by decide))
    (extra 47 8 "join_accounts" joinAccounts (by decide) (by decide))
    (extra 48 7 "join_data" dataWords (by decide) (by decide)) h

variable {mem : Heap} {sponge : SpongeRel} {r : SRec}

/-- Reuse the *same* source, replies and child records. This applies
only to the checked family, including its recursive calls. -/
theorem original (run : BookSem book mem sponge r) (id : r.region ∈ ids) :
    BookSem sbpfEvidenceBook mem sponge r := by
  induction run with
  | mk r calls runs _ ih =>
    obtain ⟨s,hs,eq,len,rs,ret,fo,st,log,rep⟩ := runs
    rw [← eq] at id
    have old := (classify s hs).resolve_right (fun h => h.2.1 id)
    refine .mk r calls ⟨s,old,eq,len,rs,ret,fo,st,log,rep⟩ ?_
    have safe : Safe (s.ops.foldl estepX (einit s r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1 := by
      apply scan_ok (ks := []) (by simp [Known]) (by simp [Safe,einit])
      simp only [einit,List.length_append,List.length_cons,List.length_nil,len]
      exact old_closed s old id
    intro c hc
    rw [← log] at hc
    exact ih c (log ▸ hc) (safe c hc)

theorem costs (s : SemSrc) (h : s ∈ book.srcs) : 1 ≤ s.cost ∧ s.cost < 2^64 := by
  rcases classify s h with old | new
  · exact sbpfEvidenceBook_costs s old
  · rw [new.1]; decide

theorem source (s : SemSrc) (h : s ∈ book.srcs) (id : w64 s.regionId = 45#64) :
    s = SemM.regionC 45 "run_pair" 1 4 runPair := by
  rcases classify s h with old | new
  · have eq := congrArg BitVec.toNat id
    simp only [w64,BitVec.toNat_ofNat] at eq
    simp only [sbpfEvidenceBook,List.mem_append] at old
    rcases old with m | m
    · have := relocate_mem_regionId_lt s m; omega
    · have := (outerSrcs_meta s m).2.1; omega
  · exact new.2.2 id

#assert_std_axioms original costs source runPair_noLook boundaries

end Replay

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
