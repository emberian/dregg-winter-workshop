import PanZk.WitnessedCall.ResponseReveal
import PanZk.WitnessedCall.ValueCommit

/-! # `PanZk.WitnessedCall.ResponseBody` — an event-stream body read and partly revealed

The body of a streamed response as the prover lays it in the arena: a stream of `blen` bytes at
cell `bb`, a list of event cells (`(node, next)`, then a cell whose first word is the length of the
event's line before its data), each node a checked parse tree of the event's JSON.

* `sse_ev` on `(cell, pos)`, carried `[bb, tb, tb2, blen]`: one lane an event: the line before the
  data (printable, no `data` field), `data: `, the JSON value by `json_val`, an empty line; at the
  end of the list the position is `blen`. Its contract (`sseC`) gives the body from `pos` as events
  (`eventEnc`), so (`responseView_events`) the view of the whole body is the array of the events'
  values, held by the list cells.
* `resp_body` on `(adv, pub)`, carried `[tb, tb2]`: reads the body's cells from the advice at
  `adv`, checks the events, then each reveal (`Rev`): `first` by `first_at` against a run of bytes
  the cell `pub + i` names, `text` by `text_at` into a text stream the advice names, whose
  commitment (`val_commit`, under the salt the advice names) must be the four words the cell
  `pub + i` points to. Its contract (`bodyC`): the body's view is an array `xs` of values with
  RFC 8259 numbers, and every reveal holds of it (`RevsOk`).

What the cells at `pub` hold is what a verifier is shown; a root that calls `resp_body` binds them
to its public output. `shownFirst_holds` and `committedText_holds` put a reveal that `RevsOk` gives
in the relation's terms (`RevealHolds`). -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. The line before an event's data -/

/-- The line of `pl` bytes at `pos` before an event's data (none when `pl = 0`): the mask of
"printable, not starting with `d`, ended by LF", and where the data line starts. -/
def preW (tx : TextIds) (bb tb pos pl : W .u64) : SemM (W .mask × W .u64) := do
  let hasPre ← neZeroW pl
  let b0 ← byteAtW bb pos
  let c100 ← constW 100#64
  let isD ← eqW b0 c100
  let notD ← notW isD
  let okPre ← scanOkW tx bb tb pos pl 14
  let p1 ← addW pos pl
  let okLf ← mW bb p1 [10]
  let p2 ← addKW p1 1#64
  let p ← muxW hasPre p2 pos
  let o0 ← andW notD okPre
  let o1 ← andW o0 okLf
  let nHas ← notW hasPre
  let ok ← orW nHas o1
  pure (ok, p)

theorem bwp_preW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} (tx : TextIds) (htx : tx.part < 2 ^ 64)
    (hCp : C tx.part = partC) {bb tb pos pl : W .u64}
    (hb : bb.id < n) (ht : tb.id < n) (hp : pos.id < n) (hl : pl.id < n)
    (htab : TableOk mem (V tb.id)) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (preW tx bb tb pos pl) (fun o n' _ =>
      n < n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      ((V pos.id).toNat < 2 ^ 60 → (V pl.id).toNat < 2 ^ 60 → (V o.1.id).getLsbD 0 = true →
        ∃ pre, PreOk pre ∧ (V pos.id).toNat ≤ (V o.2.id).toNat ∧ (V o.2.id).toNat < 2 ^ 61 ∧
          streamBytes mem (V bb.id) (V pos.id).toNat ((V o.2.id).toNat - (V pos.id).toNat) =
            (if pre = [] then [] else pre ++ [10]))) := by
  unfold preW
  refine (SemBWP.of_semWP (wp_neZeroW hl)).step ?_
  intro hasPre n1 _ _ ⟨hn1, hhasPre, _, hhasPrev⟩
  refine (bwp_byteAtW (by omega) (by omega)).step ?_
  intro b0 n2 _ _ ⟨hn2, hb0, hb0v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c100 n3 _ _ ⟨hn3, hc100, _, hc100v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isD n4 _ _ ⟨hn4, hisD, _, hisDv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro notD n5 _ _ ⟨hn5, hnotD, _, hnotDv⟩
  refine (bwp_scanOkW tx htx hCp strScanStep strScanStep_lt 14 (by decide) (by omega) (by omega)
    (by omega) (by omega) htab).step ?_
  intro okPre n6 _ _ ⟨hn6, hokPre, hokPrev⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p1 n7 _ _ ⟨hn7, hp1, _, hp1v⟩
  refine (bwp_mW' [10] (by omega) (by omega) (by decide)).step ?_
  intro okLf n8 _ _ ⟨hn8, hokLf, hokLfv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n9 _ _ ⟨hn9, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro p n10 _ _ ⟨hn10, hpp, _, hpv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o0 n11 _ _ ⟨hn11, ho0, _, ho0v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o1 n12 _ _ ⟨hn12, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nHas n13 _ _ ⟨hn13, hnHas, _, hnHasv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n14 _ _ ⟨hn14, hok, _, hokv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, by show ok.id < _; omega, by show p.id < _; omega,
    fun hpos hpl hbit => ?_⟩)
  change (V ok.id).getLsbD 0 = true at hbit
  show ∃ pre, PreOk pre ∧ (V pos.id).toNat ≤ (V p.id).toNat ∧ (V p.id).toNat < 2 ^ 61 ∧
    streamBytes mem (V bb.id) (V pos.id).toNat ((V p.id).toNat - (V pos.id).toNat) =
      (if pre = [] then [] else pre ++ [10])
  have hhb : (V hasPre.id).getLsbD 0 = decide (V pl.id ≠ 0#64) := by rw [hhasPrev, maskOf_getLsbD_zero]
  by_cases hz : V pl.id = 0#64
  · have hpE : V p.id = V pos.id := by rw [hpv, iteF (by rw [hhb]; simp [hz])]
    refine ⟨[], ⟨rfl, by simp⟩, by rw [hpE]; exact Nat.le_refl _, by rw [hpE]; omega, ?_⟩
    rw [hpE, Nat.sub_self]; rfl
  · have hht : (V hasPre.id).getLsbD 0 = true := by rw [hhb]; simpa using hz
    obtain ⟨m, hm⟩ : ∃ m, (V pl.id).toNat = m + 1 := ⟨(V pl.id).toNat - 1, by
      have hn : (V pl.id).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      omega⟩
    have hp1N : (V p1.id).toNat = (V pos.id).toNat + (m + 1) := by
      rw [hp1v, toNat_add_lt _ _ (by omega), hm]
    have hpN : (V p.id).toNat = (V pos.id).toNat + (m + 1) + 1 := by
      rw [hpv, iteT hht, hp2v]; rw [← hp1N]; exact toNat_addK _ 1 (by omega)
    rw [hokv, BitVec.getLsbD_or, hnHasv, not_bit, hht, ho1v, BitVec.getLsbD_and, ho0v, BitVec.getLsbD_and,
      hnotDv, not_bit, hisDv, maskOf_getLsbD_zero] at hbit
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      at hbit
    obtain ⟨⟨hnd, hpr⟩, hlf⟩ := hbit
    rw [hokPrev (by omega)] at hpr
    have hrun := of_decide_eq_true hpr
    rw [hokLfv (by simp only [List.length_cons, List.length_nil]; omega), hp1N] at hlf
    have hlf' := of_decide_eq_true hlf
    simp only [List.length_cons, List.length_nil] at hlf'
    rw [hm] at hrun
    obtain ⟨pre, hpre⟩ : ∃ pre, pre = streamBytes mem (V bb.id) (V pos.id).toNat (m + 1) := ⟨_, rfl⟩
    rw [← hpre] at hrun
    have hall := (strScan_header_iff pre).mp hrun
    have hne : pre ≠ [] := by
      intro h; have := congrArg List.length h; rw [hpre, streamBytes_length] at this; simp at this
    have hhead : pre.head? ≠ some 100 := by
      rw [hpre, streamBytes_succ]
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      intro h
      apply hnd
      rw [hb0v, hc100v, h]
    refine ⟨pre, ⟨List.all_eq_true.mpr (fun x hx => by simp [isPrint, hall x hx]), hhead⟩, by omega,
      by omega, ?_⟩
    rw [iteF hne, hpN, show (V pos.id).toNat + (m + 1) + 1 - (V pos.id).toNat = (m + 1) + 1 by omega,
      streamBytes_add, ← hpre, hlf']

/-! ## 2. The events -/

/-- `data: `. -/
def dataBytes : List Nat := [100, 97, 116, 97, 58, 32]

theorem toJList_cons (v : JVal) (vs : List JVal) : toJList (v :: vs) = .cons v (toJList vs) := rfl

def sseProg (tx : TextIds) (js : JsonIds) (id : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let pos ← arg1W
  let bb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let blen ← carryInW 3
  let l ← constW limit
  requireLtW pos l
  let cell ← consReadW c.toConsPtr
  let c1 ← addKW c 1#64
  let pre ← consReadW c1.toConsPtr
  let isNil ← isZeroW cell.1
  let atEnd ← eqW pos blen
  let preSmall ← ltW pre.1 l
  let pp ← preW tx bb tb pos pre.1
  let okData ← mW bb pp.2 dataBytes
  let e0 ← andW preSmall pp.1
  let evOk ← andW e0 okData
  let ok ← muxW isNil atEnd evOk
  requireW ok
  let vp ← addKW pp.2 6#64
  let vid ← constW (BitVec.ofNat 64 js.val)
  let cons ← notW isNil
  let e ← withGuard cons (callW vid cell.1 vp [bb, tb, tb2])
  let okEnd ← mW bb e [10, 10]
  let fin ← orW isNil okEnd
  requireW fin
  let e2 ← addKW e 2#64
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard cons (callW sid cell.2 e2 [bb, tb, tb2, blen])
  muxW isNil pos r

def sseSrc (tx : TextIds) (js : JsonIds) (id : Nat) : SemSrc :=
  SemM.regionC id "sse_ev" 1 4 (sseProg tx js id)

/-- `sse_ev` on `(cell, pos)`, carried `[bb, tb, tb2, blen]`: the body from `pos` is the events
the list cells hold. -/
def sseC : RegionContract
  | mem, c, pos, [bb, tb, tb2, blen], _ =>
    TableOk mem tb → TableFor respStep mem tb2 →
      ∃ evs : List (Bytes × JVal), LTree mem bb (toJList (evs.map (·.2))) c ∧ (∀ e ∈ evs, PreOk e.1) ∧
        pos.toNat ≤ blen.toNat ∧
        streamBytes mem bb pos.toNat (blen.toNat - pos.toNat) = evs.flatMap eventEnc
  | _, _, _, _, _ => True

theorem sse_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (js : JsonIds)
    (hjs : js.Small) (id : Nat) (hid : id < 2 ^ 64) (C : BookContracts book) (hCp : C tx.part = partC)
    (hCv : C js.val = valC) (hC : C id = sseC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (sseSrc tx js id) := by
  refine region4 book sponge C id "sse_ev" (sseProg tx js id) ?_
  intro mem a0 a1 bb tb tb2 blen V es h0 h1 h2 h3 h4 h5
  simp only [sseProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (Classical.em (TableOk mem tb)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h _ => absurd h hn⟩)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  have hpos : a1.toNat < 2 ^ 60 := by
    have := hposlt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n3 _ _ ⟨hn3, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V 0)).1 at hc0v
  change V cell.2.id = (mem (V 0)).2 at hc1v
  rw [h0] at hc0v hc1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro c1 n4 _ _ ⟨hn4, hc1id, _, _⟩
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1id)).step ?_
  intro pre n5 _ _ ⟨hn5, hpre0, hpre1, _, _⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n6 _ _ ⟨hn6, hisNil, _, hisNilv⟩
  refine (SemBWP.of_semWP (wp_eqW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro atEnd n7 _ _ ⟨hn7, hatEnd, _, hatEndv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro preSmall n8 _ _ ⟨hn8, hpreSmall, _, hpreSmallv⟩
  refine (bwp_preW tx htx hCp (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by omega) (by simpa [h3] using htab)).step ?_
  intro pp n9 _ _ ⟨hn9, hpp1, hpp2, hppf⟩
  refine (bwp_mW' dataBytes (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okData n10 _ _ ⟨hn10, hokData, hokDatav⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro e0 n11 _ _ ⟨hn11, he0, _, he0v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro evOk n12 _ _ ⟨hn12, hevOk, _, hevOkv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ok n13 _ _ ⟨hn13, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n14 _ _ ⟨hn14, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro vp n15 _ _ ⟨hn15, hvp, _, hvpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro vid n16 _ _ ⟨hn16, hvid, _, hvidv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n17 _ _ ⟨hn17, hcons, _, hconsv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro e n18 _ hn18 he hvT _
  refine (bwp_mW' [10, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okEnd n19 _ _ ⟨hn19, hokEnd, hokEndv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro fin n20 _ _ ⟨hn20, hfin, _, hfinv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n21 _ _ ⟨hn21, _, hreqf⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro e2 n22 _ _ ⟨hn22, he2, _, he2v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n23 _ _ ⟨hn23, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro r n24 _ hn24 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by dsimp only; omega) (by omega))).weaken ?_
  intro ret n25 _ _ ⟨_, _, _, _⟩
  -- the contract
  intro _ htab2
  simp only [h1, h2, h5] at hatEndv hppf hokDatav hokEndv
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc0v]
  have hokb := hreq rfl
  rw [hokv] at hokb
  by_cases hz : (mem a0).1 = 0#64
  · rw [iteT (by rw [hnilb]; simpa using hz), hatEndv, maskOf_getLsbD_zero] at hokb
    have hend : a1 = blen := of_decide_eq_true hokb
    refine ⟨[], by unfold LTree; exact hz, fun _ h => by simp at h, by rw [hend]; exact Nat.le_refl _, ?_⟩
    rw [hend, Nat.sub_self]; rfl
  · have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsv, not_bit, hnb]; rfl
    rw [iteF (by rw [hnb]; decide), hevOkv, BitVec.getLsbD_and, he0v, BitVec.getLsbD_and, hpreSmallv,
      maskOf_getLsbD_zero] at hokb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokb
    obtain ⟨⟨hps, hppb⟩, hdb⟩ := hokb
    rw [hlv, limit_toNat] at hps
    obtain ⟨prel, hpreok, hpP, hP61, hpreb⟩ := hppf hpos hps hppb
    obtain ⟨P, hP⟩ : ∃ P, P = (V pp.2.id).toNat := ⟨_, rfl⟩
    rw [← hP] at hpP hP61 hpreb hokDatav
    have hdata : streamBytes mem bb P 6 = dataBytes := by
      rw [hokDatav (by simp only [dataBytes, List.length_cons, List.length_nil]; omega)] at hdb
      exact of_decide_eq_true hdb
    have hvpN : (V vp.id).toNat = P + 6 := by rw [hvpv, hP]; exact toNat_addK _ 6 (by omega)
    have hv := hvT hcb
    simp only [hvidv, toNat_ofNat_lt _ (show js.val < 2 ^ 64 by have := hjs.1; omega), hCv, valC,
      List.map_cons, List.map_nil, h2, h3, h4] at hv
    obtain ⟨v, hvt, hvm⟩ := hv htab htab2
    obtain ⟨c', s, en, hm, _, hse, hen, hser⟩ := tree_ser mem bb v _ hvt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hvm.symm.trans hm)
    have hen' : (V e.id).toNat < 2 ^ 60 := hen
    rw [hvpN] at hse hser
    have hend : streamBytes mem bb (V e.id).toNat 2 = [10, 10] := by
      have h := hreqf rfl
      rw [hfinv, BitVec.getLsbD_or, hnb, Bool.false_or,
        hokEndv (by simp only [List.length_cons, List.length_nil]; omega)] at h
      exact of_decide_eq_true h
    have he2N : (V e2.id).toNat = (V e.id).toNat + 2 := by rw [he2v]; exact toNat_addK _ 2 (by omega)
    have hc := hrT hcb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, sseC, List.map_cons, List.map_nil, h2, h3, h4, h5, hc1v]
      at hc
    obtain ⟨evs, hlt, hpres, hle, hrest⟩ := hc htab htab2
    rw [he2N] at hle hrest
    refine ⟨(prel, v) :: evs, ?_, ?_, by omega, ?_⟩
    · simp only [List.map_cons, toJList_cons]
      unfold LTree
      exact ⟨hz, by rw [← hc0v]; exact hvt, hlt⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact hpreok
      · exact hpres e' he'
    · rw [show blen.toNat - a1.toNat = (P - a1.toNat) + (6 + (((V e.id).toNat - (P + 6)) +
          (2 + (blen.toNat - ((V e.id).toNat + 2))))) by omega,
        streamBytes_add mem bb a1.toNat (P - a1.toNat), hpreb, show a1.toNat + (P - a1.toNat) = P by omega,
        streamBytes_add mem bb P 6, hdata, streamBytes_add mem bb (P + 6), hser,
        show P + 6 + ((V e.id).toNat - (P + 6)) = (V e.id).toNat by omega,
        streamBytes_add mem bb (V e.id).toNat 2, hend, hrest, List.flatMap_cons]
      simp [eventEnc, dataPrefix, dataBytes]

/-! ## 3. Reveals -/

/-- A reveal the body check establishes, with the id of its walker region and, for each key of its
path, the id of that key's `find_key` region. -/
inductive Rev where
  /-- The first event where the path leads to a value: that value is shown. -/
  | first (id : Nat) (fk : List (Nat × Bytes))
  /-- The strings the path leads to in the events, concatenated: hidden and committed. -/
  | text (id : Nat) (fk : List (Nat × Bytes))

/-- Ids of the regions the body check calls beside the walkers. -/
structure BodyIds where
  sse : Nat
  copy : Nat
  commit : Nat

/-- Reveal `i` holds of the events `xs`: a `first` reveal's value is the one whose serialization
is the run the cell `pub + i` names (`(stream cell, length)`); a `text` reveal's text is UTF-8 and
its commitment, under the 32-byte salt at the cell the advice cell `adv + 2 + i` names in its
second word, is the four words at the cell `pub + i` points to. -/
def RevOk (mem : Heap) (xs : JList) (adv pub : BitVec 64) (i : Nat) : Rev → Prop
  | .first _ fk => ∃ v, xs.firstAt (keyPath fk) = some v ∧
      ser v = streamBytes mem (mem (pub + BitVec.ofNat 64 i)).1 0 (mem (pub + BitVec.ofNat 64 i)).2.toNat
  | .text _ fk =>
      Utf8 (xs.textAt (keyPath fk)) ∧ ByteRange (xs.textAt (keyPath fk)) ∧
      [(mem (mem (pub + BitVec.ofNat 64 i)).1).1, (mem (mem (pub + BitVec.ofNat 64 i)).1).2,
        (mem ((mem (pub + BitVec.ofNat 64 i)).1 + 1#64)).1,
        (mem ((mem (pub + BitVec.ofNat 64 i)).1 + 1#64)).2] =
        leWords4 (valueCommitBytes (streamBytes mem (mem (adv + BitVec.ofNat 64 (2 + i))).2 0 32)
          (esc (xs.textAt (keyPath fk))))

/-- Reveals `i, i + 1, ..` hold. -/
def RevsOk (mem : Heap) (xs : JList) (adv pub : BitVec 64) : Nat → List Rev → Prop
  | _, [] => True
  | i, r :: rs => RevOk mem xs adv pub i r ∧ RevsOk mem xs adv pub (i + 1) rs

/-- A book's contract table gives a reveal's walker its contract. -/
def RevAgrees (C : Nat → RegionContract) : Rev → Prop
  | .first id fk => id < 2 ^ 64 ∧ C id = firstC (keyPath fk)
  | .text id fk => id < 2 ^ 64 ∧ C id = textC (keyPath fk)

/-- Check reveals `i, i + 1, ..` of the event list `evl` over the body stream `bb`. -/
def revealsW (ids : BodyIds) (bb evl adv pub z : W .u64) : Nat → List Rev → SemM Unit
  | _, [] => pure ()
  | i, .first id _ :: rs => do
    let pa ← addKW pub (BitVec.ofNat 64 i)
    let pc ← consReadW pa.toConsPtr
    let fid ← constW (BitVec.ofNat 64 id)
    let _ ← callW fid evl z [bb, pc.1, pc.2]
    revealsW ids bb evl adv pub z (i + 1) rs
  | i, .text id _ :: rs => do
    let aa ← addKW adv (BitVec.ofNat 64 (2 + i))
    let ac ← consReadW aa.toConsPtr
    let pa ← addKW pub (BitVec.ofNat 64 i)
    let pc ← consReadW pa.toConsPtr
    let tid ← constW (BitVec.ofNat 64 id)
    let tlen ← callW tid evl z [bb, ac.1]
    let lim ← constW (BitVec.ofNat 64 (2 ^ 40))
    requireLtW tlen lim
    let cid ← constW (BitVec.ofNat 64 ids.commit)
    let h ← callW cid ac.1 tlen [z, ac.2]
    let h0 ← consReadW h.toConsPtr
    let one ← constW 1#64
    let hx ← xorW h one
    let h1 ← consReadW hx.toConsPtr
    let c0 ← consReadW pc.1.toConsPtr
    let cp1 ← addKW pc.1 1#64
    let c1 ← consReadW cp1.toConsPtr
    requireEqW h0.1 c0.1
    requireEqW h0.2 c0.2
    requireEqW h1.1 c1.1
    requireEqW h1.2 c1.2
    revealsW ids bb evl adv pub z (i + 1) rs

theorem bwp_revealsW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} (ids : BodyIds) (hcm : ids.commit < 2 ^ 64)
    (hCc : C ids.commit = commitC) {bb evl adv pub z : W .u64} (hz0 : V z.id = 0#64) :
    ∀ (revs : List Rev) (i : Nat) (n : Nat) (es : ESt), (∀ r ∈ revs, RevAgrees C r) →
      bb.id < n → evl.id < n → adv.id < n → pub.id < n → z.id < n →
      SemBWP mem sponge (ContractCallOk C mem) V g true n es (revealsW ids bb evl adv pub z i revs)
        (fun _ n' _ => n ≤ n' ∧ ∀ xs, LTree mem (V bb.id) xs (V evl.id) →
          RevsOk mem xs (V adv.id) (V pub.id) i revs)
  | [], i, n, es, _, _, _, _, _, _ => by
    simp only [revealsW]
    exact SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, fun _ _ => trivial⟩)
  | .first id fk :: rs, i, n, es, hag, hb, he, ha, hp, hz => by
    simp only [revealsW]
    obtain ⟨hid, hC⟩ := hag (.first id fk) (by simp)
    refine (SemBWP.of_semWP (wp_addKW hp)).step ?_
    intro pa n1 _ _ ⟨hn1, hpa, _, hpav⟩
    refine (bwp_consReadW (p := pa.toConsPtr) (by exact hpa)).step ?_
    intro pc n2 _ _ ⟨hn2, hpc0, hpc1, hpcT, _⟩
    obtain ⟨hpc0v, hpc1v⟩ := hpcT rfl
    change V pc.1.id = (mem (V pa.id)).1 at hpc0v
    change V pc.2.id = (mem (V pa.id)).2 at hpc1v
    rw [hpav] at hpc0v hpc1v
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro fid n3 _ _ ⟨hn3, hfid, _, hfidv⟩
    refine (bwp_callW (by omega) (by omega) (by omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega)).step ?_
    intro ret n4 es4 _ ⟨hn4, _, hT, _⟩
    refine (bwp_revealsW ids hcm hCc hz0 rs (i + 1) n4 es4 (fun r hr => hag r (by simp [hr])) (by omega)
      (by omega) (by omega) (by omega) (by omega)).weaken ?_
    intro _ n' _ _ ⟨hn', hrest⟩
    refine ⟨by omega, fun xs hxs => ?_⟩
    simp only [RevsOk, RevOk]
    refine ⟨?_, hrest xs hxs⟩
    have hc := hT rfl rfl
    simp only [hfidv, toNat_ofNat_lt _ hid, hC, firstC, List.map_cons, List.map_nil, hpc0v, hpc1v] at hc
    exact hc xs hxs
  | .text id fk :: rs, i, n, es, hag, hb, he, ha, hp, hz => by
    simp only [revealsW]
    obtain ⟨hid, hC⟩ := hag (.text id fk) (by simp)
    refine (SemBWP.of_semWP (wp_addKW ha)).step ?_
    intro aa n1 _ _ ⟨hn1, haa, _, haav⟩
    refine (bwp_consReadW (p := aa.toConsPtr) (by exact haa)).step ?_
    intro ac n2 _ _ ⟨hn2, hac0, hac1, hacT, _⟩
    obtain ⟨hac0v, hac1v⟩ := hacT rfl
    change V ac.1.id = (mem (V aa.id)).1 at hac0v
    change V ac.2.id = (mem (V aa.id)).2 at hac1v
    rw [haav] at hac1v
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro pa n3 _ _ ⟨hn3, hpa, _, hpav⟩
    refine (bwp_consReadW (p := pa.toConsPtr) (by exact hpa)).step ?_
    intro pc n4 _ _ ⟨hn4, hpc0, hpc1, hpcT, _⟩
    obtain ⟨hpc0v, _⟩ := hpcT rfl
    change V pc.1.id = (mem (V pa.id)).1 at hpc0v
    rw [hpav] at hpc0v
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro tid n5 _ _ ⟨hn5, htid, _, htidv⟩
    refine (bwp_callW (by omega) (by omega) (by omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega)).step ?_
    intro tlen n6 _ _ ⟨hn6, htlen, hT, _⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro lim n7 _ _ ⟨hn7, hlim, _, hlimv⟩
    refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
    intro _ n8 _ _ ⟨hn8, _, hlt⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro cid n9 _ _ ⟨hn9, hcid, _, hcidv⟩
    refine (bwp_callW (by omega) (by omega) (by omega) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega)).step ?_
    intro h n10 _ _ ⟨hn10, hh, hTc, _⟩
    refine (bwp_consReadW (p := h.toConsPtr) (by show h.id < _; omega)).step ?_
    intro h0 n11 _ _ ⟨hn11, hh00, hh01, hh0T, _⟩
    obtain ⟨hh0a, hh0b⟩ := hh0T rfl
    change V h0.1.id = (mem (V h.id)).1 at hh0a
    change V h0.2.id = (mem (V h.id)).2 at hh0b
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro one n12 _ _ ⟨hn12, hone, _, honev⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro hx n13 _ _ ⟨hn13, hhx, _, hhxv⟩
    refine (bwp_consReadW (p := hx.toConsPtr) (by show hx.id < _; omega)).step ?_
    intro h1 n14 _ _ ⟨hn14, hh10, hh11, hh1T, _⟩
    obtain ⟨hh1a, hh1b⟩ := hh1T rfl
    change V h1.1.id = (mem (V hx.id)).1 at hh1a
    change V h1.2.id = (mem (V hx.id)).2 at hh1b
    rw [hhxv, honev] at hh1a hh1b
    refine (bwp_consReadW (p := pc.1.toConsPtr) (by show pc.1.id < _; omega)).step ?_
    intro c0 n15 _ _ ⟨hn15, hc00, hc01, hc0T, _⟩
    obtain ⟨hc0a, hc0b⟩ := hc0T rfl
    change V c0.1.id = (mem (V pc.1.id)).1 at hc0a
    change V c0.2.id = (mem (V pc.1.id)).2 at hc0b
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro cp1 n16 _ _ ⟨hn16, hcp1, _, hcp1v⟩
    refine (bwp_consReadW (p := cp1.toConsPtr) (by exact hcp1)).step ?_
    intro c1 n17 _ _ ⟨hn17, hc10, hc11, hc1T, _⟩
    obtain ⟨hc1a, hc1b⟩ := hc1T rfl
    change V c1.1.id = (mem (V cp1.id)).1 at hc1a
    change V c1.2.id = (mem (V cp1.id)).2 at hc1b
    rw [hcp1v] at hc1a hc1b
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ n18 _ _ ⟨hn18, _, hq1⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ n19 _ _ ⟨hn19, _, hq2⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ n20 _ _ ⟨hn20, _, hq3⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ n21 es21 _ ⟨hn21, _, hq4⟩
    refine (bwp_revealsW ids hcm hCc hz0 rs (i + 1) n21 es21 (fun r hr => hag r (by simp [hr])) (by omega)
      (by omega) (by omega) (by omega) (by omega)).weaken ?_
    intro _ n' _ _ ⟨hn', hrest⟩
    refine ⟨by omega, fun xs hxs => ?_⟩
    simp only [RevsOk, RevOk]
    refine ⟨?_, hrest xs hxs⟩
    have hc := hT rfl rfl
    simp only [htidv, toNat_ofNat_lt _ hid, hC, textC, List.map_cons, List.map_nil, hz0] at hc
    obtain ⟨_, hbytes, hutf⟩ := hc xs hxs
    have hcm' := hTc rfl rfl
    simp only [hcidv, toNat_ofNat_lt _ hcm, hCc, commitC, List.map_cons, List.map_nil, hz0, hac1v] at hcm'
    have hw := hcm' (by decide) (by
      have := hlt rfl
      rw [hlimv, toNat_ofNat_lt _ (by decide)] at this
      exact this)
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hbytes hw
    rw [hbytes] at hw
    refine ⟨hutf, byteRange_of_esc _ (hbytes ▸ streamBytes_byteRange _ _ _ _), ?_⟩
    rw [← hw, ← hpc0v, ← hc0a, ← hc0b, ← hc1a, ← hc1b, ← hq1 rfl, ← hq2 rfl, ← hq3 rfl, ← hq4 rfl, hh0a,
      hh0b, hh1a, hh1b]

/-! ## 4. The body -/

def bodyProg (ids : BodyIds) (revs : List Rev) : SemM (W .u64) := do
  let adv ← arg0W
  let pub ← arg1W
  let tb ← carryInW 0
  let tb2 ← carryInW 1
  let c0 ← consReadW adv.toConsPtr
  let a1 ← addKW adv 1#64
  let c1 ← consReadW a1.toConsPtr
  let z ← constW 0#64
  let sid ← constW (BitVec.ofNat 64 ids.sse)
  let _ ← callW sid c1.1 z [c0.1, tb, tb2, c0.2]
  revealsW ids c0.1 c1.1 adv pub z 0 revs
  pure z

def bodySrc (id : Nat) (ids : BodyIds) (revs : List Rev) : SemSrc :=
  SemM.regionC id "resp_body" 1 2 (bodyProg ids revs)

/-- `resp_body` on `(adv, pub)`, carried `[tb, tb2]`: the advice cell `adv` names the body
`(stream cell, length)`; its view is an array of values every reveal holds of. -/
def bodyC (revs : List Rev) : RegionContract
  | mem, adv, pub, [tb, tb2], _ => TableOk mem tb → TableFor respStep mem tb2 →
    ∃ xs : JList, xs.NumsOk ∧
      responseView .eventStream (streamBytes mem (mem adv).1 0 (mem adv).2.toNat) = some (.arr xs) ∧
      RevsOk mem xs adv pub 0 revs
  | _, _, _, _, _ => True

theorem numsOk_of_toJList : ∀ (vs : List JVal), (toJList vs).NumsOk → ∀ v ∈ vs, v.NumsOk
  | [], _, v, hv => by simp at hv
  | x :: vs, h, v, hv => by
    rw [toJList_cons] at h
    simp only [JList.NumsOk] at h
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h.1
    · exact numsOk_of_toJList vs h.2 v hv

theorem body_satisfies (book : SemBook) (id : Nat) (ids : BodyIds) (hsse : ids.sse < 2 ^ 64)
    (hcm : ids.commit < 2 ^ 64) (revs : List Rev) (C : BookContracts book) (hC : C id = bodyC revs)
    (hCs : C ids.sse = sseC) (hCc : C ids.commit = commitC) (hag : ∀ r ∈ revs, RevAgrees C r)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (bodySrc id ids revs) := by
  refine region2 book sponge C id "resp_body" _ ?_
  intro mem a0 a1 tb tb2 V es h0 h1 h2 h3
  simp only [bodyProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro c0 n1 _ _ ⟨hn1, hc00, hc01, hc0T, _⟩
  obtain ⟨hc00v, hc01v⟩ := hc0T rfl
  change V c0.1.id = (mem (V 0)).1 at hc00v
  change V c0.2.id = (mem (V 0)).2 at hc01v
  rw [h0] at hc00v hc01v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro a1w n2 _ _ ⟨hn2, ha1w, _, ha1wv⟩
  simp only [h0] at ha1wv
  refine (bwp_consReadW (p := a1w.toConsPtr) (by exact ha1w)).step ?_
  intro c1 n3 _ _ ⟨hn3, hc10, hc11, hc1T, _⟩
  obtain ⟨hc10v, _⟩ := hc1T rfl
  change V c1.1.id = (mem (V a1w.id)).1 at hc10v
  rw [ha1wv] at hc10v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n4 _ _ ⟨hn4, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n5 _ _ ⟨hn5, hsid, _, hsidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hT, _⟩
  refine (bwp_revealsW ids hcm hCc hzv revs 0 _ _ hag (by omega) (by omega) (by dsimp only; omega)
    (by dsimp only; omega) (by omega)).step ?_
  intro _ n7 _ _ ⟨hn7, hrev⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro htab htab2
  have hc := hT rfl rfl
  simp only [hsidv, toNat_ofNat_lt _ hsse, hCs, sseC, List.map_cons, List.map_nil, h2, h3, hc00v, hc01v,
    hc10v, hzv] at hc
  obtain ⟨evs, hlt, hpre, _, hbytes⟩ := hc htab htab2
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hbytes
  have hnum := ltree_numsOk mem _ _ _ hlt
  have hnums : ∀ e ∈ evs, e.2.NumsOk := fun e he =>
    numsOk_of_toJList _ hnum e.2 (List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨toJList (evs.map (·.2)), hnum, ?_, ?_⟩
  · rw [hbytes]; exact responseView_events evs hpre hnums
  · have h' := hrev _ (by rw [hc00v, hc10v]; exact hlt)
    dsimp only at h'
    rw [h0, h1] at h'
    exact h'

/-! ## 5. In the relation's terms -/

theorem ser_injective {v w : JVal} (hv : v.NumsOk) (hw : w.NumsOk) (h : ser v = ser w) : v = w := by
  have h1 := parse_ser v hv
  rw [h, parse_ser w hw] at h1
  exact (Option.some.inj h1).symm

theorem get_numsOk : ∀ (ms : JObj) (k : Bytes) (v : JVal), ms.NumsOk → ms.get? k = some v → v.NumsOk
  | .nil, _, _, _, h => by simp [JObj.get?] at h
  | .cons k' x rest, k, v, hn, h => by
    simp only [JObj.NumsOk] at hn
    simp only [JObj.get?] at h
    split at h
    · cases h; exact hn.1
    · exact get_numsOk rest k v hn.2 h

theorem listGet_numsOk : ∀ (xs : JList) (i : Nat) (v : JVal), xs.NumsOk → xs.get? i = some v → v.NumsOk
  | .nil, _, _, _, h => by simp [JList.get?] at h
  | .cons x _, 0, v, hn, h => by
    simp only [JList.NumsOk] at hn
    simp only [JList.get?] at h
    cases h; exact hn.1
  | .cons _ rest, i + 1, v, hn, h => by
    simp only [JList.NumsOk] at hn
    simp only [JList.get?] at h
    exact listGet_numsOk rest i v hn.2 h

theorem at_numsOk : ∀ (p : List PathSeg) (v w : JVal), v.NumsOk → v.at? p = some w → w.NumsOk
  | [], v, w, hn, h => by
    simp only [JVal.at?] at h
    cases h; exact hn
  | .key k :: p, v, w, hn, h => by
    cases v with
    | obj ms =>
      simp only [JVal.at?] at h
      cases hg : ms.get? k with
      | none => rw [hg] at h; cases h
      | some x => rw [hg] at h; exact at_numsOk p x w (get_numsOk ms k x hn hg) h
    | null => simp [JVal.at?] at h
    | bool b => simp [JVal.at?] at h
    | num l => simp [JVal.at?] at h
    | str s => simp [JVal.at?] at h
    | arr xs => simp [JVal.at?] at h
  | .idx i :: p, v, w, hn, h => by
    cases v with
    | arr xs =>
      simp only [JVal.at?] at h
      cases hg : xs.get? i with
      | none => rw [hg] at h; cases h
      | some x => rw [hg] at h; exact at_numsOk p x w (listGet_numsOk xs i x hn hg) h
    | null => simp [JVal.at?] at h
    | bool b => simp [JVal.at?] at h
    | num l => simp [JVal.at?] at h
    | str s => simp [JVal.at?] at h
    | obj ms => simp [JVal.at?] at h

theorem firstAt_numsOk (p : List PathSeg) : ∀ (xs : JList) (w : JVal), xs.NumsOk → xs.firstAt p = some w → w.NumsOk
  | .nil, _, _, h => by simp [JList.firstAt] at h
  | .cons v rest, w, hn, h => by
    simp only [JList.NumsOk] at hn
    cases hv : v.at? p with
    | some x =>
      have hx : x = w := by simpa [JList.firstAt, hv] using h
      subst hx
      exact at_numsOk p v x hn.1 hv
    | none =>
      have h' : rest.firstAt p = some w := by simpa [JList.firstAt, hv] using h
      exact firstAt_numsOk p rest w hn.2 h'

/-- **A shown value in the relation's terms.** When the events have a first value `w` at `path`
whose serialization is that of the instance's value `v` (the bytes a verifier is shown), the
relation's `shownFirst` reveal of `v` holds of the events' array. -/
theorem shownFirst_holds (P : Primitives) (xs : JList) (hxs : xs.NumsOk) (path : List PathSeg)
    (v w : JVal) (hv : v.NumsOk) (h : xs.firstAt path = some w) (hser : ser w = ser v) (salt : Bytes) :
    RevealHolds P (.arr xs) salt (.shownFirst [] path v) := by
  have := ser_injective (firstAt_numsOk path xs w hxs h) hv hser
  subst this
  exact ⟨xs, by simp [JVal.at?], h⟩

/-- **A committed text in the relation's terms.** The relation's `committedText` reveal holds of
the events' array for the commitment of the escaped text under the salt, with the standard value
commitment. -/
theorem committedText_holds (xs : JList) (path : List PathSeg) (salt : Bytes) (hs : salt.length = 32)
    (hu : Utf8 (xs.textAt path)) (hb : ByteRange (xs.textAt path)) :
    RevealHolds realPrimitives (.arr xs) salt
      (.committedText [] path (valueCommitBytes salt (esc (xs.textAt path)))) :=
  ⟨xs, by simp [JVal.at?], hu, hb, hs, rfl⟩

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.sse_satisfies PanZk.WitnessedCall.Resp.body_satisfies
  PanZk.WitnessedCall.Resp.shownFirst_holds PanZk.WitnessedCall.Resp.committedText_holds
