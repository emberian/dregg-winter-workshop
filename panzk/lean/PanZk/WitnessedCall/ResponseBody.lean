import PanZk.WitnessedCall.ResponseLexLane
import PanZk.WitnessedCall.ValueCommit

/-! # `PanZk.WitnessedCall.ResponseBody` — an event-stream body read and partly revealed

The body of a streamed response as the prover lays it in the arena: a stream of `blen` bytes at
cell `bb`, the canonical stream at cell `cb` (each event's JSON text as the lexer rewrites it), and
a list of event cells (`(node, next)`, then `(lines length, data length)`), each node a checked
parse tree over `cb` of the event's value.

* `sse_ev` on `(cell, pos)`, carried `[bb, cb, tb, tb2, blen]`: one lane an event: its lines before
  the data (`respStep` from state `6` back to `6`: printable lines, none a `data` field), `data: `,
  the data value as the provider wrote it, lexed by `json_lex` in line mode into `cb` exactly where `json_val`
  reads the node's value, and an empty line; at the end of the list the position is `blen`. Its
  contract (`sseC`) gives the body from `pos` as events (`eventEnc`, `EventOk`), so
  (`responseView_events`) the view of the whole body is the array of the events' values, held by
  the list cells.
* `resp_body` on `(adv, pub)`, carried `[tb, tb2]`: reads the body's cells from the advice at
  `adv` (`(body stream, length)`, `(event list, canonical stream)`), checks the events, then each reveal (`Rev`): `first` by `first_at` against a run of bytes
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

/-! ## 1. The events -/

/-- `data: `. -/
def dataBytes : List Nat := [100, 97, 116, 97, 58, 32]

theorem toJList_cons (v : JVal) (vs : List JVal) : toJList (v :: vs) = .cons v (toJList vs) := rfl

/-- A region with five carried inputs, read through its words. -/
theorem region5 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 c2 c3 c4 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 → V 4 = c2 → V 5 = c3 → V 6 = c4 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨7⟩ true 8 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1, c2, c3, c4] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 5 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 5 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, c2, c3, c4, rfl⟩ : ∃ c0 c1 c2 c3 c4, cs = [c0, c1, c2, c3, c4] := by
    match cs, hcs with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  exact h mem a0 a1 c0 c1 c2 c3 c4 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide))
    (hvc 3 (by decide)) (hvc 4 (by decide))

/-- One event at `pos` of the body stream `bb`, its list cell `c` (`(node, next)`, then
`(lines length, data length)`): the lines before the data (`respStep` from state `6` back to `6`),
`data: `, the data value `[rp, re)` lexed by `json_lex` into the canonical stream `cb` from the
node's start to the end `json_val` reads the node's value to, and the empty line; then the next
event. -/
def sseProg (tx : TextIds) (js : JsonIds) (lexId id : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let pos ← arg1W
  let bb ← carryInW 0
  let cb ← carryInW 1
  let tb ← carryInW 2
  let tb2 ← carryInW 3
  let blen ← carryInW 4
  let l ← constW limit
  requireLtW pos l
  let cell ← consReadW c.toConsPtr
  let c1 ← addKW c 1#64
  let lens ← consReadW c1.toConsPtr
  let isNil ← isZeroW cell.1
  let atEnd ← eqW pos blen
  let plSmall ← ltW lens.1 l
  let dlSmall ← ltW lens.2 l
  let okPre ← scanOkW tx bb tb2 pos lens.1 6
  let p ← addW pos lens.1
  let okData ← mW bb p dataBytes
  let rp ← addKW p 6#64
  let re ← addW rp lens.2
  let okEnd ← mW bb re [10, 10]
  let e0 ← andW plSmall dlSmall
  let e1 ← andW e0 okPre
  let e2 ← andW e1 okData
  let evOk ← andW e2 okEnd
  let ok ← muxW isNil atEnd evOk
  requireW ok
  let cons ← notW isNil
  let node ← consReadW cell.1.toConsPtr
  let vid ← constW (BitVec.ofNat 64 js.val)
  let ve ← withGuard cons (callW vid cell.1 node.1 [cb, tb, tb2])
  let lid ← constW (BitVec.ofNat 64 lexId)
  let z ← constW 0#64
  let le ← withGuard cons (callW lid rp node.1 [bb, cb, re, z, z, z, z, z, z, z])
  let same ← eqW le ve
  let fin ← orW isNil same
  requireW fin
  let e3 ← addKW re 2#64
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard cons (callW sid cell.2 e3 [bb, cb, tb, tb2, blen])
  muxW isNil pos r

def sseSrc (tx : TextIds) (js : JsonIds) (lexId id : Nat) : SemSrc :=
  SemM.regionC id "sse_ev" 1 5 (sseProg tx js lexId id)

/-- `sse_ev` on `(cell, pos)`, carried `[bb, cb, tb, tb2, blen]`: the body from `pos` is events
(`EventOk`) whose values the list cells hold, their parse trees over the canonical stream `cb`. -/
def sseC : RegionContract
  | mem, c, pos, [bb, cb, tb, tb2, blen], _ =>
    TableOk mem tb → TableFor respStep mem tb2 →
      ∃ evs : List Event, LTree mem cb (toJList (evs.map (·.val))) c ∧ (∀ e ∈ evs, EventOk e) ∧
        pos.toNat ≤ blen.toNat ∧
        streamBytes mem bb pos.toNat (blen.toNat - pos.toNat) = evs.flatMap eventEnc
  | _, _, _, _, _ => True

theorem lexDec_zero : lexDec 0#64 0#64 0#64 0#64 0#64 0#64 = .out false false := by decide

theorem sse_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (js : JsonIds)
    (hjs : js.Small) (lexId : Nat) (hlex : lexId < 2 ^ 64) (id : Nat) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCp : C tx.part = partC) (hCv : C js.val = valC) (hCl : C lexId = lexC)
    (hC : C id = sseC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (sseSrc tx js lexId id) := by
  refine region5 book sponge C id "sse_ev" (sseProg tx js lexId id) ?_
  intro mem a0 a1 bb cb tb tb2 blen V es h0 h1 h2 h3 h4 h5 h6
  simp only [sseProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (Classical.em (TableOk mem tb ∧ TableFor respStep mem tb2)).elim (fun ⟨htab, htab2⟩ => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h h' => absurd ⟨h, h'⟩ hn⟩)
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
  intro c1 n4 _ _ ⟨hn4, hc1id, _, hc1wv⟩
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1id)).step ?_
  intro lens n5 _ _ ⟨hn5, hlens0, hlens1, hlensT, _⟩
  obtain ⟨hl0v, hl1v⟩ := hlensT rfl
  change V lens.1.id = (mem (V c1.id)).1 at hl0v
  change V lens.2.id = (mem (V c1.id)).2 at hl1v
  rw [hc1wv, h0] at hl0v hl1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n6 _ _ ⟨hn6, hisNil, _, hisNilv⟩
  refine (SemBWP.of_semWP (wp_eqW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro atEnd n7 _ _ ⟨hn7, hatEnd, _, hatEndv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro plSmall n8 _ _ ⟨hn8, hplSmall, _, hplSmallv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro dlSmall n9 _ _ ⟨hn9, hdlSmall, _, hdlSmallv⟩
  refine (bwp_scanOkW tx htx hCp respStep respStep_lt 6 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by simpa [h5] using htab2)).step ?_
  intro okPre n10 _ _ ⟨hn10, hokPre, hokPrev⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro p n11 _ _ ⟨hn11, hp, _, hpv⟩
  refine (bwp_mW' dataBytes (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okData n12 _ _ ⟨hn12, hokData, hokDatav⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro rp n13 _ _ ⟨hn13, hrp, _, hrpv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro re n14 _ _ ⟨hn14, hre, _, hrev⟩
  refine (bwp_mW' [10, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okEnd n15 _ _ ⟨hn15, hokEnd, hokEndv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro e0 n16 _ _ ⟨hn16, he0, _, he0v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro e1 n17 _ _ ⟨hn17, he1, _, he1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro e2 n18 _ _ ⟨hn18, he2, _, he2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro evOk n19 _ _ ⟨hn19, hevOk, _, hevOkv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ok n20 _ _ ⟨hn20, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n21 _ _ ⟨hn21, _, hreq⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n22 _ _ ⟨hn22, hcons, _, hconsv⟩
  refine (bwp_consReadW (p := cell.1.toConsPtr) (by show cell.1.id < _; omega)).step ?_
  intro node n23 _ _ ⟨hn23, hnode0, hnode1, hnodeT, _⟩
  obtain ⟨hnd0v, hnd1v⟩ := hnodeT rfl
  change V node.1.id = (mem (V cell.1.id)).1 at hnd0v
  rw [hc0v] at hnd0v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro vid n24 _ _ ⟨hn24, hvid, _, hvidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro ve n25 _ hn25 hve hveT _
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lid n26 _ _ ⟨hn26, hlid, _, hlidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n27 _ _ ⟨hn27, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro le n28 _ hn28 hle hleT _
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro same n29 _ _ ⟨hn29, hsame, _, hsamev⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro fin n30 _ _ ⟨hn30, hfin, _, hfinv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n31 _ _ ⟨hn31, _, hreqf⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro e3 n32 _ _ ⟨hn32, he3, _, he3v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n33 _ _ ⟨hn33, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro r n34 _ hn34 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by dsimp only; omega) (by omega))).weaken ?_
  intro ret n35 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ _
  simp only [h1, h2, h6] at hatEndv hokPrev hpv hokDatav hokEndv hretv
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc0v]
  have hokb := hreq rfl
  rw [hokv] at hokb
  by_cases hz0 : (mem a0).1 = 0#64
  · rw [iteT (by rw [hnilb]; simpa using hz0), hatEndv, maskOf_getLsbD_zero] at hokb
    have hend : a1 = blen := of_decide_eq_true hokb
    refine ⟨[], by unfold LTree; exact hz0, fun _ h => by simp at h, by rw [hend]; exact Nat.le_refl _, ?_⟩
    rw [hend, Nat.sub_self]; rfl
  · have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz0
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsv, not_bit, hnb]; rfl
    rw [iteF (by rw [hnb]; decide), hevOkv, BitVec.getLsbD_and, he2v, BitVec.getLsbD_and, he1v,
      BitVec.getLsbD_and, he0v, BitVec.getLsbD_and, hplSmallv, hdlSmallv, maskOf_getLsbD_zero,
      maskOf_getLsbD_zero] at hokb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokb
    obtain ⟨⟨⟨⟨hpl, hdl⟩, hpre⟩, hdb⟩, heb⟩ := hokb
    rw [hlv, limit_toNat, hl0v] at hpl
    rw [hlv, limit_toNat, hl1v] at hdl
    obtain ⟨PL, hPL⟩ : ∃ PL, PL = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
    obtain ⟨DL, hDL⟩ : ∃ DL, DL = (mem (a0 + 1#64)).2.toNat := ⟨_, rfl⟩
    rw [← hPL] at hpl
    rw [← hDL] at hdl
    replace hpl : PL < 2 ^ 60 := hpl
    replace hdl : DL < 2 ^ 60 := hdl
    -- the lines before the data
    rw [hokPrev (by rw [hl0v, ← hPL]; omega), hl0v, ← hPL] at hpre
    obtain ⟨ls, hls, hblock⟩ := respRun_pre _ (of_decide_eq_true hpre)
    -- `data: ` and the end of the event
    have hpN : (V p.id).toNat = a1.toNat + PL := by
      rw [hpv, toNat_add_lt _ _ (by rw [hl0v, ← hPL]; omega), hl0v, hPL]
    have hdata : streamBytes mem bb (a1.toNat + PL) 6 = dataBytes := by
      rw [hokDatav (by rw [hpN]; simp only [dataBytes, List.length_cons, List.length_nil]; omega), hpN] at hdb
      exact of_decide_eq_true hdb
    have hrpN : (V rp.id).toNat = a1.toNat + PL + 6 := by rw [hrpv, toNat_addK _ 6 (by rw [hpN]; omega), hpN]
    have hreN : (V re.id).toNat = a1.toNat + PL + 6 + DL := by
      rw [hrev, toNat_add_lt _ _ (by rw [hrpN, hl1v, ← hDL]; omega), hrpN, hl1v, hDL]
    have hend : streamBytes mem bb (a1.toNat + PL + 6 + DL) 2 = [10, 10] := by
      rw [hokEndv (by rw [hreN]; simp only [List.length_cons, List.length_nil]; omega), hreN] at heb
      exact of_decide_eq_true heb
    -- the value
    have hv := hveT hcb
    simp only [hvidv, toNat_ofNat_lt _ (show js.val < 2 ^ 64 by have := hjs.1; omega), hCv, valC,
      List.map_cons, List.map_nil, h3, h4, h5, hnd0v] at hv
    obtain ⟨v, hvt, hvm⟩ := hv htab htab2
    rw [hc0v] at hvm hvt
    obtain ⟨c', s, en, hm, _, hse, hen, hser⟩ := tree_ser mem cb v _ hvt
    obtain ⟨hs, he⟩ := Prod.mk.inj (hm.symm.trans hvm)
    -- the lexer
    have hlx := hleT hcb
    simp only [hlidv, toNat_ofNat_lt _ hlex, hCl, lexC, List.map_cons, List.map_nil, h2, h3, hzv, hnd0v,
      lexDec_zero, hrpN, hreN] at hlx
    obtain ⟨_, _, hrun⟩ := hlx
    have hsameb := hreqf rfl
    rw [hfinv, BitVec.getLsbD_or, hnb, Bool.false_or, hsamev, maskOf_getLsbD_zero] at hsameb
    have hlv' : V le.id = V ve.id := of_decide_eq_true hsameb
    rw [hlv', ← he, ← hs, hser] at hrun
    rw [show a1.toNat + PL + 6 + DL - (a1.toNat + PL + 6) = DL by omega] at hrun
    obtain ⟨raw, hraw⟩ : ∃ raw, raw = streamBytes mem bb (a1.toNat + PL + 6) DL := ⟨_, rfl⟩
    rw [← hraw] at hrun
    have hjl := jsonLex_of_lexRun _ raw (ser v) hrun
    have hnl := hrun.1 (by decide)
    -- the next events
    have he3N : (V e3.id).toNat = a1.toNat + PL + 6 + DL + 2 := by
      rw [he3v, toNat_addK _ 2 (by rw [hreN]; omega), hreN]
    have hc := hrT hcb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, sseC, List.map_cons, List.map_nil, h2, h3, h4, h5, h6, hc1v,
      he3N] at hc
    obtain ⟨evs, hlt, hoks, hle', hrest⟩ := hc htab htab2
    refine ⟨⟨ls, raw, v⟩ :: evs, ?_, ?_, by omega, ?_⟩
    · simp only [List.map_cons, toJList_cons]
      unfold LTree
      exact ⟨hz0, hvt, hlt⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨hls, hnl.1, hnl.2, hjl⟩
      · exact hoks e' he'
    · rw [show blen.toNat - a1.toNat = PL + (6 + (DL + (2 + (blen.toNat - (a1.toNat + PL + 6 + DL + 2))))) by
          omega, streamBytes_add, streamBytes_add, streamBytes_add, streamBytes_add,
        hdata, ← hraw, hend, hrest, List.flatMap_cons, hblock]
      simp [eventEnc, dataPrefix, dataBytes, Nat.add_assoc]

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
  let _ ← callW sid c1.1 z [c0.1, c1.2, tb, tb2, c0.2]
  revealsW ids c1.2 c1.1 adv pub z 0 revs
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
  obtain ⟨hc10v, hc11v⟩ := hc1T rfl
  change V c1.1.id = (mem (V a1w.id)).1 at hc10v
  change V c1.2.id = (mem (V a1w.id)).2 at hc11v
  rw [ha1wv] at hc10v hc11v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n4 _ _ ⟨hn4, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n5 _ _ ⟨hn5, hsid, _, hsidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hT, _⟩
  refine (bwp_revealsW ids hcm hCc hzv revs 0 _ _ hag (by omega) (by omega) (by dsimp only; omega)
    (by dsimp only; omega) (by omega)).step ?_
  intro _ n7 _ _ ⟨hn7, hrev⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro htab htab2
  have hc := hT rfl rfl
  simp only [hsidv, toNat_ofNat_lt _ hsse, hCs, sseC, List.map_cons, List.map_nil, h2, h3, hc00v, hc01v,
    hc10v, hc11v, hzv] at hc
  obtain ⟨evs, hlt, hpre, _, hbytes⟩ := hc htab htab2
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hbytes
  have hnum := ltree_numsOk mem _ _ _ hlt
  have hnums : ∀ e ∈ evs, e.val.NumsOk := fun e he =>
    numsOk_of_toJList _ hnum e.val (List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨toJList (evs.map (·.val)), hnum, ?_, ?_⟩
  · rw [hbytes]; exact responseView_events evs hpre hnums
  · have h' := hrev _ (by rw [hc11v, hc10v]; exact hlt)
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
