import PanZk.WitnessedCall.ResponseStream

/-! # `PanZk.WitnessedCall.ResponseJsonBody` — a body that is one JSON document

A tool's response (a JSON body, `ResponseForm.json`) is read by the relation as `readJson` of the
whole body: `jsonLex` rewrites the provider's text (any RFC 8259 whitespace, line feeds and
carriage returns included, every escape form) into canonical form and `parse` reads that.

* `resp_body_json` on `(adv, pub)`, carried `[tb, tb2]`: the body advice `adv` names the body
  `(stream cell, length)` and `adv + 1` the document's node and the canonical stream
  `(node, canonical stream cell)`. It checks the node's parse tree over the canonical stream with
  `json_val` from the node's start, and lexes the whole body with `json_lex` in body mode (its
  tenth word `1`: line feeds and carriage returns are whitespace between tokens) into the canonical
  stream from the node's start to the end `json_val` reads the value to. Its contract
  (`bodyFormC jsonP`): the body's view as one JSON document is a value with RFC 8259 numbers.
* `resp_check_json` is the response check's entry (`entryProg`) with `resp_body_json` as its body
  region: one HTTP/1.1 response with status 200 whose body is that document
  (`entryFormC jsonP`), and the document is the value whose tree the body advice's second cell
  names (`(node, canonical stream)`), which the reveals walk (`ResponseJsonReveal`). -/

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

/-- What `resp_body_json` establishes of a body: its view as one JSON document is a value with
RFC 8259 numbers, held by the tree at the node the body advice's second cell names over the
canonical stream it names. -/
def jsonP : BodyProp := fun body mem adv _ => ∃ v : JVal, v.NumsOk ∧ responseView .json body = some v ∧
  Tree mem (mem (adv + 1#64)).2 v (mem (adv + 1#64)).1

/-- `resp_body_json` on `(adv, pub)`, carried `[tb, tb2]`, with `json_val` at `valId` and
`json_lex` at `lexId`. -/
def jsonBodyProg (valId lexId : Nat) : SemM (W .u64) := do
  let adv ← arg0W
  let tb ← carryInW 0
  let tb2 ← carryInW 1
  let c0 ← consReadW adv.toConsPtr
  let a1 ← addKW adv 1#64
  let c1 ← consReadW a1.toConsPtr
  let node ← consReadW c1.1.toConsPtr
  let vid ← constW (BitVec.ofNat 64 valId)
  let ve ← callW vid c1.1 node.1 [c1.2, tb, tb2]
  let lid ← constW (BitVec.ofNat 64 lexId)
  let z ← constW 0#64
  let one ← constW 1#64
  let le ← callW lid z node.1 [c0.1, c1.2, c0.2, z, z, z, z, z, z, one]
  requireEqW le ve
  pure z

def jsonBodySrc (id valId lexId : Nat) : SemSrc :=
  SemM.regionC id "resp_body_json" 1 2 (jsonBodyProg valId lexId)

/-- **`resp_body_json` satisfies `bodyFormC jsonP`** in any book whose contract table gives
`json_val` and `json_lex` their contracts. -/
theorem jsonBody_satisfies (book : SemBook) (id valId lexId : Nat) (hv : valId < 2 ^ 64)
    (hl : lexId < 2 ^ 64) (C : BookContracts book) (hC : C id = bodyFormC jsonP) (hCv : C valId = valC)
    (hCl : C lexId = lexC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (jsonBodySrc id valId lexId) := by
  refine region2 book sponge C id "resp_body_json" _ ?_
  intro mem a0 a1 tb tb2 V es h0 h1 h2 h3
  simp only [jsonBodyProg, arg0W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind]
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
  refine (bwp_consReadW (p := c1.1.toConsPtr) (by show c1.1.id < _; omega)).step ?_
  intro nd n4 _ _ ⟨hn4, hnd0, hnd1, hndT, _⟩
  obtain ⟨hnd0v, _⟩ := hndT rfl
  change V nd.1.id = (mem (V c1.1.id)).1 at hnd0v
  rw [hc10v] at hnd0v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro vid n5 _ _ ⟨hn5, hvid, _, hvidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro ve n6 _ _ ⟨hn6, hve, hveT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lid n7 _ _ ⟨hn7, hlid, _, hlidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n8 _ _ ⟨hn8, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n8' _ _ ⟨hn8', hone, _, honev⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro le n9 _ _ ⟨hn9, hle, hleT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n10 _ _ ⟨hn10, _, heq⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro htab htab2
  -- the value
  have hvl := hveT rfl rfl
  simp only [hvidv, toNat_ofNat_lt _ hv, hCv, valC, List.map_cons, List.map_nil, h2, h3, hc10v, hc11v,
    hnd0v] at hvl
  obtain ⟨v, hvt, hvm⟩ := hvl htab htab2
  obtain ⟨c', s, en, hm, _, _, _, hser⟩ := tree_ser mem _ v _ hvt
  obtain ⟨hs, he⟩ := Prod.mk.inj (hm.symm.trans hvm)
  -- the lexer
  have hlx := hleT rfl rfl
  simp only [hlidv, toNat_ofNat_lt _ hl, hCl, lexC, List.map_cons, List.map_nil, hzv, hc00v, hc01v, hc11v,
    hnd0v, honev, lexDec_zero] at hlx
  obtain ⟨_, _, hrun⟩ := hlx
  have hlv : V le.id = V ve.id := heq rfl
  rw [hlv, ← he, ← hs, hser] at hrun
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hrun
  have hjl := jsonLex_of_lexRun _ _ _ hrun
  have hnum := tree_numsOk mem _ v _ hvt
  refine ⟨v, hnum, ?_, hvt⟩
  show readJson _ = some v
  simp only [readJson, hjl, Option.bind_some, parse_ser v hnum]

/-- `resp_check_json`: the response check's entry with `resp_body_json` as its body region. -/
def jsonEntrySrc (id : Nat) (s : StreamIds) (bodyId : Nat) : SemSrc :=
  entrySrcAt id "resp_check_json" s bodyId

/-- **`resp_check_json` satisfies `entryFormC jsonP`**: one HTTP/1.1 response with status 200
whose body reads as one JSON document. -/
theorem jsonEntry_satisfies (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (hC : s.Agrees C) (id bodyId : Nat) (hbid : bodyId < 2 ^ 64) (hCe : C id = entryFormC jsonP)
    (hCb : C bodyId = bodyFormC jsonP) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (jsonEntrySrc id s bodyId) :=
  entryAt_satisfies book s hs C hC.tx hC.hdr hC.chunk id "resp_check_json" bodyId hbid jsonP hCe hCb sponge

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.jsonBody_satisfies PanZk.WitnessedCall.Resp.jsonEntry_satisfies
