import PanZk.WitnessedCall.ResponseHttpLength
import PanZk.WitnessedCall.ResponseJsonBody

/-! # `PanZk.WitnessedCall.ResponseJsonLength` — a response whose body `Content-Length` frames

`readResponse_length`: a status line `HTTP/1.1 200 ` and a printable reason, header lines none of
which is a `Transfer-Encoding` and whose first `Content-Length` is the decimal length of the body,
the empty line, then the body: `readResponse` reads status `200`, those headers and that body.

`resp_check_json_cl` on `(ra, pub)`: the response check's entry for a body framed by its length. The
advice `ra`: `(plaintext cell, plaintext length)`, `(reason length, header list cell)`, `(body
length, body advice cell)`. It reads the status line and reason as `resp_check` does, the header
lines with `http_hdr_cl` from the carried `want = body length + 1` (so the first `Content-Length` is
the body's length), requires that the head and the body length end where the plaintext ends,
copies the body from the plaintext into the body stream the body advice names (`copy_run`, from
offset `0`, of the body length the advice gives), and runs the body region on `(body advice, pub)`.
Its contract is the one the chunked entry has (`entryFormC P`): one whole HTTP/1.1 response with
status 200 that `readResponse` reads, whose body satisfies the body region's `P`. -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-- **A response framed by `Content-Length`, in checked pieces, is one `readResponse` accepts.** -/
theorem readResponse_length (reason : Bytes) (hs : List (Bytes × Bytes)) (body : Bytes)
    (hr : reason.all isPrint = true) (hok : ∀ h ∈ hs, HeaderOk h)
    (hte : hs.find? (fun h => lower h.1 = ascii "transfer-encoding") = none)
    (hcl : (hs.find? fun h => lower h.1 = ascii "content-length").map (·.2) = some (decimal body.length)) :
    readResponse (ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++ body) =
      some { status := 200, headers := hs, body := body } := by
  have h13 : 13 ∉ ascii "HTTP/1.1 200 " ++ reason := by
    have e : ascii "HTTP/1.1 200 " = [72, 84, 84, 80, 47, 49, 46, 49, 32, 50, 48, 48, 32] := by decide +kernel
    have := not_mem_of_all hr (c := 13) (by decide)
    rw [e]; simp [this]
  have hsplit := splitOn_first 13 [10] (ascii "HTTP/1.1 200 " ++ reason) (hs.flatMap headerLine ++ [13, 10] ++ body) h13
  have hb : ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++ body =
      ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ (hs.flatMap headerLine ++ [13, 10] ++ body) := by
    simp only [List.append_assoc]
  have hh := readHeaders_lines hs hok body ((hs.flatMap headerLine ++ [13, 10] ++ body).length + 1) (by
    have := length_le_flatMap_headerLine hs
    simp only [List.length_append]; omega)
  rw [hb]
  unfold readResponse
  simp only [hsplit, Option.bind_eq_bind, Option.bind_some, readStatus_ok reason hr, hh, hte, hcl,
    Option.map_none]
  exact ite_eq_left_iff.mpr (fun h => absurd trivial h)

end PanZk.WitnessedCall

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

/-- The entry of a response framed by `Content-Length` on `(ra, pub)`, with `http_hdr_cl` at
`hdrClId` and the body region `bodyId`. -/
def entryClProg (s : StreamIds) (hdrClId bodyId : Nat) : SemM (W .u64) := do
  let ra ← arg0W
  let pub ← arg1W
  let z ← constW 0#64
  let tb2 ← constW table2Base
  let a0 ← consReadW ra.toConsPtr
  let ra1 ← addKW ra 1#64
  let a1 ← consReadW ra1.toConsPtr
  let ra2 ← addKW ra 2#64
  let a2 ← consReadW ra2.toConsPtr
  let l ← constW limit
  requireLtW a1.1 l
  requireLtW a2.1 l
  let okSt ← mW a0.1 z statusBytes
  requireW okSt
  let k13 ← constW 13#64
  let okR ← scanOkW s.tx a0.1 z k13 a1.1 14
  requireW okR
  let p1 ← addW k13 a1.1
  let okC ← mW a0.1 p1 [13, 10]
  requireW okC
  let p2 ← addKW p1 2#64
  let want ← addKW a2.1 1#64
  let hid ← constW (BitVec.ofNat 64 hdrClId)
  let hend ← callW hid a1.2 p2 [a0.1, z, tb2, want]
  let e ← addW hend a2.1
  requireEqW e a0.2
  let b0 ← consReadW a2.2.toConsPtr
  requireEqW b0.2 a2.1
  let cid ← constW (BitVec.ofNat 64 s.body.copy)
  let _ ← callW cid hend z [a0.1, b0.1, a2.1]
  let bid ← constW (BitVec.ofNat 64 bodyId)
  let _ ← callW bid a2.2 pub [z, tb2]
  pure z

/-- The entry `name` at region `id`, framed by `Content-Length`. -/
def entryClSrcAt (id : Nat) (name : String) (s : StreamIds) (hdrClId bodyId : Nat) : SemSrc :=
  SemM.region id name 1 (entryClProg s hdrClId bodyId)

theorem entryCl_arith (H BL N : Nat) (hH : H < 2 ^ 60 + 2) (hB : BL < 2 ^ 60) (_hN : N < 2 ^ 64)
    (e : (H + BL) % 2 ^ 64 = N) : H + BL = N := by
  rw [Nat.mod_eq_of_lt (by omega)] at e; exact e

set_option maxRecDepth 8000 in
/-- **The entry framed by `Content-Length` satisfies `entryFormC P`**, at any id `id` of any book
whose contract table gives it that contract, the body region `bodyId` the contract `bodyFormC P`,
`http_hdr_cl` at `hdrClId` and `copy_run` and the string regions their contracts. -/
theorem entryClAt_satisfies (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (htxa : s.tx.Agrees C) (hCcopy : C s.body.copy = copyC) (hdrClId : Nat) (hhid : hdrClId < 2 ^ 64)
    (hChdr : C hdrClId = hdrClC) (id : Nat) (name : String) (bodyId : Nat) (hbid : bodyId < 2 ^ 64)
    (P : BodyProp) (hCe : C id = entryFormC P) (hCb : C bodyId = bodyFormC P) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (entryClSrcAt id name s hdrClId bodyId) := by
  obtain ⟨⟨htxp, _, _⟩, _, hsb⟩ := hs
  have hHd : (BitVec.ofNat 64 hdrClId).toNat = hdrClId := toNat_id _ hhid
  have hCp : (BitVec.ofNat 64 s.body.copy).toNat = s.body.copy :=
    toNat_id _ (by show s.base + 13 < 2 ^ 64; omega)
  have hBd : (BitVec.ofNat 64 bodyId).toNat = bodyId := toNat_id _ hbid
  unfold entryClSrcAt
  refine regionSatisfiesContract_of_bwp0 book sponge C id name 1 (entryClProg s hdrClId bodyId) ?_
  intro mem a0 a1 V es₁ h0 h1
  rw [hCe]
  by_cases ht : TableOk mem 0#64 ∧ TableFor respStep mem table2Base
  case neg => exact ⟨fun _ _ _ _ _ _ h1' h2' => absurd ⟨h1', h2'⟩ ht⟩
  obtain ⟨htab, htab2⟩ := ht
  simp only [entryClProg, arg0W, arg1W]
  rw [sem_pure_bind, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n1 _ _ ⟨hn1, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tb2 n2 _ _ ⟨hn2, htb2, _, htb2v⟩
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro c0 n5 _ _ ⟨hn5, hc00, hc01, hc0T, _⟩
  obtain ⟨hc00v, hc01v⟩ := hc0T rfl
  change V c0.1.id = (mem (V 0)).1 at hc00v
  change V c0.2.id = (mem (V 0)).2 at hc01v
  refine (SemBWP.of_semWP (wp_addKW (by show 0 < _; omega))).step ?_
  intro r1 n6 _ _ ⟨hn6, hr1, _, hr1v⟩
  refine (bwp_consReadW (p := r1.toConsPtr) (by exact hr1)).step ?_
  intro c1 n7 _ _ ⟨hn7, hc10, hc11, hc1T, _⟩
  obtain ⟨hc10v, hc11v⟩ := hc1T rfl
  change V c1.1.id = (mem (V r1.id)).1 at hc10v
  change V c1.2.id = (mem (V r1.id)).2 at hc11v
  refine (SemBWP.of_semWP (wp_addKW (by show 0 < _; omega))).step ?_
  intro r2 n8 _ _ ⟨hn8, hr2, _, hr2v⟩
  refine (bwp_consReadW (p := r2.toConsPtr) (by exact hr2)).step ?_
  intro c2 n9 _ _ ⟨hn9, hc20, hc21, hc2T, _⟩
  obtain ⟨hc20v, hc21v⟩ := hc2T rfl
  change V c2.1.id = (mem (V r2.id)).1 at hc20v
  change V c2.2.id = (mem (V r2.id)).2 at hc21v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n10 _ _ ⟨hn10, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n11 _ _ ⟨hn11, _, hrllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n11' _ _ ⟨hn11', _, hbllt⟩
  refine (bwp_mW statusBytes (by omega) (by omega) (by decide) (by rw [hzv]; decide)).step ?_
  intro okSt n12 _ _ ⟨hn12, hokSt, hokStv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n13 _ _ ⟨hn13, _, hreqSt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k13 n14 _ _ ⟨hn14, hk13, _, hk13v⟩
  refine (bwp_scanOkW s.tx htxp htxa.1 strScanStep strScanStep_lt 14 (by decide) (by omega)
    (by omega) (by omega) (by omega) (by rw [hzv]; exact htab)).step ?_
  intro okR n15 _ _ ⟨hn15, hokR, hokRv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n16 _ _ ⟨hn16, _, hreqR⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p1 n17 _ _ ⟨hn17, hp1, _, hp1v⟩
  refine (bwp_mW' [13, 10] (by omega) (by omega) (by decide)).step ?_
  intro okC n18 _ _ ⟨hn18, hokC, hokCv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n19 _ _ ⟨hn19, _, hreqC⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n20 _ _ ⟨hn20, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro want n20' _ _ ⟨hn20', hwant, _, hwantv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro hid n21 _ _ ⟨hn21, hhid', _, hhidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro hend n22 _ _ ⟨hn22, hhend, hhT, _⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro e n23 _ _ ⟨hn23, he, _, hev⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n24 _ _ ⟨hn24, _, heeq⟩
  refine (bwp_consReadW (p := c2.2.toConsPtr) (by show c2.2.id < _; omega)).step ?_
  intro b0 n25 _ _ ⟨hn25, hb00, hb01, hb0T, _⟩
  obtain ⟨hb00v, hb01v⟩ := hb0T rfl
  change V b0.1.id = (mem (V c2.2.id)).1 at hb00v
  change V b0.2.id = (mem (V c2.2.id)).2 at hb01v
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n26 _ _ ⟨hn26, _, hbleq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n27 _ _ ⟨hn27, hcid, _, hcidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega)).step ?_
  intro _ n28 _ _ ⟨hn28, _, hcpT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bid n30 _ _ ⟨hn30, hbid', _, hbidv⟩
  refine (bwp_callW (by omega) (by omega) (by dsimp only; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).step ?_
  intro _ n31 _ _ ⟨hn31, _, hbT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  simp only [entryFormC]
  intro _ _
  simp only [h0] at hc00v hc01v hr1v hr2v
  rw [hr1v] at hc10v hc11v
  rw [hr2v] at hc20v hc21v
  rw [hc21v] at hb00v hb01v
  obtain ⟨PB, hPB⟩ : ∃ PB, PB = (mem a0).1 := ⟨_, rfl⟩
  obtain ⟨RL, hRL⟩ : ∃ RL, RL = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
  obtain ⟨BL, hBL⟩ : ∃ BL, BL = (mem (a0 + 2#64)).1.toNat := ⟨_, rfl⟩
  have hrl : RL < 2 ^ 60 := by
    have := hrllt rfl; rwa [hc10v, hlv, limit_toNat, ← hRL] at this
  have hbl : BL < 2 ^ 60 := by
    have := hbllt rfl; rwa [hc20v, hlv, limit_toNat, ← hBL] at this
  -- the status line
  have hst : streamBytes mem PB 0 13 = statusBytes := by
    have h := hreqSt rfl; rw [hokStv, hc00v, hzv, ← hPB] at h; exact of_decide_eq_true h
  have hk13N : (V k13.id).toNat = 13 := by rw [hk13v]; rfl
  obtain ⟨R, hRdef⟩ : ∃ R, R = streamBytes mem PB 13 RL := ⟨_, rfl⟩
  have hR : R.all isPrint = true := by
    have h := hreqR rfl
    rw [hokRv (by rw [hc10v]; omega), hc00v, hk13N, hc10v, ← hPB, ← hRL, ← hRdef] at h
    have h14 := (strScan_header_iff R).mp (of_decide_eq_true h)
    rw [List.all_eq_true]; intro x hx; have := h14 x hx; simp [isPrint]; omega
  have hp1N : (V p1.id).toNat = 13 + RL := by
    rw [hp1v, toNat_add_lt _ _ (by rw [hk13N, hc10v]; omega), hk13N, hc10v, ← hRL]
  have hcr : streamBytes mem PB (13 + RL) 2 = [13, 10] := by
    have h := hreqC rfl
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hokCv
    rw [hokCv (by omega), hc00v, hp1N, ← hPB] at h; exact of_decide_eq_true h
  have hp2N : (V p2.id).toNat = 15 + RL := by
    rw [hp2v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp1N]
    omega
  -- the header lines
  have hwN : (V want.id).toNat = BL + 1 := by
    rw [hwantv, hc20v, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, toNat_addK _ 1 (by omega), ← hBL]
  have hwnz : V want.id ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hwN] at this; simp at this
  have hh := hhT rfl rfl
  simp only [hhidv, hHd, hChdr, hdrClC, List.map_cons, List.map_nil, hc00v, hzv, htb2v, hc11v] at hh
  obtain ⟨hs, hhs, hle1, hlt1, hb1, hfte, hfcl⟩ := hh htab htab2
  have hcl := hfcl hwnz
  rw [hwN, Nat.add_sub_cancel] at hcl
  rw [hp2N] at hle1
  rw [hp2N, ← hPB] at hb1
  -- the body: from the end of the head to the end of the plaintext
  have hendE : (V hend.id).toNat + BL = (mem a0).2.toNat := by
    have h := heeq rfl
    rw [hev, hc20v, hc01v] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, ← hBL] at h'
    exact entryCl_arith _ _ _ hlt1 hbl (mem a0).2.isLt h'
  have hb0l : (mem (mem (a0 + 2#64)).2).2 = (mem (a0 + 2#64)).1 := by
    rw [← hb01v, hbleq rfl, hc20v]
  have hcp := hcpT rfl rfl
  simp only [hcidv, hCp, hCcopy, copyC, List.map_cons, List.map_nil, hc00v, hb00v, hc20v, hzv] at hcp
  have hcopy := hcp (by rw [← hBL]; omega) (by rw [← hBL]; show 0 + BL < 2 ^ 62; omega)
  rw [← hBL, ← hPB, show (0#64 : BitVec 64).toNat = 0 from rfl] at hcopy
  -- the plaintext
  obtain ⟨Bd, hBdef⟩ : ∃ Bd, Bd = streamBytes mem PB (V hend.id).toNat BL := ⟨_, rfl⟩
  have hplain : streamBytes mem PB 0 (mem a0).2.toNat =
      ascii "HTTP/1.1 200 " ++ R ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++ Bd := by
    rw [show (mem a0).2.toNat = 13 + (RL + (2 + (((V hend.id).toNat - (15 + RL)) + BL))) by omega,
      streamBytes_add, streamBytes_add, streamBytes_add, streamBytes_add, hst, ← hRdef,
      show 0 + 13 = 13 from rfl, hcr, show 13 + RL + 2 = 15 + RL by omega, hb1,
      show 15 + RL + ((V hend.id).toNat - (15 + RL)) = (V hend.id).toNat by omega, ← hBdef, statusBytes_eq]
    simp only [List.append_assoc]
  have hBdl : Bd.length = BL := by rw [hBdef, streamBytes_length]
  have hread := readResponse_length R hs Bd hR hhs hfte (by rw [hBdl]; exact hcl)
  rw [← hplain, hPB] at hread
  -- the body region
  have hb := hbT rfl rfl
  simp only [hbidv, hBd, hCb, bodyFormC, List.map_cons, List.map_nil, hzv, htb2v, hc21v, h1] at hb
  have hP := hb htab htab2
  refine ⟨_, hread, rfl, ?_⟩
  show P Bd mem (mem (a0 + 2#64)).2 a1
  rw [hb0l, ← hBL, ← hcopy, ← hBdef] at hP
  exact hP

/-- `resp_check_json_cl`: the entry framed by `Content-Length` with `resp_body_json` as its body
region. -/
def jsonEntryClSrc (id : Nat) (s : StreamIds) (hdrClId bodyId : Nat) : SemSrc :=
  entryClSrcAt id "resp_check_json_cl" s hdrClId bodyId

/-- **`resp_check_json_cl` satisfies `entryFormC jsonP`**: one HTTP/1.1 response with status 200,
framed by `Content-Length`, whose body reads as one JSON document. -/
theorem jsonEntryCl_satisfies (book : SemBook) (s : StreamIds) (hs : s.Small) (C : BookContracts book)
    (hC : s.Agrees C) (hdrClId : Nat) (hhid : hdrClId < 2 ^ 64) (hChdr : C hdrClId = hdrClC)
    (id bodyId : Nat) (hbid : bodyId < 2 ^ 64) (hCe : C id = entryFormC jsonP)
    (hCb : C bodyId = bodyFormC jsonP) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (jsonEntryClSrc id s hdrClId bodyId) :=
  entryClAt_satisfies book s hs C hC.tx hC.copy hdrClId hhid hChdr id "resp_check_json_cl" bodyId hbid
    jsonP hCe hCb sponge

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.readResponse_length PanZk.WitnessedCall.Resp.entryClAt_satisfies
  PanZk.WitnessedCall.Resp.jsonEntryCl_satisfies
