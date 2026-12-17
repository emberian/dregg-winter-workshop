import PanZk.WitnessedCall.ResponseHttpHeaders

/-! # `PanZk.WitnessedCall.ResponseHttp` — the opened response read as HTTP/1.1, in regions

The record regions open the response's records into one plaintext stream. These regions read that
stream as the relation's `readResponse` does and lay its dechunked body into the body stream
`resp_body` checks (`ResponseBody.lean`), so a proof ties the reveals to the bytes the server sent:

* `hex_run` on `(pos, len)`, carried `[sb, tb2, acc]`: one lane a digit, the value of a run of
  hexadecimal digits, from the second automaton's lookup row `13` (`hexC`).
* `http_hdr` on `(cell, pos)`, carried `[sb, tb, tb2, seen]`: one lane a header line
  `name: value` CRLF (a `tchar` name by the second automaton's state `12`, a printable value by
  the string automaton's state `14`), then the empty line; no `Content-Length`, and the first
  `Transfer-Encoding` (compared after ASCII lowercasing) is `chunked` unless `seen` says an earlier
  line had one (`hdrC`).
* `http_chunk` on `(cell, pos)`, carried `[sb, bb, tb2, blen]`: one lane a chunk, its size line a
  run of hexadecimal digits whose value is the data's length, the data copied into the body stream
  `bb` at the offset its cell names (`copy_run`), the last chunk's size zero (`chunkC`).

A header cell is `(name length, next)` then `(value length, 0)`, a name length `0` ending the
list. A chunk cell is `(size line length, data length)` then `(next cell, body offset)`; the
chunk with data length `0` is the last. Positions are below `2 ^ 60`.

The contracts are the pieces `ResponseLayout.readResponse_chunked` takes; `resp_check` (in
`ResponseStream.lean`) assembles them into `readResponse` of the plaintext. `hex_run` and `http_hdr`
are in `ResponseHttpHeaders`; this module holds `http_chunk`. -/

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
/-! ## 3. Chunks -/

theorem scan14_all (l : Bytes) (hl : ByteRange l) (h : scanRun respStep 14 l = 14) :
    ∀ x ∈ l, respStep 14 x = 14 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons c l ih =>
    intro x hx
    have hc : c < 256 := hl c (by simp)
    rw [scanRun_cons] at h
    rcases respStep_14_cases c hc with h14 | h5
    · rw [h14] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h14
      · exact ih (fun y hy => hl y (by simp [hy])) h x hx
    · rw [h5, scanRun_five] at h; omega

theorem respStep_14_13 : respStep 14 13 = 5 := by decide

def chunkProg (tx : TextIds) (hexId copyId id : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let bb ← carryInW 1
  let tb2 ← carryInW 2
  let blen ← carryInW 3
  let l ← constW limit
  requireLtW pos l
  let x ← consReadW c.toConsPtr
  let c1 ← addKW c 1#64
  let y ← consReadW c1.toConsPtr
  requireLtW x.1 l
  requireLtW x.2 l
  requireLtW y.2 l
  let slNz ← neZeroW x.1
  requireW slNz
  let okHex ← scanOkW tx sb tb2 pos x.1 14
  requireW okHex
  let z ← constW 0#64
  let hid ← constW (BitVec.ofNat 64 hexId)
  let v ← callW hid pos x.1 [sb, tb2, z]
  requireEqW v x.2
  let p1 ← addW pos x.1
  let okA ← mW sb p1 [13, 10]
  requireW okA
  let p2 ← addKW p1 2#64
  let last ← isZeroW x.2
  let more ← notW last
  let p3 ← addW p2 x.2
  let okB ← mW sb p3 [13, 10]
  requireW okB
  let n1 ← addKW y.1 1#64
  let ny ← consReadW n1.toConsPtr
  let bsum ← addW y.2 x.2
  let bNext ← eqW ny.2 bsum
  let bEnd ← eqW y.2 blen
  let okC ← muxW last bEnd bNext
  requireW okC
  let cid ← constW (BitVec.ofNat 64 copyId)
  let _cp ← withGuard more (callW cid p2 y.2 [sb, bb, x.2])
  let p4 ← addKW p3 2#64
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard more (callW sid y.1 p4 [sb, bb, tb2, blen])
  muxW last p4 r

def chunkSrc (tx : TextIds) (hexId copyId id : Nat) : SemSrc :=
  SemM.regionC id "http_chunk" 1 4 (chunkProg tx hexId copyId id)

/-- `http_chunk` on `(cell, pos)`, carried `[sb, bb, tb2, blen]`: from `pos` the stream holds
chunks and the last chunk, and their data is the body stream `bb` from the offset the cell names
to `blen`. -/
def chunkC : RegionContract
  | mem, c, pos, [sb, bb, tb2, blen], ret => TableFor respStep mem tb2 →
      ∃ (cs : List (Bytes × Bytes)) (zl : Bytes), (∀ x ∈ cs, ChunkOk x) ∧ 13 ∉ zl ∧
        hexNat zl = some 0 ∧ pos.toNat ≤ ret.toNat ∧ ret.toNat < 2 ^ 62 ∧
        streamBytes mem sb pos.toNat (ret.toNat - pos.toNat) =
          cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10] ∧
        (mem (c + 1#64)).2.toNat ≤ blen.toNat ∧
        streamBytes mem bb (mem (c + 1#64)).2.toNat (blen.toNat - (mem (c + 1#64)).2.toNat) =
          cs.flatMap (·.2)
  | _, _, _, _, _ => True

theorem chunk_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64)
    (hexId copyId id : Nat) (hhid : hexId < 2 ^ 64) (hcid : copyId < 2 ^ 64) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCp : C tx.part = partC) (hCh : C hexId = hexC) (hCc : C copyId = copyC)
    (hC : C id = chunkC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (chunkSrc tx hexId copyId id) := by
  refine region4 book sponge C id "http_chunk" (chunkProg tx hexId copyId id) ?_
  intro mem a0 a1 sb bb tb2 blen V es h0 h1 h2 h3 h4 h5
  simp only [chunkProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (Classical.em (TableFor respStep mem tb2)).elim (fun htab2 => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h => absurd h hn⟩)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro x n3 _ _ ⟨hn3, hx0, hx1, hxT, _⟩
  obtain ⟨hx0v, hx1v⟩ := hxT rfl
  change V x.1.id = (mem (V 0)).1 at hx0v
  change V x.2.id = (mem (V 0)).2 at hx1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro c1 n4 _ _ ⟨hn4, hc1, _, hc1v⟩
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1)).step ?_
  intro y n5 _ _ ⟨hn5, hy0, hy1, hyT, _⟩
  obtain ⟨hy0v, hy1v⟩ := hyT rfl
  change V y.1.id = (mem (V c1.id)).1 at hy0v
  change V y.2.id = (mem (V c1.id)).2 at hy1v
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hsllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hdllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n8 _ _ ⟨hn8, _, hbolt⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro slNz n9 _ _ ⟨hn9, hslNz, _, hslNzv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n10 _ _ ⟨hn10, _, hreqSl⟩
  refine (bwp_scanOkW tx htx hCp respStep respStep_lt 14 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by simpa [h4] using htab2)).step ?_
  intro okHex n11 _ _ ⟨hn11, hokHex, hokHexv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreqHex⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n13 _ _ ⟨hn13, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro hidw n14 _ _ ⟨hn14, hhidw, _, hhidwv⟩
  refine (bwp_callW (by omega) (by dsimp only; omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro v n15 _ _ ⟨hn15, hv, hvT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n16 _ _ ⟨hn16, _, hveq⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro p1 n17 _ _ ⟨hn17, hp1, _, hp1v⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okA n18 _ _ ⟨hn18, hokA, hokAv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n19 _ _ ⟨hn19, _, hreqA⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n20 _ _ ⟨hn20, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro last n21 _ _ ⟨hn21, hlast, _, hlastv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro more n22 _ _ ⟨hn22, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p3 n23 _ _ ⟨hn23, hp3, _, hp3v⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okB n24 _ _ ⟨hn24, hokB, hokBv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n25 _ _ ⟨hn25, _, hreqB⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro nx1 n26 _ _ ⟨hn26, hnx1, _, hnx1v⟩
  refine (bwp_consReadW (p := nx1.toConsPtr) (by exact hnx1)).step ?_
  intro ny n27 _ _ ⟨hn27, hny0, hny1, hnyT, _⟩
  obtain ⟨_, hny1v⟩ := hnyT rfl
  change V ny.2.id = (mem (V nx1.id)).2 at hny1v
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro bsum n28 _ _ ⟨hn28, hbsum, _, hbsumv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro bNext n29 _ _ ⟨hn29, hbNext, _, hbNextv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by dsimp only; omega))).step ?_
  intro bEnd n30 _ _ ⟨hn30, hbEnd, _, hbEndv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro okC n31 _ _ ⟨hn31, hokC, _, hokCv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n32 _ _ ⟨hn32, _, hreqC⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n33 _ _ ⟨hn33, hcidw, _, hcidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro cp n34 _ hn34 _ hcpT _
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p4 n35 _ _ ⟨hn35, hp4, _, hp4v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n36 _ _ ⟨hn36, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n37 _ hn37 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n38 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _
  simp only [h0, h1, h2, h3, h4, h5] at hx0v hx1v hc1v hokHexv hp1v hokAv hokBv hbEndv
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hokAv hokBv
  rw [hc1v] at hy0v hy1v
  have hpos : a1.toNat < 2 ^ 60 := by
    have := hposlt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  have hsl : (mem a0).1.toNat < 2 ^ 60 := by
    have := hsllt rfl; rwa [hx0v, hlv, limit_toNat] at this
  have hdl : (mem a0).2.toNat < 2 ^ 60 := by
    have := hdllt rfl; rwa [hx1v, hlv, limit_toNat] at this
  have hbo : (mem (a0 + 1#64)).2.toNat < 2 ^ 60 := by
    have := hbolt rfl; rwa [hy1v, hlv, limit_toNat] at this
  obtain ⟨P, hP⟩ : ∃ P, P = a1.toNat := ⟨_, rfl⟩
  obtain ⟨SL, hSL⟩ : ∃ SL, SL = (mem a0).1.toNat := ⟨_, rfl⟩
  obtain ⟨DL, hDL⟩ : ∃ DL, DL = (mem a0).2.toNat := ⟨_, rfl⟩
  obtain ⟨BO, hBO⟩ : ∃ BO, BO = (mem (a0 + 1#64)).2.toNat := ⟨_, rfl⟩
  have hSL0 : SL ≠ 0 := by
    have h := hreqSl rfl
    rw [hslNzv, maskOf_getLsbD_zero, hx0v] at h
    intro h0; apply of_decide_eq_true h
    exact BitVec.eq_of_toNat_eq (by rw [← hSL, h0]; rfl)
  -- the size line
  obtain ⟨S, hSdef⟩ : ∃ S, S = streamBytes mem sb P SL := ⟨_, rfl⟩
  have hSr : ByteRange S := by rw [hSdef]; exact streamBytes_byteRange _ _ _ _
  have hS14 : scanRun respStep 14 S = 14 := by
    have h := hreqHex rfl
    rw [hokHexv (by rw [hx0v]; omega), hx0v, ← hSL, ← hP, ← hSdef] at h
    exact of_decide_eq_true h
  have hSne : S ≠ [] := by
    intro hS; have := congrArg List.length hS; rw [hSdef, streamBytes_length] at this; simp at this
    exact hSL0 this
  have hval : hexFold 0 S = DL := by
    have hc := hvT rfl rfl
    simp only [hhidwv, toNat_ofNat_lt _ hhid, hCh, hexC, List.map_cons, List.map_nil, h1, h2, h4, hzv] at hc
    have := hc htab2 (by rw [hx0v]; omega) (by decide)
    rw [hx0v, ← hSL, ← hP, ← hSdef, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    rw [← this, hveq rfl, hx1v, ← hDL]
  have hSok : 13 ∉ S ∧ hexNat S = some DL := by
    refine ⟨fun h13 => ?_, by rw [hexNat_of_scan S hSr hSne hS14, hval]⟩
    have := scan14_all S hSr hS14 13 h13
    rw [respStep_14_13] at this; omega
  have hp1N : (V p1.id).toNat = P + SL := by
    rw [hp1v, hx0v, toNat_add_lt _ _ (by omega), ← hP, ← hSL]
  have hcrlfA : streamBytes mem sb (P + SL) 2 = [13, 10] := by
    have h := hreqA rfl; rw [hokAv (by omega), hp1N] at h; exact of_decide_eq_true h
  have hp2N : (V p2.id).toNat = P + SL + 2 := by
    rw [hp2v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp1N]
  have hp3N : (V p3.id).toNat = P + SL + 2 + DL := by
    rw [hp3v, hx1v, toNat_add_lt _ _ (by rw [hp2N]; omega), hp2N, ← hDL]
  have hcrlfB : streamBytes mem sb (P + SL + 2 + DL) 2 = [13, 10] := by
    have h := hreqB rfl; rw [hokBv (by omega), hp3N] at h; exact of_decide_eq_true h
  have hp4N : (V p4.id).toNat = P + SL + 2 + DL + 2 := by
    rw [hp4v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp3N]
  have hlastb : (V last.id).getLsbD 0 = decide ((mem a0).2 = 0#64) := by
    rw [hlastv, maskOf_getLsbD_zero, hx1v]
  have hokCb := hreqC rfl
  rw [hokCv] at hokCb
  by_cases hd0 : (mem a0).2 = 0#64
  · -- the last chunk
    have hDL0 : DL = 0 := by rw [hDL, hd0]; rfl
    rw [iteT (by rw [hlastb]; simpa using hd0), hbEndv, maskOf_getLsbD_zero, hy1v] at hokCb
    have hbe : mem (a0 + 1#64) = ((mem (a0 + 1#64)).1, blen) := by
      rw [← of_decide_eq_true hokCb]
    rw [hretv, iteT (by rw [hlastb]; simpa using hd0), hp4N]
    refine ⟨[], S, fun _ h => by simp at h, hSok.1, by rw [hSok.2, hDL0], by omega, by omega, ?_, ?_, ?_⟩
    · rw [show P + SL + 2 + DL + 2 - a1.toNat = SL + (2 + 2) by omega, streamBytes_add, ← hP, ← hSdef,
        streamBytes_add, hcrlfA, show P + SL + 2 = P + SL + 2 + DL by omega, hcrlfB]
      simp
    · rw [hbe]; exact Nat.le_refl _
    · rw [hbe, Nat.sub_self]; rfl
  · -- a chunk with data
    have hlb : (V last.id).getLsbD 0 = false := by rw [hlastb]; simpa using hd0
    have hmb : (V more.id).getLsbD 0 = true := by rw [hmorev, not_bit, hlb]; rfl
    have hDL0 : DL ≠ 0 := fun h0 => hd0 (BitVec.eq_of_toNat_eq (by rw [← hDL, h0]; rfl))
    rw [iteF (by rw [hlb]; decide), hbNextv, maskOf_getLsbD_zero, hny1v, hnx1v, hy0v, hbsumv, hy1v,
      hx1v] at hokCb
    have hnext : (mem ((mem (a0 + 1#64)).1 + 1#64)).2 = (mem (a0 + 1#64)).2 + (mem a0).2 :=
      of_decide_eq_true hokCb
    -- the data
    have hcp := hcpT hmb
    simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, copyC, List.map_cons, List.map_nil, h2, h3, hx1v,
      hy1v] at hcp
    rw [hp2N, ← hDL, ← hBO] at hcp
    have hdata := hcp (by omega) (by omega)
    -- the rest
    have hc := hrT hmb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, chunkC, List.map_cons, List.map_nil, h2, h3, h4, h5,
      hy0v] at hc
    obtain ⟨cs, zl, hcs, hz13, hz0, hle, hlt, hbytes, hble, hbbytes⟩ := hc htab2
    rw [hp4N] at hle hbytes
    rw [hnext, toNat_add_lt _ _ (by omega), ← hBO, ← hDL] at hble hbbytes
    obtain ⟨D, hDdef⟩ : ∃ D, D = streamBytes mem sb (P + SL + 2) DL := ⟨_, rfl⟩
    rw [hretv, iteF (by rw [hlb]; decide)]
    refine ⟨(S, D) :: cs, zl, ?_, hz13, hz0, by omega, hlt, ?_, by omega, ?_⟩
    · intro c hc'; simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · refine ⟨hSok.1, ?_, ?_⟩
        · rw [hSok.2, hDdef, streamBytes_length]
        · intro hD; have := congrArg List.length hD; rw [hDdef, streamBytes_length] at this
          simp at this; exact hDL0 this
      · exact hcs c hc'
    · rw [show (V r.id).toNat - a1.toNat = SL + (2 + (DL + (2 + ((V r.id).toNat - (P + SL + 2 + DL + 2))))) by
        omega, streamBytes_add, ← hP, ← hSdef, streamBytes_add, hcrlfA, streamBytes_add, ← hDdef,
        show P + SL + 2 + DL = P + SL + 2 + DL from rfl, streamBytes_add, hcrlfB, hbytes]
      simp [chunkEnc, List.flatMap_cons]
    · rw [← hBO, show blen.toNat - BO = DL + (blen.toNat - (BO + DL)) by omega, streamBytes_add, ← hdata,
        ← hDdef, hbbytes]
      simp [List.flatMap_cons]

end PanZk.WitnessedCall.Resp
