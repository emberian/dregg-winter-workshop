import PanZk.WitnessedCall.ResponseBody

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
`ResponseStream.lean`) assembles them into `readResponse` of the plaintext. -/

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

/-! ## 1. Hexadecimal digits -/

/-- The value of a run of hexadecimal digits after `acc`, by the lookup row. -/
def hexFold (acc : Nat) (l : Bytes) : Nat := l.foldl (fun a c => 16 * a + respStep 13 c) acc

/-- One digit of `hexNat`. -/
def hexStepF (acc c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (acc * 16 + (c - 48))
  else if 97 ≤ c ∧ c ≤ 102 then some (acc * 16 + (c - 87))
  else if 65 ≤ c ∧ c ≤ 70 then some (acc * 16 + (c - 55))
  else none

theorem hexStepF_acc (acc c : Nat) : hexStepF acc c = (hexStepF 0 c).map (16 * acc + ·) := by
  unfold hexStepF
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · rfl

theorem respStep_hex_fin : ∀ c < 256, respStep 14 c = 14 → hexStepF 0 c = some (respStep 13 c) := by
  decide +kernel

theorem respStep_14_cases : ∀ c < 256, respStep 14 c = 14 ∨ respStep 14 c = 5 := by decide +kernel

theorem respStep_five_five (c : Nat) : respStep 5 c = 5 := by
  have h9 : numStep 9 c = 9 := by simp [numStep]
  simp [respStep, numDec, h9, numEnc]

theorem scanRun_five (l : Bytes) : scanRun respStep 5 l = 5 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [scanRun_cons, respStep_five_five, ih]

theorem foldlM_hexStepF (l : Bytes) (hl : ByteRange l) (h : scanRun respStep 14 l = 14) :
    ∀ acc, l.foldlM hexStepF acc = some (hexFold acc l) := by
  induction l with
  | nil => intro acc; rfl
  | cons c l ih =>
    intro acc
    have hc : c < 256 := hl c (by simp)
    rw [scanRun_cons] at h
    rcases respStep_14_cases c hc with h14 | h5
    · rw [h14] at h
      rw [List.foldlM_cons, hexStepF_acc, respStep_hex_fin c hc h14]
      show List.foldlM hexStepF (16 * acc + respStep 13 c) l = _
      rw [ih (fun x hx => hl x (by simp [hx])) h]
      rfl
    · rw [h5, scanRun_five] at h; omega

/-- **A run the automaton keeps in state `14` is a hexadecimal number**, of the value the lookup
row gives. -/
theorem hexNat_of_scan (l : Bytes) (hl : ByteRange l) (hne : l ≠ []) (h : scanRun respStep 14 l = 14) :
    hexNat l = some (hexFold 0 l) := by
  unfold hexNat
  rw [if_neg hne]
  exact foldlM_hexStepF l hl h 0

/-- `hex_run` on `(pos, len)`, carried `[sb, tb2, acc]`. -/
def hexProg (id : Nat) : SemM (W .u64) := do
  let pos ← arg0W
  let len ← arg1W
  let sb ← carryInW 0
  let tb2 ← carryInW 1
  let acc ← carryInW 2
  let more ← neZeroW len
  let b ← byteAtW sb pos
  let k ← constW (BitVec.ofNat 64 (13 * 256))
  let r0 ← addW tb2 k
  let r ← addW r0 b
  let row ← consReadW r.toConsPtr
  let lim ← constW (BitVec.ofNat 64 (2 ^ 56))
  let small ← ltW acc lim
  let nm ← notW more
  let ok ← orW nm small
  requireW ok
  let a16 ← shlW acc 4
  let acc1 ← addW a16 row.1
  let pos1 ← addKW pos 1#64
  let len1 ← subKW len 1#64
  let sid ← constW (BitVec.ofNat 64 id)
  let ret ← withGuard more (callW sid pos1 len1 [sb, tb2, acc1])
  muxW more ret acc

def hexSrc (id : Nat) : SemSrc := SemM.regionC id "hex_run" 1 3 (hexProg id)

/-- `hex_run` on `(pos, len)`, carried `[sb, tb2, acc]`: the value of the `len` digits from `pos`
after `acc`. -/
def hexC : RegionContract
  | mem, pos, len, [sb, tb2, acc], ret => TableFor respStep mem tb2 →
      pos.toNat + len.toNat < 2 ^ 62 → acc.toNat < 2 ^ 60 →
      ret.toNat = hexFold acc.toNat (streamBytes mem sb pos.toNat len.toNat)
  | _, _, _, _, _ => True

theorem hex_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (C : BookContracts book)
    (hC : C id = hexC) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (hexSrc id) := by
  refine region3 book sponge C id "hex_run" (hexProg id) ?_
  intro mem a0 a1 sb tb2 acc V es h0 h1 h2 h3 h4
  simp only [hexProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_neZeroW (by dsimp only; omega))).step ?_
  intro more n1 _ _ ⟨hn1, hmore, _, hmorev⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro b n2 _ _ ⟨hn2, hb, hbv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n3 _ _ ⟨hn3, hk, _, hkv⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro r0 n4 _ _ ⟨hn4, hr0, _, hr0v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro r n5 _ _ ⟨hn5, hr, _, hrv⟩
  refine (bwp_consReadW (p := r.toConsPtr) (by exact hr)).step ?_
  intro row n6 _ _ ⟨hn6, hrow0, hrow1, hrowT, _⟩
  obtain ⟨hrow0v, _⟩ := hrowT rfl
  change V row.1.id = (mem (V r.id)).1 at hrow0v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n7 _ _ ⟨hn7, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_ltW (by dsimp only; omega) (by omega))).step ?_
  intro small n8 _ _ ⟨hn8, hsmall, _, hsmallv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nm n9 _ _ ⟨hn9, hnm, _, hnmv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n10 _ _ ⟨hn10, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n11 _ _ ⟨hn11, _, hreq⟩
  refine (SemBWP.of_semWP (wp_shlW (by dsimp only; omega))).step ?_
  intro a16 n12 _ _ ⟨hn12, ha16, _, ha16v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro acc1 n13 _ _ ⟨hn13, hacc1, _, hacc1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pos1 n14 _ _ ⟨hn14, hpos1, _, hpos1v⟩
  refine (SemBWP.of_semWP (wp_subKW (by dsimp only; omega))).step ?_
  intro len1 n15 _ _ ⟨hn15, hlen1, _, hlen1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n16 _ _ ⟨hn16, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro ret n17 _ hn17 hret hretT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).weaken ?_
  intro out n18 _ _ ⟨_, _, _, houtv⟩
  -- the contract
  intro htab hpl hacc
  simp only [h0, h1, h2, h3, h4] at hbv hmorev hr0v hrv hsmallv ha16v hpos1v hlen1v houtv
  rw [houtv, hmorev, maskOf_getLsbD_zero]
  by_cases hz : a1 = 0#64
  · subst hz; simp [hexFold, streamBytes]
  · have hmb : (V more.id).getLsbD 0 = true := by rw [hmorev, maskOf_getLsbD_zero]; simpa using hz
    simp only [ne_eq, hz, not_false_eq_true, decide_true, if_true]
    have hsm : acc.toNat < 2 ^ 56 := by
      have h := hreq rfl
      rw [hokv, BitVec.getLsbD_or, hnmv, not_bit, hmb, hsmallv, maskOf_getLsbD_zero, hlimv] at h
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
      rwa [toNat_ofNat_lt _ (by decide)] at h
    obtain ⟨m, hm⟩ : ∃ m, a1.toNat = m + 1 := ⟨a1.toNat - 1, by
      have : a1.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      omega⟩
    have hsbv := streamByte_lt mem sb a0.toNat
    have hrowv : (V row.1.id).toNat = respStep 13 (streamByte mem sb a0.toNat) := by
      rw [hrow0v, hrv, hr0v, hkv, hbv, BitVec.add_assoc, ← BitVec.ofNat_add]
      have := htab (13 * 256 + streamByte mem sb a0.toNat) (by omega)
      rw [this, show (13 * 256 + streamByte mem sb a0.toNat) / 256 = 13 by omega,
        show (13 * 256 + streamByte mem sb a0.toNat) % 256 = streamByte mem sb a0.toNat by omega]
      exact toNat_ofNat_lt _ (by have := respStep_lt 13 (streamByte mem sb a0.toNat); omega)
    have hacc1N : (V acc1.id).toNat = 16 * acc.toNat + respStep 13 (streamByte mem sb a0.toNat) := by
      have hl := respStep_lt 13 (streamByte mem sb a0.toNat)
      have hsh : (acc <<< (4 : UInt8).toNat).toNat = 16 * acc.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
          show acc.toNat * 2 ^ 4 < 2 ^ 64; omega)]
        show acc.toNat * 2 ^ 4 = 16 * acc.toNat; omega
      rw [hacc1v, ha16v, toNat_add_lt _ _ (by rw [hsh, hrowv]; omega), hsh, hrowv]
    have hc := hretT hmb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, hexC, List.map_cons, List.map_nil, h2, h3] at hc
    have e1 : (a0 + 1#64).toNat = a0.toNat + 1 := toNat_addK a0 1 (by omega)
    rw [hpos1v, hlen1v, e1, toNat_sub_one a1 hz, hm, Nat.add_sub_cancel, hacc1N] at hc
    rw [hc htab (by omega) (by have := respStep_lt 13 (streamByte mem sb a0.toNat); omega), hm,
      streamBytes_succ]
    rfl

/-! ## 2. Header lines -/

/-- The lowercase names the header check compares. -/
def nTE : List Nat := ascii "transfer-encoding"
def nCL : List Nat := ascii "content-length"
def nChunked : List Nat := ascii "chunked"

theorem names_ok : ConstOk true nTE ∧ ConstOk true nCL ∧ ConstOk true nChunked ∧
    nTE.length = 17 ∧ nCL.length = 14 ∧ nChunked.length = 7 := by decide +kernel

theorem name_bit (mem : Heap) (sb : BitVec 64) (pos nl : Nat) (cs : List Nat) :
    (decide (nl = cs.length) && decide (normBytes true (streamBytes mem sb pos cs.length) = cs)) =
      decide (lower (streamBytes mem sb pos nl) = cs) := by
  by_cases h : nl = cs.length
  · subst h; simp [normBytes]
  · have hne : lower (streamBytes mem sb pos nl) ≠ cs := fun e => h (by
      rw [← e]; simp [lower, streamBytes_length])
    simp [h, hne]

theorem eqK_bit (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    decide (x = BitVec.ofNat 64 k) = decide (x.toNat = k) := by
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h]; exact toNat_ofNat_lt k hk
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, toNat_ofNat_lt k hk]

/-- `http_hdr` on `(cell, pos)`, carried `[sb, tb, tb2, seen]`. -/
def hdrProg (tx : TextIds) (id : Nat) : SemM (W .u64) := do
  let h ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let seen ← carryInW 3
  let l ← constW limit
  requireLtW pos l
  let c0 ← consReadW h.toConsPtr
  let h1 ← addKW h 1#64
  let c1 ← consReadW h1.toConsPtr
  requireLtW c0.1 l
  requireLtW c1.1 l
  let isNil ← isZeroW c0.1
  let okName ← scanOkW tx sb tb2 pos c0.1 12
  let p1 ← addW pos c0.1
  let okSep ← mW sb p1 [58, 32]
  let p2 ← addKW p1 2#64
  let okVal ← scanOkW tx sb tb p2 c1.1 14
  let p3 ← addW p2 c1.1
  let okEnd ← mW sb p3 [13, 10]
  let k17 ← constW 17#64
  let l17 ← eqW c0.1 k17
  let isTE ← matchW true sb pos nTE l17
  let k14 ← constW 14#64
  let l14 ← eqW c0.1 k14
  let isCL ← matchW true sb pos nCL l14
  let k7 ← constW 7#64
  let l7 ← eqW c1.1 k7
  let isCh ← matchW true sb p2 nChunked l7
  let unseen ← isZeroW seen
  let firstTE ← andW isTE unseen
  let nf ← notW firstTE
  let teOk ← orW nf isCh
  let notCL ← notW isCL
  let o1 ← andW okName okSep
  let o2 ← andW o1 okVal
  let o3 ← andW o2 okEnd
  let o4 ← andW o3 notCL
  let lineOk ← andW o4 teOk
  let okBlank ← mW sb pos [13, 10]
  let seenNz ← notW unseen
  let blankOk ← andW okBlank seenNz
  let ok ← muxW isNil blankOk lineOk
  requireW ok
  let one ← constW 1#64
  let seen1 ← muxW isTE one seen
  let p4 ← addKW p3 2#64
  let cons ← notW isNil
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard cons (callW sid c0.2 p4 [sb, tb, tb2, seen1])
  let pe ← addKW pos 2#64
  muxW isNil pe r

def hdrSrc (tx : TextIds) (id : Nat) : SemSrc := SemM.regionC id "http_hdr" 1 4 (hdrProg tx id)

/-- `http_hdr` on `(cell, pos)`, carried `[sb, tb, tb2, seen]`: from `pos` the stream holds header
lines and the empty line; none is a `Content-Length`; unless `seen` is nonzero, the first
`Transfer-Encoding` among them is `chunked`. -/
def hdrC : RegionContract
  | mem, _, pos, [sb, tb, tb2, seen], ret => TableOk mem tb → TableFor respStep mem tb2 →
      ∃ hs : List (Bytes × Bytes), (∀ x ∈ hs, HeaderOk x) ∧ pos.toNat ≤ ret.toNat ∧
        ret.toNat < 2 ^ 60 + 2 ∧
        streamBytes mem sb pos.toNat (ret.toNat - pos.toNat) = hs.flatMap headerLine ++ [13, 10] ∧
        hs.find? (fun x => lower x.1 = nCL) = none ∧
        (seen = 0#64 → ∃ te, (hs.find? fun x => lower x.1 = nTE).map (·.2) = some te ∧
          lower te = nChunked)
  | _, _, _, _, _ => True

theorem hdr_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (id : Nat)
    (hid : id < 2 ^ 64) (C : BookContracts book) (hCp : C tx.part = partC) (hC : C id = hdrC)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (hdrSrc tx id) := by
  obtain ⟨hte, hcl, hch, hte17, hcl14, hch7⟩ := names_ok
  refine region4 book sponge C id "http_hdr" (hdrProg tx id) ?_
  intro mem a0 a1 sb tb tb2 seen V es h0 h1 h2 h3 h4 h5
  simp only [hdrProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (Classical.em (TableOk mem tb)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h _ => absurd h hn⟩)
  refine (Classical.em (TableFor respStep mem tb2)).elim (fun htab2 => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun _ h => absurd h hn⟩)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro c0 n3 _ _ ⟨hn3, hc00, hc01, hc0T, _⟩
  obtain ⟨hc00v, hc01v⟩ := hc0T rfl
  change V c0.1.id = (mem (V 0)).1 at hc00v
  change V c0.2.id = (mem (V 0)).2 at hc01v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro hh1 n4 _ _ ⟨hn4, hhh1, _, hhh1v⟩
  refine (bwp_consReadW (p := hh1.toConsPtr) (by exact hhh1)).step ?_
  intro c1 n5 _ _ ⟨hn5, hc10, hc11, hc1T, _⟩
  obtain ⟨hc10v, _⟩ := hc1T rfl
  change V c1.1.id = (mem (V hh1.id)).1 at hc10v
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hnllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hvllt⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n8 _ _ ⟨hn8, hisNil, _, hisNilv⟩
  refine (bwp_scanOkW tx htx hCp respStep respStep_lt 12 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by simpa [h4] using htab2)).step ?_
  intro okName n9 _ _ ⟨hn9, hokName, hokNamev⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro p1 n10 _ _ ⟨hn10, hp1, _, hp1v⟩
  refine (bwp_mW' [58, 32] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okSep n11 _ _ ⟨hn11, hokSep, hokSepv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n12 _ _ ⟨hn12, hp2, _, hp2v⟩
  refine (bwp_scanOkW tx htx hCp strScanStep strScanStep_lt 14 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by omega) (by omega) (by simpa [h3] using htab)).step ?_
  intro okVal n13 _ _ ⟨hn13, hokVal, hokValv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p3 n14 _ _ ⟨hn14, hp3, _, hp3v⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by omega) (by decide)).step ?_
  intro okEnd n15 _ _ ⟨hn15, hokEnd, hokEndv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k17 n16 _ _ ⟨hn16, hk17, _, hk17v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro l17 n17 _ _ ⟨hn17, hl17, _, hl17v⟩
  refine (bwp_matchW true nTE _ l17 n17 _ (by dsimp only; omega) (by dsimp only; omega) hl17 hte).step ?_
  intro isTE n18 _ _ ⟨hn18, hisTE, hisTEv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k14 n19 _ _ ⟨hn19, hk14, _, hk14v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro l14 n20 _ _ ⟨hn20, hl14, _, hl14v⟩
  refine (bwp_matchW true nCL _ l14 n20 _ (by dsimp only; omega) (by dsimp only; omega) hl14 hcl).step ?_
  intro isCL n21 _ _ ⟨hn21, hisCL, hisCLv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n22 _ _ ⟨hn22, hk7, _, hk7v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro l7 n23 _ _ ⟨hn23, hl7, _, hl7v⟩
  refine (bwp_matchW true nChunked _ l7 n23 _ (by dsimp only; omega) (by omega) hl7 hch).step ?_
  intro isCh n24 _ _ ⟨hn24, hisCh, hisChv⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by dsimp only; omega))).step ?_
  intro unseen n25 _ _ ⟨hn25, hunseen, _, hunseenv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro firstTE n26 _ _ ⟨hn26, hfirstTE, _, hfirstTEv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nf n27 _ _ ⟨hn27, hnf, _, hnfv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro teOk n28 _ _ ⟨hn28, hteOk, _, hteOkv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro notCL n29 _ _ ⟨hn29, hnotCL, _, hnotCLv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o1 n30 _ _ ⟨hn30, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o2 n31 _ _ ⟨hn31, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o3 n32 _ _ ⟨hn32, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro o4 n33 _ _ ⟨hn33, ho4, _, ho4v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lineOk n34 _ _ ⟨hn34, hlineOk, _, hlineOkv⟩
  refine (bwp_mW' [13, 10] (by dsimp only; omega) (by dsimp only; omega) (by decide)).step ?_
  intro okBlank n35 _ _ ⟨hn35, hokBlank, hokBlankv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro seenNz n36 _ _ ⟨hn36, hseenNz, _, hseenNzv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro blankOk n37 _ _ ⟨hn37, hblankOk, _, hblankOkv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ok n38 _ _ ⟨hn38, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n39 _ _ ⟨hn39, _, hreq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n40 _ _ ⟨hn40, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro seen1 n41 _ _ ⟨hn41, hseen1, _, hseen1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p4 n42 _ _ ⟨hn42, hp4, _, hp4v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n43 _ _ ⟨hn43, hcons, _, hconsv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n44 _ _ ⟨hn44, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n45 _ hn45 hr hrT _
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pe n46 _ _ ⟨hn46, hpe, _, hpev⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n47 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ _
  simp only [h0, h1, h2, h3, h4, h5] at hc00v hc01v hhh1v hokNamev hp1v hokSepv hp2v hokValv hp3v hokEndv hisTEv hisCLv hisChv hunseenv hokBlankv hseen1v hpev
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hokSepv hokEndv hokBlankv
  have hpos : a1.toNat < 2 ^ 60 := by
    have := hposlt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  have hnl : (mem a0).1.toNat < 2 ^ 60 := by
    have := hnllt rfl; rwa [hc00v, hlv, limit_toNat] at this
  have hvl : (mem (a0 + 1#64)).1.toNat < 2 ^ 60 := by
    have := hvllt rfl; rwa [hc10v, hhh1v, hlv, limit_toNat] at this
  rw [hhh1v] at hc10v
  obtain ⟨P, hP⟩ : ∃ P, P = a1.toNat := ⟨_, rfl⟩
  obtain ⟨NL, hNL⟩ : ∃ NL, NL = (mem a0).1.toNat := ⟨_, rfl⟩
  obtain ⟨VL, hVL⟩ : ∃ VL, VL = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
  have hp1N : (V p1.id).toNat = P + NL := by
    rw [hp1v, hc00v, toNat_add_lt _ _ (by omega), ← hP, ← hNL]
  have hp2N : (V p2.id).toNat = P + NL + 2 := by
    rw [hp2v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp1N]
  have hp3N : (V p3.id).toNat = P + NL + 2 + VL := by
    rw [hp3v, toNat_add_lt _ _ (by rw [hp2N, hc10v]; omega), hp2N, hc10v, ← hVL]
  have hp4N : (V p4.id).toNat = P + NL + 2 + VL + 2 := by
    rw [hp4v, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hp3N]
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc00v]
  have hunseenb : (V unseen.id).getLsbD 0 = decide (seen = 0#64) := by
    rw [hunseenv, maskOf_getLsbD_zero]
  have hokb := hreq rfl
  rw [hokv] at hokb
  by_cases hz : (mem a0).1 = 0#64
  · -- the empty line
    rw [iteT (by rw [hnilb]; simpa using hz), hblankOkv, BitVec.getLsbD_and, hseenNzv, not_bit,
      hunseenb, hokBlankv (by omega)] at hokb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hokb
    obtain ⟨hblank, hseen⟩ := hokb
    rw [hretv, iteT (by rw [hnilb]; simpa using hz), hpev]
    have hpeN : (a1 + 2#64).toNat = P + 2 := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hP]
    rw [hpeN]
    refine ⟨[], fun _ h => by simp at h, by omega, by omega, ?_, rfl, fun h => absurd h hseen⟩
    rw [← hP] at hblank ⊢
    rw [show P + 2 - P = 2 by omega, hblank]; rfl
  · -- a header line
    have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsv, not_bit, hnb]; rfl
    have hNL0 : NL ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [← hNL, h0]; rfl))
    rw [iteF (by rw [hnb]; decide), hlineOkv, BitVec.getLsbD_and, ho4v, BitVec.getLsbD_and, ho3v,
      BitVec.getLsbD_and, ho2v, BitVec.getLsbD_and, ho1v, BitVec.getLsbD_and, hnotCLv, not_bit,
      hteOkv, BitVec.getLsbD_or, hnfv, not_bit, hfirstTEv, BitVec.getLsbD_and, hunseenb] at hokb
    simp only [Bool.and_eq_true] at hokb
    obtain ⟨⟨⟨⟨⟨hName, hSep⟩, hVal⟩, hEnd⟩, hNotCL⟩, hTe⟩ := hokb
    -- the line's bytes
    obtain ⟨N, hNdef⟩ : ∃ N, N = streamBytes mem sb P NL := ⟨_, rfl⟩
    obtain ⟨Vb, hVdef⟩ : ∃ Vb, Vb = streamBytes mem sb (P + NL + 2) VL := ⟨_, rfl⟩
    have hNrun : scanRun respStep 12 N = 12 := by
      rw [hokNamev (by rw [hc00v]; omega), hc00v, ← hNL, ← hP, ← hNdef] at hName
      exact of_decide_eq_true hName
    have hNt : N.all isTchar = true := (respRun_tchar N).mp hNrun
    have hsep : streamBytes mem sb (P + NL) 2 = [58, 32] := by
      rw [hokSepv (by omega), hp1N] at hSep; exact of_decide_eq_true hSep
    have hVrun : strScanRun 14 Vb = 14 := by
      rw [hokValv (by rw [hc10v]; omega), hp2N, hc10v, ← hVL, ← hVdef] at hVal
      exact of_decide_eq_true hVal
    have hVp : Vb.all isPrint = true := by
      rw [List.all_eq_true]; intro x hx
      have := (strScan_header_iff Vb).mp hVrun x hx
      simp [isPrint]; omega
    have hcrlf : streamBytes mem sb (P + NL + 2 + VL) 2 = [13, 10] := by
      rw [hokEndv (by omega), hp3N] at hEnd; exact of_decide_eq_true hEnd
    have hline : streamBytes mem sb P (NL + 2 + VL + 2) = headerLine (N, Vb) := by
      rw [show NL + 2 + VL + 2 = NL + (2 + (VL + 2)) by omega, streamBytes_add, streamBytes_add,
        streamBytes_add, hsep, hcrlf, ← hNdef, ← hVdef]
      simp [headerLine]
    have hNok : HeaderOk (N, Vb) := ⟨by
      intro hN; have := congrArg List.length hN; simp [hNdef, streamBytes_length] at this; omega, hNt, hVp⟩
    -- the names
    have hTEb : (V isTE.id).getLsbD 0 = decide (lower N = nTE) := by
      rw [hisTEv (by omega), hl17v, maskOf_getLsbD_zero, hc00v, hk17v,
        show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl, eqK_bit _ 17 (by decide), ← hNL, ← hP,
        ← hte17, name_bit, ← hNdef]
    have hCLb : (V isCL.id).getLsbD 0 = decide (lower N = nCL) := by
      rw [hisCLv (by omega), hl14v, maskOf_getLsbD_zero, hc00v, hk14v,
        show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, eqK_bit _ 14 (by decide), ← hNL, ← hP,
        ← hcl14, name_bit, ← hNdef]
    have hChb : (V isCh.id).getLsbD 0 = decide (lower Vb = nChunked) := by
      rw [hisChv (by rw [hp2N]; omega), hl7v, maskOf_getLsbD_zero, hc10v, hk7v,
        show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, eqK_bit _ 7 (by decide),
        ← hVL, hp2N, ← hch7, name_bit, ← hVdef]
    rw [hCLb] at hNotCL
    have hnCL : ¬ lower N = nCL := by simpa using hNotCL
    rw [hTEb, hChb] at hTe
    -- the rest of the lines
    have hc := hrT hcb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, hdrC, List.map_cons, List.map_nil, h2, h3, h4,
      hc01v] at hc
    obtain ⟨hs, hhs, hle, hlt, hbytes, hfindCL, hfindTE⟩ := hc htab htab2
    rw [hp4N] at hle hbytes
    rw [hretv, iteF (by rw [hnb]; decide)]
    refine ⟨(N, Vb) :: hs, ?_, by omega, hlt, ?_, ?_, ?_⟩
    · intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hNok
      · exact hhs x hx
    · rw [show (V r.id).toNat - a1.toNat = (NL + 2 + VL + 2) + ((V r.id).toNat - (P + NL + 2 + VL + 2)) by
        omega, streamBytes_add, ← hP, hline, show P + (NL + 2 + VL + 2) = P + NL + 2 + VL + 2 by omega,
        hbytes]
      simp [List.flatMap_cons]
    · simp [List.find?_cons, hnCL, hfindCL]
    · intro hs0
      have hsTrue : decide (seen = 0#64) = true := by simpa using hs0
      by_cases hTEN : lower N = nTE
      · refine ⟨Vb, by simp [List.find?_cons, hTEN], ?_⟩
        rw [hsTrue] at hTe
        simpa [hTEN] using hTe
      · have hseen1 : V seen1.id = seen := by
          rw [hseen1v, iteF (by rw [hTEb]; simpa using hTEN)]
        rw [hseen1] at hfindTE
        obtain ⟨te, hte', hch'⟩ := hfindTE hs0
        exact ⟨te, by simpa [List.find?_cons, hTEN] using hte', hch'⟩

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
