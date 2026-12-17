import PanZk.WitnessedCall.CallBook
import PanZk.WitnessedCall.RecordChunk
import PanZk.WitnessedCall.ResponseStreamSound
import PanZk.Zkvm.SemBookFacts

/-! # `PanZk.WitnessedCall.CallSound` — what a run of the call book establishes

`callBook_sound`: every status-0 run of `call_root` satisfies `callC`: the tables it anchors hold,
and `CallFacts`, what `call_body` establishes given them. Both directions are opened
(`RecordContracts.rootC` of each), the request stream is the one `req_check` checked against the
layout in the arena (`ReqChecked`) over the layout's request length, the response stream is the one
`resp_check` read (`Resp.entryC`: one HTTP/1.1 response with status 200, its event view and the
three reveals against the public cells), and the returned record holds the hash of the two
directions' roots, the layout's digest, the shown values' commitments and the committed text's
words.

The book's sponge relation is the one `SemVmLinkChecks.trace_sound_real` exports for a
`turboShake12` book (`realSponge`: a one-block `Keccak-p[1600, 12]` sponge instance or a
permutation instance). The record regions are proved over `spongeOf H` and their own book's table
(`RecordContracts.recordContracts`); `rsc_transfer` carries a region theorem to another book, a
smaller sponge relation and a table that agrees with the region's on every id it calls. -/

namespace PanZk.WitnessedCall.Call

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text
open PanZk.WitnessedCall.RecordBook
open PanZk.WitnessedCall.Resp (StreamIds entryC kMessage kModel kDelta kStop kText)
open PanZk.Zkvm.SemVmLinks (SpongeReal PermReal spongeOutOf spongeReal_of_length spongeReal_append)

set_option autoImplicit false

/-! ## 1. The sponge -/

/-- The relation `trace_sound_real` exports for a `turboShake12` book: a one-block sponge
instance (`Keccak-p[1600, 12]`, domain byte `0x1F`) or a permutation instance. -/
def realSponge : SpongeRel := fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io

/-- The book's one-block sponge as a function of eight words. -/
def Hr : Hash8 := spongeOutOf 12 0x1F

theorem real_spongeOf (io : List (BitVec 64)) (h : realSponge io) : spongeOf Hr io := by
  intro hl
  have hs := spongeReal_of_length h (by omega)
  have e : io = io.take 8 ++ io.drop 8 := (List.take_append_drop 8 io).symm
  rw [e] at hs
  exact spongeReal_append (by simp [hl]) hs

/-- A one-block query over the real relation returns `Hr` of its eight words. -/
theorem real_hash (inp out : List (BitVec 64)) (hi : inp.length = 8) (ho : out.length = 4)
    (h : realSponge (inp ++ out)) : out = Hr inp := by
  have := real_spongeOf _ h (by simp [hi, ho])
  rwa [List.drop_left' hi, List.take_left' hi] at this

/-! ## 2. Carrying a region theorem to another book -/

theorem not_ltu (a b : BitVec 64) (h : (~~~ltuMask64 a b).getLsbD 0 = false) : a.toNat < b.toNat := by
  unfold ltuMask64 at h
  cases hd : decide (a.toNat < b.toNat) with
  | true => exact of_decide_eq_true hd
  | false => rw [hd] at h; exact absurd h (by decide)

theorem replyOk_mono {mem : Heap} {sp sp' : SpongeRel} (hsp : ∀ io, sp' io → sp io)
    (qr : Query × Reply) (h : ReplyOk mem sp' qr) : ReplyOk mem sp qr := by
  obtain ⟨q, r⟩ := qr
  cases q with
  | hash ins nout => exact ⟨h.1, hsp _ h.2⟩
  | _ => exact h

/-- **A region theorem in another book.** A region satisfies, in any book, under a smaller sponge
relation, a contract table `C'` that asks no more of the region's callees than `C` does and gives
the region a contract its own establishes. (A contract table names its book only in its type.) -/
theorem rsc_transfer (book book' : SemBook) (sp sp' : SpongeRel) (C : BookContracts book)
    (C' : BookContracts book') (src : SemSrc) (hsp : ∀ io, sp' io → sp io)
    (hC : ∀ r mem a0 a1 cs ret, C' r mem a0 a1 cs ret → C r mem a0 a1 cs ret)
    (hR : ∀ mem a0 a1 cs ret, C src.regionId mem a0 a1 cs ret → C' src.regionId mem a0 a1 cs ret)
    (h : RegionSatisfiesContract book sp C src) : RegionSatisfiesContract book' sp' C' src := by
  intro mem a0 a1 fuelIn cs rs hcs hok hlog
  apply hR
  apply h mem a0 a1 fuelIn cs rs hcs hok
  intro qr hqr
  obtain ⟨hr, hc⟩ := hlog qr hqr
  exact ⟨replyOk_mono hsp qr hr, fun c hcr hst => hC _ _ _ _ _ _ (hc c hcr hst)⟩

/-! ## 3. The call contract -/

/-- The four words of the commitment of the shown value the public cell `cell` names (its stream
cell and length), under the 32 salt bytes at cell `zs`. -/
def shownWords (mem : Heap) (zs : BitVec 64) (cell : BitVec 64 × BitVec 64) : List (BitVec 64) :=
  leWords4 (valueCommitBytes (streamBytes mem zs 0 32) (streamBytes mem cell.1 0 cell.2.toNat))

/-- The four words of the committed text's commitment: the cell `pub + 2` points to them. -/
def textWords (mem : Heap) (pub : BitVec 64) : List (BitVec 64) :=
  [(mem (mem (pub + 2#64)).1).1, (mem (mem (pub + 2#64)).1).2,
    (mem ((mem (pub + 2#64)).1 + 1#64)).1, (mem ((mem (pub + 2#64)).1 + 1#64)).2]

/-- The words the shown values and the committed text add to the root. -/
def revealWords (mem : Heap) (pub zs : BitVec 64) : List (BitVec 64) :=
  Hr (Hr (shownWords mem zs (mem pub) ++ shownWords mem zs (mem (pub + 1#64))) ++ textWords mem pub)

/-- **What a run of `call_body` establishes** on the call advice `a` (cells `(respAdv, reqAdv)`,
`(lay, ra)`, `(pub, zs)`) and its returned record `ret`: both directions' `dir_root` contracts with
their returned records `rr`, `rq`; the request stream at the request direction's base is checked
against the layout at `lay` (`ReqChecked`), its length the layout's request length; the response
check's plaintext is the response direction's stream and `resp_check`'s contract holds; the shown
values' runs are shorter than `2^40` bytes; and the returned record holds
`Hr (Hr (Hr (rr ‖ rq) ‖ D) ‖ revealWords)`, `D` the layout's digest record at `lay + 4`. -/
def CallFacts (mem : Heap) (a ret : BitVec 64) : Prop :=
  ∃ rr rq : BitVec 64,
    rootC Hr mem (mem a).1 0#64 [] rr ∧ rootC Hr mem (mem a).2 1#64 [] rq ∧
    ReqChecked realSponge mem (adviceWord mem (mem a).2 15) (mem (a + 1#64)).1 ∧
    adviceWord mem (mem a).2 16 = (mem (mem (a + 1#64)).1).2 ∧
    mem (mem (a + 1#64)).2 = (adviceWord mem (mem a).1 15, adviceWord mem (mem a).1 16) ∧
    entryC callStreamIds mem (mem (a + 1#64)).2 (mem (a + 2#64)).1 [] 0#64 ∧
    (mem (mem (a + 2#64)).1).2.toNat < 2 ^ 40 ∧ (mem ((mem (a + 2#64)).1 + 1#64)).2.toNat < 2 ^ 40 ∧
    digestAt mem ret = Hr (Hr (Hr (digestAt mem rr ++ digestAt mem rq) ++ digestAt mem ((mem (a + 1#64)).1 + 4#64)) ++
      revealWords mem (mem (a + 2#64)).1 (mem (a + 2#64)).2)

/-- The two automata's tables: the string automaton's at cell `0`, the response automaton's at
`Resp.table2Base`. -/
def Tables (mem : Heap) : Prop := TableOk mem 0#64 ∧ TableFor Resp.respStep mem Resp.table2Base

/-- `call_body`'s contract: given the tables, `CallFacts`. -/
def bodyC : RegionContract
  | mem, a, _, [], ret => Tables mem → CallFacts mem a ret
  | _, _, _, _, _ => True

/-- **`call_root`'s contract**: the tables hold and `CallFacts` of the advice and the returned
record. -/
def callC : RegionContract
  | mem, a, _, [], ret => Tables mem ∧ CallFacts mem a ret
  | _, _, _, _, _ => True

/-- The contract table of the call book. -/
def callContracts : BookContracts callBook
  | 0 => rootC Hr | 1 => kdfC | 2 => startC Hr | 3 => RecordBook.chunkC Hr | 4 => endC Hr
  | 5 => callC | 6 => partC | 7 => fullC | 8 => tableC strScanStep
  | 9 => checkC realSponge | 10 => litsC realSponge | 11 => runsC realSponge
  | 12 => commitC | 13 => commitBlockC
  | 14 => entryC callStreamIds | 15 => tableC Resp.respStep
  | 16 => Resp.valC | 17 => Resp.valC | 18 => Resp.valC | 19 => Resp.valC | 20 => Resp.valC
  | 21 => Resp.valC | 22 => Resp.valC | 23 => Resp.valC
  | 24 => Resp.tailC | 25 => Resp.membersC | 26 => Resp.sseC | 27 => Resp.copyC
  | 28 => Resp.findC kMessage | 29 => Resp.findC kModel | 30 => Resp.firstC (Resp.keyPath callStreamIds.fkModel)
  | 31 => Resp.findC kDelta | 32 => Resp.findC kStop | 33 => Resp.firstC (Resp.keyPath callStreamIds.fkStop)
  | 34 => Resp.findC kDelta | 35 => Resp.findC kText | 36 => Resp.textC (Resp.keyPath callStreamIds.fkText)
  | 37 => Resp.bodyC callStreamIds.revs | 38 => Resp.hexC | 39 => Resp.hdrC | 40 => Resp.chunkC
  | 41 => bodyC
  | _ => fun _ _ _ _ _ => True

theorem callStreamIds_small : callStreamIds.Small := ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem callStreamIds_agrees : callStreamIds.Agrees callContracts where
  tx := ⟨rfl, rfl, rfl⟩
  commit := rfl
  commitBlock := rfl
  entry := rfl
  table2 := rfl
  js := ⟨rfl, fun i hi => by
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl,
    rfl, rfl⟩
  sse := rfl
  copy := rfl
  fMessage := rfl
  fModel := rfl
  firstModel := rfl
  fDelta1 := rfl
  fStop := rfl
  firstStop := rfl
  fDelta2 := rfl
  fText := rfl
  text := rfl
  body := rfl
  hex := rfl
  hdr := rfl
  chunk := rfl

theorem callReqIds_small : callReqIds.Small :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

theorem callReqIds_agrees : callReqIds.Agrees realSponge callContracts :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. The record regions in the call book -/

theorem callContracts_record : ∀ (r : Nat) (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64), callContracts r mem a0 a1 cs ret → recordContracts Hr r mem a0 a1 cs ret
  | 0, _, _, _, _, _, h => h
  | 1, _, _, _, _, _, h => h
  | 2, _, _, _, _, _, h => h
  | 3, _, _, _, _, _, h => h
  | 4, _, _, _, _, _, h => h
  | r + 5, _, _, _, _, _, _ => by
    simp [recordContracts, ridRoot, ridKdf, ridStart, ridChunk, ridEnd]

theorem record_call (r : Nat) (hr : r < 5) (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64) (h : recordContracts Hr r mem a0 a1 cs ret) : callContracts r mem a0 a1 cs ret := by
  match r, hr with
  | 0, _ => exact h
  | 1, _ => exact h
  | 2, _ => exact h
  | 3, _ => exact h
  | 4, _ => exact h

/-- A region's id is the one it was built with (whatever its slot base). -/
theorem regionC_id (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat) :
    (SP.regionC regionId name cost ncarry prog).regionId = regionId := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem record_in_call (src : SemSrc) (hid : src.regionId < 5)
    (h : RegionSatisfiesContract recordBook (spongeOf Hr) (recordContracts Hr) src) :
    RegionSatisfiesContract callBook realSponge callContracts src :=
  rsc_transfer recordBook callBook _ _ _ _ src real_spongeOf callContracts_record
    (fun mem a0 a1 cs ret => record_call _ hid mem a0 a1 cs ret) h

/-! ## 5. `call_body` and `call_root` -/

theorem call_body_satisfies : RegionSatisfiesContract callBook realSponge callContracts callBodySrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show callBodySrc.regionId = 41 by decide +kernel]
  show bodyC mem a0 a1 [] _
  intro htabs
  -- the two directions, the request check and the response check
  have htab : TableOk mem 0#64 := htabs.1
  have hr : rootC Hr mem v4 0#64 [] v16 := hcall11 rfl
  have hq : rootC Hr mem v5 1#64 [] v17 := hcall12 rfl
  have hchk : v31 = v8 + 4#64 ∧ ReqChecked realSponge mem v21 v8 := (hcall24 rfl) htab
  have hent : entryC callStreamIds mem v9 v12 [] v47 := hcall39 rfl
  have hlen : v24 = v27 := neZero_false _ _ htrap22
  have hpt : v40 = v35 := neZero_false _ _ htrap34
  have hpl : v41 = v38 := neZero_false _ _ htrap37
  have hl0 : v49.toNat < 2 ^ 40 := not_ltu _ _ htrap50
  have hl1 : v53.toNat < 2 ^ 40 := not_ltu _ _ htrap53
  have hm0 : digestAt mem v64 = shownWords mem v13 (mem v12) := (hcall55 rfl) (by decide) hl0
  have hm1 : digestAt mem v65 = shownWords mem v13 (mem v51) := (hcall56 rfl) (by decide) hl1
  -- the sponge steps
  have e72 := real_hash _ _ rfl rfl hhash71
  have e73 := real_hash _ _ rfl rfl hhash72
  have e89 := real_hash _ _ rfl rfl hhash88
  have e90 := real_hash _ _ rfl rfl hhash89
  have e91 := real_hash _ _ rfl rfl hhash90
  refine ⟨v16, v17, hr, hq, hchk.2, hlen, Prod.ext hpt hpl, hent, hl0, hl1, ?_⟩
  show [(mem v127).1, (mem v127).2, (mem (v127 ^^^ 1#64)).1, (mem (v127 ^^^ 1#64)).2] =
    Hr (Hr (Hr (digestAt mem v16 ++ digestAt mem v17) ++ digestAt mem (v8 + 4#64)) ++
      Hr (Hr (shownWords mem v13 (mem v12) ++ shownWords mem v13 (mem v51)) ++ textWords mem v12))
  rw [halloc91.1, halloc91.2, ← hm0, ← hm1, ← hchk.1]
  show [v123, v124, v125, v126] = _
  have k1 : Hr (digestAt mem v16 ++ digestAt mem v17) = [v115, v116, v117, v118] := e89.symm
  have k2 : Hr ([v115, v116, v117, v118] ++ digestAt mem v31) = [v119, v120, v121, v122] := e90.symm
  have k3 : Hr (digestAt mem v64 ++ digestAt mem v65) = [v86, v87, v88, v89] := e72.symm
  have k4 : Hr ([v86, v87, v88, v89] ++ textWords mem v12) = [v90, v91, v92, v93] := e73.symm
  have k5 : Hr ([v119, v120, v121, v122] ++ [v90, v91, v92, v93]) = [v123, v124, v125, v126] := e91.symm
  rw [k1, k2, k3, k4, k5]

theorem call_root_satisfies : RegionSatisfiesContract callBook realSponge callContracts callRootSrc := by
  apply regionSatisfiesContract_of_opsBWP0 callBook realSponge callContracts _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show callRootSrc.regionId = 5 by decide +kernel]
  show callC mem a0 a1 [] v8
  have h3 : tableC strScanStep mem 0#64 0#64 [0#64] v5 := hcall3 rfl
  have h4 : tableC Resp.respStep mem 0#64 0#64 [Resp.table2Base] v6 := hcall4 rfl
  have ht : Tables mem := ⟨table_of_row0 mem _ _ _ _ h3, table_of_row0 mem _ _ _ _ h4⟩
  have hb : bodyC mem a0 0#64 [] v8 := hcall6 rfl
  exact ⟨ht, hb ht⟩

theorem rootSrc_id : rootSrc.regionId = ridRoot := regionC_id _ _ _ _ _
theorem recStartSrc_id : recStartSrc.regionId = ridStart := regionC_id _ _ _ _ _
theorem chunkSrc_id : chunkSrc.regionId = ridChunk := regionC_id _ _ _ _ _
theorem recEndSrc_id : recEndSrc.regionId = ridEnd := regionC_id _ _ _ _ _

/-! ## 6. The book -/

theorem callBook_srcs : callBook.srcs = callBookHead ++ callStreamIds.srcs ++ [callBodySrc] := rfl

attribute [local irreducible] RegionSatisfiesContract in
/-- **Every region of the call book satisfies its contract** in `callContracts`, under the
relation `trace_sound_real` exports: the record regions by their own theorems carried over
(`record_in_call`), `call_root` by `call_root_satisfies`, the text, request and value-commitment
regions by theirs at the call book's ids, the response regions by `Resp.srcs_satisfy`.
(`RegionSatisfiesContract` is irreducible here: elaborating `kdf_satisfies` applied otherwise
reduces its conclusion, and with it the `kdf` region's program.) -/
theorem callBook_regions : ∀ src ∈ callBook.srcs, RegionSatisfiesContract callBook realSponge callContracts src := by
  intro src hsrc
  rw [callBook_srcs] at hsrc
  rcases List.mem_append.mp hsrc with h | h
  case inr =>
    clear hsrc
    rw [List.mem_singleton.mp h]
    exact call_body_satisfies
  rcases List.mem_append.mp h with h | h
  · clear hsrc
    simp only [callBookHead, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact record_in_call _ (by rw [rootSrc_id]; decide) (root_satisfies Hr)
    · exact record_in_call _ (by rw [RecordKdf.kdf_regionId]; decide) (RecordKdf.kdf_satisfies Hr)
    · exact record_in_call _ (by rw [recStartSrc_id]; decide) (start_satisfies Hr)
    · exact record_in_call _ (by rw [chunkSrc_id]; decide) (chunk_satisfies Hr)
    · exact record_in_call _ (by rw [recEndSrc_id]; decide) (end_satisfies Hr)
    · exact call_root_satisfies
    · exact part_satisfies callBook callTextIds callReqIds_small.1 callContracts callReqIds_agrees.1 realSponge
    · exact full_satisfies callBook callTextIds callReqIds_small.1 callContracts callReqIds_agrees.1 realSponge
    · exact table_satisfies callBook 8 (by decide) strScanStep callContracts rfl realSponge
    · exact check_satisfiesR callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact lits_satisfies callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact runs_satisfies callBook callReqIds callReqIds_small realSponge callContracts callReqIds_agrees
    · exact commit_satisfies callBook 12 (by decide) callContracts rfl rfl realSponge
    · exact commitBlock_satisfies callBook 13 (by decide) callContracts rfl realSponge (fun _ h => h)
  · clear hsrc
    exact Resp.srcs_satisfy callBook callStreamIds callStreamIds_small callContracts callStreamIds_agrees
      realSponge src h


/-- **The call book passes the anchor gate at `call_root`**, decided over its regions' facts
(`SemBookFacts.checkBookAnchors_eq_facts`), which read the operations and compile no region. -/
theorem callBook_anchors : checkBookAnchors callBook ridCall = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts]
  decide +kernel

/-- **Soundness of the call book.** On any heap, every run of the entry `call_root` with nothing
carried that ends with status `0`, over the relation `trace_sound_real` exports, satisfies `callC`:
the two automata's tables are in the arena (`Tables`) and `CallFacts` holds of the call advice and
the returned record: both directions' records open under secrets whose commitments enter their
roots (`rootC`), the request stream is checked against the layout in the arena and has its length,
the response stream is the one `resp_check` read as one HTTP/1.1 response with status 200 whose
event view carries the three reveals against the public cells (`Resp.entryC`), and the returned
record holds the hash of the roots, the layout's digest, the shown values' commitments and the
committed text's words.

Who discharges the hypotheses: `hsem` (with `realSponge`) is what `SemVmLinkChecks.trace_sound_real`
gives an accepted trace of `callBook` (`prove_sembook_sound`'s premise); `hentry`, `hcarry` are the
statement's entry region and the root call's empty carry, read off the public statement. The anchor
gate is the theorem `callBook_anchors`. -/
theorem callBook_sound (mem : Heap) (rec : SRec)
    (hsem : BookSem callBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 ridCall)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    callC mem rec.arg0 rec.arg1 [] rec.ret := by
  have h := prove_sembook_sound callBook ridCall callBook_anchors realSponge callContracts callBook_regions
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h


end PanZk.WitnessedCall.Call


#assert_std_axioms PanZk.WitnessedCall.Call.call_root_satisfies PanZk.WitnessedCall.Call.callBook_regions
  PanZk.WitnessedCall.Call.callBook_sound PanZk.WitnessedCall.Call.rsc_transfer
