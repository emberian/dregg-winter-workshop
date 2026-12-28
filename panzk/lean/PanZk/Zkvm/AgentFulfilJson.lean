-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilHttp
import PanZk.Zkvm.PublicHttpsJsonAgent

/-! # The response interval hashed into the agent's letter

The entry calls the installed scanner just after the HTTP header. Its
capacity comes from the agent's terms. Even with zero capacity a successful
scan has to capture a nonempty interval of the response.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (initialCarry allWords agent_response)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.RecordBook (adviceWord)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall (Bytes ByteRange readResponse)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option Elab.async false

variable {sp : SpongeRel} {H : Comp} {Q : Asked}

def jsonCalls (H : Comp) (Q : Asked) (sp : SpongeRel) : RegionContract := fun mem _ _ _ _ =>
  let f := cellD mem cFulfil
  let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
  let room := (cellD mem (cT 1)).c
  let len := (cellD mem cJsonArg).b
  let base := f.b + w 15
  ∃ pos acc ret,
    ranAt sp 27#64 mem 0#64 (w 16) [base, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] pos ∧
    (if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) ∧
    ranAt sp 28#64 mem pos (w 16) (initialCarry base (cellD mem cJsonArg).a
      (cellD mem (cCall 4)).c (if room = 0#64 then 0#64 else 1#64) room len acc) ret

local macro "skipJsonOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

local macro "jsonBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

theorem jsonCalls_region (hs : IsComp H Q sp) (K : BookContracts book)
    (h : K ridEntry = jsonCalls H Q sp)
    (hh : K ridHttpHead = ranAt sp 27#64) (hj : K ridJsonExtract = ranAt sp 28#64) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl,
    show zD = Sovereign.Book.zD from rfl, lit]
  mstep zero hzero
  mstep one hone
  iterate 2 skipJsonOp
  jsonBlock terms bt ht
  have tc := bt.c
  iterate 40 skipJsonOp
  iterate 14 skipJsonOp -- deletion
  iterate 29 skipJsonOp -- payout and transaction
  iterate 4 skipJsonOp
  jsonBlock metadata bm hm
  have mc := bm.c
  iterate 10 skipJsonOp
  jsonBlock json bj hjv
  have ja := bj.a
  have jb := bj.b
  have jc := bj.c
  iterate 2 skipJsonOp
  jsonBlock ful bf hf
  have fb := bf.b
  iterate 23 skipJsonOp -- quorum and signed fields
  mstep advice hadvice
  iterate 10 skipJsonOp -- secret, records and count
  refine (bwp_cellsW (by widx) 2 7 (Nat.le_refl _)).step ?_
  intro loc nL _ _ ⟨_, bloc, lloc, hloc⟩
  have bound (i : Nat) : (loc.getD i zero).id < nL := by
    rw [List.getD_eq_getElem?_getD]
    cases e : loc[i]? with
    | none => simp only [Option.getD_none]; omega
    | some u => exact bloc u (List.mem_of_getElem? e)
  have b1 := bound 1
  have b2 := bound 2
  skipJsonOp
  mstep stream hstream
  iterate 13 skipJsonOp -- response tree and commitment
  mstep kh hkh
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro body _ _ _ ⟨_, _, headCall, _⟩
  mstep has hhas
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro first _ _ _ ⟨_, bfirst, firstEq⟩
  refine (muxD_bwp (by widx) bfirst (by dlt)).step ?_
  intro acc _ _ _ ⟨_, bacc, accEq⟩
  mstep emitted he
  mstep kj hkj
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro ret _ _ _ ⟨_, _, scanner, _⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have b := called hh hkh (by decide) (headCall rfl rfl)
  have j := called hj hkj (by decide) (scanner rfl rfl)
  have locVal (i : Nat) (hi : i < 4) : V (loc.getD i zero).id =
      adviceWord (shifted mem (V ful.b.id)) (V json.c.id) (14 + i) := by
    rw [← getD_vs (V := V) (i := i) loc zero (by omega), hloc i hi, hadvice]
    simp only [ite_eq_left True.intro, adviceWord, wd, shifted, w64, BitVec.add_assoc, show 2 * 7 = 14 by rfl]
  have count : V emitted.id = if V terms.c.id = 0#64 then 0#64 else 1#64 := by
    by_cases eq : V terms.c.id = 0#64 <;> simp [he, hhas, hzero, hone, eq]
  simp only [List.map_append, List.map_cons, List.map_nil, hstream, hzero,
    locVal 1 (by decide), locVal 2 (by decide), count] at b j
  dsimp only [jsonCalls]
  rw [← hf, ← hjv, ← ht, ← hm]
  refine ⟨V body.id, acc.v V, V ret.id, b, ?_, j⟩
  have z : (Sovereign.Book.zD zero).v V = Dg.zero := by
    simp only [DW.v, Sovereign.Book.zD, hzero]; rfl
  change (if V terms.c.id = 0#64 then _ else _)
  split
  next eq => simp [accEq, hhas, eq, z]
  next ne =>
    have out := firstEq (by simp [hhas, ne])
    rw [z] at out
    simp only [accEq, hhas, maskOf_getLsbD_zero, decide_eq_true_eq, if_pos ne]
    simpa only [DW.v, hzero] using out

theorem jsonCalls_of_run (hs : IsComp H Q sp) {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    jsonCalls H Q sp mem r.arg0 r.arg1 r.carry r.ret :=
  entry_calls_of_run (jsonCalls H Q sp) (jsonCalls_region hs _ rfl rfl rfl) run hr ok

/-- The captured bytes occur together in this response. `room` counts
the length word. This does not identify a JSON object path. -/
def LetterInterval (H : Comp) (Q : Asked) (room : Nat) (root : Dg) (body : Bytes) : Prop :=
  ∃ raw before after : Bytes, body = before ++ raw ++ after ∧ raw ≠ [] ∧ ByteRange raw ∧
    (let ws := (raw.length :: (allWords raw).map BitVec.toNat).take room
     root = wordsD H ws ∧ WordsIn H Q ws)

theorem entry_interval (hs : IsComp H Q sp) {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let f := cellD mem cFulfil
    let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
    ∀ resp, readResponse (streamBytes mem (f.b + w 15) 0 (w 16).toNat) = some resp →
      LetterInterval H Q (cellD mem (cT 1)).c.toNat (cellD mem cWordsDg) resp.body := by
  intro f w resp parsed
  obtain ⟨pos, acc, ret, header, init, fi, fo, scanner⟩ := jsonCalls_of_run hs run hr ok
  obtain ⟨seen, raw, l, t, found, _, body, nonempty, _, _, range, wordEq, queries⟩ :=
    agent_response hs scanner rfl rfl (acc := acc) init rfl header rfl
  have eq : seen = resp := Option.some.inj (found.symm.trans parsed)
  subst seen
  exact ⟨raw, l, t, body, nonempty, range, wordEq, queries⟩

#assert_std_axioms jsonCalls_region jsonCalls_of_run entry_interval
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
