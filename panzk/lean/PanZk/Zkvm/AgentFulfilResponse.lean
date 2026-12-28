-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilHashes

/-! # The record tree and HTTP calls in the agent entry

The tree starts at the record pointer of the same advice used by region
19. Its sentinel and the length bounds are checked by the caller. Region
27 receives the stream address and length from that advice. The server traffic secret and response tree hashes
are computed from those inputs and the session ID in the quorum message.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option Elab.async false

open PanZk.Zkvm.FpPcsLink (shifted)
variable {sp : SpongeRel}

open PanZk.WitnessedCall.RecordBook (adviceWord bytesOfWords)
open PanZk.WitnessedCall (toU8)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Tree (bytes)

def responseCalls (sp : SpongeRel) : RegionContract := fun mem _ _ _ _ =>
  let f := cellD mem cFulfil
  let w := adviceWord (shifted mem f.b) (cellD mem cJsonArg).c
  let msg := arrBytes (shifted mem f.a) 128#64 408
  blockBytes (digestAt mem (w64 cSatsOut)) =
    PqTlsn.Spec.Wire.satsCommitment (toU8 (bytesOfWords ((List.range 4).map w))) ∧
  (1 ≤ f.c.toNat ∧ f.c.toNat < 2^16) ∧
    (∃ tr, ranAt sp 24#64 mem (f.b + w 14) f.c [0#64, 0#64, f.b + w 17, f.c, f.d] tr ∧
      (mem (mem (mem tr).2).1).1 = 0#64 ∧
      blockBytes (digestAt mem (w64 cRespOut)) =
        PqTlsn.Spec.Keccak.keccak256Sponge (PqTlsn.Spec.Records.responseDomain ++
          (msg.drop 39).take 32 ++ PqTlsn.Spec.Wire.le 4 f.c.toNat ++ bytes (recAt mem (mem tr).1))) ∧
    ∃ body, ranAt sp 27#64 mem 0#64 (w 16) [f.b + w 15, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] body

/-- Retain the monotone wire bound through an operation whose result
does not occur in the return value. The caller still needs a successful run. -/
local macro "passOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

/-- Keep the four bounds together when opening all the blocks of the agent. -/
local macro "openBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

theorem responseCalls_region (hp : IsPerm sp) (K : BookContracts book)
    (hk : K ridSponge = ranAt sp 2#64)
    (h : K ridEntry = responseCalls sp) (ht : K ridTree = ranAt sp 24#64)
    (hh : K ridHttpHead = ranAt sp 27#64) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  mstep zero hzero
  mstep one hone
  iterate 43 passOp -- openings
  iterate 14 passOp -- deletion
  iterate 29 passOp -- payout and transaction
  iterate 15 passOp -- request
  openBlock json bj hj
  have jc := bj.c
  iterate 2 passOp -- path
  openBlock ful bful hful
  have bb := bful.b
  have bc := bful.c
  have bd := bful.d
  iterate 8 passOp -- bases and quorum call
  refine (bwp_cellsW bful.a 26 128 (by omega)).step ?_
  intro m _ _ _ ⟨_, bm, hmLen, hmVal⟩
  iterate 14 passOp -- signed fields
  mstep advice hadvice
  refine (bwp_cellsW (by widx) 2 0 (Nat.le_refl _)).step ?_
  intro secret _ _ _ ⟨_, bs, ls, hs⟩
  mstep sOut hsOut
  refine (secretHash_bwp hp hk (by widx) (Below.mono' bs (by omega)) ls).step ?_
  intro _ _ _ _ ⟨_, hsecret⟩
  iterate 2 passOp -- compare with the signed traffic-secret commitment
  iterate 2 passOp -- response decryption
  mstep limit hlimit
  mstep lo hlo
  mstep hi hhi
  refine (bwp_cellsW (by widx) 2 7 (Nat.le_refl _)).step ?_
  intro loc nL _ _ ⟨_, bloc, lloc, hloc⟩
  have bound (i : Nat) : (loc.getD i zero).id < nL := by
    rw [List.getD_eq_getElem?_getD]
    cases e : loc[i]? with
    | none => simp only [Option.getD_none]; omega
    | some u => exact bloc u (List.mem_of_getElem? e)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  mstep recPtr hrecPtr
  mstep stream hstream
  mstep adv hadv
  mstep kt hkt
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro tree _ _ _ ⟨_, _, treeCall, _⟩
  mstep pair hpair
  mstep rest hrest
  mstep last hlast
  mstep eq heq
  refine (readD_bwp (by widx)).step ?_
  intro root _ _ _ ⟨_, br, hr⟩
  refine (stmtField_bwp 18 (Below.mono' bm (by omega)) hmLen (by decide) (by decide)).step ?_
  intro sid _ _ _ ⟨_, bSid, lSid, hSid⟩
  mstep rOut hrOut
  rw [hlimit] at hhi
  refine (responseHash_bwp hp hk (by widx) (Below.mono' bSid (by omega)) lSid
    (by widx) hhi (DW.Lt.mono br (by omega))).step ?_
  intro _ _ _ _ ⟨_, hcommit⟩
  iterate 2 passOp -- compare with the signed response commitment
  mstep kh hkh
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro body _ _ _ ⟨_, _, headCall, _⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have t := called ht hkt (by decide) (treeCall rfl rfl)
  have b := called hh hkh (by decide) (headCall rfl rfl)
  have locVal (i : Nat) (hi : i < 4) : V (loc.getD i zero).id =
      adviceWord (shifted mem (V ful.b.id)) (V json.c.id) (14 + i) := by
    rw [← getD_vs (V := V) (i := i) loc zero (by omega), hloc i hi, hadvice]
    simp only [ite_eq_left True.intro, adviceWord, wd, shifted, w64, BitVec.add_assoc, show 2 * 7 = 14 by rfl]
  simp only [List.map_cons, List.map_nil, hrecPtr, hstream, hadv, hzero,
    locVal 0 (by decide), locVal 1 (by decide), locVal 2 (by decide), locVal 3 (by decide)] at t b
  have endAt : (mem (mem (mem (V tree.id)).2).1).1 = 0#64 :=
    (congrArg (fun p => (mem (mem p).1).1) hpair.2).symm.trans
      ((congrArg (fun p => (mem p).1) hrest.1).symm.trans (hlast.1.symm.trans (heq.trans hzero)))
  dsimp only [responseCalls]
  rw [← hful, ← hj]
  rw [hone] at hlo
  have sk : vs V secret = (List.range 4).map
      (adviceWord (shifted mem (V ful.b.id)) (V json.c.id)) := by
    apply List.ext_getElem (by rw [vs_length, ls, List.length_map, List.length_range])
    intro i hi hj'
    have small : i < 4 := by simpa using hj'
    have eq := hs i small
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hadvice] at eq
    rw [List.getElem_map, List.getElem_range, eq]
    simp only [ite_eq_left True.intro, Nat.mul_zero, Nat.zero_add, adviceWord, shifted, wd, w64,
      BitVec.add_assoc]
  have sidBytes : ((arrBytes (shifted mem (V ful.a.id)) 128#64 408).drop 39).take 32 =
      toU8 (bytesOfWords (vs V sid)) := by
    have moved : arrBytes (shifted mem (V ful.a.id)) 128#64 408 =
        arrBytes mem (V ful.a.id + 128#64) 408 := by
      simp only [arrBytes, wd, shifted, BitVec.add_assoc]
    rw [moved, ← fourBytes _ (by rw [vs_length, lSid])]
    apply arrBytes_slice_eq 18 (by decide)
    intro i hi
    rw [hSid i hi, hmVal _ (by omega), ite_eq_left rfl,
      show (128#64 : Word) = w64 128 from rfl, wd_shift]
  rw [hsOut, sk] at hsecret
  rw [hrOut, ← sidBytes, hr rfl, hpair.1] at hcommit
  exact ⟨hsecret, ⟨hlo, Nat.lt_succ_of_le hhi⟩, ⟨V tree.id, t, endAt, hcommit⟩, V body.id, b⟩

theorem responseCalls_of_run (hp : IsPerm sp) {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    responseCalls sp mem r.arg0 r.arg1 r.carry r.ret :=
  entry_calls_of_run (responseCalls sp) (responseCalls_region hp _ rfl rfl rfl rfl) run hr ok

#assert_std_axioms responseCalls_region responseCalls_of_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
