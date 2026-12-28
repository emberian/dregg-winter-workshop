-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilContextBytes
import PanZk.Zkvm.DirectoryWebAttestedChild.Keccak

/-! # The context in the signed statement

The second sponge block ends at the linear output cells starting at
124. This is the digest compared to bytes 71 through 102 in the same
message on which the seats agree.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.Quorum (spongeRuns_absorb_pad)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option Elab.async false

variable {sp : SpongeRel} {mem : Heap}
private def initCtx : List Word :=
  List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, w64 cCtxOut, 0#64]

private theorem linearBytes (m : Heap) (p : Word) :
    arrBytes m p 32 = blockBytes (digestAt m p) := by
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  have range : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases range with h | h | h | h <;> rw [h] <;> first
    | rfl
    | (simp only [wd, show w64 (0/2) = 0#64 by rfl, show w64 (1/2) = 0#64 by rfl,
        BitVec.add_zero]; rfl)

private theorem ctxHash (hp : IsPerm sp) {ret : Word} (m d k : Dg) (e p : Word)
    (same : ∀ i, i < 34 → wd mem (w64 cCtxBuf) i = (ctxWords m d k e p).getD i 0#64)
    (call : ranAt sp 2#64 mem (w64 cCtxBuf) 2#64 initCtx ret) :
    blockBytes (digestAt mem (w64 (cCtxOut + 11))) = askContext (wide m) ⟨e.toNat,p.toNat⟩ (wide d) (wide k) := by
  obtain ⟨fi, fo, hd⟩ := call
  have sc : PublicHttps.spongeAtC mem (w64 cCtxBuf) 2#64 initCtx ret :=
    DirectoryWebChild.spongeAt_sound verifier_sources hp hd rfl rfl
  have sr := sc (by decide) (by decide)
  have move : shifted mem (initCtx.getD 28 0#64) = mem := by
    change shifted mem 0#64 = _
    funext i; simp [shifted]
  rw [move] at sr
  obtain ⟨st, init, step⟩ := sr
  have run : SpongeRuns mem 2 (fun _ => 0#64) (w64 cCtxBuf) false true (w64 cCtxOut) := by
    refine ⟨st, fun i hi => ?_, step⟩
    rw [init i hi]
    change initCtx.getD i 0#64 = 0#64
    rw [initCtx, getD_append_l (by simpa using hi), List.getD_eq_getElem?_getD,
      List.getElem?_replicate_of_lt hi, Option.getD_some]
  rw [askContext, ← DirectoryWebChild.keccak256_eq_keccak256Sponge, ← linearBytes]
  symm
  refine spongeRuns_absorb_pad (n := 2) (by decide) 1 run _ (by rw [ctxSize]) ?_ 32 (by decide)
  intro i hi
  rw [ctxPadded _ _ _ _ _ i hi, same _ (by omega)]

private theorem checkContext_bwp {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {m d k : DW} {e p : U} {K : BookContracts book}
    (hp : IsPerm sp) (hk : K ridSponge = ranAt sp 2#64)
    (bm : m.Lt n) (bd : d.Lt n) (bk : k.Lt n) (be : e.id < n) (bp : p.id < n) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (checkAskContext m d k e p)
      (fun _ _ _ => blockBytes (digestAt mem (w64 (cCtxOut + 11))) =
        askContext (wide (m.v V)) ⟨(V e.id).toNat, (V p.id).toNat⟩ (wide (d.v V)) (wide (k.v V))) := by
  obtain ⟨_, _, _, _⟩ := bm
  obtain ⟨_, _, _, _⟩ := bd
  obtain ⟨_, _, _, _⟩ := bk
  unfold checkAskContext lit
  mstep zero hz
  mstep yes hy
  mstep stop ht
  mstep d0 h0
  mstep d1 h1
  mstep d2 h2
  mstep d3 h3
  mstep a3 ha3
  mstep w3 hw3
  mstep a4 ha4
  mstep b4 hb4
  mstep w4 hw4
  mstep a5 ha5
  mstep b5 hb5
  mstep w5 hw5
  mstep a6 ha6
  mstep b6 hb6
  mstep w6 hw6
  mstep w7 hw7
  mstep w9 hw9
  mstep a10 ha10
  mstep b10 hb10
  mstep w10 hw10
  mstep a11 ha11
  mstep b11 hb11
  mstep w11 hw11
  mstep a12 ha12
  mstep b12 hb12
  mstep w12 hw12
  mstep a13 ha13
  mstep b13 hb13
  mstep w13 hw13
  mstep a14 ha14
  mstep b14 hb14
  mstep w14 hw14
  mstep w15 hw15
  mstep pad hpad
  mstep buf hbuf
  refine (bwp_cellsW (by widx) 17 0 (Nat.le_refl _)).step ?_
  intro got n₁ _ _ ⟨_, bg, len, atWord⟩
  refine (bwp_sameL rfl _ _ bg (by cwires)).step ?_
  intro _ _ _ _ ⟨_, check⟩
  mstep ks hks
  mstep two htwo
  mstep out hout
  refine (bwp_callW (by widx) (by widx) (by widx) (by
    refine List.forall_mem_append.2 ⟨?_, by cwires⟩
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    omega)).step ?_
  intro ret _ _ _ ⟨_, _, call, _⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have sub := called hk hks (by decide) (call rfl rfl)
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, hz, hy, hout, htwo, hbuf] at sub
  refine ctxHash hp _ _ _ _ _ ?_ sub
  intro i hi
  have eq := (atWord i hi).symm.trans (check i (by rw [len]; exact hi) hi)
  simp only [Nat.zero_add, Nat.mul_zero, vs, List.map_cons, List.map_nil,
    hbuf, hz, ht, h0, h1, h2, h3, ha3, hw3, ha4, hb4, hw4, ha5, hb5, hw5, ha6, hb6, hw6, hw7, hw9,
    ha10, hb10, hw10, ha11, hb11, hw11, ha12, hb12, hw12, ha13, hb13, hw13, ha14, hb14, hw14, hw15, hpad] at eq
  exact eq

private def contextCall : RegionContract := fun mem _ _ _ _ =>
  blockBytes (digestAt mem (w64 (cCtxOut + 11))) =
    askContext (wide (cellD mem cMe))
      ⟨(cellD mem (cX 3)).a.toNat, (cellD mem (cX 3)).b.toNat⟩
      (wide (cellD mem (cX 1))) (wide (cellD mem cKeeper))

local macro "skipCtxOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))
local macro "ctxBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

private theorem context_region (hp : IsPerm sp) (K : BookContracts book)
    (h : K ridEntry = contextCall) (hk : K ridSponge = ranAt sp 2#64) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  iterate 42 skipCtxOp -- terms, agents and transaction
  ctxBlock me bm hm
  skipCtxOp
  ctxBlock keeper bk hkpr
  skipCtxOp
  ctxBlock req br hr
  skipCtxOp
  ctxBlock ask ba ha
  iterate 10 skipCtxOp -- due and deletion
  iterate 29 skipCtxOp -- payout and transaction
  iterate 18 skipCtxOp -- request and path
  iterate 10 skipCtxOp -- bases, quorum and message
  refine (checkContext_bwp hp hk (by dlt) (by dlt) (by dlt)
    (Nat.lt_of_lt_of_le ba.a (by omega)) (Nat.lt_of_lt_of_le ba.b (by omega))).step ?_
  intro _ _ _ _ ctx
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  unfold contextCall
  rw [← hm, ← hkpr, ← hr, ← ha]
  exact ctx

theorem entry_context (hp : IsPerm sp) {r : SRec}
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let msg := arrBytes (shifted mem (cellD mem cFulfil).a) 128#64 408
    (msg.drop 71).take 32 =
      askContext (wide (cellD mem cMe))
        ⟨(cellD mem (cX 3)).a.toNat, (cellD mem (cX 3)).b.toNat⟩
        (wide (cellD mem (cX 1))) (wide (cellD mem cKeeper)) :=
  (commitments_of_run run hr ok).1.trans
    (entry_calls_of_run contextCall (context_region hp _ rfl rfl) run hr ok)

private theorem le_mod (n x : Nat) :
    PanZk.Bushel.PqSmartWallet.le n (x % 256^n) = PanZk.Bushel.PqSmartWallet.le n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, PanZk.Bushel.PqSmartWallet.le, PanZk.Bushel.PqSmartWallet.le,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _), Nat.mod_mul_left_div_self, ih]

/-- Both fields are serialized at width eight by `askContext`. Equality
of the encoded contexts alone does not prove injectivity on unbounded naturals. -/
theorem context_numD (me : Key) (a : Ask) (d : Digest) (keeper : Key) :
    let block := numD a.episode a.place 1 0
    askContext me ⟨block.a.toNat, block.b.toNat⟩ d keeper = askContext me a d keeper := by
  simp only [askContext, askPreimage, w, numD, w64, BitVec.toNat_ofNat,
    show 2^64 = (256 : Nat)^8 by decide, le_mod]

#assert_std_axioms ctxHash checkContext_bwp context_region entry_context context_numD
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
