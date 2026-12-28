-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Step
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.TransparentHidingSound

/-!
# A brain entry contract as a move of a sovereign agent

An entry run keeps the child call on the same heap. Its 48 statement words
split into the 26 prompt inputs, 18 outputs and the four seed words. The
registered descriptor and the hiding verifier specification give the host
predicate consumed by the step proof. Descriptor collisions are explicit.

`IsComp` applies only to the queries in the derivation. Widening to all
permutation and sponge results before asking for `¬ Broken` would require
collision freedom on every block. Only the child call needs this widening.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords dgS called_proof)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof statedWords)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified HidingSays hiding_isProof_verified)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi (brainHost)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Hiding-slab child verifier bridge (`TransparentMachine` -> `HidingVerified`) -/

/-- The 4-word descriptor name of a `TransparentMachine` descriptor `D`. -/
def descDg (D : List Word) : Dg := dgS (fun j => (nameOf 12 D).getD j 0#64) 0

/-- **Hiding-child soundness for `SovereignBrainBook`**: any `Checked` call inside
`BookSem brainBook mem (realSponge 12 dom)` returning the pinned descriptor digest `descDg D`
yields EITHER a `TurboSHAKE12` descriptor collision OR `IsProof child S ∧ HidingVerified c p stmt S`
on the exact returned statement words (`44` public words + `4` `seedD` context words). -/
theorem brain_child_hiding_sound {mem : Heap} {dom : UInt8} {base : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (hchk : Checked (BookSem brainBook mem (realSponge 12 dom)) mem base (descDg D))
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (outOf mem base (nameWords + j)).toNat) S := by
  rcases called_proof installed hchk.even hchk.low hchk.call hchk.name child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : statedWords child S =
      ((List.range child.stated.length).map fun j => (outOf mem base (nameWords + j)).toNat) := by
    unfold statedWords outOf
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_map, List.getElem_range, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-! ## 2. The concrete hiding-child `Host Reflex` and whole-book `Sovereign.step` soundness -/

open Classical in
/-- Exact hiding-slab brain verification predicate for a pinned descriptor `D` (`Circuit` `c`,
`BinPcsShape` `p`): accepts `(d, pr, seed, x)` iff `d = wide (descDg D)` and there is a draw `dr`
such that `seed` is `seedD` on `dr`, `inWords` succeeds with `inp`, `x.words.length = 18`, and
`HidingSays c p ((inp ++ x.words ++ (nar seed).words).map BitVec.toNat)` holds! -/
noncomputable def hidingVerify (H : Comp) (T : Terms) (me : Dg)
    (D : List Word) (c : TransparentHiding.Circuit) (p : BinPcsShape) :
    Digest → Prompt Reflex → Digest → Shown → Bool := fun d pr seed x =>
  decide (d = wide (descDg D) ∧ x.words.length = BrainAbi.outCount ∧
    ∃ dr : Dg, seed = wide (seedD H me (T.dg H) pr dr) ∧
      ∃ inp : List Word, BrainAbi.inWords H me pr dr = some inp ∧
        HidingSays c p ((inp ++ x.words ++ (nar seed).words).map BitVec.toNat))

/-- The concrete `Host Reflex` for a `Mind.vk` hiding-child brain pinned to `(D, c, p)`. -/
noncomputable def hidingBrainHost (H : Comp) (Q : Asked) (T : Terms) (me : Dg)
    (D : List Word) (c : TransparentHiding.Circuit) (p : BinPcsShape) : Host Reflex :=
  brainHost H T (wide me) (drawOf H Q T) (hidingVerify H T me D c p)

/-- The five fields in the last fourteen words of a bound leg. Keep the
child interface independent of the reflex book's region induction. -/
structure BrainPlace where
  tx : Dg
  nonce : Word
  slot : Word
  me : Dg
  inst : Dg

def brainOuts (own gain : Word) (p : BrainPlace) : List Word :=
  own :: gain :: 0#64 :: (p.tx.words ++ (p.nonce :: p.slot :: (p.me.words ++ p.inst.words)))

/-- One shown move under `hidingBrainHost`. -/
structure BrainShows (H : Comp) (Q : Asked) (T : Terms)
    (D : List Word) (c : TransparentHiding.Circuit) (p_pcs : BinPcsShape)
    (pl : BrainPlace) (gain : Word) (s : Agent Reflex) (m : Move Reflex) (t : Agent Reflex) : Prop where
  step : step (hidingBrainHost H Q T pl.me D c p_pcs) T pl.slot.toNat s m = some t
  gain : gain = BitVec.ofInt 64 (m.gain (hidingBrainHost H Q T pl.me D c p_pcs) T s)
  tx : InTx H pl.me pl.tx s m
  drawn : (∃ x, m = .crank x) →
    ∃ cut d, s.cut = some cut ∧ T.Draws H Q (cut.slot + 1) d ∧
      (hidingBrainHost H Q T pl.me D c p_pcs).beacon (cut.slot + 1) = some d
  keeps : KnowsBrain H Q T t

/-- What an accepted run of `brainBook` establishes when the agent's brain is pinned to `(D, c, p_pcs)`. -/
def BrainAccepted (H : Comp) (Q : Asked)
    (D : List Word) (c : TransparentHiding.Circuit) (p_pcs : BinPcsShape)
    (terms pre post : Dg) (gain : Word) (pl : BrainPlace) : Prop :=
  ∀ (T : Terms) (s : Agent Reflex),
    KnownTermsBrain H Q T → T.dg H = terms → KnowsBrain H Q T s → s.dg H = pre →
    (∀ d, s.mind = .vk d → nar d = descDg D) →
    ∃ m t, BrainShows H Q T D c p_pcs pl gain s m t ∧ t.dg H = post

private theorem brain_stmt_split (mem : Heap) (base : Word) :
    ((List.range 48).map fun j => (outOf mem base (nameWords + j)).toNat) =
    (((List.range 26).map fun i => outOf mem base (nameWords + i)) ++
     ((List.range 18).map fun i => outOf mem base (nameWords + 26 + i)) ++
     (dgS (outOf mem base) (nameWords + 44)).words).map BitVec.toNat := by
  rfl

set_option maxHeartbeats 3000000 in
/-- A contract for this heap gives the exact `Sovereign.step`, the gain,
and the post-state commitment. The collision alternative names a checked
descriptor on this heap. -/
theorem brain_entry_sound {H : Comp} {Q : Asked} {dom : UInt8} {sp : SpongeRel}
    (nb : ¬ Book.Broken H Q)
    (hash : ∀ io, sp io → realSponge 12 dom io)
    {D : List Word} {c : TransparentHiding.Circuit} {p_pcs : BinPcsShape} {child : Child}
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p_pcs)
    (hPublic : c.publicWords = 44) (hContext : c.contextBytes = 32)
    {mem : Heap} {r : SRec}
    (he : brainEntryC H Q (BookSem brainBook mem sp) mem r.arg0 r.arg1 r.carry r.ret) :
    (∃ base : Word, Checked (BookSem brainBook mem sp) mem base (descDg D) ∧ readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ((List.range 17).map (spineWord mem (mem r.ret).2) = legWords mem ∧
       BrainAccepted H Q D c p_pcs (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1)
         (cellD mem cAt).d ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩) := by
  have hStatedLen : child.stated.length = 48 := by
    rw [hc.stated]
    simp [TransparentHiding.Circuit.stated, TransparentHiding.Circuit.contextWords, hPublic, hContext]
  obtain ⟨qT, eT, qO, eO, qN, mv, post, outs⟩ := he
  by_cases hcoll : ∃ base : Word, Checked (BookSem brainBook mem sp) mem base (descDg D) ∧ readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D
  · exact .inl hcoll
  right
  refine ⟨outs, ?_⟩
  intro T s kt eqT ks eqS hPin
  have hT := chain_eq nb kt.asked.whole qT (eqT.trans eT.symm)
  have hS := chain_eq nb ks.asked.whole qO (eqS.trans eO.symm)
  have b : BrainBefore H Q mem T s :=
    ⟨nb, isTerms_of (List.cons.inj hT).2.symm, isAgent_of (List.cons.inj hS).2.symm,
     kt.asked, ks.asked.toPartsIn, kt.fits, ks.fits, ks.good, ks.goodAssets⟩
  have fin : ∀ m t, BrainMoved H Q mem T (hidingVerify H T (cellD mem cMe) D c p_pcs) s m t →
      ((∃ x, m = .crank x) → ∃ cut d, s.cut = some cut ∧ T.Draws H Q (cut.slot + 1) d) →
      ∃ m t, BrainShows H Q T D c p_pcs
        ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩
        (cellD mem cAt).d s m t ∧ t.dg H = recAt mem (mem r.ret).1 := by
    intro m t mo dr
    have cells : newCells mem = agentTag :: t.blocks H := congrArg (agentTag :: ·) mo.after.blocks
    refine ⟨m, t, ⟨mo.step, mo.gain, mo.tx, fun x => ?_,
      ⟨⟨mo.parts, by rw [← cells]; exact qN⟩, mo.fits, step_good ks.good mo.step, mo.goodA⟩⟩,
      by rw [post, cells]; rfl⟩
    obtain ⟨cut, d, hcut, hd⟩ := dr x
    exact ⟨cut, d, hcut, hd, by unfold hidingBrainHost brainHost; exact drawOf_eq nb hd⟩
  rw [← eqT] at mv
  generalize (cellD mem cAt).c.toNat = k at mv
  match k, mv with
  | 12, mv => obtain ⟨m, t, mo, hnc⟩ := brainMail_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 13, mv => obtain ⟨m, t, mo, hnc⟩ := brainFund_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 14, mv => obtain ⟨m, t, mo, hnc⟩ := brainCut_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 15, mv =>
    obtain ⟨cut, draw, brainDesc, base, inp, outWords, hcut, hMind, _, _, hchk, hDraws, hinpEq, houtEq, hInW, hSeedE, hStepF⟩ :=
      brainCrank_moves b mv
    have hDescEq : brainDesc = descDg D := by
      have := hPin (wide brainDesc) hMind
      rwa [nar_wide] at this
    rw [hDescEq] at hchk hStepF
    have checked := hchk.mono (fun r hr => SemVmLinks.bookSem_mono brainBook mem hash r hr)
    rcases brain_child_hiding_sound checked hD hc hwf hsh with coll | ⟨S_tr, _, hVer⟩
    · exact absurd ⟨base, hchk, coll⟩ hcoll
    have hSays : HidingSays c p_pcs ((inp ++ outWords ++ (nar (wide (seedD H (cellD mem cMe) (T.dg H) (s.asks cut) draw))).words).map BitVec.toNat) := by
      refine ⟨S_tr, ?_⟩
      rw [nar_wide, hSeedE, hinpEq, houtEq, ← brain_stmt_split mem base, ← hStatedLen]
      exact hVer
    have hVok : hidingVerify H T (cellD mem cMe) D c p_pcs (wide (descDg D)) (s.asks cut)
        (wide (seedD H (cellD mem cMe) (T.dg H) (s.asks cut) draw)) ⟨outWords, []⟩ = true := by
      classical
      unfold hidingVerify
      apply decide_eq_true
      exact ⟨rfl, by simp only [houtEq, List.length_map, List.length_range, BrainAbi.outCount], draw, rfl, inp, hInW, hSays⟩
    obtain ⟨t, mo⟩ := hStepF (hidingVerify H T (cellD mem cMe) D c p_pcs) hVok
    exact fin _ t mo fun _ => ⟨cut, wide draw, hcut, hDraws⟩
  | 16, mv => obtain ⟨m, t, mo, hnc⟩ := brainPass_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 17, mv => obtain ⟨m, t, mo, hnc⟩ := brainCollect_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 18, mv => obtain ⟨m, t, mo, hnc⟩ := brainLapse_moves (V := hidingVerify H T (cellD mem cMe) D c p_pcs) b mv; exact fin m t mo fun ⟨x, e⟩ => absurd e (hnc x)
  | 0, mv | 1, mv | 2, mv | 3, mv | 4, mv | 5, mv | 6, mv | 7, mv | 8, mv | 9, mv | 10, mv | 11, mv | _ + 19, mv => exact mv.elim

#assert_std_axioms brain_child_hiding_sound brain_entry_sound

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
