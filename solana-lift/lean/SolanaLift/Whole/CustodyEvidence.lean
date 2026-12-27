-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodyExtraction
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims

/-! # Evidence shared by the opening, the decoded table and the exit

The list may be a common bound on smaller per-draw lists. The wiring
checks and the decoder refer to the same packed words for each member.
Proximity, honest polynomials and the decoder's lane and link checks
remain inputs to these implications. -/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot Settlement)
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.TransparentRun (Streams)
open Dsig.BinField (bin192)
open Dsig.LastProof.Ext (Ext)
open Dsig.LastProof (memWord)
open CustodyOpening (Site Member)

set_option autoImplicit false

variable {P : Type} {R : Room Ext} {c : Check Ext P} {S : Streams} {Q : Asked}
  {x : Site} {ms : List Member}

/-- Local lists can differ between draws. It suffices that their final
polynomials are all represented in one bounded list of honest members. -/
theorem CustodyOpening.Site.listEvidence_of_cover
    (bound : ms.length ≤ CustodyOpening.row.shape.listBound)
    (honest : ∀ m ∈ ms, m.Honest CustodyOpening.row.shape [x.reduced S] none
      (TransparentOpeningVerifier.finalEvalM TransparentOpeningTwRegShape.custodyShape.final) (x.weight S))
    (cover : ∀ η α, ∃ fs, (∀ f ∈ fs, f ∈ ms.map Dsig.Spine.BinPcsMember.trueFinal) ∧
      Dsig.Spine.CWYZ26_AffineBaseFoldSound bin192 CustodyOpening.row.shape (x.paths S η α) fs False) :
    x.ListEvidence S ms := by
  refine ⟨honest, fun η α => ?_⟩
  obtain ⟨fs, sub, _, sound⟩ := cover η α
  refine ⟨by simpa only [List.length_map] using bound, fun clear final => ?_⟩
  obtain ⟨bad, good, hit, count, fibers⟩ := sound clear final
  exact ⟨bad, good, fun rs qs hr hl miss ok =>
    hit rs qs hr hl (fun f hf => miss f (sub f hf)) ok, count, fibers⟩

namespace CustodyExtraction
open Dsig.Verifier.WiringSpec (Wiring runs_holds)

/-- Keep the ledger queries and add just the compression requests in
the traces decoded from the candidate tables. -/
def withTraces (Q : Asked) (ts : List Trace) : Asked :=
  fun a b => Q a b ∨ ∃ t ∈ ts, ∃ r : Dg, t.spongeRel (a.words ++ b.words ++ r.words)

theorem covered_of_member {ts : List Trace} {t : Trace} (ht : t ∈ ts) :
    Covered (withTraces Q ts) t :=
  fun _ _ r h => .inr ⟨t, ht, r, h⟩

/-- Assemble extraction from wiring runs rather than a postulated bit table.
All traces share the layout and offsets, with their own gate and link checks. -/
theorem reads_of_runs {w : Wiring} {e r : Nat} {decode : (Nat → Nat) → Trace}
    (place : Placed R S w e r)
    (runs : ∀ m ∈ ms, x.AllTrue S m → ∀ it ∈ w.plan, ∀ u ∈ w.runs it.kind,
      u.HoldsB (HiddenStatement.tableBits (packed x m)))
    (loc : ∀ m ∈ ms, x.AllTrue S m → AtWords (decode (packed x m)) (packed x m) e r)
    (rows : ∀ m ∈ ms, x.AllTrue S m → Rows R S (decode (packed x m)))
    (links : ∀ m ∈ ms, x.AllTrue S m → (decode (packed x m)).LinksOk custodyBook) :
    Reads R S (withTraces Q (ms.map fun m => decode (packed x m))) x ms decode := by
  refine fun _ _ => ⟨w, e, r, place, fun m hm ok => ?_⟩
  exact ⟨runs_holds w _ (runs m hm ok), loc m hm ok, (rows m hm ok).toGates,
    covered_of_member (List.mem_map.mpr ⟨m, hm, rfl⟩), links m hm ok⟩

/-- Reduce the accepted custody statement on the actual candidate tables.
The two counted alternatives remain separate. In the settlement case the
same query set covers the ledger and every candidate trace. -/
theorem reduce_of_runs {stmt : List Nat} {w : Wiring} {e r : Nat} {decode : (Nat → Nat) → Trace}
    (room : CustodyRoom R custodyBookWords)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    (site : CustodyOpening.Installed x R)
    (bound : ms.length ≤ CustodyOpening.row.shape.listBound)
    (honest : ∀ m ∈ ms, m.Honest CustodyOpening.row.shape [x.reduced S] none
      (TransparentOpeningVerifier.finalEvalM TransparentOpeningTwRegShape.custodyShape.final) (x.weight S))
    (cover : ∀ η α, ∃ fs, (∀ f ∈ fs, f ∈ ms.map Dsig.Spine.BinPcsMember.trueFinal) ∧
      Dsig.Spine.CWYZ26_AffineBaseFoldSound bin192 CustodyOpening.row.shape (x.paths S η α) fs False)
    (place : Placed R S w e r)
    (runs : ∀ m ∈ ms, x.AllTrue S m → ∀ it ∈ w.plan, ∀ u ∈ w.runs it.kind,
      u.HoldsB (HiddenStatement.tableBits (packed x m)))
    (loc : ∀ m ∈ ms, x.AllTrue S m → AtWords (decode (packed x m)) (packed x m) e r)
    (rows : ∀ m ∈ ms, x.AllTrue S m → Rows R S (decode (packed x m)))
    (links : ∀ m ∈ ms, x.AllTrue S m → (decode (packed x m)).LinksOk custodyBook) :
    SettledBy HiddenSponge.turbo (withTraces Q (ms.map fun m => decode (packed x m)))
      (keccakPerm 12) (dgIn stmt 4) (dgIn stmt 0) (frameOf stmt) ∨
    x.OpeningSmall S ms ∨ ∃ m ∈ ms, x.BatchSmall S m :=
  reduce room h site (x.listEvidence_of_cover bound honest cover)
    (reads_of_runs place runs loc rows links)

end CustodyExtraction

variable {H : Comp} {π : Permutation} {p : Plan} {I state : Bytes} {base : UInt64}
  {r : Past_} {program vault receipt : Dg}

/-- With both outer errors excluded, failure to realize this frame
is a groundless acceptance of this very table. -/
theorem MultiEvidence.groundless_of_unrealized (e : MultiEvidence R c p I state base)
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt) (luck : ¬ c.Unlucky R) (intact : ¬ e.view.Broke)
    (missing : ¬ SettledBy H Q π (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt)) :
    c.Groundless H Q π R := by
  rcases e.settled_run room same s with run | u | b
  · exact ⟨run.accepted, missing⟩
  · exact (luck u).elim
  · exact (intact b).elim

/-- The claim index refers to the same exit in the tree and in the
concatenated payouts of the ledger actions. -/
theorem paidAt_of_verified {u : GuestMem} {j : Nat} {v : Dg}
    {es : List Crossing} {acts : List (Action Seal)}
    (paid : acts.flatMap exitsOf = es.map (fun x => x.pays H))
    (verified : Clean.ExitPath.Verified keccakF24 v (exitRoot keccakF24 v (es.map exitLeaf))
      es.length (Clean.ClaimPath.index u j) (Clean.ClaimPath.shown u j) (Clean.ClaimPath.sibling u j)) :
    PaidAt H u j v es acts := by
  rcases Clean.ExitPath.verified_member verified (by simp) with shown | hit
  · rw [List.getElem?_map] at shown
    obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp shown
    exact .inl ⟨y, hy, eq, by rw [paid, List.getElem?_map, hy]; rfl⟩
  · exact .inr hit

variable {ι M : Type} {d : Deployment Ext ι M} {cfg : Config}

/-- Recover the actions when the verifier, book and inbox alternatives
have been excluded for the receipt in question. -/
theorem settled_actions (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
    (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
    (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
    (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    (luck : ¬ c.Unlucky R) (intact : ¬ e.view.Broke) (realized : ¬ c.Groundless H Q π R)
    (binding : ¬ Broken H Q) (prefixOk : ¬ PrefixConflict H (frameOf c.stmt) st.inbox before own) :
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions H Q π cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' := by
  have batch := settled_ledger (π := π) a hr req e room same bc g w ri under own before few chained consumed queue
  exact ((((batch.resolve_left luck).resolve_left intact).resolve_left realized).resolve_left binding).resolve_left prefixOk

#assert_std_axioms CustodyOpening.Site.listEvidence_of_cover CustodyExtraction.covered_of_member
  CustodyExtraction.reads_of_runs CustodyExtraction.reduce_of_runs
  MultiEvidence.groundless_of_unrealized paidAt_of_verified settled_actions

end SolanaLift.SolanaSquared.Whole
