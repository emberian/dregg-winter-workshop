-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodySettles
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Certified

/-!
# A settlement of the custody vault that names a committee is of a certified block, if honest seats sign only those

`MultiEvidence.settles_certified_ledger` puts `MultiEvidence.settles_ledger` (a settlement on a last proof's receipt is a batch of the kernel) and
`custody_approved_is_samasika_certified` together, over one instance and one statement. Four things are premises and not read off the vault:

* the receipt names a committee (`nz`; `key` says as much where the blocks hashed are not `Broken`). A settlement of the force window names none, and there is no certificate to conclude for it;
* what it names is the key of the committee `com` (`key`). The vault's program compares the receipt's committee with its own
  (`Clean.Committee.named`), and nothing here uses that or says how the vault came to hold that key;
* at most a third of the committee's stake is off the rules (`third`);
* the other seats sign only for certified blocks (`honest`, `CertifiesSamasika`).

The data root `d` is what the committee signed. That it is the root of the data of `acts` is not concluded.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement wordsAt v3StateRoot)
open PanZk.Zkvm.SolanaSquared (Action Config L2State applyAll)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FocilInclusionList (totalStake)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Net Votes Statement SignsAhead certified_blocks_agree signsAhead_ruled)

set_option autoImplicit false

section

variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {program vault receipt : Dg} {r : Past_} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}

/-- **A settlement that names its committee is a batch of the kernel, and the state after it is that of a certified block.** The first is
`settles_ledger`. The second is of the same instance and statement, by the approval that the run read, and rests on `honest`.
Otherwise one of the cases of `settles_ledger` happened in this very proof, or a block that was hashed is an `OddBlock`. -/
theorem MultiEvidence.settles_certified_ledger {n : Nat} {ι : Type}
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords)
    (same : ReceiptAt (r.before receipt) state base) (s : Settlement program r vault receipt)
    (bc : BookCfg H Q cfg) {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
    (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
    (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
    (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    (com : Committee n) {t : Word}
    (enough : 2 * totalStake com.stake < 3 * t.toNat)
    (hq : QuorumIn H Q t com.places)
    {net : Net ι Block} {stateOf headerDg : List Block → Dg}
    {off : Fin n → Bool} (third : com.toTable.Third off)
    (nz : (frameOf c.stmt).committee ≠ Dg.zero)
    (key : (frameOf c.stmt).committee = quorumKey H t com.places)
    (honest : ∀ v, off v = false → CertifiesSamasika H Q com net stateOf headerDg v) :
    c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
      PrefixConflict H (frameOf c.stmt) st.inbox before own ∨
      (∃ t' i, OddBlock H Q t' i) ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing)
        (acts : List (Action Seal)) (st' : L2State)
        (d : Dg) (k : Word) (h : Statement Block) (b : List Block),
        InstOf π (dgIn c.stmt 0) inst here ∧ Taken H (frameOf c.stmt).ref (w64 st.inbox) own ds ∧
        (frameOf c.stmt).exits = exitRoot keccakF24 (dgIn c.stmt 0) (es.map exitLeaf) ∧
        (frameOf c.stmt).count = w64 es.length ∧
        (frameOf c.stmt).total.toNat = solTotal (es.map exitLeaf) ∧
        applyAll cfg (closedBackend H Q π inst) st acts = some st' ∧
        rootIs (rootOf H st') (wordsAt (r.after vault) v3StateRoot) ∧
        acts.flatMap exitsOf = es.map (fun x => x.pays H) ∧
        CustodyEffects H Q cfg inst (frameOf c.stmt) st own es acts st' ∧
        WordIn H Q inst (frameOf c.stmt) d k ∧
        Says H Q (frameOf c.stmt).committee k.toNat (settleWord H inst (frameOf c.stmt) d k) ∧
        net.Final h ∧ b ∈ h ∧ headerDg b = d ∧ stateOf b = (frameOf c.stmt).post := by
  by_cases hb : Broken H Q
  · exact .inr (.inr (.inr (.inl hb)))
  rcases e.settles_ledger (π := π) room same s bc g w ri under own before few chained consumed queue with
    u | vb | gr | br | pc | ⟨inst, here, ds, es, acts, st', io, tk, ex, ct, tot, run, post, paid, eff⟩
  · exact .inl u
  · exact .inr (.inl vb)
  · exact .inr (.inr (.inl gr))
  · exact .inr (.inr (.inr (.inl br)))
  · exact .inr (.inr (.inr (.inr (.inl pc))))
  · rcases custody_approved_is_samasika_certified hb com enough hq third honest key (eff.approved nz) with
      odd | ⟨d, k, h, b, wi, says, hfin, hmem, hdg, hst⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl odd)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨inst, here, ds, es, acts, st', d, k, h, b,
        io, tk, ex, ct, tot, run, post, paid, eff, wi, says, hfin, hmem, hdg, hst⟩)))))

end

#assert_std_axioms MultiEvidence.settles_certified_ledger

end SolanaLift.SolanaSquared.Whole
