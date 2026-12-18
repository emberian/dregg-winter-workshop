-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceipt
import Dsig.ConcreteSecurity.Join

/-!
# A slot receipt's four proofs, counted together

`Solana.SlotReceipt.receive` returns every proof's public input from the receipt's shared fields,
and `receive_sound` and `receive_signatures` take each proof's statement as a hypothesis. This
module puts the count between "the receiver's four proof checks accepted" and those hypotheses
(`Dsig.ConcreteSecurity.Join`): over the joint challenge tuples of the four proofs, part `0` the
epoch's key table, `1` the certificate, `2` the Ed25519 batch, `3` the bank step, the tuples on
which all four accept while what the receipt gives (`Gives`) fails.

Three of the four statements are fixed by the receipt: the bank step's public words `st.pubIo`,
the batch's signatures `st.items`, and the certificate's payload, bits and signature. The fourth
link is a claim that crosses proofs: the epoch proof commits its table and draws `zeta` after the
table's root, and the certificate proof absorbs `(root, zeta, T~(zeta))` and opens `zeta`
(`dsig-sidecar` `sidecar.rs`, `TableCommitment`, `verify_chained`), so the certificate's statement
holds a challenge of the epoch proof. `Dsig.Sidecar.Bls.Received` (one table `T` both proofs hold)
is therefore bounded by the union over those two parts (`join_union`), and the bank step and the
batch each by its own count (`join_public`). `receive_count`: the maximum of the three;
`receive_count_frac`: with every part's count at most an `ε` fraction, `2 ε` (the factor `2` is
the table pin's union; it is the completion term only, which `Dsig.Cost.Join` evaluates as
invisible at our tiers).
-/

namespace Solana.SlotReceipt

open Solana.Votor (ranks)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.Join (joint part size allAccept join_public join_union size_eraseIdx)

set_option autoImplicit false

/-- What a received slot receipt gives: `receive_sound`'s conclusion for some trace of the bank
step, and `receive_signatures`'. -/
def Gives (h : Held) (r : SlotReceipt) (st : Statement) (s : List PanZk.Solana.BankOpen.Change) : Prop :=
  Votor.receive (AlpenglowBlock.runChecks r.opening) h.schedule [] r.cert ⟨st.target, 0⟩ = some st.target ∧
  (∃ w : Nat → BitVec 64, Chain.Opens ⟨h.parent, st.target.slot⟩ (Step.parentState w) ∧
    Root.Chain (Step.parentState w) [OpenStep.blockOf w s] (OpenStep.childState w s) ∧
    (OpenStep.childState w s).hash = PanZk.Passkey.beBytes 32 st.target.bank ∧
    PanZk.Solana.Poh.Gives .alpenglow h.parentLast st.poh (OpenStep.blockOf w s).last
      (OpenStep.blockOf w s).signatures) ∧
  (∀ x ∈ st.items, Dsig.Curves.Spec.VerifyStrict x.1 x.2.1 x.2.2) ∧
  ∀ e ∈ st.poh, ∀ tx ∈ e.transactions, ∀ g ∈ tx, ∃ m k, (m, k, g) ∈ st.items ∧
    Dsig.Curves.Spec.VerifyStrict m k g

/-- The three statements give what the receipt gives (`receive_sound`, `receive_signatures`). -/
theorem gives_of (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SlotReceipt} {st : Statement}
    (ok : receive h r = some st) {s : List PanZk.Solana.BankOpen.Change} (hs : ∀ c ∈ s, c.WF)
    (hr : ∀ c ∈ s, c.read = none)
    (batches : List (List (Bytes × Bytes × Bytes))) (cover : batches.flatten = st.items)
    (cert : Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
      st.signature)
    (sigs : ∀ b ∈ batches, BatchReceived b)
    (bank : ∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w) :
    Gives h r st s := by
  obtain ⟨w, hw⟩ := bank
  obtain ⟨a, b, c, d, e⟩ := receive_sound hE ok cert hs hr hw
  obtain ⟨f, g⟩ := receive_signatures ok batches cover sigs
  exact ⟨a, ⟨w, b, c, d, e⟩, f, g⟩

/-- **The receiver's four proof checks, counted.** When `receive` returns `st` and what the receipt
gives fails (`hfail`), the challenge tuples of the four proofs on which all four accept number at
most the largest of: the epoch's and the certificate's escapes together, the batch's count, the
bank step's count, each times the other parts' tuples.

Hypotheses, each a part's soundness for every way the other parts' challenges fall, and who
discharges it:

* `hbank`, part `3`: the bank step's slab proof (`verify_slab_circuit_transparent` of the slot's
  key). Its Lean receivers are `ClaimBatchCRun.receive_sound`, `ClaimBatchCEnd.receive_sound_binExt`,
  `WiringCEnd`, `WordRowsCEnd` and `IntMulCReceiveSound.receive_count_binExt`, with the opening's
  `OpeningFs.opening_fs_sound`; their composition into one count for the whole step is not yet a
  theorem of the tree.
* `hsig`, part `2`: the Ed25519 batch, a native-field sidecar proof (`dsig_sidecar::ed25519_batch`).
  The native-field prover has no Lean verifier: this count is the assumption every sidecar theorem
  names (`BatchReceived`: "up to that proof system's soundness error").
* `hbls` and `hblsCount`, parts `0` and `1`: the epoch and certificate proofs
  (`bls12381::BlsEpoch::verify`, `BlsCertificate::verify`), native-field sidecar proofs with no Lean
  verifier. `esc 0`: the epoch proof accepts and `zeta` does not single out one table that its
  statement holds of; `esc 1`: the certificate proof accepts a statement `(root, zeta, value)` that
  is false of that table. `hbls` is the table pin's argument that, when `Received` fails and both
  accept, one of them escapes; `hblsCount`, each one's count, taken for every `zeta`.

`hs`, `hr`, `hE`, `cover`: as in `receive_sound` and `receive_signatures`. -/
theorem receive_count {β : Type} (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SlotReceipt} {st : Statement}
    (ok : receive h r = some st) {s : List PanZk.Solana.BankOpen.Change} (hs : ∀ c ∈ s, c.WF)
    (hr : ∀ c ∈ s, c.read = none)
    (batches : List (List (Bytes × Bytes × Bytes))) (cover : batches.flatten = st.items)
    (Ss : List (List β)) (hk : Ss.length = 4) (acc esc : Nat → List β → Bool) (e : Nat → Nat)
    (hbls : ¬ Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
        st.signature →
      ∀ t ∈ joint Ss, acc 0 t = true → acc 1 t = true → (esc 0 t || esc 1 t) = true)
    (hblsCount : ∀ i, i < 2 →
      ∀ x ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => esc i (x.insertIdx i c)) ≤ e i)
    (hsig : ¬ (∀ b ∈ batches, BatchReceived b) →
      ∀ x ∈ joint (Ss.eraseIdx 2), (part Ss 2).countP (fun c => acc 2 (x.insertIdx 2 c)) ≤ e 2)
    (hbank : ¬ (∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w) →
      ∀ x ∈ joint (Ss.eraseIdx 3), (part Ss 3).countP (fun c => acc 3 (x.insertIdx 3 c)) ≤ e 3)
    (hfail : ¬ Gives h r st s) :
    (joint Ss).countP (allAccept 4 acc)
      ≤ max (e 0 * size (Ss.eraseIdx 0) + e 1 * size (Ss.eraseIdx 1))
          (max (e 2 * size (Ss.eraseIdx 2)) (e 3 * size (Ss.eraseIdx 3))) := by
  have hall : allAccept 4 acc = allAccept Ss.length acc := by rw [hk]
  by_cases hB : Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
      st.signature
  · by_cases hS : ∀ b ∈ batches, BatchReceived b
    · by_cases hK : ∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w
      · exact absurd (gives_of hE ok hs hr batches cover hB hS hK) hfail
      · have := join_public Ss acc (fun i => i = 3 → ∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w) e
          (fun i _ hn => by
            have h3 : i = 3 := Classical.byContradiction fun h3 => hn fun e => absurd e h3
            subst h3; exact hbank hK)
          3 (by omega) (fun hh => hK (hh rfl))
        rw [hall]
        exact Nat.le_trans this (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    · have := join_public Ss acc (fun i => i = 2 → ∀ b ∈ batches, BatchReceived b) e
        (fun i _ hn => by
          have h2 : i = 2 := Classical.byContradiction fun h2 => hn fun e => absurd e h2
          subst h2; exact hsig hS)
        2 (by omega) (fun hh => hS (hh rfl))
      rw [hall]
      exact Nat.le_trans this (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · have := join_union Ss esc [0, 1] e (fun i hi => by simp at hi; omega)
      (fun i hi => hblsCount i (by simp at hi; omega)) (allAccept 4 acc)
      (fun t ht ha => by
        unfold allAccept at ha
        have h0 := List.all_eq_true.mp ha 0 (by simp)
        have h1 := List.all_eq_true.mp ha 1 (by simp)
        have := hbls hB t ht h0 h1
        simpa [List.any_cons] using this)
    refine Nat.le_trans this (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_left _ _))
    simp

/-- `receive_count` as a fraction: with every part's count at most an `ε` fraction of its
challenges, the four checks accept a receipt whose `Gives` fails on at most `2 ε` of the joint
tuples (the `2` is the table pin's union over the epoch and certificate proofs). -/
theorem receive_count_frac {β : Type} (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SlotReceipt}
    {st : Statement} (ok : receive h r = some st) {s : List PanZk.Solana.BankOpen.Change}
    (hs : ∀ c ∈ s, c.WF) (hr : ∀ c ∈ s, c.read = none)
    (batches : List (List (Bytes × Bytes × Bytes))) (cover : batches.flatten = st.items)
    (Ss : List (List β)) (hk : Ss.length = 4) (acc esc : Nat → List β → Bool) (e : Nat → Nat) (ε : Frac)
    (hbls : ¬ Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
        st.signature →
      ∀ t ∈ joint Ss, acc 0 t = true → acc 1 t = true → (esc 0 t || esc 1 t) = true)
    (hblsCount : ∀ i, i < 2 →
      ∀ x ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => esc i (x.insertIdx i c)) ≤ e i)
    (hsig : ¬ (∀ b ∈ batches, BatchReceived b) →
      ∀ x ∈ joint (Ss.eraseIdx 2), (part Ss 2).countP (fun c => acc 2 (x.insertIdx 2 c)) ≤ e 2)
    (hbank : ¬ (∃ w, (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w) →
      ∀ x ∈ joint (Ss.eraseIdx 3), (part Ss 3).countP (fun c => acc 3 (x.insertIdx 3 c)) ≤ e 3)
    (hε : ∀ i, i < 4 → e i * ε.den ≤ ε.num * (part Ss i).length)
    (hfail : ¬ Gives h r st s) :
    (joint Ss).countP (allAccept 4 acc) * ε.den ≤ 2 * ε.num * size Ss := by
  have hmain := receive_count hE ok hs hr batches cover Ss hk acc esc e hbls hblsCount hsig hbank hfail
  have term : ∀ i, i < 4 → e i * size (Ss.eraseIdx i) * ε.den ≤ ε.num * size Ss := fun i hi => by
    rw [size_eraseIdx Ss i (by omega), Nat.mul_right_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hε i hi)
  refine Nat.le_trans (Nat.mul_le_mul_right _ hmain) ?_
  have t0 := term 0 (by omega); have t1 := term 1 (by omega)
  have t2 := term 2 (by omega); have t3 := term 3 (by omega)
  rw [Nat.mul_assoc 2 ε.num (size Ss)]
  generalize ε.num * size Ss = X at t0 t1 t2 t3 ⊢
  generalize e 0 * size (Ss.eraseIdx 0) = A at t0 ⊢
  generalize e 1 * size (Ss.eraseIdx 1) = B at t1 ⊢
  generalize e 2 * size (Ss.eraseIdx 2) = C at t2 ⊢
  generalize e 3 * size (Ss.eraseIdx 3) = D at t3 ⊢
  generalize ε.den = d at t0 t1 t2 t3 ⊢
  have hAB : (A + B) * d ≤ 2 * X := by rw [Nat.add_mul]; omega
  rcases Nat.le_total (A + B) (max C D) with hm | hm
  · rw [Nat.max_eq_right hm]
    rcases Nat.le_total C D with hm' | hm'
    · rw [Nat.max_eq_right hm']; omega
    · rw [Nat.max_eq_left hm']; omega
  · rw [Nat.max_eq_left hm]; exact hAB

#assert_std_axioms gives_of receive_count receive_count_frac

end Solana.SlotReceipt
