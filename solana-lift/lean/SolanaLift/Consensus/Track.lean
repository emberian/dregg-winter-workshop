import SolanaLift.Consensus.Track.Epoch

/-!
# Block execution keeps the accounts lattice hash in step with the accounts

A bank of the runtime specification (`Svm.SlotBank`) carries `lthash`, the SIMD-0215 lattice
hash of all live accounts: 1024 lanes of 16 bits, the lane-wise sum of one 2048-byte BLAKE3 output
per account (`Svm.LtHash.ofAccount`, Firedancer `fd_hashes_account_lthash_simple`, Agave
`AccountLtHash`). Every write of the runtime goes through `Svm.SlotBank.put`, which stores the
account and updates the hash homomorphically (`Svm.LtHash.update`: subtract the old account's
hash, add the new one's); `putTracked` (`fd_accdb_svm_close_rw`) and `setSysvar`
(`fd_sysvar_account_update`) call it.

`Tracks b b'` says that `b'` is `b` after such writes: the frame fields `Svm.SlotBank.child` sets
are unchanged, and for a duplicate-free list `K` of addresses that holds every address whose
account changed, lane `i` of `b'.lthash` is lane `i` of `b.lthash` plus, over `K`, the lane of the
account's hash after minus before, modulo `2^16`. A covering list can be enlarged freely
(`sum_delta_cover`: the terms of unchanged addresses are zero), so the relation composes
(`Tracks.trans`).

`Tracks.executeBlock` proves that no path of `Svm.executeBlock` breaks the relation: preparing
the bank (`Svm.Epoch.prepare` with the epoch boundary's feature activations, stake history,
delegated weights, admission tickets, vote rewards, reward sysvar and inflation account, the
SIMD-0118 partitioned payouts, then the fee rate and the clock, slot hashes and last restart slot
sysvars; Firedancer `fd_runtime_block_execute_prepare`, `fd_runtime_process_new_epoch`), the
transactions (`fd_runtime_commit_txn`: the writable accounts of a successful transaction, or the
nonce and fee payer of a failed one), the Alpenglow footer (`apply_footer`: the clock, the
timestamp account and the signers' vote accounts), and finalization
(`fd_runtime_block_execute_finalize`: recent blockhashes, slot history, fee settlement, the
incinerator). The fee, sysvar, reward and epoch changes of a slot are therefore covered by the
same change table as the transactions' writes.

The relation, its algebra and the slot's own steps are in `SolanaLift.Consensus.Track.Basic`;
the epoch transition, whose helpers are `private` to their Svm modules, in
`SolanaLift.Consensus.Track.Epoch`.
-/

set_option autoImplicit false

namespace SolanaLift.Consensus.Track

open Svm

/-- Preparing a bank for its slot (`Svm.SlotBank.prepareBlock`): the epoch transition, then the
slot's fee rate and sysvars. -/
theorem prepareBlock {b b' : SlotBank} (h : b.prepareBlock = .ok b') : Tracks b b' := by
  unfold SlotBank.prepareBlock at h
  cases he : Epoch.prepare b with
  | error e => simp [he, Except.mapError, bind, Except.bind] at h
  | ok epoch =>
    cases hp : (b.takeEpoch epoch).prepare with
    | none => simp [he, hp, Except.mapError, bind, Except.bind, throw] at h
    | some p =>
      simp [he, hp, Except.mapError, bind, Except.bind, pure, Except.pure] at h
      subst b'
      exact (Slot.takeEpoch ((Ep.prepare b).out epoch he)).trans (Slot.prepare hp)

/-- **Block execution keeps the lattice hash in step with the accounts.** After
`Svm.executeBlock c blk = .ok o`, lane `i` of `o.bank.lthash` is lane `i` of `c.lthash` plus, over
the addresses whose account changed, the lane of the account's lattice hash after minus before,
modulo `2^16`; the frame fields `Svm.SlotBank.child` sets are as in `c`. -/
theorem Tracks.executeBlock {c : Svm.SlotBank} {blk : Svm.Block} {o : Svm.BlockOutcome}
    (h : Svm.executeBlock c blk = .ok o) : Tracks c o.bank := by
  unfold Svm.executeBlock at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hp : c.prepareBlock with
  | error e => simp [hp] at h
  | ok b1 =>
    cases hr : Svm.executeBlockTxns b1 blk.txns with
    | error e => simp [hp, hr] at h
    | ok p =>
      obtain ⟨last, os⟩ := p
      simp only [hp, hr] at h
      cases hf : last.applyFooter blk.footer with
      | error e => simp [hf] at h
      | ok b3 =>
        cases hfin : b3.finalize blk.blockhash with
        | none => simp [hf, hfin] at h
        | some p =>
          obtain ⟨bank, hash⟩ := p
          simp [hf, hfin] at h
          subst o
          exact (((prepareBlock hp).trans (executeBlockTxns _ hr)).trans (Footer.applyFooter hf)).trans
            (Slot.finalize hfin)

end SolanaLift.Consensus.Track
