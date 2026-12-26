-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.VaultReceipt
import SolanaLift.Vault.CleanCommittee
import SolanaLift.Vault.CleanInboxChain
import SolanaLift.Vault.CleanReserve

/-!
# What is proved of a settled batch

The theorems that `docs/mainnet-evaluation/settled-batch.md` cites, put together over one run of `vault_node.so`.

* `SettleOnce`: what one accepted `OP_SETTLE` read and wrote, all of the same execution: the roots, the pin of the verifier and its circuit,
  the committee and its successor, the inbox, and the vault's lamports.
* `settle_once`: every settlement in a history that the specification of Solana's runtime (`Svm`) ran is one.
* `settled_batch`: with the evidence of the last proof under its receipt, the settlement moves the vault between the two roots of an accepted
  proof of a run of the custody book. Otherwise that very proof's coins fell in a counted case, or its opening failed.

`SettleOnce.lamports` asks `AccountScan.Calls` of the run's runtime: what it does for `TransferChecked`, `GetAccountDataSize` and return data. It
has a model (`run_calls`), and it is not derived from `Svm` here. All else about the runtime is.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean
open SolanaLift.Vault.AccountScan (num)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)
open Trjitt Trjitt.Sbpf

set_option autoImplicit false

/-- **One accepted settlement**, from the memory `g` that its handler began with to the memory `m` that became the accounts after it. The
vault is account 1 and the receipt account 2, at `A 1` and `A 2`; the instruction's `l` bytes are at `D`. -/
structure SettleOnce (day : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (Vs : Dg → Prop) (r : Past_) (vault receipt : Dg)
    (g m : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  /-- `g` shows the accounts before the run, and `m` is the accounts after it. -/
  turn : Turn day r.runtime K I Vs Q r.before r.after g m 7 A D l
  vaultAt : keyOf_ g A 1 = vault
  receiptAt : keyOf_ g A 2 = receipt
  /-- The vault is the program's, by owner, length and tag. -/
  isVault : IsVault g (D + l) (A 1)
  roots : SettledRoots g m A
  /-- The vault's pin is the hash of the verifier's program, the circuit's name and the statement's first four words. -/
  pin : ∀ j, j < 4 → wd g (A 1 + (aData + v3VkHash + 8 * j)) = some (K (receiptKeyBytes g (A 2)) j)
  committee : Committee K g m A D l
  inbox : InboxNamed g A D l
  /-- The batch's number and the cursor go forward; what the receipt sets aside for exits leaves the reserve and stays in the vault. -/
  lamports : AccountScan.Calls r.runtime →
    ((∃ seq, wd g (A 1 + (aData + v3BatchSeq)) = some seq ∧ wd m (A 1 + (aData + v3BatchSeq)) = some (seq + 1) ∧ seq.toNat + 1 < 2 ^ 64) ∧
      ∃ was to tip, wd g (A 1 + (aData + v3ConsumedSeq)) = some was ∧ wd g (A 2 + (aData + 376)) = some to ∧
        wd g (A 1 + (aData + v3InboxSeq)) = some tip ∧ wd m (A 1 + (aData + v3ConsumedSeq)) = some to ∧
        was.toNat ≤ to.toNat ∧ to.toNat ≤ tip.toNat) ∧
    num g (A 2 + (aData + 304)) ≤ reserveOf g (A 1) ∧ reserveOf m (A 1) = reserveOf g (A 1) - num g (A 2 + (aData + 304)) ∧
    lamportsOf m (A 1) = lamportsOf g (A 1)

theorem settle_once_of_life {day : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I vault receipt : Dg} {Vs : Dg → Prop}
    {out : Assembled} {runs : List Past_} {now : Nat} {W : World} {r : Past_} (built : Clean.build = .ok out)
    (life : Life day K Q I Vs out runs now W) (hr : r ∈ runs) (req : SettleInput r vault receipt) :
    ∃ g m A D l, SettleOnce day K Q I Vs r vault receipt g m A D l := by
  obtain ⟨h, j, v, host, V, mem, ⟨k, run⟩, turn⟩ := Packet.machine_of_member life hr
  have F : Flat r.input := flat_of_member life hr
  obtain ⟨g, c, A, L, D, l, op, m, B, walk, tag, act, fin⟩ :=
    main_dispatched (mem ▸ F) (clean_accepted built host.answers V run)
  rw [mem] at walk B
  -- The instruction that ran is the one that the request names.
  obtain ⟨_, m1, read, flat, byte, _, _⟩ := id req
  obtain ⟨_, m2, _, read', src, _, stored⟩ := id walk
  cases Stm.eval_one read read'
  rw [at_val] at stored
  have three : UInt64.ofNat op = .ofNat opSettle := Option.some.inj (tag.symm.trans (stored.trans (src.symm.trans byte)))
  have hop : op = opSettle := by
    revert three
    cases act <;> first | exact fun _ => rfl | (intro e; exact absurd e (by decide))
  subst hop
  have t := turn walk B
  have iv := (id act : Dispatched r.runtime g m opSettle)
  cases act with
  | settle e =>
    obtain ⟨rfl, roots⟩ := settled_roots host.tidy host.system B e
    rw [fin (roots.tag.trans tag)] at t
    have given := SettleInput.of_walk F walk B tag
    have keys : keyOf_ g A 1 = vault ∧ keyOf_ g A 2 = receipt := by
      by_cases a : keyOf_ g A 1 = vault
      · by_cases b : keyOf_ g A 2 = receipt
        · exact ⟨a, b⟩
        · exact absurd req (wrong_input_keys given (.inr b))
      · exact absurd req (wrong_input_keys given (.inl a))
    have isv := settled_is_vault host.tidy host.system B e
    refine ⟨g, m, A, D, l, t, keys.1, keys.2, isv, roots, settled_vk host.tidy.tidy host.hashes B e,
      (settled_committee host.tidy host.system host.hashes B e).2, settled_inbox host.tidy host.system B e, fun H => ?_⟩
    obtain ⟨seq, cur, -, -⟩ := clean_vault_settle_advances H B iv isv
    exact ⟨⟨seq, cur⟩, (clean_vault_sol_reserve_accounting_sound H B iv (i := 1) (by decide) isv).settle rfl rfl⟩
where
  /-- The input of every run is laid out flat. -/
  flat_of_member {day : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {out : Assembled}
      {runs : List Past_} {now : Nat} {W : World} {r : Past_} (life : Life day K Q I Vs out runs now W) (hr : r ∈ runs) : Flat r.input := by
    induction life with
    | deployed => cases hr
    | other _ _ _ _ _ _ ih => exact ih hr
    | ran _ _ _ _ F _ _ _ ih =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F
      · exact ih hr

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}

/-- **Every settlement of `vault_node.so` in a history of Solana's.** -/
theorem settle_once (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt) :
    Settlement d.setup.program r vault receipt ∧
    ∃ g m A D l, SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l :=
  ⟨a.settled hr req, settle_once_of_life a.emitted a.life.life hr req⟩

/-- **A settled batch**, from the transaction on Solana down to the run that its proof is of. `a`: the history is one that the runtime's
specification ran of the file that Lean emits. `e`, `same`: the receipt is the account that the last proof's verifier left when it accepted.
`room`: the verifier is the one for proofs of the book that `book` names. -/
theorem settled_batch {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {book : List (BitVec 64)}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R book) (same : ReceiptAt (r.before receipt) state base) :
    Settlement d.setup.program r vault receipt ∧
    (∃ g m A D l, SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l) ∧
    (SettledRun R book c.stmt r vault receipt (R.circuit.streams (Dsig.LastProof.memWord c.table)) ∨ c.Unlucky R ∨ e.view.Broke) :=
  have s := settle_once a hr req
  ⟨s.1, s.2, e.settled_run room same s.1⟩

end

#assert_std_axioms settle_once_of_life settle_once settled_batch

end SolanaLift.SolanaSquared.Whole
