# Forelog · Solana and interchain · 15 December 2026

[Regression tests](TESTS.md) · [Horizonlog](HORIZONLOG.md) · [Aftlog](AFTLOG.md) · [Backlog](BACKLOG.md)

[Current handoff results and prices](HANDOFF.md) supersede the earlier local controls.

## 22:09 · After the Keccak packet reader

The [packet experiment](../solana-bank-keccak.md) closes the hash work on
both bank orders. The [direct gate](../solana-bank-joint.md) still owns the
funded control. Keep the two paths side by side until the first can replace
the second on the same orders with the same payouts and refusal behavior.
All experiments below use local signers, fixtures and private validators.

### Work to run in parallel

| Question | First discriminating run | What counts as progress |
|---|---|---|
| Can the browser order pay through bank evidence? | Take the [fresh 169-byte invoice](../solana-agave-wallet.md) from approval through funded ETH escrow and Agave capture. Remove the local root publisher. Restart after the first confirmed bank page and let a different fee payer finish. | Match all 197 marker bytes, pay the quoted solver exactly once, withdraw and spend onward in a fresh browser. Refuse another order's genuinely certified bank. Repeat on expiry. Identify which bank and validator pins the reader still trusts. |
| Can Solana accept the Ethereum checkpoint itself? | Feed a verified execution payload into the [retained-tip reader](../solana-history.md). First check a historic header through committee rotation. Separately run a local fill and proven absence under the same adapter. | Replace the administrative checkpoint write with checked succession. Reject an unrelated network, stale or conflicting update and a pre-expiry gap. Withhold the archive and require a visibly pending reservation, then resume without double payment. A historic mainnet header cannot authorize a local payment. |
| Can a worker recover after unrelated work? | Close a [short lease](../solana-short-close.md), lose the transaction history and both submitting processes, and append unrelated notes. Give each owner just its retained rights and independently authenticated state. | Reconstruct the split and two paths, or identify precisely the missing siblings and price a recovery service. Withdraw independently in both orders. Refuse a stale spent lookup paired with a newer root. Keep public and private lease disclosure distinct. |
| Can a recipient exit without SOL? | Benchmark a dedicated one-input exit against both exits in the 149-packet split. Reuse [Exit2's](../p3-exit.md) schedule ideas only where Pool5 ownership, nullifiers and commitments agree. Drop the sponsor after it funds the stage. | A replacement finishes without another user signature or debit. Reconcile sponsor principal, earned fee, abandonment, first-use rent and residual accounts. Report 4 KiB v1 signed packets, all cranks, total and peak CU. Keep the individual exit live without a batch. |
| What can the wallet forget? | Rotate a contact key and revoke a service grant after approval. Reopen the signed request on an independent Lair without the directory cache. Race an unrelated payment and a stale solver. | The old invoice stays payable only as approved, new requests use the new key, and a revoked grant creates no new authority. Compare retained bytes with the evidence a third party can reconstruct. |

### Economics of the missing verifier

The normal packet used 328,580 calldata bytes and 13,115,150 gas. With
1,309,415 calldata tokens, ordinary transaction overhead and data cost
21,000 + 4 × 1,309,415 = 5,258,660 gas. The measured body took 3,462,210.
That leaves **at most 4,394,280** additional execution gas before the data
floor stops hiding work, and **at most 8,056,346** before the 16,777,216
cap. These ceilings hold calldata constant and omit unmetered dispatch
and return costs. The second ceiling is about 739 gas per first-tree pair
if we spend it all there. The remaining equations need room too.

1. **Fold the actual fibers.** On both retained orders, the 173 first-tree
   fibers each contain 64 GF64 words. Pair adjacent words and XOR each
   pair. All 5,536 differences were distinct and nonzero in each run.
   In [fold_pair](../../../dsig-v2/crates/dsig-binfield/src/pcs.rs), the
   first round can multiply the challenge coefficient by a base-field
   scalar. The other 5,363 pairs use extension inputs. Price these
   separately. Factor the affine twiddle and point into query and lane
   contributions. Check every one of the 173 omitted symbols against the
   independent Rust opening under the real transcript, then remove the
   6,920 bytes of symbol advice. Another 346 bytes encode positions.
2. **Decide the rest.** Use the same draws for the remaining tree folds,
   final polynomial, ring switch, batch, wiring and SIMD checks. For each
   equation, build a false claim with downstream commitments and challenges
   regenerated. Flipping one byte usually only tests the transcript. Carry
   the result through one funded decision with replay and rollback checks.
   The Keccak suite still needs a Fiat–Shamir argument and the generated
   wiring needs a compiler correspondence theorem.
3. **Challenge the statement.** The first packet carries 136,056 bytes of
   fibers and 100,848 bytes of siblings. Compare a direct check, a shared
   authenticated bank transition with independent per-order paths, and a
   smaller proof of the necessary account fact. Include certificate cost,
   cold start, replacement and the last user alone. A membership proof
   against a publisher-chosen root fails this comparison.
4. **Prove what the marker means.** Link Clock, PDA creation, invoice
   deposit, failure rollback and immutable code identity to the executable
   marker. Keep validator-table succession and the signed LtHash difference
   assumption separate. Neither faster hashing nor a correct program alone
   establishes canonical state.

## 20:41 · After the first EVM bank decisions

[The local gate](../solana-bank-gate.md) replaced the independent root
signer for three replayed orders. The path version checked all three
for 82.64M gas with deployment. It is not wired into the separate fresh
[Agave browser journey](../solana-agave-wallet.md). The [obligations
register](OBLIGATIONS.md) describes the remaining assumptions.

| Next experiment | Acceptance condition |
|---|---|
| Same fresh order from browser approval through bank gate | Remove the direct publisher. Preserve the approved invoice and order across Agave capture. Reopen the recipient and withdraw. Submit the correct bank for a different funded order as a refusal control. |
| Independent committee succession | Pin a genesis quorum, derive scheduled stake changes and cross a real boundary with several validators. Require the same strict subset to be refused on one side and accepted on the other. Detect conflicting decisions before settlement. |
| Program meaning and byte refinement | Derive the committed marker from the executable deposit path including CPI, rollback, Clock and code policy. Refuse a marker left by an incompatible deployment. Connect the decoded table law to EVM execution. |
| Price and availability | Reuse authenticated unchanged bank subtrees on representative dense blocks. Lose the original posting process halfway through the first bank. Measure all costs to resume, including durable storage, before asking a wallet to rely on this route. |
| Other direction | Require the Solana checkpoint writer to check Ethereum finality and execution payload identity before the existing historical walk. Keep the trusted-tip control explicit. |

## Earlier parallel cycle

[Powercall compilation and recovery experiments](COMPILATION.md) follow
the [64-link execution checkpoint run](../solana-history.md). Begin with
the actual request port, same-slot lease outcomes and the cost of two
independent exits. Run the bank proof and sBPF semantics investigations
alongside them. The [earlier targets below](#the-next-run-i-want-to-see)
remain useful controls, including the already exercised 4,095/4,096 carry.

## Carried through the local rehearsal

Fresh signed intake, maker exit before confirmation, standby solver
admission, lost terminal response and a separately collected refund
now run. The recipient rediscovered its credential on a virtual device.
Indices 4,095 and 4,096 both paid. The next step is to exercise these
cuts with independent storage, clocks and evidence providers.

## The next run I want to see

A person asks their wallet to pay a scoped contact an exact **net**
amount on another chain. They set a total debit cap and a deadline. The
first solver disappears, the device reboots and somebody else completes
the original order. The contact withdraws from a fresh wallet. Repeat
in reverse, including an expired order. Require that every balance and
every retained account reconcile. Start with the
[working pair of local routes](AFTLOG.md).

The following work can proceed together. Use the same order identifiers
and deliberately interrupt one group's work while another still needs it.

| Thread | First implementation | Pass condition |
|---|---|---|
| Symmetric intake | Use the signed billing and directory review from ETH → SOL when SOL buys an ETH note. Derive the target invoice from the actual vault deployment. Keep the approved digest independent of the transport. | Replacing the directory entry changes the next lookup and cannot redirect an existing payment. No hardcoded buyer key or order fixture. |
| Irreversible handoff | Persist each prepared send and its reconciliation key before dispatch. Kill the submitting process after inclusion but before its acknowledgement. | Another Lair can identify the existing effect, complete delivery and avoid a second debit. A timeout leaves a visible pending state. |
| Target outcomes | Extend the EVM vault to keep an immutable payout format, address, amount, time and index per order. Prove against a later accepted state root. | Pay after unrelated blocks and a lost event archive. A fill through a different payout format cannot occupy the order's slot. |
| Recipient recovery | Exercise the indexed-opening path at 4,095 and 4,096. Withhold access to the sender, solver and indexer after the origin credit. | The recipient finds, proves and spends its note using the retained opening. Also price the privacy cost of the chosen root. |
| Directory continuity | Restore the contact book, one-use onion reservations, capability graph, revocations and payment book from independently authenticated versions. | A reused slot, stale root, replaced key, old grant or wrong service cannot authorize a fresh order. An already authorized order remains observable. |
| Operator exit | Price a disappearing solver and a replacement relay using different fee payers. Include capital-time, marker rent, storage top-ups and lost submissions. | No role can draw beyond its agreed budget. Show exactly who loses money if completion stops after each paid step. |
| Verifier portability | Feed the direct Plonky3 payment emitted by the browser through a Solana verifier. Derive challenges, enforce wiring, close the hiding argument, then settle. | An altered but internally consistent computation fails. Measure the full spend and the independent exit against JSP2 on both chains. Keep the existing proof as a control. |

## First cuts to exercise

1. The billing signer dies after sending the encrypted invoice but before
   learning whether it arrived. Reopen the reply with the payer's intended
   receiving key. A missing reply conveys no authority.
2. Two solvers return different fees. Reserve one invoice, lose the
   funding reply, rotate the alias, then try to fund a fresh order ID.
   Recover the first decision and look up the original escrow.
3. Expire on the target. Finalize the EVM vault refund, then stop before
   the adapter pays the maker. A second operator should collect it. A
   watcher must stay pending while the adapter pin remains.
4. Kill the Solana submitter after the first evidence upload. Resume
   with its retained scratch key or replace the proof stage. Reconcile
   the original stage's rent independently of the winning payout.
5. Withhold the destination checkpoint entirely. Record which principal
   is safe, which principal is frozen, and which actions remain enabled.
   A finite bound on useful steps is not a bound on elapsed time.

Keep these experiments local until the trust assumptions change.
