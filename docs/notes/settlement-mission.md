# Settlement mission and live priorities

Our mission is to make private payments usable from a browser, with chain
acceptance derived from a complete proof and an independently recoverable
recipient exit. The common payment statement is the interface. Different
proofs and adapters can establish it, but scope, spent-state and finality
still need explicit enforcement. Lair policy and Anchorcalls/Powercalls
remain the authorization architecture.

## What we can run now

* Direct private EVM payments and independent withdrawals on local Osaka.
  The complete verifier and router are emitted through Lean EvmDsl and
  Jaune. [Direct receipts](direct-p3-jaune.md).
* Independent groups of eight and sixteen payments sharing the expensive
  public wiring calculation. Width-16 rate-8 averages 7.89M for a transfer
  and 7.93M for its recipient withdrawal, including both certificates and
  root publications. Direct fallback survives a stale row. These are
  experimental DirectP3Lab costs. [Funded batch](p3-joint.md).
* Two-party ETH/token trades with both legs atomic, then independent
  proceeds and change withdrawals. [Trade receipts](direct-p3-jaune.md).
* An exact fixed-tape algebraic privacy theorem under explicit map
  assumptions, constructive tests and a faster optional rank check.
  This is not general ZK of the hash-derived packet. [Privacy](p3-privacy.md).
* Public recursive receipts delivered across independent Osaka publishers,
  then checked by a cold native verifier. No EVM cryptographic acceptance
  for that receipt format yet. [Delivery experiment](receipt-parts.md).
* Existing SDK ML-KEM-1024 EVM memos are now connected to the isolated
  wallet build. Full no-invoice payment and exit passed at both rates and are recorded
  in [encrypted delivery](p3-delivery.md).

All measured funds and credentials in this lane are local synthetic
fixtures. No public deployment or live payment is authorized in this wave.

## Near-term priorities

| Priority | Outcome | Acceptance criterion |
|---|---|---|
| P0 | General privacy of the payment proof | Connect the implemented maps to the simulator, bound bad tapes and aborts, and establish joint Merkle hiding plus the actual Fiat–Shamir transformation. Cover fresh-seed use and implementation leakage. |
| P0 | Recovery after sender and relay loss | Publish bound encrypted openings with the accepted spend. A fresh recipient uses its credential and independently pinned public chain history, without an invoice, sender memory or relayer archive. |
| P1 | Lower cost of the entire remaining proof | Compress the full opening or batch its authenticated checks. Count all data, input binding, final PCS, effects and independent exit. Partial scalars cannot grant authority. |
| P1 | Paid delivery and fee sponsorship | Bind quote, fee, expiry and destination to the authorized operation. Keep evidence available to replacement workers and bound their financial exposure. Coordinate Solana and market. |
| P1 | Recursive receipt settlement | Port the real registered recursive verifier to an EVM decision, or prove a compatible adapter. Preserve the independently expected frontier and application policy. A hash or delivered receipt alone is insufficient. |
| P1 | Cross-chain statement compatibility | Consume independently authenticated finalized state and the exact payout/absence evidence. Keep one authoritative spent domain for each asset movement. Coordinate proof, consensus, induction and Solana. |

## Salted batches and receiver decisions

* [S03 shared wiring](p3-salted-joint.md) joins encrypted wallet recovery
  to shared computation and the two-thread coset prover. The shared
  certificate pays for the public wiring calculation. Every row still
  carries its own complete opening and can use the solo route.
* [Replay-selected challenges](p3-salted-simulation.md) extends the
  algebraic result to a conditional release distribution and ordered
  fresh attempts. Connecting the real seeded prover to that model and
  constructing an efficient simulator remain P0.
* [The recursive receiver](receipt-terminal.md) verifies SDG1 and SDG2
  against one approved graph and atomically records the result once.
  The application is a local history checkpoint. A payout still needs
  an effect relation and an EVM cryptographic decision.

## Earlier parallel cycle

Five deputies completed a versioned [salted opening](p3-salted-wire.md),
a [spendable-note reader](p3-spendable.md), a complete [opening bill](p3-opening-bill.md),
a receiver [policy binding study](receipt-policy.md) and a [sponsorship model](p3-sponsor.md).
The parent integrated encrypted delivery with shared verification and
tested sixteen cold recipient exits. See [complete cycle results](p3-joint-delivery.md).

General privacy remains P0. API-compatible salt support is an implementation
milestone. It has not closed the hash-derived protocol proof. Durable
wallet state and larger-history recovery remain active questions.

The opt-in [salted delivery profile](p3-salted-delivery.md) also settles
and withdraws from Chrome on Osaka. Its separate proof key, encrypted
discovery and local fee-account control are exercised. The work closes
a commitment-integration milestone. General privacy and full compressed
verification remain open.

## Broader direction

A reusable settlement layer can accept application statements backed by
private payments, computation receipts, proof-carrying histories and
cross-chain evidence. The central capability is a complete decision that
survives the original actors disappearing. Cheap verification helps that
capability. It does not replace custody, availability, cryptographic
soundness or the receiver's policy.

The project should become simpler as this expands. Prefer one canonical
statement, one encoded recovery record and shared compiler-generated
checks over separate implementations of the same authorization rule.
Use the existing encrypted memo, recursive verifier and transport
primitives where their semantics match. Compare whole paths before
inventing another proof protocol.

## Ownership and coordination

Settlement owns Lean EvmDsl to Jaune, EVM tests, direct payment browser
integration, complete gas accounting and the evidence presented to the
vault. Proof owns recursive closure. Solana owns SBF settlement and
interchain payouts. Market owns paid service recovery and economics.
Induction owns cross-boundary compiler and historical evidence work.
Check scripts/board and the settlement inbox after builds and compaction.
Record a new task there rather than leaving the actual next work only
in a chat summary.
