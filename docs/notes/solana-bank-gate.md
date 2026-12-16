# Who decides whether the ETH escrow pays?

**Local result, 15 December 2026.** On private Osaka Anvil, the original
[ReverseOrigin](../../dreggference/scripts/ReverseOrigin.sol.in) constructor
received the address of [BankGate](../../dreggference/scripts/bank_gate/BankGate.sol)
as its immutable publication authority. Sending a root from the earlier
signer failed. A courier without a validator or publisher key supplied
public inputs. The EVM authenticated the bank, derived the winning
record, released 10¹⁵ test wei to a solver and returned 10¹⁵ to each
of two separate makers. A refund is counted only after collection.

The [runner](../../dreggference/scripts/bank_gate/replay.py) funds fresh
escrows with exactly the terms of [local Agave 4.5.0 captures](frozen-bank.md).
It uses historical test nonces and the matching local EVM scope. This is
replay of known orders on a new private chain. The [WebAuthn order](solana-agave-wallet.md)
still uses a separate trusted RPC publisher. No live bridge is running.

**Later Run10 update.** The [joint bank experiment](solana-bank-joint.md)
also tested deterministic zero-subtree constants on this direct gate.
The matched [paid replay](../../dreggference/scripts/bank_gate/measured/zero.json)
took 62,358,379 gas across 67 transactions. Use `--path --zero-book`.
Tables below preserve the earlier controls.

## The actual authorization path

1. The receiver enrolls a positive-stake genesis validator, network, shred
   version, program and approved deployment. The gate derives the
   Everyday80 pool address and checks the target scope. It recognizes one
   origin contract. [FastCert](../../dreggference/scripts/bank_gate/FastCert.sol)
   forms the notarization message from block, slot and version on the EVM,
   expands it with SHA-256 and verifies the BLS pairing. The accepted
   profile is one validator with all stake and assumed proof of possession,
   a fixed bitmap and slots 1–127 under the fixture's epoch policy.
2. [BankFooter](../../dreggference/scripts/bank_gate/BankFooter.sol) opens
   the certified BlockId to its own frozen bank, timestamp and last tick.
   This assumes valid execution and the tested component layout, including
   one FEC set for the footer and another for the last tick. Internal tree
   hashing uses 20-byte prefixes. An RPC slot is insufficient.
3. [ImageBook](../../dreggference/scripts/bank_gate/ImageBook.sol) accepts
   public account bytes, computes every 2,048-byte BLAKE3-XOF result via
   [AccountXof](../../dreggference/scripts/bank_gate/AccountXof.sol) and
   memoizes its digest by account key. There is no curator registration key.
   Verified interior chunks are reusable. Zero lamports denote absence.
   Each nonempty image includes the executable flag, owner and address.
4. The gate checks one sorted table of at most 32 changed keys with no
   unchanged image pairs. It opens the parent bank from the inner digest
   and raw vector, applies all 1,024 wrapping u16 updates per row and
   reconstructs the child bank from the result, signature count and tick.
   An external caller cannot install intermediate rows. All row writes
   revert on a failed check. This profile requires contiguous Clock slots,
   positive execution time and the ordinary bank formula without a fork
   suffix. Creation uses the pre-execution Clock timestamp and the new
   Clock agrees with the footer. The gate rejects a second admission for
   a slot. That guard cannot identify a dishonest validator's canonical fork.
5. In the two Run10 modes the same bank must expose both the executable
   Program pointing to the derived ProgramData PDA and the approved
   ProgramData body. Enrollment verifies the independently pinned ELF
   SHA-256 and builds the slot-zero loader metadata, owner, flags and key.
   The contract checks the resulting content commitment. This is the
   restricted genesis deployment profile from the capture. It is not a
   general upgrade-history proof.
6. The gate derives the outcome PDA from the intent, checks the live
   escrow pin and rehashes the proposed 101-byte marker with exact owner,
   address, flags and balance. A later one-lamport credit is accepted only
   when the prior image has identical contents and the historical time is
   no later than execution. A credit alone does not establish a payment.
   The program's outcome stores time big-endian. Account balances and the
   Clock use little-endian. The 197-byte leaf includes program, genesis
   and PDA. The origin checks full terms, expiry branch and payee, and
   consumes the escrow. The two expiries share a verified bank but retain
   separate pins and collections.

## Choosing the program commitment

The full Run10 control hashes all 2,382,462 bytes on chain, checks the
manifest against receiver enrollment and caches verified subtrees.
It can reuse the path for later balance changes.

The shorter path commits to the same approved account image with the
first eight bytes set to zero. This enrollment string is never a live
account. [The offline encoder](../../dreggference/scripts/bank_gate/code_path.rs)
computes its ordinary BLAKE3 digest and supplies 12 right siblings for
chunk zero. The receiver needs the digest independently of the courier.
The EVM verifies the zero-balance root, substitutes the measured positive
balance in the first 1,024-byte chunk and recomputes the complete XOF
under the same path. Other headers cannot borrow the cached decision.
This removes 294 submissions for the first bank. Both Run10 modes
produced identical digests for all 44 distinct account vectors and
identical outcome roots, intent IDs and balance changes.

## Successful transaction receipts

| Profile | First bank | Second bank, two refunds | Entire run with setup | Transactions |
|---|---:|---:|---:|---:|
| [Run10 full](../../dreggference/scripts/bank_gate/measured/full.json) | 403,565,616 | 17,298,080 | 446,964,026 | 382 |
| [Run10 path](../../dreggference/scripts/bank_gate/measured/path.json) | 39,439,707 | 17,104,834 | 82,644,906 | 88 |
| [Run7 external code history](../../dreggference/scripts/bank_gate/measured/control.json) | 35,588,577 | 8,916,087 | 70,135,221 | 72 |

All figures are EVM gas across transactions. Run7 uses different orders
and a weaker deployment assumption. The path run includes 22,683,193
gas to deploy all eight contracts, 56,544,541 to establish both banks
and 3,417,172 for funding, publication, claims and collections. Bank
traffic alone used 209,072 and 73,692 calldata bytes. The largest path
transaction used 5,194,315 gas during vault deployment. These measurements
exclude failed controls, original Solana execution, data acquisition,
new receiver enrollment work and liquidity costs. They are not a quote
for three arbitrary new orders. Permanent memo storage and fees for
unrelated account changes still need an economic policy.

## Proof checks and outstanding obligations

[BankFooter.lean](../../dreggference/scripts/bank_gate/BankFooter.lean)
checks conditional authentication of visible shreds under prefix binding.
[AccountXof.lean](../../dreggference/scripts/bank_gate/AccountXof.lean)
checks packed addition bounds and rotation masks.
[BankMix.lean](../../dreggference/scripts/bank_gate/BankMix.lean)
proves the eight-lane arithmetic bound and per-coordinate reduction.
[ImageBook.lean](../../dreggference/scripts/bank_gate/ImageBook.lean)
checks replacement of the first chunk under fixed authenticated siblings.
[Projection.lean](../../dreggference/scripts/bank_gate/Projection.lean)
proves that ordered, keyed, distinct rows satisfy the canonical table
conditions of the [signed-difference reduction](../../consensus/research/difference/README.md).
It also proves that binding of the compared root, internal nodes and
initial leaf fixes the replacement result for every new balance.

The cryptographic hardness of bounded signed differences remains an
assumption. Missing refinements include Solidity execution, serialized
row decoding, the complete BLS and hash implementations, the binding
from signed votes to valid execution, and the proof that the deployed
SBF always creates a marker exactly when the intended deposit commits.
Validator rotation, availability and an honest non-equivocating epoch
anchor remain external. Native BLS also remains a classical assumption.

Independent GLM and Kimi review prompted explicit receiver binding,
deployment checks, ordered-row controls and checks for the previous
publisher and repeated admissions. The suggestion to interpret the
marker timestamp as little-endian disagreed with the Rust encoder.
The proposed historical Merkle delta model also disagreed with the
captured banks. The complete lattice update reproduced both actual
footer hashes. Negative controls include changed votes, shreds, counts,
parent vector, missing, reordered and repeated rows, unknown XOF, wrong
Clock, different deployment, wrong input or payee, and repeated spend.

## Reproduce

Use the workshop Rust toolchain, Lean from dsig-v2/lean/lean-toolchain,
Foundry with local solc 0.8.30, Python 3 and the existing Lean vault
artifacts. Set BLAKE3_RLIB to a matching blake3 1.8.9 rlib built with
the workspace toolchain, with its dependencies alongside it. Use a new
output directory for BANK_GATE_REPORTS. The script launches only private
loopback Anvil instances.

```sh
export BLAKE3_RLIB=/absolute/path/to/libblake3-HASH.rlib
export BANK_GATE_REPORTS=/new/path/to/reports
bash dreggference/scripts/bank_gate/check.sh
```

For the path replay alone run
`python3 -B dreggference/scripts/bank_gate/replay.py --path`.

## How much room is there for a PanZK verifier?

The two Run10 banks took 56,544,541 gas to admit using the code-path
route, excluding deployment, funding and order-specific settlement.
The matching [fragment proofs](panzk-fragments.md) and
[reusable subtree proofs](panzk-reuse.md) already check the expensive
BLAKE3 compression, wiring and accumulation in a native reader.
They leave certificate, footer, interpretation and publication obligations
to their consumer. The existing EVM WPRG verifier accepts another protocol.

The [meter](../../dreggference/scripts/bank_gate/price_packets.py) loaded
the actual Run10 packets and sent each raw proof concatenated with its
verbatim JSON metadata to a no-code account on private Osaka. Five
transactions individually matched the data floor. These are neither
verifier measurements nor universal bounds for a different encoding.

| Packet | Proof B | Opening B | Metadata B | Gas floor | Execution at same bill |
|---|---:|---:|---:|---:|---:|
| Ordinary credit | 341,308 | 332,640 | 12,410 | 14,124,840 | 8,462,304 |
| Ordinary expiry pair | 348,020 | 339,352 | 13,157 | 14,420,620 | 8,639,772 |
| Shared subtrees | 343,628 | 337,008 | 1,028 | 13,759,510 | 8,243,106 |
| Credit importing subtrees | 251,548 | 243,280 | 15,912 | 10,684,330 | 6,397,998 |
| Expiry pair importing subtrees | 294,836 | 286,368 | 16,659 | 12,440,330 | 7,451,598 |

For the measured plain calls, let T be the number of zero bytes plus
four times the number of nonzero bytes. The floor is 21,000 + 10T.
Intrinsic gas is 21,000 + 4T. A single call can spend up to 6T on
execution within the floor. A real verifier needs framing and may require
multiple calls. The [measurements](../../dreggference/scripts/bank_gate/measured/transport.json)
include hashes, individual frame lengths and headroom under the Osaka cap.

The two ordinary receipts cost 28,545,460 gas to carry. Importing a
previously checked certificate lowers that to 23,124,660. Charging the
certificate to these two banks brings the total to 36,884,170. Use the
ordinary pair as the first cold control. Rerun from the workshop root
with `python3 -B dreggference/scripts/bank_gate/price_packets.py DIR`
where DIR is the output of `reuse_demo.py produce` and contains the
ordinary packets as well as the shared certificate and two importers.

A useful first target is a single bank statement covering two independently
requested endpoints. Test sharing the opening while retaining each order's
ability to settle alone. Verify the exact same roots and old/new vectors,
and reject a proof under a different deployment, cut, request or anchor.
Keep native BLS and footer checks in the EVM comparison. A prover which
only binds a host-supplied verdict would not meet this target.
