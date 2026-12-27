# A single floor proof for a fixed two-asset escrow

This experiment starts after admission of the original wallet, under a sealed
policy. Of the wallet's canonical change from the chain layout to the tree layout
such a receiver takes one proof in the place of the Agile certificates: the terms
that name the policy pin the two layouts, their translator and the migration.
The old root may still be blinded. The finder needs no opening.

The receiver reconstructs the new kernel's `SlbcAdmits` goal from its SLBC,
SLRN, the public floor, the old row count and the finder. It requires a single
closed hiding proof, then checks the fixed migration and the public equality
substitution. Every other deferral still requires the full set of Agile certificates.

| Cost at deferral | General wallet | Fixed layout pair |
|---|---:|---:|
| Fresh zkLean proofs | 8 | 1 |
| Proving | 1,289.163036 s | 30.572614 s |
| Ledger verification | 1,435.939 ms | 72.464 ms |
| Bytes across the three evidence fields | 7,575,920 | 929,100 |
| Factory peak RSS in KiB | 16,291,528 | 5,302,588 |
| One-minute load before and after | 35.50 to 27.07 | 42.25 to 39.47 |

Each column is one loaded diagnostic with eight workers, in the `measure`
profile, and the two are of different machines and revisions: the general wallet
on dregg-burst-7 at c9300c8dd, the fixed pair on dregg-burst-3 at 0f656b7ef with
this change laid over it, before the zkLean book took `NatOpOk` (0bc8da70fe).
After that book one run of the fixed pair on dregg-burst-3 (load 102.94 at its
start) proved in 24.284978 s, with 933,972 bytes in the three fields and
94.254 ms of ledger verification. The original factory
also built genesis. The fixed pair is a narrower statement. These figures
cannot establish a speedup for a common workload or a quiet-core result.
The single certificate occupied 928,496 bytes. The rest of its evidence was
the circuit, schedule and rewrite. Preparing the whole offer including the
factory's self-check took 30.843150 seconds. The verification timer starts
after ticket opening and leg parsing. A fresh receiver peaked at 137,936 KiB
including the exits and refusal tests.

The successor uses four rows for two checked sums. The predecessor also
copies one payment through a seventh word. The public schedule computes
both outputs from two balances and the complete inbox. A wrapped sum fails.
The SLBC weights fall from 48 to 44. The wallet's verifier steps fall from
650 to 646. The receiver checks both differences and pays 400 to the finder
at a rate of 100 per unit, capped by the bounty. The steward leaves with
balances (1,991, 77). A deposit of (7, 2) arrives during the pending
migration. A separate signed, blinded proof consumes the old root and pays
(1,998, 79) in a single step. This took 60.064 ms to prove and 8.040 ms to
check, with 146,776 proof bytes.

## Reproduction

On a provisioned Linux builder, refresh the three emitters before building
the test binary. From the repository root run

```sh
scripts/emit-all panzk/zklean-agile panzk/zklean-slbc-upgrade panzk/slbc-escrow
paper=docs/papers/proof-authenticated-optimizing-daos
python3 "$paper/bench.py" --case wallet-slbc --prepare
python3 "$paper/bench.py" --case wallet-slbc --cpu "$CPU" --runs 5 --out samples.json
```

Set `CPU` to one permitted CPU number on a host with one-minute load below
two. The benchmark checks the freshly emitted circuits, schedules and
rewrite against the files used to build the binary. The default wallet
case still measures the ten-proof run including genesis.

## Settlement scope

The ledger checks the blinded exit and the sealed upgrade. The separate
`slbc_escrow_inbox_settles_under_the_vault_proof` test exercises a public
deposit only. Its circuit is Lean's `SlbcEscrow.Inbox.inbox`, emitted as
`inbox.slbc`: the same SLBC sums over two signed port gains and two
prior totals, and two rows that reject debit gains. The test carries the transaction through
the Mosaic payment program and the recursive closing. It has no authority
to release funds. The private wallet, sealed delivery and finder payment
still require their own bound program before an L1 proof can settle them.

The `sealed_escrow_rewrite_pays_the_finder_under_the_vault_proof` test
uses the same SLBC pair and schedule in the kernel bounty venue. The
finder certificate and public substitution are checked before the venue
is registered. The venue binds the pair of commitments and transaction,
checks the reduced weight and caps the payment. These independent tests
do not compose into a single proof of the Agile account's life cycle.
