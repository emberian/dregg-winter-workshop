# Which Run10 bank evidence should travel?

A reader asking for the credit at slot 10 and both expiries at slot 12
needed **324,366 B** from a cold start after enrollment. A returning
reader who kept the credit packet and its checked subtree ports needed
**307,939 B**. The second reader mixed a previous importing receipt
with an independently sealed expiry proof.

The [planner](../../panzk/research/bank/plan.py) reran the producers and
readers under two pinned block IDs. The joint and solo packet digests
matched the [archived measurements](solana-bank-joint.json). All six
cold routes produced the same three ordered 197-byte records. Their
intent IDs and singleton Keccak roots matched the
[funded run](../../dreggference/scripts/bank_gate/measured/path.json).

| Evidence under the same Qrom128 request | Missing bytes per reader |
|---|---:|
| Joint with proven zero interiors fixed by the schedule | 324,366 |
| General joint | 413,838 |
| Two solo proofs | 574,059 |
| Imported credit and solo expiries, cold | 920,055 |
| Solo credit and imported expiries, cold | 922,271 |
| Both imported, ten-port certificate charged once | 923,611 |
| Both imported, retained credit and checked ports | 311,495 |
| Retained importing credit and solo expiries | 307,939 |

The returning reader retained 267,460 B for credit and 1,171 B of
[checked ports](panzk-reuse.md). The first isolated sender had only
the joint zero proof and the importing expiry packet. The second also
had the solo expiry proof. Neither had the ELF, source changes, original
certificate or credit packet. The receiver rechecked its credit proof.
The result saves 16,427 B over retransmitting the joint packet. If the
joint packet itself was retained, it can simply be rechecked locally.

The common enrollment allowance is 6,876 B per reader using
[the original serialization](panzk-fragments.md) of registration,
trusted anchor and orders. The Python reader uses the checked-in pins
and checks the registration against a fixed digest. Sizes count proof,
manifest and required certificate files. They exclude verifier code,
comparison fixtures, discovery, filesystem overhead and transactions.
Ranking by missing bytes assumes a local inventory. The diagnostic
verifies all available alternatives, so downloading every candidate
to perform discovery would invalidate that price.

## Exercise the actual reader

From `panzk/research/bank`, use the built native `bank-xof` or pass
`--binary PATH`. Only issuance opens the original Agave capture.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
work=$(mktemp -d)
python3 -B plan.py --issue "$work/out"
python3 -B plan.py --test "$work/out"
python3 -B plan.py --verify "$work/out" --readers 2 --max-bytes 648732
```

The reader checks deployment and order scope before ranking. It derives
the bank and final tick from the footer under each chosen block, runs
the Rust proof verifier, checks clock, parties and later-credit semantics
and compares all ordered outputs. Missing packet directories disable
those routes. A malformed supplied candidate fails the run. For a warm
reader, `--cache DIR` selects locally retained packet directories and
`checked.json` from native admission. The checked state is pinned to
this exact fixture. The test exercises wrong last pins, altered
deployment stake, swapped banks, changed footer, a Classical128 cache
under Qrom128 in Python and Rust, missing witnesses and a one-byte
budget shortfall. Issuance flips a SlotHistory interior byte and
recomputes the synthetic bank so the zero-schedule refusal reaches the
interior check.

The receiver takes the two archived block IDs as trusted inputs.
This comparison skips fast-certificate verification and makes no claim
of consensus, continuity between banks or entitlement to spend.
The [original joint run](solana-bank-joint.md) checked fast certificates
in local Osaka. No RPC or chain is involved here.

## Forecasts when the producer changes

These commands require only Python and checked-in measurements.
`accepted` is null for every forecast. They never issue an answer.

```sh
python3 -B plan.py --forecast fresh
python3 -B plan.py --forecast general-only
python3 -B plan.py --forecast lost-elf                # refused
python3 -B plan.py --forecast cold-registration
python3 -B plan.py --forecast append                  # refused
python3 -B plan.py --forecast append --allow-classical
python3 -B plan.py --forecast lost-prefix --allow-classical  # refused
```

The producer needs both changes and the ELF for fresh joint issuance.
The receiver can instead use an enrolled registration or reconstruct
it from a local ELF. A missing registration adds 3,118 B under an
independently approved digest. A required [recursive append](panzk-recursive-fragment.md)
needs the 15-step predecessor, its public CV and the next block at
the issuer, plus both bank receipts and the other nine ports.
With explicit Classical128 permission the modeled delivery is 1,445,123 B,
including the mixed bundle index. The historical final step took
37,720 ms once. That path was forecast from the recorded run, without
reissuing a recursive proof. The issuer timings shown are separate
historical observations across hosts. Already sealed packets incur
zero new issuance. Reader count multiplies delivery alone.
