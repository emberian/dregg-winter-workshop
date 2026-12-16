# An actual Agave settlement bank

Experiment E, 15 December 2026. The private hbox run executes the workshop
SBF program under Agave 4.5.0 Alpenglow, independently replays its ledger,
and opens the resulting bank through its own finalized block. It supplies
real account changes to [experiment F](panzk-bank.md).
[Source and cold controls](../../consensus/agave/controls.py).

The local genesis and sole validator remain trusted. No mainnet state was
used for this settlement. The EVM still accepts roots from a local signer.
The signed-difference assumption in [bank binding](solana-bank-binding.md)
remains necessary even when PanZK proves every BLAKE3 compression.

## What ran

The initial machine had 185 GiB free and 24 CPUs. All checks used private
`/home/hbox/lanes/dww-e-812`, swarm-build, two CPU threads and a 12 GiB
cap. No shared gate tree was built in. The installed 4.0.2 binary first
established feasibility. The subsequent runs use released 4.5.0
`889c59a6`, with Alpenglow active at genesis. Release archive SHA-256 is
`cac2dbc6ac279d0742baa5750d6ce09fded5fbac18409afce862ff97b56ceb5f`.

Run7 rebuilt the SBF from workshop `f7f8f49fd` with platform tools v1.53,
SBPFv3, row-verifier and two jobs. ELF SHA-256 is
`e0f8bb2d89821817af666383010c83ead568d98c122da30b55f142760d374f5d`.
Its complete account replay agrees with both the live freeze log and the
own-block footer for every checked bank. The native Agave BLS verifier
accepts fast certificates extracted from subsequent footers against the
local epoch-zero validator. The certificate targets the preceding block.
The record is taken from that target block's own footer and difference.

| Captured operation | Slot | Changed accounts | Result |
|---|---:|---:|---|
| Prefund marker, then abort after successful settlement instruction | 3–4 | 8 at 4 | Fees remain, marker remains system-owned and uninitialized |
| Fill 13 million lamports into the pool | 5 | 11 | Exact 101-byte outcome |
| One-lamport marker credit | 10 | 9 | Same 197-byte record and original outcome time |
| Two funded expiries in one transaction | 11 | 10 | Two distinct outcomes and one shared proof archive |

The parent vector is reconstructed from every live replayed account,
including sysvars, then checked against the native checksum and bank hash.
The child vector is separately reconstructed from its whole state and
from the complete ordered old/new differences. SlotHistory contributes
131,097 bytes per image. Zero lamports means absence. Nothing substitutes
a checksum or an unconstrained remainder for the raw 2,048-byte vector.

Run7's actual EVM orders were funded before Solana execution. A cold
receiver selected the later credit without loading the creation witness.
PanZK Qrom128 joined archives were 547,144 bytes for the credit and
554,016 bytes for the paired expiry, taking 8.93 and 8.72 seconds to prove.
Verification took 279–290 ms. F independently regenerated identical
archives and checked the settlement outputs. These measurements exclude
native certificate verification, capture, replay and EVM costs.

The solver received 10^15 wei. Two makers recovered 10^15 wei each.
The existing Origin.finish controls refused changed program, genesis,
PDA, intent, outcome, timestamp, payer and payee, direct unsupported
claims, replayed outcomes and duplicate collection. Refund requests
retain the pin until collection. Both refunds cleared it on completion.
The assertion about final balances uses actual Anvil receipts.

## Two consequential findings

**Execution time is the parent's timestamp.** Agave updates the Clock
slot before execution and its timestamp from the footer after execution.
Run4 filled with outcome time 1797379921 while the frozen child Clock was
1797379922. The cold verifier now checks creation against the old Clock
timestamp and checks the new Clock against the footer. A later credit
retains the historical outcome time. A compressed real boundary fixture
prevents a future accidental return to equality with the child timestamp.

**A credit cannot establish code history by itself.** On a separate fork,
an authorized loader upgrade at slot 12 replaced the program with another
actual SBF binary. Slot 13 credited the marker. The unchanged record still
opened under a valid certificate and bank difference. Full replay refused
the deployment. A caller could substitute the old ELF label without
affecting the certificate or bank. The diagnostic explicitly tests this
and never publishes its outcome.

Run10 credits the marker, Program and ProgramData accounts
together. Their positive postimages expose the program address, loader,
ProgramData PDA, deployment slot, authority and full ELF under the same
bank. All three orders again settled after these code-inclusive checks.
Credit covers 5,089,464 input bytes and paired expiry 5,089,812 bytes.
The verifier requires deployment slot zero, the genesis zero
authority encoding and the pinned ELF digest. This is a narrow genesis
deployment policy. It does not authorize arbitrary upgraded programs.
A future general policy needs an authenticated deployment history.

Agave allows this credit when the program is not invoked in that
transaction. Invoking the program and subsequently crediting its executable
account in one transaction fails with ReadonlyLamportChange and rolls back.
The recovery route therefore credits both expiry markers and both code
accounts in the following transaction.

## Boundaries and decision

Use native public replay for a public CPU reader. F measured roughly
4.74 ms for the smaller complete difference versus 196–246 ms for its
proof verifier. PanZK becomes useful when another proof system consumes
the result. Code openings add roughly 4.8 MB of old/new input. Price that
actual witness before promising a compact recursive bridge.

Keep the capture, deployment evidence, funded request and finality anchor
separate from sender-selected witness data. The exporter checks every
replayed deployment image, while the compact verifier's ELF label alone
does not establish code history. The explicit code-opening path addresses
this for the restricted genesis deployment.

The signed difference reveals net changes only. It cannot establish
absence of an unchanged account, intermediate instruction results or a
globally complete state membership proof. Duplicate keys, cancellation,
missing Clock, changed account bytes, wrong parent vector and altered
signature count are rejected. Certificate tests reject changed block and
foreign signature. Missing evidence never starts a refund.

The local publisher runs the verification gate before publishing, but
ReverseOrigin.publish still trusts that EVM account. No on-chain verifier
checks BLS or PanZK here. A production bridge also needs authenticated
validator-set succession, a supported fork schedule, code policy, archive
availability, proof composition analysis and an EVM acceptance mechanism.

## Reproduce and retained evidence

The committed public captures are in `consensus/agave/changes.json.gz`.
The separate `pins.json` contains receiver test policy. `results.json`
contains public local settlement results. The additional `code-opening.json.gz` stores both actual code-inclusive
edges with data blobs deduplicated by SHA-256. Run `code_opening.py`
for cold verification. Its enclosed anchor is a test pin and must be held
independently when using the verifier against an untrusted sender.
No validator secret, ledger
identity file or unrelated user data is included. Full ledgers, replayed
accounts and proof archives remain on hbox in run7 and later private
directories. They are deliberately not bulk-committed.

From the workshop root on hbox, create a private checkout and run

```sh
cd consensus/agave
python3 -m venv env
env/bin/pip install -r requirements.txt
CARGO_BUILD_JOBS=2 SWARM_MEM_MAX=8G swarm-build cargo build --locked
SWARM_MEM_MAX=8G swarm-build env/bin/python -B controls.py
SWARM_MEM_MAX=8G swarm-build env/bin/python -B code_opening.py
```

For a new capture, install Agave 4.5.0 in a private tool directory and
put its bin directory on PATH. Build the current SBF with
`cargo-build-sbf --arch v3 -j2 --features row-verifier` and copy that
ELF to `program.so` in this crate's working directory. Compile
`gcc -shared -fPIC loopback.c -ldl -o loopback.so`. This also restricts
the test validator's normally wildcard faucet listener to loopback.
Use unused ports 18892, 19892 and 21000–21100.

Build F's `panzk/research/bank` release binary with two jobs. Install
Anvil, Forge, Cast and solc 0.8.30. Set PYTHONPATH to the workshop's
dreggference/scripts and panzk/research/bank directories, then run
`env/bin/python -B join.py NEW_PRIVATE_DIRECTORY` under swarm-build
with CARGO_BUILD_JOBS, RAYON_NUM_THREADS, SOLANA_RAYON_THREADS and
DSIG_THREADS set to 2. The `--open-code` option uses native verification
for the larger code-inclusive difference. The unflagged path exercises
F's proof while relying on the independently replayed deployment history.
Never reuse an existing capture directory.

The independent Kimi review requested authenticated code continuity,
independently sourced funding policy, explicit publisher provenance,
refund replay tests and direct-fill coverage. Code opening and funding
object comparisons address the first two. Existing real refund replay
controls and cold direct-fill controls cover those paths. The funded
proof run deliberately consumes later credit recovery. Publisher
provenance remains an off-chain artifact and a contract trust boundary.
GLM returned after roughly fourteen minutes. It independently identified
the same trust-directory and code-label concerns. Separate retained pins,
funded-object checks and code openings address the concrete paths tested
here. Added negative bitmap and version tests and a changed footer parent.
Its suggestion to clear the refund pin on request would break the existing
two-stage collection protocol, so the current lifecycle is preserved and
actual replay refusal retained. Its 96-shred concern does not apply to
the exporter, which counts FEC sets and hashes the prefix, but contiguous
slots and the single footer/tick FEC layout remain explicit limits.
Skipped slots and slow finalization require a broader capture/parser.
The narrower GLM retry is redundant after this result.
Review packets and responses stay outside Git.
