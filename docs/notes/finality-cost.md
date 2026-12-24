# What it costs to check a finalized execution block

15 December 2026 · [host probe](../../consensus/research/cost/probe.rs) · [two-period replay](../../consensus/src/bin/eth-replay.rs) · [relay boundary](consensus.md)

**Pay once per accepted checkpoint, then answer many questions under it.**
A consumer with a trusted starting state can check the public signature
and SSZ paths directly. On a captured Ethereum update the cryptographic
part took **0.79 ms** after committee installation. The workshop has
SHA-256 and Ethereum Keccak circuits. I found no complete BLS12-381
signature verifier in the PanZK recursive relation. Its proving time
remains unknown.

## What ran

The probe uses Breadstuffs `93f2893d8`, specifically
`eth-lightclient/tests/fixtures/e2e_mainnet.rs` and
`eth-lightclient/src/ssz.rs`. Execution block 25,514,839, Fulu,
397 of 512 positions signed. It checks the committee branch against
**the fixture's previous state root**. It reconstructs the signing root,
checks the aggregate over that message, opens the finalized beacon
header under the attested state, then checks the execution block hash
under the finalized body. Changes to the block hash, message or signer
bitmap fail. All-set selection returns the full sum. This is an offline
measurement with a supplied anchor and fixed fork, without client-store,
clock, availability or chain-selection checks.

| Work on decoded bytes | Median µs |
|---|---:|
| Committee SSZ root and branch | 361.5 |
| Validate 512 keys, sum and compare to committee aggregate | 25,741.2 |
| Decode, validate and add 397 participating keys | 20,098.2 |
| Scan bitmap and subtract sum of 115 missing keys from cached sum | 54.1 |
| Compact SSZ paths and signing root | 11.8 |
| Decode and verify signature including group checks | 705.7 |
| Paths, direct key selection and signature together | 20,915.8 |
| Paths, cached selection and signature together | 785.8 |

Apple M2 Max, rustc 1.99.1 optimized with thin LTO, existing release
artifacts for blst 0.3.17 and sha2 0.10.9. Each row is timed separately,
one warmup and 31 samples of a repeated vector. JSON decoding and path
production are outside the timer. The direct and cached G1 results
match. At this participation rate the extra installation work pays
back by the second update. With a sibling Breadstuffs checkout, the
[standalone manifest](../../consensus/research/cost/Cargo.toml) reproduces
the workload via

```sh
cargo run --offline --locked --release -j2 --manifest-path consensus/research/cost/Cargo.toml
```

Authenticate the **ordered** keys, including repeated positions. Pin
the chain, period and exact committee commitment. Compute the full sum
from validated keys and check it against the committed aggregate. For
a 342-position minimum, subtraction takes at most 170 missing positions.
The final signature check still validates the resulting key. Key
registration and proof of possession remain consensus assumptions.
If the cache lives outside a verifier, authenticate its contents or
recompute them. A prover cannot choose a cached sum.

## Cost of expressing those facts in PanZK

An SSZ pair hashes 64 bytes. Padding means **two** SHA-256 compressions.
[compressRows_length and compressRows_sound](../../panzk/lean/PanZk/Passkey/Sha256Slab.lean)
give 912 word AND rows and a 936-word region per compression, with
semantics on the low 32 bits. Below are unoptimized counts at 1,824
rows per pair, before links, byte packing, fixed inputs, branch
selection, commitment openings, key arithmetic and recursion.

| Fulu computation | Pairs | Word AND rows |
|---|---:|---:|
| Single beacon header, five fields padded to eight | 7 | 12,768 |
| Finalized header root into attested state, gindex 169 | 7 | 12,768 |
| Full execution header, 31 container nodes + 7 bloom + 1 length, then branch 25 | 43 | 78,432 |
| Only the block hash into the finalized body, 5 + 4 levels | 9 | 16,416 |
| Probe with two beacon headers, fork data, signing data, finality branch and block hash | 32 | 58,368 |
| Committee, 512 key hashes + 511 vector nodes + aggregate hash + container | 1,025 | 1,869,600 |
| Committee and six levels into state, gindex 86 or 87 | 1,031 | 1,880,544 |

The probe checks field 12 at gindex `(25 << 5) | 12 = 812`. This
authenticates only the block hash. Recover height, time and trie roots
by checking the exact RLP header against that hash, or open more SSZ
fields. A full light-client update may separately require validity of
the attested execution header. Retain those checks for that relation.

The [workshop replay](../../consensus/src/bin/eth-replay.rs) actually
checks both full headers on each update. Each costs 50 pairs including
its beacon header. Bootstrap costs 50 + 1,031, handoff costs
2 × 50 + 7 + 2 + 1,031, and finality costs 2 × 50 + 7 + 2. Total
**2,330 pairs or 4,249,920 rows** before BLS, the execution ancestry
and trie proofs. This is a static count of the accepted path. The
[fixture](../../consensus/research/eth/mainnet.json) has 512 and 511
signers. A useful alternative **if relying on valid beacon-state
construction of the aggregate** is to authenticate the aggregate and
vector root (two pairs), then open only missing positions. One absence
adds one key hash and nine vector siblings. With the six state levels,
the two committee checks would cost 8 + 18 pairs instead of 2 × 1,031.
The bitmap must determine every omitted index. This changes the
assumptions compared with independently recomputing the aggregate.
A fixed circuit provisioned for 170 absences still pays for its padding
unless it has a separately bound smaller shape.

**Limits on extrapolation.** [Transition capacity](transition-capacity.md)
is 2,048 application AND rows and 4,096 words per recursive block.
Literal placement of 58,368 rows needs at least 29 such blocks by
row count alone. Even one pair needs wiring and a fitting verifier
program. [Registration](../../dsig-v2/crates/dsig-sheetpan/src/transition.rs)
uses four-word state ports and [the endpoint compiler](../../panzk/crates/panzk-zkvm/src/word_ivc/sem.rs)
currently offers one-block TurboSHAKE12. There is no demonstrated SSZ
lowering into those slots. The [64-compression benchmark](../../panzk/docs/VOLEITH.md#52-the-protocol-as-of-7fdeb37)
reports 2.31 s proving, 0.44 s verifying and 341,152 bytes for the
non-hiding XOR-AND spine on independent compressions. The probe has
the same compression count with different wiring. The measured payment
[recursive receipts](endpoint-recursion.md) likewise time another relation.
Neither result prices a recursive consensus proof.

[Keccak256Slab](../../panzk/lean/PanZk/Keccak/Keccak256Slab.lean)
uses 600 chi rows and 625 words per 24-round permutation, plus sponge
wiring. A byte string of length L takes floor(L / 136) + 1 permutations.
The [12-round chunk bank](../../panzk/lean/PanZk/Keccak/KeccakChunkBank.lean)
cannot substitute for Ethereum Keccak. Share already checked header
segments and trie ancestors across queries to the same accepted root.

## What still has to verify the signature

For one message, check the selected G1 key against the G2 signature
with a two-term pairing product and one final exponentiation. Bind
the G2 message point to the signing root. In blst 0.3.17
`blst/src/{hash_to_field.c,map_to_g2.c,pairing.c}`, the POP suite uses
four 64-byte field inputs. XMD needs one 143-byte initial SHA-256
message and eight 77-byte messages for a 32-byte signing root and
43-byte tag. That is 19 compressions, or 18 after fixing the initial
zero-block state as blst does. The latter costs 16,416 more word
rows before reductions, two maps, isogeny and cofactor clearing.
The two-term `miller_loop_n` schedule has 63 doubling lines and five
addition lines per term, 62 shared Fp12 squares and 135 sparse line
multiplications. This counts operations in one implementation.
A circuit needs sound non-native field reductions, encodings,
subgroup and infinity rules and the final product test as well.

* [QSAG migration](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-migrate/src/bls12_381.rs)
  has native G1 arithmetic, compressed decoding and subgroup tests.
  Its ownership relation does not check an Ethereum aggregate.
* Breadstuffs `metatheory/Dregg2/Circuit/Emit/Bls12381{Tower,TowerExt,Forcing}.lean`
  supplies arithmetic generators and selected acceptance proofs. The
  integer-to-BabyBear width obligation, higher tower and G2 gadget
  connections, Miller loop and final exponentiation remain. Read
  `LightClientEth{Fin,Exec}Fold.lean` for separate SHA branch results.
  The served `circuit/tests/eth_lightclient_proves.rs` still supplies
  `BLS_OK`, `FIN_OK`, `EXEC_OK` and participant count. It tests
  bounds and shape. By contrast `eth-lightclient/src/finality.rs::project_update`
  computes those facts with blst and SHA before the Lean decision.
* MiniDregg `3cfc12070` has `Compiler/AirKeccak.lean` (38,400 Boolean
  constraints for the permutation), `Compiler/Sha256.lean` and
  `Selvage/LightClient*.lean` for ordered claims and folding hypotheses.
  These do not authenticate a committee or implement a BLS verifier.

## Cost at the receiving program

The workspace [lockfile](../../Cargo.lock) pins solana-program-runtime
4.3.2 (`src/execution_budget.rs`), solana-syscalls 4.3.2
(`src/lib.rs`, feature `enable_bls12_381_syscall`) and
solana-bls12-381-syscall 0.1.1 (`src/{decompression,pairing}.rs`).
**Conditional tariff arithmetic only.** Activation and actual SBF cost
have not been tested. A 64-byte SHA call in one slice costs 85 + 32.
With authenticated uncompressed keys and aggregate in storage, the
probe's signature decompression, 115 G1 subtractions, two-term pairing
and 32 SHA pairs cost 3,050 + 115 × 129 + 25,445 + 13,023 + 32 × 117
= **60,097 CU**. Installing that cache separately costs 512 × 2,100
for subgroup-checking G1 decompression, 511 × 128 for adds and
1,031 × 117 for SSZ, or **1,261,235 CU**. Both exclude instruction
work, storage, transport, nonidentity checks and other validation.
Crucially the syscall set lacks the hash-to-G2 map. Accepting a supplied
G2 point would lose the connection to the signed block. A hybrid proof
must bind that map's input and output to the program's exact pairing.

For the reverse direction, Breadstuffs
`circuit/tests/solana_lightclient_proves.rs` folds a stake table and
denominator while supplying rooted stake, `ED_OK`, `ROOTED_OK` and
`AUTH_OK`. The [Votor replay](../../consensus/research/votor/src/main.rs)
uses a different relation. Agave 4.5.0 `cert_verify.rs` accumulates
stake from decoded ranks and checks BLS on one payload or separate
primary and fallback groups. The latter can require two message maps
and a three-term pairing product. Fast finalization has one certificate,
slow finalization two. Reuse the epoch table, validated possession
history and shared BLS machinery. Keep vote bytes, stake weights and
thresholds chain-specific. A stake threshold gives no Ethereum-style
bound on absent key count. Pinned replay tables do not establish
registration, epoch transitions, bank identity or account contents.

The decisive boundary is the party that can release funds. It must
check the native evidence or verify a proof that constrains it. A local
host's checked checkpoint is useful to that host. To reuse it on another
chain, install it through that chain's checked succession rule. Recursing
over supplied verdicts would preserve the original trust in their author.
