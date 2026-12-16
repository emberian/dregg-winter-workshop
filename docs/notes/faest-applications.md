# FAEST, release rights and the returned buyer

16 December 2026 · personal · private persvati · local Anvil

## Decision

Use a FAEST adaptor experiment to study **who can recover a selected
release**. The existing ETH inference worker chose one cumulative voucher
and signed one collection transaction. Its normal exit can already be
submitted by a keyless collector. The adaptor pilot places those two
exact files behind a private 16-byte recovery seed and a public completion.
An order and the worker's Ed448 certificate select the one
completion that counts. This does not adjudicate whether encrypted
inference was delivered and does not change the contract's payment rule.

The experiment is in [adaptor/transfer.py](faest/adaptor/transfer.py) and
[adaptor/lease.rs](faest/adaptor/lease.rs). The latter builds against
[zama-ai/adaptor-faest](https://github.com/zama-ai/adaptor-faest) at
`98c53a75e0f544f7008a200c9fef98d65862bd4a`. It includes upstream
modules unchanged to encode their private fields, then runs a small
binary command interface. It is research code. Serialized fields are
hard coded to this upstream revision and profile.

### Observed run

The native buyer performed 96 encrypted R1 Everyday80 projections
against the pinned Ternary-Bonsai 2B model. It verified the result
`[11751, 13]` and issued four cumulative vouchers. The worker selected
one transaction and died before broadcasting. A `seal` process read
its 108-byte voucher and 801-byte claim, then created the presignature
and ciphertext before the operator directory disappeared.

A later `complete` process had only the pending assignment. The
`audit` process had the public order, 57-byte worker identity from the offer and
release bytes. The `open` process additionally held the 16-byte seed.
It recovered the exact 909-byte package, and the ordinary keyless relay
settled four ticks once. A second relay sent nothing.

| Retained item | Size | Who used it |
| --- | ---: | --- |
| Order, channel and selected transaction hash | 64 B | Auditor and holder |
| Worker Ed448 public key retained from the offer | 57 B | Auditor and holder |
| Recovery seed | 16 B | Holder |
| Public release including worker certificate, FAEST completion and ciphertext | 13,015 B | Auditor and holder |

The 16-byte seed alone is insufficient. The holder also needs the
order and identity pins, release bytes and a matching verifier
for this run. The original buyer result was verified **before**
worker departure. This is collection after payment authorization, rather
than a solution to buyer withholding.

The control generated two distinct, valid adaptor completions on the
same message and AES instance. Either works with its own descriptor,
seed and ciphertext. The worker's signed descriptor selected one.
An unrelated self-consistent descriptor failed authentication against
the offer's retained worker identity. The local fixture did not
authenticate that offer against a separate registry. Wrong order, owner, descriptor,
ciphertext, seed and contract-valid earlier voucher all failed before a
second broadcast. A completion with a valid AES witness and ciphertext
sealed under an unrelated key passed FAEST verification, then failed
decryption. Application binding remains essential.

## Persvati evidence and commands

The host was an AMD Ryzen AI 9 HX PRO 370. The shared swarm slice was
limited to 41 GiB. We used `swarm-build`, two build jobs and CPU
affinity 4,5. The local Rust source and Cargo dependencies were fetched
after Ember explicitly authorized this. No project deployment changed.

```sh
git clone https://github.com/zama-ai/adaptor-faest.git
cd adaptor-faest
git checkout 98c53a75e0f544f7008a200c9fef98d65862bd4a
cp PATH_TO_WORKSHOP/docs/notes/faest/adaptor/lease.rs src/bin/lease.rs
RUSTFLAGS="-C target-cpu=native" swarm-build taskset -c 4,5 \
  cargo test --locked --release -j2 --lib
RUSTFLAGS="-C target-cpu=native" swarm-build taskset -c 4,5 \
  cargo build --locked --release -j2 --bin lease
swarm-build taskset -c 4 ./target/release/lease bench \
  > PATH_TO_PRIVATE_OUTPUT/persvati.csv
```

The upstream suite passed 28 tests. Fifty timed fresh runs after five
warmups gave the following medians from [the raw CSV](faest/adaptor/persvati.csv).
These are standalone crypto calls in microseconds. The original source
benchmark reported different hardware and build conditions.

| Presign | Verify presignature | Adapt | Verify | Extract |
| ---: | ---: | ---: | ---: | ---: |
| 3,329.5 | 2,934 | 1,894 | 3,274.5 | 1,292.5 |

The full test used the cached native buyer and Vulkan worker with
`scripts/check-activity-buyer --faest PATH_TO_BUILT_LEASE --cold-trials 100`.
Its 100 independent cold auditor processes took 60.15 ms median,
65.69 ms p95, 69.36 ms maximum. The cold holder processes took
64.03 ms median, 67.93 ms p95, 70.08 ms maximum. These include
Python startup, FAEST verification, extraction and the AES-SIV
opening. One complete model, contract and recovery run took 27.11 s,
under shared host load.

## What the proofs require

Standard FAEST-128f v2 uses an AES key as witness to one public
plaintext/ciphertext pair, AES-based expansion, vector commitments,
QuickSilver and Fiat–Shamir with SHAKE128. Its proof argues
unforgeability in a [quantum random oracle model](https://faest.info/faest-spec-v2.0.pdf#page=104).
The adaptor adds extraction with the presigning randomness and its
own commitment and proof assumptions. The [authors' implementation](https://github.com/zama-ai/adaptor-faest)
uses FAEST v2, while [FAEST v3](https://faest.info/resources.html)
is the current NIST round-three submission. Do not silently mix
transcripts or treat a bound for base signatures as a bound for this
application.

The present worker certificate is Ed448. It authenticates the
descriptor in this local fixture, while the FAEST completion controls
recovery of the payload. A quantum-resistant application needs a
quantum-resistant selection anchor and transport identity as well.
The winter workshop can replace this format between experiments.
No compatibility with an earlier experiment is required. Within one
run, recovery still depends on retaining its private seed, public
completion and original order pins until the run finishes.

## Other grounded uses

* [NAEST](https://lclhost.org/blog/naest/) proposes nesting the AES
  relation to let a watch-only wallet derive child public keys without
  the spending witness. In [the technical discussion](https://delvingbitcoin.org/t/introducing-naest-watch-only-wallets-and-stealth-addresses-for-post-quantum-bitcoin/3139/2)
  a reviewer observes that the intermediate value can satisfy a
  shallower relation. The authors require the full depth in the
  spending verifier. This suggests a concrete design question for
  personal agents: can a watcher recognize a pending obligation without
  gaining the right to exercise it? The paper's size estimates have
  not been benchmarked as an integrated wallet.
* [Cloudflare's VOLE-MOLE](https://github.com/cloudflareresearch/vole-mole)
  applies the FAEST proof machinery to anonymous credentials. Its
  [M4 Pro measurements](https://github.com/cloudflareresearch/vole-mole/blob/main/docs/perf.md)
  report a 17,383-byte credit-spend request produced in 1.45 ms, and a
  127-byte issuer response in 0.84 ms. Its example holds spent IDs in
  memory. A persistent issuer needs a durable mapping from each spent
  nullifier and request digest to the exact answer so a client can
  recover after a lost reply. The library describes itself as
  experimental and unaudited.
* [Threshold ring signatures from VOLE-in-the-head](https://opencryptology.org/2025/113/versions/20250124T044913Z.pdf)
  can hide which eligible people approved one mandate. Actual
  distinct-key enrollment and one-use accounting would still be
  necessary. DWW already has [its own VOLE-in-the-head proof code](../../panzk/docs/VOLEITH.md),
  so compare a narrow relation against that implementation before
  adding a separate stack.

[Frank Denis](https://00f.net/2026/12/04/minisign2/) chose
standardized SLH-DSA for durable Minisign signatures because the FAEST
format may still change. That concern does not constrain this workshop.
[Hacker News](https://news.ycombinator.com/item?id=50819011)
had a direct signature-size objection, and [another thread](https://news.ycombinator.com/item?id=50784424)
questioned the complexity of independently reviewing the scheme.
An [X announcement](https://x.com/jedisct1/status/2132409099421680011)
points to [libfaest v3](https://github.com/jedisct1/libfaest).
The X text was available only through indexed snippets. No substantial
public discussion of the Abe adaptor itself surfaced in our searches.

## Next test that changes the decision

Complete a conditional exchange on **one real encrypted projection**
with a funded mandate issued before the request. The public evidence
must bind the exact query, model, session, predecessor and deadline.
The holder must recover a usable answer after the buyer process dies.
The worker must remain unable to replace the request or select an
earlier voucher while the decision is pending. Use the existing
incorrect-answer injection and an alternate valid query as controls.
Measure custody and retained bytes as well as proof time. The pilot
above does not supply that mandate or those guarantees.
