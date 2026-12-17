# FAEST, release rights and the returned buyer

16 December 2026 · personal · private persvati · local Anvil

## What the holder can keep

A claim has two audiences. A new auditor must see the public completion
and the evidence that selected it. A holder who already trusts the
successful audit can retain much less. [FaestRelease](../../hfhss/lean/Hfhss/FaestRelease.lean)
proves that projecting an approved completion preserves opening for every
seed, up to a hash collision. It also exhibits the problem with erasing
the online proof before audit. The result assumes the verifier, extractor
and authenticated checkpoint. It gives no size lower bound.

The [Rust implementation](../../dreggference/research/faest/release.rs)
compares a full opening with a fresh process opening just the retained
projection. In the native [buyer departure test](conditional-projection.md)
a worker selected a four-tick claim and died before broadcast. The fixture
sealed its actual 902-byte voucher and transaction package. After full
verification it dropped the public archive. The relay received the exact
reopened bytes, refused another contract-valid voucher and paid once.
This test uses an ephemeral custodian identity and a random order label
paired with the package digest. The relay independently pins the chosen
transaction hash. The ETH contract never verifies FAEST.

| Input | Bytes | Required by |
| --- | ---: | --- |
| Order label and payload SHA-256 | 64 | Both readers |
| Custodian Ed448 key and selection signature | 57 + 114 | Full audit |
| Adaptor verification key and completion | 32 + 11,912 | Full audit |
| Sealed package including authentication tag | 918 | Both readers |
| Projected header | 224 | Returning holder after audit |
| Independently retained checkpoint digest | 32 | Returning holder after audit |
| Private recovery seed | 16 | Either opening |

The compact object was 1,142 bytes before the order, trusted checkpoint
and private seed. The holder cannot use it to convince a new auditor.
If the checkpoint comes from the same untrusted source as the capsule,
replacement of both defeats that check. A second valid completion under
the same message and AES instance failed selection. A damaged certificate
failed compaction. Changed seed or retained evidence failed opening.
A separate Rust test verifies a valid completion and rejects ciphertext
sealed under an unrelated key. Recovering a witness alone does not establish
what service the buyer received.

## Reproduce on the workshop host

The optional fixture builds outside the root workspace because it includes
private codecs from an experimental upstream. The Cargo integration test
in the root workspace consumes the resulting binary when
`DWW_FAEST_RELEASE` is set. Use a fresh directory for the upstream clone.

```sh
(cd hfhss/lean && swarm-build taskset -c 14,15 lake build Hfhss.FaestRelease)
(
  cd dreggference/research/faest
  git clone https://github.com/zama-ai/adaptor-faest.git adaptor-faest
  git -C adaptor-faest checkout 98c53a75e0f544f7008a200c9fef98d65862bd4a
  swarm-build taskset -c 14,15 cargo test --locked --release -j2
  swarm-build taskset -c 14,15 cargo build --locked --release -j2 --bin lease
)
export DWW_FAEST_RELEASE="$PWD/dreggference/research/faest/target/release/lease"
```

All 19 Rust tests passed. For historical context, fifty fresh primitive
runs after five warmups on persvati gave the following medians from
[the original CSV](faest/adaptor/persvati.csv). The measurements exclude
the application, process startup, proof of payment and chain reads.

| Presign µs | Verify presignature µs | Adapt µs | Verify µs | Extract µs |
| ---: | ---: | ---: | ---: | ---: |
| 3,329.5 | 2,934 | 1,894 | 3,274.5 | 1,292.5 |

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

The fixture's custodian certificate is Ed448. It authenticates the
descriptor in this local fixture, while the FAEST completion controls
recovery of the payload. A quantum-resistant application needs a
quantum-resistant selection anchor and transport identity as well.
The winter workshop can replace this format between experiments.
No compatibility with an earlier experiment is required. Within one
run, recovery still depends on retaining its private seed, public
completion and original order pins until audit. After audit the returning holder can use the smaller retained set above.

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
