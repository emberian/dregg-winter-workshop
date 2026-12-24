# Which QSAG work should a DreggOS payment use?

Review of [chapter 12](https://github.com/emberian/dregg-winter-workshop/blob/35e16e214/docs/manual/ch12-qsag-custody-and-credentials.typ)
against the December 2026 workshop. Start from the decision a verifier
must make. The word *threshold* appears in several different decisions.

| Decision | Existing mechanism | What a replacement must preserve |
| --- | --- | --- |
| May several custodians use one key? | [Cut-the-Hash and quorum rotation](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/README.md) | The relying party's key, signature wire, crash recovery and constraints on reuse across rotations. |
| Did independent members approve? | Direct verification, public Hem, regional proofs and [high-arity batching](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/docs/QUORUM_AND_CONSENSUS_SCALING.md) | The authorized roster, participation policy, message and signer profile. High-arity proving requires the leaf witnesses together. |
| Can the holder exercise a right privately? | [zk-Hem credential presentation](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-cred/src/presentation.rs#L278) and [UniformBlindVC](../../panzk/crates/panzk-zkvm/tests/uniform_blind_vc_bench.rs) | Issuance and revocation roots, attribute capacity, context freshness, delegation depth and disclosures. Compare the same operation before migrating issuers. |
| Will an authorized worker collect? | [Delegated allowances, funded channels and local pacing](paid-resumption.md#when-a-reservation-becomes-a-claim) | The actual payer, amount, payee, remaining reserve, time unit, claim window and custody. |

## What the signatures cost

For a small known committee, start with direct checks. A local M2 Max run
used release libraries, a shared message, height-six Jorts, an in-memory
epoch journal and two workers. At eight signers the raw checks took 4.27 ms
serially, **2.17 ms with two workers**. Decoding and verifying the public
TurboShake400 HQM2 aggregate took **2.12 ms**, after 1,042 ms proving.
The signatures occupied 34,624 B and the aggregate 390,821 B. These are
three-run medians. The raw control uses already decoded signatures and
known keys. Include parsing, membership, duplicate tracking and durable
signing state before deciding a production crossover.

Regional proofs and witness batching have different costs. The
[four-region Beam benchmark](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/docs/PERFORMANCE.md) sends
2,072,874 B for 128 signers, 6.69 times the bytes of 128 ML-DSA-44
signatures. The [256 one-member committee fixture](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/docs/QUORUM_AND_CONSENSUS_SCALING.md)
shares one opening and sends 761,549 B. Compare that against **1,107,968 B**
for 256 height-six Jorts signatures. Chapter 12's height-20 example
uses 1,222,656 B, but the [current policy](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-agg/src/zk_hem/multisig.rs#L140)
accepts the short-key profile. Include rotation after 64 signing epochs.
Measure the total wire at 64, 128 and 256 signers with the same roster
and anonymity requirements. A receiver requiring independent regional
evidence cannot trade it away merely to get a smaller total.

For Ethereum, even the smaller of those two aggregate fixtures exceeds
the current direct vault interface. A signature proof would still leave
execution, conservation and payout binding to prove. The useful idea to
carry over is sharing work across statements where one prover really has
the witnesses. [Local and immediate settlement](../../dreggference/evm/COMPARISON.md#immediate-settlement-and-local-acceptance)
need separate prices. Independent wallets keep private openings.

## Two boundary checks to keep

* **Transport.** [Serialize the entire pool funding transaction](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/dreggference/crates/dreggference-sdk/tests/qsag_pool_packets.rs).
  The Everyday80 treasury-spend and deposit pair uses 1,316 B in legacy
  form, 1,356 B with an explicit compute limit. A pre-existing four-address
  lookup table brings v0 to 1,228 or 1,268 B. Only the former fits a
  1,232 B packet. The SDK also models a v1 inline limit. Check cluster
  support, account preparation, computation and cost separately before
  claiming live one-transaction funding. Changing to Cat1 changes the
  assurance target.
* **Collection.** [Restore an escrow during reclaim](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-cred/src/tab.rs)
  and present the same voucher twice. For 60 and 40 units reserved, B's
  third tick at ten units pays 30 once, releases 10 and leaves A's 60
  locked. The closed interval stays consumed. This checks accounting.
  A live integration needs a funded vault. The manual's credential example
  authorizes a Bushel debit of 350 and does not execute this voucher path.

## What to unify

The easiest dependency to separate is single-signer ML-DSA in
[`qsag-cred`](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-cred/src/fips204_ntt.rs). A [worker
receipt](../../dreggference/crates/dreggference-node/src/receipt_pq.rs)
needs that signature algorithm. Pulling in the credential crate also
brings in committee aggregation and policy dependencies. A narrow shared
signature API could serve those consumers while preserving existing wire
vectors and proof checks. No workshop caller outside QSAG was found
verifying a public Hem committee proof in this review.

Give callers one way to specify the expected scope, principal or roster,
authorized effect, amount and expiry. Keep the evidence type and registered
verifier explicit. An issuer signature, a valid presentation, a released
tick and a successful payout justify different state changes. Likewise,
shared WHIR terminology does not make the quintic Goldilocks verifier
compatible with DSIG's extension over a different prime or the binary VM.
Use [the assurance inventory](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/ASSURANCE.md) to find the actual
proof for each verifier. A reference to an extracted helper establishes
neither a trusted roster nor end-to-end acceptance of the caller's policy.

Reproduce the [small-committee control](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-agg/src/hem_quintic/tests.rs#L592),
allowance restart and packet checks from the workshop root.

```sh
QSAG_WORKERS=2 cargo test --release --locked -j2 -p qsag-agg --lib hqm2_small_committee_timings -- --ignored --nocapture
cargo test --locked -j2 -p qsag-cred --lib -- tab_sibling_reclaim_after_restart
cargo test --locked -j2 -p dreggference-sdk --test qsag_pool_packets
```
