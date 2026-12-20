# Target 1a review: unlabeled transcript schedule and omitted rebinding

Reviewed repository `emberian/dregg-winter-workshop` at `a774fe466e9b6aef540afa29f6cf7b44677be49f`.

## Scope and method

This report covers only the first two bullets of Target 1 in `brief-review.md`: (1) whether the proposed word transcript without labels or message lengths has a well-defined schedule for every named prover/verifier path, including rejection-sampled challenges, and (2) whether removing claim-point and opening-statement rebinding leaves any prover-chosen point, weight, index, coefficient, or shape unbound. I read `notes/wire.md` in full before starting. Per the review constraints, I did not build or run Rust or Lean and did not read the other reviewers' reports.

The switch has not happened at this commit. I therefore treat the typed `WordChannel`/`BinTranscript` calls now being staged as the best executable specification of what the flip will absorb, while separately checking the current prover/verifier control flow and the proposed `Duplex`/Lean model.

## Findings

### 1. High, pre-flip blocker: public external claim points become completely unbound

The proposed omission of claim points is not sound for the slab's public `push_claims` path. This is a direct counterexample to the premise in `wire.md` 2.3 that claim points need not be absorbed because the verifier computes them from earlier challenges.

`SlabProver::push_claims` and `SlabVerifier::push_claims` accept ordinary `(Vec<BinExt>, BinExt)` values and only check point length; they neither absorb the claims nor carry evidence that an earlier transcript step derived them (`dsig-v2/crates/dsig-slab/src/slab.rs:351-356`, `:416-421`). The existing integration test deliberately exercises this public contract with points sampled independently from an RNG and never put into the transcript (`dsig-v2/crates/dsig-slab/tests/slab.rs:174-205`). Thus these are not merely a typed representation of transcript-derived points.

Today the path is rescued by the two bindings that the flip proposes to remove:

1. For two or more claims, `claim_batch::bind_claims` absorbs each point and value before drawing `gamma` (`dsig-v2/crates/dsig-slab/src/claim_batch.rs:202-213`).
2. For one claim on a non-tiled layout there is no claim batch at all (`dsig-v2/crates/dsig-slab/src/slab.rs:179-203`), but `bind_pcs_statement` currently absorbs the claim count, every point and every value (`dsig-v2/crates/dsig-binfield/src/pcs.rs:1513-1546`).

After the approved change (claim batch: count and values only; inside opening: bind nothing), a call sequence already supported by the public API has this transcript:

```text
bind(header including layout, parameters, statement, root)
push_claims([(prover_chosen_z, v)])       # absorbs nothing
consolidate                              # one non-tiled claim: no batch, absorbs nothing
inside BinPcs opening                    # proposed to bind nothing
first opening message / challenge
```

Replacing `z` with any other same-length point gives the identical sponge input up to the opening messages. With two or more external claims, replacing any subset of points while preserving the count and values likewise gives the same claim-batch challenge. This is the precise case `wire.md:309-313` says labels previously protected when the schedule argument fails. The point changes the multilinear weight that the claim batch or opening checks, so it is not inert metadata.

The same unsafe source exists in the two lattice wrappers that expose `push_claims` and then call the shared slab claim batch: `dsig-v2/crates/dsig-compress/src/wrap.rs:798-806`, `:849-859`, with the shared calls at `:676` and `:733`; and `dsig-v2/crates/dsig-compress/src/labinius71.rs:2857-2864`, `:2908-2915`, importing the shared batch at `:90`. Their wrappers always batch, but removing the points from that batch has the same effect.

Who gains: a malicious prover using the supported external-claim API. It can choose the linear functional after seeing the transcript prefix, and the Fiat-Shamir challenges no longer commit it to the statement whose opening is being checked. I am classifying this as a pre-flip design blocker, not claiming that commit `a774fe46` already accepts a forged proof: at this commit the two absorptions above are still present.

The fix should make the distinction explicit rather than rely on caller discipline: either bind raw/external points when they enter the slab (including the one-claim, non-tiled case), or require `push_claims` to take a non-forgeable `TranscriptDerivedClaim`/bound-claim token produced by the coprocessor transcript. A raw `Claim` must retain bare statement binding. The `BoundStatement` split planned in E3 (`wire.md:856-862`) proves that the slab bound the root and descriptor; by itself it says nothing about where an external point came from, so it does not repair this case.

The regression should be added to the existing integration test and run by the owner after the flip:

```rust
#[test]
fn external_claim_points_are_bound_before_an_inside_opening() {
    let layout = Layout::new(&[("a", 10)]).unwrap();
    let words = vec![0u64; layout.words()];
    let z0 = vec![BinExt::ZERO; layout.bit_vars()];
    let mut z1 = z0.clone();
    z1[0] = BinExt::ONE;

    // The all-zero table evaluates to the same true value at both distinct points.
    let coin_after_push = |z: Vec<BinExt>| {
        let mut t = BinTranscript::new(b"external-claim-binding");
        let mut p = SlabProver::commit(layout.clone(), words.clone(), TARGET, b"stmt", &mut t).unwrap();
        p.push_claims([(z, BinExt::ZERO)]).unwrap();
        t.challenge_ext()
    };

    assert_ne!(
        coin_after_push(z0),
        coin_after_push(z1),
        "an external point must affect the transcript before the inside opening"
    );
}
```

Exact command (not run here):

```text
cargo test -p dsig-slab --test slab external_claim_points_are_bound_before_an_inside_opening -- --exact
```

This test intentionally fails on the current staging code because binding still happens later in `bind_pcs_statement`; it should be landed together with the inside-opening split, when that fallback disappears. If the raw API is replaced by a token type, this becomes a compile-fail/API test: there must be no constructor for that token from an arbitrary `Vec<BinExt>`.

## Paths checked and found sound

The following is my schedule ledger for the entire named scope. “Sound” means I found no prover-controlled length/kind or unbound branch before the next challenge, subject to the migration invariants called out below; it is not a statement about algebraic soundness outside this review.

| Area | What fixes or binds the schedule | Result |
| --- | --- | --- |
| `dsig-slab` core and coprocessors | Layout/descriptor-fixed arrays and exact verifier-side vector checks before replay; public modes select optional branches | Sound except Finding 1's raw `push_claims` provenance |
| Hiding openings (`hidden.rs`, `zk_ligero.rs`, `zk_basefold.rs`) | `HiddenShape`, verifier-reconstructed sparse queries, and pre-replay statement/proof shape validation | Sound if bare and pre-bound opening APIs remain distinct |
| `dsig-keccak-gkr` | Public variant/instance count and complete proof-shape validation before transcript replay | Sound |
| `dsig-twist` | Public parameters/mode and `shape_ok`; boundary discharges are separate bare openings | Sound; those bare bindings must remain |
| `dsig-ring-switch` | Public modes/table parameters; exact claim, auxiliary-evaluation and GKR/sum-check shape checks | Sound |
| `dsig-piop` and `dsig-agg::symphony_tick` | Descriptor-derived `Schedule`/verified claim counts; explicit byte length for oracle commitment payloads | Sound if E1 uses `absorb_header`, not raw words |
| `dsig-compress::{wrap,bridge,labinius71}` | Public lattice shape, exact packed-vector checks, bound mode/nonces, and deterministic rejection loops | Sound except their use of Finding 1's shared raw claim batch |

### Duplex and rejection sampling

- I read the Rust duplex and the complete Lean model (`dsig-field/src/duplex.rs`; `lean/Dsig/Emit/Duplex.lean`). Padding, the 16 absorbed-word boundary, the 17 output words, and absorb-after-draw/draw-after-absorb transitions agree. The Lean result establishes the duplex/TurboSHAKE correspondence for reachable states; it does **not** establish any protocol's message schedule.
- Prime challenges use rejection sampling in `Fp::from_channel`: a masked 61-bit word is retried when it is at least the modulus, and an `Ext5` repeats that operation five times. This does not by itself destroy the schedule. Given the same complete duplex state, including its read cursor, both sides see the same candidate words and therefore take the same number of retries. A retry can cross a 17-word output boundary, but that too is deterministic. The schedule statement should say “prior duplex state/history,” not merely “words absorbed,” because the cursor matters.
- LaBinius' row sampler likewise draws until it has 46 distinct indices below 162. In the plain protocol the proof-controlled nonce is range-checked, absorbed, and only then used to sample; in the ZK protocol sampling is fixed and an unlucky attempt aborts/recommits. I found no verifier/prover divergence or unbound branch in either rejection loop.

### Variable byte strings and prime protocols on the binary transcript

- I initially suspected `dsig-piop`'s commitment blob because its proof serialization carries `u32 length | bytes`, while `Writer::blob`/`Reader::blob` currently absorb only the bytes (`dsig-piop/src/proof.rs:45-50`, `:84-91`). I refuted that as a planned schedule failure: `Oracle::commit` is allowed to return arbitrary binding bytes (`dsig-piop/src/oracle.rs:15-20`), but the staged `WordChannel::absorb_bytes` operation maps to `BinTranscript::absorb_header`, whose post-flip representation includes a length word (`dsig-field/src/transcript.rs:29-36`; `dsig-binfield/src/transcript.rs:162-170`). The E1 conversion of `Writer::blob`/`Reader::blob` must use that operation. A raw `absorb_words` conversion would reintroduce the boundary collision `(A, BC)` versus `(AB, C)` across two committed tables.
- The PIOP schedule otherwise comes from `Schedule::new(desc)`: committed-table count, sum-check degrees, GKR layers and evaluation counts are descriptor-fixed. The verifier parses the same exact counts and rejects trailing bytes. In the slab caller, `SlabOracle` returns the fixed string `dsig-spine`; in Symphony, ideal commitments are 32 bytes and ring-switch commitments are later parsed canonically against public table parameters.
- In `dsig-agg/src/symphony_tick.rs`, the number and order of commitments/evaluation claims comes from verified PIOP `Claims`; line-polynomial length is checked against the public boundary size before its coefficients are absorbed; discharge opening counts are checked before use. Commitment byte payloads must use `absorb_header` in E1e for the same reason as the PIOP blob.

### Coprocessors and mixed protocols

- Across the slab coprocessors I checked, proof vectors are fixed arrays, fixed by the public layout/descriptor, or rejected for exact public length before their first absorb. This includes the shared hidden algebra, adjacent/aligned links, BinExt multiplication, channel, circuit, integer multiplication, Keccak and in-place Keccak, pointer links, Shout/self-Shout, and word operations (transparent, SIMD/ragged and hiding variants). Optional branches are selected by public mode/layout, not by an unabsorbed proof value.
- The shared wiring verifier checks the part count and each public round count before replay, including the word-wiring path. The slab-circuit wrapper checks its member/Shout/multiplication proof-vector counts before constructing the verifier. The Twist wrappers check root, turn and boundary-opening vector lengths and the fixed three masks before replay. I found no wrapper that converted a proof-chosen count into transcript control flow first.
- Keccak GKR validates the complete public proof shape before transcript replay; layer and boundary sizes are functions of the public variant and instance count.
- Twist validates `proof.shape_ok(params)` before replay, including the public-mode optional branches. I found no proof-chosen vector length that reaches an absorb first. One important classification is already correct in `wire.md`: the multi-turn slab derives each boundary claim on a turn transcript, then opens it on a fresh `boundary_opening_transcript` (`dsig-slab/src/twist.rs:570-574`, `:709-710`, `:744-753`). The BaseFold and BitPCS `umem` APIs simply forward the caller's point/value into their PCS (`dsig-twist/src/umem.rs:182-207`, `:249-272`). These are **bare** openings, not inside openings, so their parameter/root/point/value binding must not be deleted.
- Ring switch validates claim lengths, auxiliary evaluation counts, modes and sum-check/GKR shapes before replay. The BitZ bridge absorbs its external prime claim `(r_p, v_p)` before messages; the returned binary point is challenge-derived.
- For the hiding slab path, the sparse mask-query indices and coefficients are reconstructed by the verifier's `Recorder` from public `HiddenShape`, the verifier algebra and already-absorbed padded messages. `cross` and `opened` have exact public product count and are absorbed before use (`dsig-slab/src/hidden.rs:730-773`). The Ligero trace entry points validate point/query slots and then bind each query's term count, index, coefficient and value (`dsig-binfield/src/zk_ligero.rs:1739-1784`); BaseFold performs the analogous binding and checks proof shape before replay (`dsig-binfield/src/zk_basefold.rs:3026-3069`, `:3657-3670`). Thus omitting their re-binding inside the final hiding opening is sound **for the slab-created queries**, provided the opening API distinguishes this pre-bound context from a bare opening.
- Current `WordClaim` terms are fully bound by the bare PCS statement (`dsig-binfield/src/pcs.rs:1537-1545`). I found no deployed non-test caller of `open_with_words`/`verify_with_words` outside the uniform/fiber-pad prototype. Within that prototype the terms are caller inputs, so an inside-opening variant may omit them only behind a type/API that proves the uniform plan already bound or verifier-derived them.
- In `labinius71`, the plain proof range-checks `row_fold_nonce < 64` before absorbing it and sampling; `sample_r243_chal` then draws until it has 46 distinct indices below 162 from that same state (`dsig-compress/src/labinius71.rs:1869`, `:2734`, `:2765-2766`). Its GF(2^162) challenge is a fixed three-word draw. The ZK form uses fixed draws and aborts/recommits rather than putting a secret retry branch into verifier replay. Exact row/round vector lengths are checked before either form starts absorbing. The bridge's bit-packed count length is fixed by public `l2` and checked exactly (`dsig-compress/src/bridge.rs:661`).

## Not reached / residual uncertainty

- The flip itself is not in this commit. Every conclusion about an omitted binding is therefore an audit of the approved control flow and staged typed APIs, not a claim about final code that does not yet exist.
- The public trace-opening functions in `zk_ligero.rs` and `zk_basefold.rs` currently bind parameters, root, point, claimed value, and every extra query's term count, slot, coefficient and value. The slab reconstructs those extras verifier-side, so an *inside-slab* entry point may skip rebinding. The same public functions are also used as bare openings in crate tests/examples. The migration needs separate bare and pre-bound entry points, analogous to the planned transparent `BoundStatement`; deleting `bind_trace_statement` globally would leave those direct callers with no statement binding. I did not rank this as a finding because the flip can implement that split without changing the approved wire.
- I did not run any Rust or Lean command, as directed. The test above is proposed code and an exact owner command, not an observed run.
- I found no in-scope prover/verifier path that I knowingly left unreviewed. In the largest modules I followed every transcript entry point, absorb/draw site, proof-controlled branch and corresponding shape validator; I did not review unrelated polynomial, lattice or circuit algebra for this transcript-only assignment.
