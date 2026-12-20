# Target 3a outside review: generic hidden layer

Reviewer: outside lane `t3a`  
Repository: `emberian/dregg-winter-workshop`, `main` at `a774fe46`  
Date: 2026-12-12

## Scope and method

This report covers only Target 3's first bullet: `dsig-v2/crates/dsig-slab/src/hidden.rs`, both
`run_hidden` implementations in `dsig-v2/crates/dsig-slab/src/zk.rs`, and
`dsig-v2/lean/Dsig/Crypto/HiddenAlgebra.lean`, for soundness and zero knowledge. I first read the
review brief in full. I read `dsig-v2/notes/hiding.md` and each named implementation file in full,
then traced every hidden-layer value into the mask-bank and opening-query interfaces and every
current `run_hidden` caller. I did not run Cargo, Lean, builds, or tests on this shared
machine; any proposed regression will be given as code and an exact command for the owner.

## Ranked result

1. **P2 / latent zero-knowledge boundary failure:** `run_hidden` checks only the counts of field
   sends and products. It neither constrains the rest of `C::Proof` nor prevents direct use of the
   raw transcript, yet `HiddenProof<P>` is blanket-labelled `HidingProof` for every `P`. Thus the
   advertised generic guarantee is false: a conforming coprocessor can pad every field element,
   pass every check, and still reveal a witness bit in proof shape or metadata. I found no such
   leak in the current three production `run_hidden` users.

I found no soundness failure in the layer or its current word-coprocessor callers. The soundness
statement is conditional on the hiding opening binding every supplied linear query, and the
zero-knowledge statement is conditional on that opening hiding those queries; those are the
explicit, already-known opening obligations, not new findings here.

## Finding 1 — P2: `run_hidden` does not enforce the proof-shape premise of its generic ZK claim

### Claim and affected code

The design says that every prover value is padded and that `HiddenShape` reveals only public
layout/coprocessor parameters (`notes/hiding.md:115-150`). The implementation does ensure one
fresh slot per call to `Tx::send` and three slots per recorded hidden product, but its public
interface leaves two unguarded channels:

* `Coprocessor::Proof` is unconstrained (`hidden.rs:353-369`), while `HiddenShape` records only
  `sends` and `products` (`hidden.rs:234-250`). Non-field metadata, vector partitioning, and lengths
  may therefore depend on the witness without changing either count.
* `Tx::t()` returns `&mut BinTranscript` (`hidden.rs:296-299`), so an implementation can also
  absorb a clear witness value without using `Tx::send`. The verifier receives another raw
  `&mut BinTranscript` in `verify_in`.

Nevertheless, `HiddenProof<P>` has public fields (`hidden.rs:372-380`) and implements the security
marker `HidingProof` for **every** `P` (`zk.rs:1828-1830`). This is stronger than a documentation
precondition: `HidingProof` is specifically the compile-time assertion used by containers of
private-witness proofs (`zk.rs:1805-1815`).

### Concrete accepted leak

This coprocessor obeys the narrow stated rule—its only field element is sent through `Tx` and its
declared field/product counts are exact—but includes one table bit as Boolean proof metadata. It
makes a valid claim on bit 0 while leaking unconstrained bit 1. `run_hidden`, the opening, and the
verifier all accept, and `assert_hiding` compiles. The verifier gains the private bit directly from
`proof.inner.leaked_bit`.

The owner can place this test in `dsig-v2/crates/dsig-slab/src/hidden.rs`'s `tests` module:

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
struct ShapeLeakProof {
    // Proof shape/metadata is not covered by HiddenShape.
    leaked_bit: bool,
    // The only field element is correctly padded.
    sent: BinExt,
}

struct ShapeLeakCo {
    seg: crate::layout::SegId,
}

impl Coprocessor for ShapeLeakCo {
    type Proof = ShapeLeakProof;
    type Error = core::convert::Infallible;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape { sends: 1, products: 0 }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(Self::Proof, Vec<Claim>), Self::Error> {
        let leaked_bit = table.segment(self.seg)[0] & 2 != 0;
        let sent = tx.send(b"shape-leak/value", &[BinExt::ZERO])[0];
        let local = vec![BinExt::ZERO; table.layout.segment(self.seg).vars];
        let claim = (table.layout.lift(self.seg, &local), BinExt::ZERO);
        Ok((ShapeLeakProof { leaked_bit, sent }, vec![claim]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, Self::Error> {
        // Ignoring leaked_bit does not remove it from the verifier's proof view.
        let value = a.recv(t, b"shape-leak/value", &[proof.sent]).pop().unwrap();
        let local = vec![BinExt::ZERO; layout.segment(self.seg).vars];
        Ok(vec![(layout.lift(self.seg, &local), value)])
    }
}

#[test]
fn run_hidden_accepts_public_metadata_derived_from_the_witness() {
    let layout = Layout::new(&[("data", 6)]).unwrap();
    let seg = layout.id("data").unwrap();
    let mut table = vec![0u64; layout.words()];
    table[0] = 2; // claimed bit 0 is zero; leaked bit 1 is one
    let co = ShapeLeakCo { seg };

    let proof = harness::run(
        &layout,
        &table,
        &co,
        crate::zk::ZkPcsMode::Ligero,
        harness::Cheat::default(),
    )
    .expect("the leaky hiding proof is accepted");

    assert!(proof.inner.leaked_bit, "the verifier learns witness bit 1");
    crate::zk::assert_hiding::<HiddenProof<ShapeLeakProof>>();
}
```

Exact command, from `dsig-v2/`:

```text
cargo test -p dsig-slab --lib -- hidden::tests::run_hidden_accepts_public_metadata_derived_from_the_witness --exact
```

This is an exploit/tooth test: it passes on the affected API. After repair, it should cease to
compile (for an unapproved proof type) or `run_hidden` should reject it.

### Why this is not a current `sem_vm` leak

I tried to refute the finding against every current implementation and caller. The only production
calls are the entry `WordAndCo`, ragged regions `RaggedSimdWordAndCo`, and optional sponge
`SimdWordAndCo` in `sem_vm.rs:3616-3621`, mirrored at `sem_vm.rs:3763-3776`. Their proof payloads
contain only `BinExt` arrays/vectors (`word_ops.rs:3846-3857`, `4063-4074`, `4359-4370`), every one
is populated by `Tx::send`/`send_pair`, and their verifier checks every vector count against public
system/lane dimensions. Their `tx.t()` uses draw challenges or bind public system/segment data; I
found no witness absorption through it. `AdjacentLinkCo` also satisfies these conditions, but the
repository-wide `run_hidden` search found it only in the test harness, not a production caller.

For `sem_vm`, ordinary `prove_zk` deliberately publishes which regions ran and their power-of-two
size classes (`sem_vm.rs:3384-3390`). The oblivious API derives the whole shape from its public
envelope and rejects a proof whose `trace_shape` differs (`sem_vm.rs:3662-3681`, `3695-3701`). Thus
that documented ordinary-mode silhouette is not this finding, and the current oblivious-mode word
layer does not add another one.

### Recommended boundary

Seal `Coprocessor` to reviewed implementations, and do not implement `HidingProof` for arbitrary
`HiddenProof<P>`. A sealed marker on proof payloads whose complete encoding has been audited would
make the compile-time claim honest. Also replace raw `Tx::t()` access with the smallest challenge
API needed by coprocessors; public transcript binding should have an explicit reviewed path. Making
`HiddenProof`'s fields non-public would prevent constructing the marker type without the layer, but
by itself would not stop a `prove_in` implementation from returning secret-dependent metadata.

## Soundness checks that held

### Pads and shape

* `HiddenShape::mask_shape` allocates one random polynomial whose independent coefficients are the
  slots (`hidden.rs:242-251`; `zk_sumcheck.rs:70-74`). `MaskBank::push_mask` and the verifier's
  `MaskLayout::at` advance disjoint offsets in the same order (`zk_masks.rs:35-67`; `zk.rs:1181-1196`,
  `1515-1529`). I found no pad overlap between runs.
* `Tx` advances `next` once per field element, marks an exhausted slice short, and accepts only an
  exact `shape.sends` count (`hidden.rs:301-350`). Products start after all send slots and use the
  disjoint triples `sends + 3j .. sends + 3j + 3` (`hidden.rs:698-705`). Both `run_hidden` sides
  rederive the shape and compare it to the committed mask layout (`zk.rs:1263-1269`, `1655-1660`).
* The prover replays the verifier from the transcript state immediately before `prove_in`, compares
  every replayed claim point/value with the true prover claim under the committed pads, and refuses
  every false recorded query (`zk.rs:1272-1293`). This closes the obvious attack in which the
  prover supplies a padded proof unrelated to its table.

### Hidden arithmetic and products

* `Hid` maintains sorted, nonzero sparse terms under addition and scalar multiplication
  (`hidden.rs:196-230`). A multiplication is treated as scalar multiplication only when one
  operand has no pad terms; cancellation to that state also makes the evaluated value genuinely
  public. In all current word checks the `A * B` factors are separately received padded values, so
  exactly the declared one product per region is recorded.
* For product `j`, the product pad, `alpha`, and cross pad are distinct slots. `w'` and `t'` are
  absorbed before the shared challenge `e`; only `z` is chosen after `e` (`hidden.rs:730-750`,
  `757-772`). The recorded equations at `hidden.rs:708-723` evaluate to
  `z = e a + alpha` and `z b = e w + t`. With `w != ab`, all values except `e` fixed, these hold
  for at most one field challenge. Sharing `e` across products adds a union bound over products;
  it does not let one false product cancel another because each gives separate linear queries.
* The verifier checks exact lengths of `products`, `cross`, and `opened`; extra, missing, or
  shape-skipped products fail in `seal_verifier` (`hidden.rs:755-773`). Every resulting query is
  appended to `self.sparse` and survives to `prepare_finish` (`zk.rs:1662-1669`, `1705-1720`).

### Hidden claims and the opening interface

* `pad_claims` appends the data-half selector `0` and preserves both the public constant and the
  sparse pad terms (`zk.rs:1023-1032`). The batch public value uses only constants, while
  `batch_pads` combines hidden terms by the same powers of `eta` (`zk.rs:647-662`).
* I checked the characteristic-two carry used when the verifier starts the batch from the public
  part: the initial hidden claim contributes `prod_k L_1(rho_k)` to the reduced claim
  (`zk.rs:664-669`). `batch_otp_mask_query` inserts precisely that coefficient on the claim-pad
  terms (`zk.rs:747-787`). The prover and verifier construct the same query at `zk.rs:1370-1387`
  and `1705-1720`.
* Both finish paths require the exact commitment bound before the first challenge and pass every
  sparse query to the selected opening (`zk.rs:1724-1776`). At the interface, ZK-Ligero rejects a
  bank slot outside `num_masks` and batches each query under successive powers of a fresh field
  challenge (`zk_ligero.rs:1739-1759`, `2010-2025`). I did not find a query that is computed by
  `run_hidden` but omitted from this list.

These checks do not prove the hiding PCS. They establish that the layer hands the PCS the intended
relations. A false product or false linear check still has the product challenge error plus the
opening's query-batching/binding error; it is not literally “exact” without those terms.

## Zero-knowledge checks that held

For the current callers, each sent field element has a fresh independent bank coefficient. For a
fixed transcript view, changing witnesses shifts each message pad by the message difference; per
product it shifts the product pad, chooses `alpha' = z + e a'`, and shifts the cross pad. This is a
bijection because the mapping is its own inverse in characteristic two. Consequently `sent`,
`w'`, `t'`, and `z` have the same distribution for two valid witnesses, and the queries and hidden
claims—deterministic functions of that equal view—are equal as sparse expressions. The current
Rust harness checks this on all three word coprocessors and the adjacent link; I inspected the
construction at `hidden.rs:521-623` rather than relying on the test result.

The number of sends/products for those implementations depends on public system dimensions,
public lane counts, and the public region list. The number of `Algebra::zero` calls is also fixed
on every accepting proof path. Structural cancellation inside `Hid` can depend on public field
challenges, but not on hidden values; it therefore cannot reveal a witness. No current verifier
branches on `A::V`—the trait does not expose equality or its representation.

## Lean review

I read `HiddenAlgebra.lean` in full. I found its theorems sound for their stated models:

* `eval_add`, `eval_smul`, `eval_padded`, and `query_iff` correctly use characteristic two to match
  Rust's `sent + pad` convention (`HiddenAlgebra.lean:108-161`).
* `quadNext_eq` and `Hid.eval_quadNext` match Rust's special `(c0,c2)` quadratic-round reduction
  (`HiddenAlgebra.lean:167-192`; `hidden.rs:137-160`).
* `view_shift` plus `shift_shift` is a genuine pad-space bijection for fixed coins
  (`HiddenAlgebra.lean:196-245`). It includes the three product pads and is not merely a statement
  about the padded transcript messages.
* `product_check_sound` is special soundness: two accepting, distinct field challenges force the
  product (`HiddenAlgebra.lean:256-280`). Over `GF(2^320)`, the difference of distinct challenges
  is a unit, giving the claimed one-bad-challenge argument once pre-challenge values are fixed.

The file is deliberately not a refinement theorem for Rust. In particular, `Clear.msg` assumes
that the modeled messages exhaust the proof view (`HiddenAlgebra.lean:12-20`, `200-224`); it says
nothing about the arbitrary `C::Proof` metadata in Finding 1. It also does not compose runs, model
the batch/opening, or prove Fiat–Shamir zero knowledge (`HiddenAlgebra.lean:38-43`). The latter
limitations are stated plainly in the source and in the brief, so I do not report them again as
findings.

## Limits and work not reached

* Per instruction, I ran no Cargo tests, Lean builds, or other builds on this desktop. The test in
  Finding 1 is supplied for the owner to run.
* I read the review brief, all 917 lines of `notes/hiding.md`, all of `hidden.rs`, all of `zk.rs`,
  and all of `HiddenAlgebra.lean`. I traced the current `run_hidden` implementations through their
  word proof construction/verification and through `sem_vm`'s prover/verifier shape handling.
* I did not re-prove the semantic soundness of the word zerochecks or adjacent-link protocol; I
  checked only that the hidden layer preserves and discharges the checks those verifiers state.
* The single new hiding opening, its uniform-row ranks, and its Merkle leakage are Target 3's
  second bullet and were not reviewed here. For the two openings currently used by `run_hidden`, I
  followed the sparse-query interface far enough to check retention, slot bounds, and batching,
  but did not audit their full zero-knowledge simulators or proximity/binding proofs.
* I did not re-audit the old hand-written hiding twins except where their claims share the same
  batch/opening with `run_hidden` claims.
