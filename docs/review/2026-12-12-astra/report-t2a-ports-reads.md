# Target 2a review: ports as rows and reads without a lookup

Reviewer: outside review lane T2a  
Date: 2026-12-12  
Reviewed revision: `a774fe46` (`main`)

## Scope and method

This report covers only the first two bullets of Target 2 in `brief-review.md`: the ports-as-rows pointer-link change and the next instance of a positional read that establishes only “some valid row there.” I am reviewing by source and proof inspection only, as directed: I did not run Rust or Lean builds or tests. Any proposed regression below therefore includes the exact command for the owner to run.

Check log, started before conclusions: I read `brief-review.md` in full and inventoried every file named by these two bullets. The detailed claim traces, attempted refutations, findings, sound checks, and unreached areas follow as the review proceeds.

## Ranked findings

1. **Medium impact, high confidence: the called reader head can float, so `static_reads` proves the wrong deterministic result.** A malicious prover can retain the now-pinned source chain at source rows `[0, n)`, add a second valid source chain later in that table, and call a second reader chain whose physical row is aligned with the second source chain. The reader's `.shift 1` reads the second source chain while its `.row 0` broadcast reads the pinned first source head. Every row and every link holds, but the public return value is not `static_reads_ref(n, s0)`. This affects the embedded test program, not either inspected verifier program; I therefore rank the demonstrated impact below a production-verifier soundness break.

I found no ports-as-rows defect.

## Finding 1: pinning the source head does not pin the reader head

### Claim being violated

`staticReadsBook` is presented as a deterministic computation of a state chain from public `s0`. Its entry calls the source chain and then the reader, reads source row `0`, and checks that this row has `(arg0, arg1, carry) = (0, n, s0)` (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean:3425-3454`). The source chain is adjacent, so that check really does pin the source rows following row `0`.

The missing premise is the physical position of the *reader* chain. The reader's semantic counter `u` is an argument, while `SP.look more 1 (.shift 1)` is relative to the reader's physical row (`SemVmRegionsEmit.lean:3471-3489`). The non-adjacent entry call to the reader proves that a matching reader activation exists; it does not prove that this activation is physical reader row `0`. Pointer lookup explicitly has no coverage (`dsig-v2/crates/dsig-slab/src/pointer_link.rs:20-23`).

The native executor happens to place a non-adjacent callee at the next free physical row (`panzk/crates/panzk-zkvm/src/sem_vm.rs:2080-2105`), but this is witness construction, not a circuit or link constraint. The static-read executor and link both use the physical reader row: a shift reads `row + s` (`sem_vm.rs:2142-2164`), and `adjacent_co` constructs the static link with that `StaticTarget` (`sem_vm.rs:2535-2595`). The Lean results prove precisely that physical relation: `static_link_rejects`, `row_link_rejects`, and `cross_shift_link_rejects` in `panzk/lean/PanZk/Zkvm/PortChecks.lean:180-228`. They do not relate physical reader row to semantic `u` or to the entry's call.

### Concrete accepting trace

Let `n = 2`, let the statement's source state be `s0`, and choose `s1 != s0`.

Lay out these activations:

| Region | Physical rows | Chain | Called? |
|---|---:|---|---|
| source (1) | `0, 1` | honest chain from `s0` | yes, by entry's source call |
| source (1) | `2, 3` | second valid chain from `s1` | no; phantom |
| reader (2) | `0, 1` | honest reader of the first source chain | no; phantom |
| reader (2) | `2, 3` | reader whose semantic `u` is still `0, 1` | yes, by entry's reader call |

Give the called reader chain these otherwise honest oracle values:

- At physical reader row `2 + u`, the enabled shift read is source physical row `2 + u + 1`. For `u = 0`, that is source row `3`, the second chain's semantic row `1`. Its `arg0` is `1`, so the reader's only identity check, `nx.arg0 == u + 1`, passes.
- Its fixed-row broadcast still reads source physical row `0`; use the honest `s0` record for that port. Thus the accumulated answer is based on the second chain's suffix but the first chain's broadcast state.
- For `n = 2`, the two `s0 << 3` broadcast contributions cancel. If `T(s) = rotr(s, 7) ^ 0x9e3779b97f4a7c15`, the returned word is `T(s1)`, not `T(s0)`; these differ because rotation is a bijection and both transitions xor the same constant.
- The entry's source call points to source row `0`, and its explicit row-0 read sees `(0, n, s0)`, so the added head check passes.
- The entry's reader call points to physical reader row `2`. That row has exactly the requested `(arg0, arg1, carry) = (0, n, 0)` and returns the forged result, so the execution lookup holds.
- Each source and reader pair is an internally adjacent chain. The last row disables its next call and shift read. There is no adjacency edge between the two chains.

Consequently all local region equations hold, all three static-read relations (reader shift, reader broadcast, and the entry's source-row-0 broadcast) hold, all adjacent links hold, and both entry execution lookups hold. The extra source and reader chains need no incoming call because the lookup protocol deliberately does not provide coverage. The malicious prover gains a proof for a public `ret0` different from the program's advertised native result for `(n, s0)`.

This is not the older forgery covered by `a_static_read_trusts_only_a_pinned_row` (`sem_vm.rs:4905-4943`). That test moves the source chain ahead of the called source, so the new source-row-0 check traps. This construction leaves the called source at row `0` and moves the called *reader* instead.

### Owner-run regression

I did not run this test, per the review instructions. Add it in the existing `sem_vm.rs` test module after the static-read helpers. It deliberately states the required refusal with `expect_err`; on the reviewed code the argument above predicts `prove_verify` returns `Ok(())`, so the test fails at that line.

```rust
#[test]
fn a_static_reader_head_must_be_pinned_to_its_physical_row() {
    let prog = SemVmProgram::embedded_static_reads().unwrap();
    let (n, s0, s1) =
        (2u64, 0x0123_4567_89ab_cdefu64, 0x0bad_0bad_0bad_0badu64);

    let honest = prog.execute(0, n, s0, 1 << 30, [0; 4], vec![]).unwrap();

    // Make a valid second reader chain over the s1 source suffix, but give its
    // row-0 broadcasts the record that will really occupy source row 0 (s0).
    let mut other = static_reads_lie(&prog, n, s1, (2, 1, 0, 6, s0 ^ s1));

    // A LookPort links the whole source record, including fields this program
    // does not use. Replace every broadcast field by the actual source-row-0
    // value. The carry was already used while executing `other`, so changing
    // the other (unused) fields does not change its computation.
    let source = &prog.regions[1];
    let source0_words = source.jit.eval_1_vec(&honest.region_lane_inputs[1][0]);
    let source0_vals: Vec<u64> = source
        .record
        .iter()
        .skip(2)
        .map(|&word| source0_words[word])
        .collect();
    let broadcast = prog.regions[2]
        .effects
        .iter()
        .find_map(|e| match e {
            SemEffect::Look(p)
                if p.src == 1 && p.target == StaticTarget::Row(0) =>
            {
                Some(p)
            }
            _ => None,
        })
        .expect("the source-row-0 broadcast");
    assert_eq!(broadcast.val_words.len(), source0_vals.len());
    for lane in &mut other.region_lane_inputs[2] {
        for (&word, &value) in broadcast.val_words.iter().zip(&source0_vals) {
            lane[input_of(&prog, 2, word)] = value;
        }
    }

    let mut forged = honest.clone();
    forged.region_lane_inputs[1] = honest.region_lane_inputs[1]
        .iter()
        .chain(other.region_lane_inputs[1].iter())
        .cloned()
        .collect();
    forged.region_lane_inputs[2] = honest.region_lane_inputs[2]
        .iter()
        .chain(other.region_lane_inputs[2].iter())
        .cloned()
        .collect();

    // Keep the source call and the source-row-0 read honest. Only make the
    // entry's second call receive the second reader head's reply.
    let reader_call = prog.regions[0]
        .effects
        .iter()
        .filter_map(|e| match e {
            SemEffect::Call(p) => Some(p),
            _ => None,
        })
        .nth(1)
        .expect("the entry's reader call");
    for word in [
        reader_call.ret0_word,
        reader_call.fuel_out_word,
        reader_call.status_word,
    ] {
        let i = input_of(&prog, 0, word);
        forged.region_lane_inputs[0][0][i] = other.region_lane_inputs[0][0][i];
    }

    forged.activation_counts[1] = (2 * n) as usize;
    forged.activation_counts[2] = (2 * n) as usize;
    forged.statement.ret0 = other.statement.ret0;
    forged.statement.fuel_out = other.statement.fuel_out;
    forged.statement.outcome = other.statement.outcome;
    forged.statement.settled_root = other.statement.settled_root;
    forged.post_root = other.post_root;

    assert_ne!(forged.statement.ret0, static_reads_ref(n, s0));
    for (k, r) in prog.regions.iter().enumerate() {
        for lane in &forged.region_lane_inputs[k] {
            assert!(
                r.system.eval_check(&r.jit.eval_1_vec(lane)),
                "region {k}: every row is locally valid"
            );
        }
    }
    let start = &prog.regions[0];
    let words = start.jit.eval_1_vec(&forged.region_lane_inputs[0][0]);
    assert_eq!(words[start.status_word], SemOutcome::Ok as u64);

    prove_verify(&prog, &forged, "")
        .expect_err("a reader used by positional reads must not float to a later row");
}
```

Run exactly this named test from the repository root:

```text
cd panzk
cargo test -p panzk-zkvm sem_vm::tests::a_static_reader_head_must_be_pinned_to_its_physical_row -- --exact --nocapture
```

### Repair direction

The property needed is not another check on the source row: it is a binding between the called reader activation and the physical base used by its positional reads. For this book, the smallest repair is for the entry to read reader row `0` and compare the complete relevant call record (including the returned word), not merely the reader inputs. A protocol-level repair would make the base row explicit and linked to the call, enforce coverage/canonical layout for activations consumed positionally, or replace the positional read with a lookup carrying a chain identity that every source row is constrained to share. Checking only semantic `u` is insufficient because both chains contain valid rows with `u = 0, 1`.

## Ports as rows: checks that held

I read `dsig-v2/crates/dsig-slab/src/pointer_link.rs`, `Dsig/Piop/PointerLinkRows.lean`, and `PointerLinkBatch.lean` in full, plus all of `notes/pointer-link.md` with particular attention to section 10. I traced the prover and verifier independently rather than accepting the design note as a specification.

The implementation and the Lean layer agree on the important representation change:

- A host row point splits as port variables `pi` and lane variables `rho`; a host-column claim is the public gather `sum_{p < P} eq(pi, p) Host(word_p, rho)` (`pointer_link.rs:470-500`, `PointerLinkRows.lean:89`).
- The pointer segment has a row for every value of the port-variable block. Real port rows take the host enable/coordinates; no-port rows take zero and their pointer word is zero (`pointer_link.rs:631-670`).
- The row identity's target side uses `live = sum_{p < P} eq(tau_port, p)` (`pointer_link.rs:953-962`). This is the same polynomial proved by `live_weight` (`PointerLinkRows.lean:282-290`), rather than an ad hoc Boolean-only test.
- Lookup rejection for an enabled real port is retained as `rows_lookup_rejects` (`PointerLinkRows.lean:160-229`). One-hot rejection is independent of enable, so disabling a real port does not permit an arbitrary pointer (`rows_onehot_rejects`, lines 329-352). Honest real ports and zero no-port rows satisfy the mirror identity (`rows_mirror_complete`, lines 302-327).
- Per-chunk one-hotness composes to the pointer product in `pointer_product` (`PointerLinkBatch.lean:131-170`), and the challenge batching count is supplied by `batched_defect_rejects` (lines 192-226).
- The host/target row values left by the sum-checks become ordinary table claims. The public gather coefficients are not prover inputs (`pointer_link.rs:966-1030`).
- The prover's `access` and `rv` shares are absorbed before `lambda` and `lambda2` are sampled (`pointer_link.rs:910-919`, with the proving order at 1077 onward), closing the direct cancellation in which a prover chooses one share after seeing the coefficient of the other.

I tried the following counterexamples and did not obtain one:

1. **Put a nonzero one-hot pointer in a no-port row.** The host gather contributes zero there, but the row mirror polynomial still sees that row at the random row point. The target correction is weighted only by `live`, so it cannot silently treat padding as a real port. The small Lean tooth `padding_row_needs_the_live_weight` (`PointerLinkRows.lean:359-400`) confirms the sign/weight choice.
2. **Use zero as a fake one-hot pointer in a real row.** The zero chunk's mirror is not a one-hot extension; `rows_onehot_rejects` supplies the per-row defect, and the batch theorem applies to that defect.
3. **Exploit a disabled port.** Disable removes the lookup product term, but it does not remove the mirror term; its pointer still has to be one-hot. Conversely, a no-port row is zero rather than one-hot and is balanced by the live-weighted target term.
4. **Cancel a wrong target value with final shares.** `lambda2` is drawn after the shares are transcript-bound, and the target, host-gather, and pointer evaluations are all returned as claims to the common claim batch.
5. **Use the unused high bits of the 64-bit pointer word.** Only the declared chunk bits represent the pointer, and both encoding and the claimed chunk forms use those same offsets and widths. I found no later consumer that interprets ignored high bits as part of the address.

There is still no single theorem composing the Rust `PointerLinkCo::verify`, all row/index sum-checks, claim batching, and opening. The brief identifies that boundary as known, so I do not report it as a finding. The Lean file also has a padding-row tooth and completeness statement rather than a dedicated end-to-end rejection theorem for every possible nonzero padding row. I checked the concrete Rust identity and the generic batch ingredients around that gap and found no contradictory convention or missing term.

## Reads without a lookup: sound cases checked

I read `dsig-v2/crates/dsig-slab/src/adjacent_link.rs`, `panzk/lean/PanZk/Zkvm/PortChecks.lean`, all of `dsig-v2/notes/ports.md` (concentrating on sections 12-16), and both requested verifier programs in full.

The adjacent/static link itself does what it claims: its committed-source target is a physical fixed row or physical shifted row. `static_link_rejects` proves rejection when the port tuple differs from the tuple at that physical target; the later shift-automaton lemmas prove the cross-region MLE realizes `u + s`, including different lane-cube sizes. Finding 1 does not contradict those theorems: every port in the forgery contains exactly the record at its physical target. What fails is the program-level interpretation of which semantic chain occupies that target.

I did not find this class in either verifier book:

- `SemVmQueryPhase.lean:59-60` says the chain heads are pinned by entry calls, later lanes by adjacency, and there are no static reads. Inspection agrees: its data-dependent accesses are indexed arena reads, not `SP.look`.
- `SemVmTranscript.lean:298` uses `SP.tread one u tbl (.shift 0) 95` against a public, uncommitted program table. The linked public record includes its enumerated key. If a transcript chain head floated so semantic `u` differed from the physical row, the host's key `u` would differ from the public target row's key and the static link would reject. Its other data accesses are indexed arena reads.

A repository search of the emitted books found the relevant `SP.look` uses only in `staticReadsBook` (`SemVmRegionsEmit.lean:3446,3479-3480`), which is why the concrete finding is in that test program.

## What I did not reach

- I did not review the remaining Target 2 bullets (program digest, hosted circuits, or compiled verifier/refinement correctness).
- I did not run Rust tests, Lean, Cargo, or any proof generation. The proposed regression is source-reviewed but unexecuted, as required for this shared desktop.
- I did not attempt to close the known global composition gaps for pointer link, coprocessor claims, Fiat-Shamir, or the opening. My ports-as-rows conclusion is therefore an audit of the implementation equations, challenge order, and the cited local Lean statements, not an end-to-end mechanized soundness claim.

