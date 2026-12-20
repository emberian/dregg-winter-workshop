# Target 2b review: digest binding, hosted circuits, and the verifier program

Reviewed tree: `a774fe466e9b6aef540afa29f6cf7b44677be49f` (`main`).

## Ranked result

1. **High — concrete soundness mismatch:** `SVB6` flattens public-table rows without their lengths. Two distinct Lean programs can have identical book bytes and digest, while Rust silently resegments the table and verifies a different return value.
2. **Medium — proof gap, no counterexample found:** the theorems about `BinPcsVerify.verify` do not reach an accepting execution/proof of `vpBook`. The missing lane-by-lane simulation is explicitly acknowledged in the Lean sources; ten of the advertised 51 differential cases do not run the verifier program.
3. **Low — contract mismatch:** the hosted ChaCha artifact documents an RFC encryption block with `counter >= 1`, but its relation is total for every input and `chachaBlockSrc` never checks the counter. Counter zero is accepted when the expected output is the block-zero output.

I found no flaw in the general mechanism that embeds a hosted circuit's rows into a region, and no concrete case where the verifier program accepts a proof that `BinPcsVerify.verify` refuses.

## Scope and method

I read `brief-review.md` first and then read the named files in full: `sem_vm.rs`, `SemVmBookDigest.lean`, `SemVmRegionsEmit.lean`, `SemVmRefine.lean`, `SemVmChaCha.lean`, `SemVmTranscript.lean`, `SemVmQueryPhase.lean`, and `BinPcsVerify.lean`. I followed the hosted-circuit change through commit `9dad3bc6`, read the relevant ChaCha reference definitions and soundness theorem in `ChaChaPolyEmit.lean`, and inspected the verifier-program differential tests in `sem_vm_query_tests.rs`. I did not read another lane's report.

Per the review instructions, I ran no Cargo or Lean build or test. The regression below is code for the owner to run.

## Findings

### 1. High: `SVB6` is non-injective for public tables, and Rust silently verifies a different table

The program digest is computed over emitted `SVB6` bytes, not over the Lean `SemBook`. That is sufficient only if the bytes determine the source-level program whose semantics and refinement are proved. Public-table row boundaries violate that premise:

1. Lean preserves the list-of-lists shape. `ReplyOk` requires a table reply to equal exactly `tbl.getD j []` (`SemVmRefine.lean:1976-1986`), and `treadOp` pads a short reply with zero only when selecting its requested `n` outputs (`:154-158`).
2. `encodeEffect` writes `p.vals` (which determines the requested width), the number of table rows, and then concatenates every word of every source row. It writes no per-row length and checks no common width (`SemVmRegionsEmit.lean:3552-3557`).
3. Rust reads exactly `n = val_words.len()` words for each of `nrows` rows (`sem_vm.rs:1711-1737`). It therefore discards the source boundaries and resegments the flat stream.

For a one-word table read, these two tables have the same row count and the same flattened words `[10, 20]`, so they emit identical effects and identical books:

```lean
def rowsA : List (List (BitVec 64)) := [[], [10#64, 20#64]]
def rowsB : List (List (BitVec 64)) := [[10#64], [20#64]]
```

In Lean, a read of row zero from `rowsA` has reply `[]`; `treadOp ... n = 1` supplies zero and a source program returning that output returns `0`. Rust decodes the same bytes as `rowsB`, supplies `10` from row zero, and its static public-table link proves that value. A proof with `ret0 = 10` can therefore be accepted under the digest of the `rowsA` book although the corresponding `BookSem rowsA` run can return only `0`. No TurboSHAKE collision is needed.

This is a concrete failure of the injectivity premise recorded but unproved in `SemVmBookDigest.lean:12-18`. It also defeats a decoder-round-trip theorem unless the format is first changed. The currently used public tables are not affected: `SP.tread` has only two call sites, the fixed-width example in `SemVmRefine.lean` and the transcript template whose every row is constructed with 95 words (`SemVmTranscript.lean:209-275,298`).

**Fix.** Give public tables a canonical rectangular type/encoding. At minimum, encode one width and reject unless every row has exactly that width and it equals `p.vals.length`. Alternatively length-prefix every row and make the Rust semantics preserve the exact row. Then prove encoder/decoder round trip and semantic preservation, not only byte equality on emitted artifacts.

This minimal Lean regression should fail on the current tree and pass after the fix:

```lean
import PanZk.Zkvm.SemVmRegionsEmit

namespace PanZk.Zkvm.SemVmRegionsEmit

def codecRowsA : List (List (BitVec 64)) := [[], [10#64, 20#64]]
def codecRowsB : List (List (BitVec 64)) := [[10#64], [20#64]]

def codecSrc (tbl : List (List (BitVec 64))) : SemSrc := SP.region 0 "codec_table" 1 do
  let one ← SP.const 1#64
  let zero ← SP.const 0#64
  let v ← SP.tread one zero tbl (.row 0) 1
  return v.getD 0 0

def codecBook (tbl : List (List (BitVec 64))) : SemBook :=
  { name := "codec_table", hashKind := .keccak256, rootMode := .retWord,
    srcs := [codecSrc tbl] }

example : encodeSemBook (codecBook codecRowsA) ≠ encodeSemBook (codecBook codecRowsB) := by
  decide

end PanZk.Zkvm.SemVmRegionsEmit
```

Owner command after saving it as `panzk/lean/PanZk/Zkvm/SemVmBookCodecTest.lean`:

```powershell
Set-Location panzk
lake env lean lean/PanZk/Zkvm/SemVmBookCodecTest.lean
```

### 2. Medium: the verifier-program proof stops before the compiled program

The model side is meaningful and reaches the opening-soundness statement:

- `BinPcsVerify.verify` computes `coins`, `colsOk`, `sumcheckOk`, PoW, and `queryPhase` (`BinPcsVerify.lean:531-712`).
- `verify_accept_binPcsVerifyAt` maps a model-verifier accept into the abstract soundness model (`:805-849`), and `verify_opening_sound` applies the shipped-row bound (`:856-882`).

The program side does not establish the antecedent needed to use those theorems:

- `SemVmTranscript.lean` proves the two word-level duplex identities `absorb_block` and `refill_copy`, but explicitly leaves unproved that `txSrc` computes its template/arena words and that `txEvents`/`txStream` are the byte order consumed by `coins` (`:542-552,680-732`).
- `SemVmQueryPhase.qrun_iff_rootFromOpening` is a useful equivalence for the abstract queue climb (`:1713-1754`), but there is no theorem identifying an enabled `climbSrc` lane with `qstep`, nor a composition from its lane chain to `qrun`.
- Section 7 explicitly lists the remaining unproved `evalSrc` correspondences: transcript coins, `fill`, leaf hashes, `foldFiber`, `finalCodeword`, the field checks, and `stmtDigest` (`SemVmQueryPhase.lean:1767-1777`).
- Despite its name, `verify_ok_iff` merely unfolds the model function `BinPcsVerify.verify`; neither side mentions `vpBook`, `BookSem`, `evalSrc`, or an accepted `sem_vm` trace (`:1781-1802`).

The differential tests are good teeth, but not a proof substitute. `verifier_program_gives_every_case_the_models_verdict` totals 51 cases by adding `ran.len()` and `by_construction.len()` (`sem_vm_query_tests.rs:854-882`). The repository's own test ledger records that 41 execute the program and ten decode/claims/fixed-shape cases have no arena advice and are classified by the harness rather than run. Separate tests cover a generated `2^27` row and the resumed transcript inside a `sem_vm` proof (`:1051-1110`).

I compared the concrete programs against the model along the omitted boundaries: transcript framing and challenge positions; the bidirectional sorted-query-set checks; later-stage `fill`; leaf/node hashes and sibling counts; final-codeword indexing; `colsOk`, Frobenius/W, sigma, final evaluation, and the sum-check end; and the exposed statement digest. I found no model-refused/program-accepted construction. I also tried the apparently suspicious pointer updates such as `pp ← SP.sub pp hit`: they are correct because `hit` is a mask (`0` or `2^64-1`), so subtracting a true mask increments the word modulo `2^64`.

**Impact.** A byte-offset, index, mux, or field-chain mistake in any of these handwritten regions is outside `verify_opening_sound`. An accepted proof of the verifier program is therefore not presently covered by the claimed model theorem, even though the sampled executions agree.

**Fix.** Prove region lemmas at the `evalSrc` level, then compose them through the existing `compile_refines`/book semantics. The final theorem should start from an accepting `vpBook` run (including its arena and statement cell), reconstruct the fixed-shape `Proof`/claims/root, and conclude `BinPcsVerify.verify ... = .ok ()` plus equality of the exposed `stmtDigest`. The present `qrun_iff_rootFromOpening` and duplex lemmas can be reused once their concrete lane simulations are established.

### 3. Low: the hosted ChaCha “encryption block” does not enforce `counter >= 1`

`ChaChaPolyEmit.lean` describes `chacha20EncBlockProg` as the RFC 8439 encryption block with `counter >= 1` (`:12-14`). The relation does not enforce that precondition:

- the packed counter/nonce word is an unconstrained input to `chachaInitLin` (`:1710-1723`);
- `chacha20EncBlock_sound` is quantified over an arbitrary satisfying word assignment (`:1891-1897`);
- `chacha20EncBlockProg_total`, and consequently `SemVmChaCha.chachaBlock_total`, supplies a satisfying assignment for every input (`SemVmChaCha.lean:144-162`);
- `chachaBlockSrc` checks only the eight output words against the expected ciphertext (`:168-177`).

Thus a block with counter zero and its correct block-zero output is accepted. The underlying ChaCha block function is well-defined at zero, so this is not a wrong permutation. It is a contract problem: counter zero is the Poly1305 one-time-key block in RFC ChaCha20-Poly1305, not an encryption block. I found this artifact used as a test/demo book, not as a production AEAD gate, so the current impact is limited.

**Fix.** Either document and name the hosted relation as the generic ChaCha20 block function, leaving the counter policy to a proved caller, or mask the low 32 bits of input word 4, prove them nonzero, and trap otherwise.

If the documented `counter >= 1` policy is intended to be enforced here, this regression added to `panzk/crates/panzk-zkvm/tests/sem_vm_chacha.rs` fails today:

```rust
#[test]
fn chacha_encryption_block_rejects_counter_zero() {
    let prog = SemVmProgram::embedded_chacha20_block().unwrap();
    let mut b = rfc_block();
    b.ctr = 0;
    let exec = run(&prog, &[b], None);
    assert_eq!(exec.statement.outcome, SemOutcome::Trap);
}
```

Owner command:

```powershell
cargo test -p panzk-zkvm --test sem_vm_chacha chacha_encryption_block_rejects_counter_zero
```

There is also an ordinary specification boundary here, not a second implementation bug: `chacha20EncBlock_sound` proves the circuit against the local handwritten `qrPairBV` / `chacha20DoubleRoundBV` / `chacha20RoundsBV` model (`ChaChaPolyEmit.lean:1266-1314`), not an independently formalized RFC object. The RFC 8439 section 2.3.2 known-answer lane and a one-bit-flipped unsatisfiable lane are present (`SemVmChaCha.lean:285-352`), which are the right teeth. A stronger closure would define the RFC state independently as sixteen 32-bit words and prove the packing equivalence.

## Checks that held

### Digest and verifier-consumed data

- Rust hashes the exact, fully consumed `SVB6` input bytes with the same 50-byte TurboSHAKE domain used by Lean (`sem_vm.rs:1833-1847`; `SemVmBookDigest.lean:34-55`).
- The proof transcript absorbs the book digest, the active hash kind's domain and rounds, the public statement, and the trace shape (`sem_vm.rs:2359-2371`). `with_hash_kind` is the only post-load semantic override I found; its selected kind is therefore separately bound.
- Region WPRGs, costs, records, effects, port lists, public-table contents, root mode, and field systems are in the hashed bytes. Layout is derived from those decoded objects and the separately bound trace shape.
- Root mode selects one of four globally pinned Lean entry artifacts; plain/oblivious proof modes use different transcript protocols. I found no attacker-controlled selector that swaps an entry circuit without also changing the verifier implementation/protocol. The entry artifacts are part of the generic verifier implementation, not self-contained in a book digest.
- Test-only `skip_check("book")` is behind `cfg(test)`; non-test builds always bind the digest (`sem_vm.rs:3955-3975`).

The sole source-to-byte ambiguity I found is finding 1. It is enough to refute general `encodeSemBook` injectivity even though current tables are rectangular.

### Hosted circuits

- `HostedCircuit` excludes multiplication rows (`SemVmRegionsEmit.lean:1125-1128`). `opBlock` materializes the input words, allocates the remaining words, renames and appends every AND row, and exposes the declared output words (`:1919-1930`).
- Block effects are deliberately omitted from `SVB6` (`:3531-3533,3601-3602`), but the hosted relation is not omitted: its renamed rows and its output wiring are already in the compiled region WPRG. Rust's staged solver solves those rows; it does not need a separate runtime block effect.
- `sim_block`, `compile_refines`, `ReplyOk(.block ...)`, and `log_block_ok` connect satisfying region rows to the hosted circuit relation (`SemVmRefine.lean:1151-1207,1752-1764,1985-1986,2135-2148`). I found no path for a host to supply outputs without satisfying the embedded rows.
- For ChaCha, `chachaBlock_sound`, `chachaBlock_reply`, `chachaBlock_total`, and `chachaLane_block` establish the local block relation and its placement in an enabled lane (`SemVmChaCha.lean:106-162,269-282`). Although there is no theorem named “wrong expected ciphertext traps,” it follows from `compile_refines`: the unique reply is the proved ciphertext, the remaining source operations XOR/OR it with the expected words, `neZero` produces a true mask on any difference, and `trapIf` sets status 2. The known vector and flipped-output tooth reinforce that chain.

## Residual limits

- I did not run the existing tests or the proposed failing test on this shared desktop.
- I did not audit the cryptographic assumptions behind `verify_opening_sound`, the plan-table accounting, or the underlying Keccak/field implementations; I checked the connection of the program to those models.
- I did not prove the missing verifier-program simulations, and I found no concrete differential counterexample after the manual comparison described above.
