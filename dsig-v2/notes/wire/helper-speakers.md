# helper-speakers: who speaks the binary transcript format, what mirrors it, what is pinned to its bytes

Repository `/Users/ember/dev/dregg-winter-workshop`, branch `main`, working tree as of 2026-12-12 14:30 EST
(HEAD `1890cec1`). Read-only search; nothing built or run.

**The tree was being edited while I read it.** Uncommitted edits by other lanes touch
`dsig-v2/crates/dsig-field/src/keccak.rs` (+`DOMAIN_SEM_BOOK = 0x2F`), `dsig-v2/crates/dsig-slab/src/{binext_mul,word_ops}.rs`,
`panzk/crates/panzk-zkvm/src/{sem_vm,sem_vm_query_tests}.rs`, `panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean`,
`panzk/lean/ZkvmEmit.lean`, new `panzk/lean/PanZk/Zkvm/SemVmBookDigest.lean` and (empty, 0 bytes at 14:26)
`panzk/crates/panzk-zkvm/artifacts/sem_vm/book_digests.txt`. Line numbers below are the working tree's at the
time of the last extraction (14:30); in those files they move.

**How the counts were made.** A script extracted every call of `.absorb / .absorb_gf64 / .absorb_ext /
.absorb_digest / .absorb_digest32 / .absorb_field / .absorb_fp` ("absorb") and of `.challenge_ext(s) /
.challenge_gf64 / .challenge_index / .next_u64 / .challenge_fp / .challenge_bytes32 / .challenge(s)` ("chal") in
every Rust file under `dsig-v2/crates`, `panzk/crates`, `hfhss`, `dreggference` that names `BinTranscript` or
`dsig_field::Transcript`, dropping receivers that are an RNG, a raw `Sponge`, or a hasher (`rng`, `sponge`, `h`,
`kdf`, `s`, `sp`, `d`). "indirect" counts calls that absorb through a helper: `dsig_field::sumcheck::{verify_rounds,
verifier_round, prover_round, transcript_channel, prove_product, prove_multivariate}`, `hidden::verify_rounds /
verify_quad_rounds`, `Tx::send / send_pair / rounds`, `Algebra::recv`, `zk_sumcheck::{prove, verify}`,
`round_step`, `masked_prove`, and sheetpan's `TranscriptRecorder::absorb_*`. Counts are call sites in source
(tests in the same file included), not absorbs at run time. A file whose only receiver names are unusual is
undercounted; I did not find one.

Type column: `Bin` = uses `BinTranscript`; `Bin+inner` = also names `dsig_field::Transcript` (it unwraps with
`inner()/inner_mut()` or builds a prime-field transcript too); `prime` = `dsig_field::Transcript` only
(domain `dsig-v2/transcript`).

Flag columns are **script candidates**, then corrected by hand in section 1.4 for the files I read:
* `BYTES`: a raw `.absorb(label, data)` whose data is not a `u64::to_le_bytes()`, or a digest absorb.
* `VEC?`: a field-vector absorb whose argument is not an array literal. This is the candidate list for
  `VARLEN`; whether the length is fixed by earlier data needs the verifier's shape check (1.4).
* `SPONGE`: `.sponge()`, `.inner()`, `.inner_mut()`, or a `.clone()` of a transcript variable.
* `POW`: `find_pow_nonce`, or a label containing `pow`/`nonce`.
* `BIGABS?`: raw absorb of a descriptor, statement, layout, image or `to_bytes()` blob (size checked in 1.4).

## 1. The speakers

### 1.1 Shared code between the binary system and the prime-field systems

These are single definitions used by both sides; changing them in place changes the prime-field systems.

| shared item | definition | binary users | prime-field users |
|---|---|---|---|
| `Transcript` (framing, `refill`, `"squeeze"` re-absorb, 136-byte buffer) | `dsig-v2/crates/dsig-field/src/transcript.rs:22-210` | `BinTranscript(Transcript)` newtype, `dsig-v2/crates/dsig-binfield/src/transcript.rs:10`; every method forwards (lines 29-71) | `dsig-whir`, `dsig-piop`, `dsig-lattice-pcs`, `dsig-hypergraph`, `dsig-sidecar`, `dsig-dark-coord`, `dsig-certs`, `dsig-calltree`, `dsig-satkat`, `dsig-agg/src/guardrail_envelope.rs`, `panzk-zkvm/src/zkml_oracle.rs:313` |
| challenge sampling `FromXof::from_transcript` | trait `dsig-field/src/field.rs:150`; `BinExt` impl `dsig-binfield/src/ext.rs:2526-2530` (5 x `GF2_64`), `GF2_64` impl `dsig-binfield/src/gf64.rs:269` (`next_u64`) | all `challenge_ext/gf64` | `Fp`/`Ext5` impls `dsig-field/src/field.rs:193,243` |
| generic sum-check rounds on `&mut Transcript` | `dsig-field/src/sumcheck.rs:45 prover_round`, `:57 verifier_round`, `:73 verify_rounds`, `:344 transcript_channel`, `:358 prove_multivariate`, `:373 prove_product` | via `t.inner_mut()`: `dsig-slab/src/{binext_mul.rs:1248,1576; channel.rs:1342; circuit.rs:323,337; intmul.rs:1133; keccak.rs:391; pointer_link.rs:1139,1237,1282,1307; self_shout.rs:488,506,531,548,571,577,589,605; shout.rs:613,649,752,769}`, `dsig-twist/src/sumcheck.rs:16`, `dsig-sheetpan/src/{bshout.rs:338,369,421,431; fft_gkr.rs:504; ring_frob_gkr.rs:626; structured.rs:1383,2238; unified.rs:1554}`, `panzk-xorand/src/{lib.rs:978,1000; simd.rs:517,527}` | `dsig-piop`, `dsig-hypergraph`, `dsig-field/src/libra.rs:191-240` |
| proof-of-work nonce search with the framing header baked in (`len(label) | label | 8u64`) | `dsig-field/src/transcript.rs:148-200` (header at 153-156) | `dsig-binfield/src/pcs.rs:1840` (`binpcs/pow`), `dsig-binfield/examples/binpcs_plan_table.rs:194` | `dsig-whir/src/verifier.rs:96,577` (`whir/pow`) |
| off-transcript grind on a squeezed 4-word seed | `dsig-field/src/keccak/pow.rs:19 pow_state`, `:36 pow_ok`, `:97 grind_pow` | `dsig-binfield/src/zk_ligero.rs:1305,1395,2515`, `zk_basefold.rs:2601,3092,3694` | `dsig-sidecar/src/basefold.rs:912,1001` |
| 50-byte digest, node and leaf hash | `dsig-field/src/keccak.rs:856-857 DIGEST_BYTES/Digest`, `:928 hash_leaf`, `:936 hash_node` (100 of 136 bytes, domain byte at offset 100), `keccak/simd.rs:198 hash_nodes_batch` | `dsig-binfield/src/merkle.rs:3,16-33,134-150` (re-exports `MerkleTree`, `root_from_opening`) | `dsig-whir/src/merkle.rs:8-9` re-exports the same `Digest`, `MerkleTree`, `root_from_opening`; app-level trees in `panzk-zkvm` (`bushel_host.rs`, `layerless_spine.rs`, `mmr.rs`, ...), `dsig-sheetpan` (`sorted_gap_nft.rs`, `receipt_step.rs`), `dsig-agg`, `dsig-dark-coord`, `qsag` |
| 50-byte tree | `dsig-field/src/merkle.rs:44 MerkleTree`, `:142 root_from_opening`, `:22 hash_field_leaf` | BinPcs and the hiding openings | WHIR |

**Mixed transcripts (a prime-field or lattice protocol speaking on a `BinTranscript`'s inner `Transcript`).**
A binary-only format has to decide what these do:
* `dsig-slab/src/piop.rs:358,414`: `dsig_piop::prove_deferring / verify_deferring(..., t.inner_mut())`, and
  `Ext5` absorbs and challenges on the inner transcript at `:393-394, :456-457`.
* `dsig-ring-switch/src/seam.rs:116,170,200`: `verify_ring_switch / prove_ring_switch(..., t.inner_mut())`.
* `dsig-agg/src/symphony_tick.rs:1220`: `prove_ring_switch(..., t.inner_mut())`.
* `dsig-compress/src/wrap.rs:408,448,688,745`, `bridge.rs:555,573`, `labinius71.rs:2450,2520,2611,2765-2787,5262,5496,5738,5799,7459,7491,7584-7600`:
  the lattice wrap runs on `t.inner_mut()`; `labinius71.rs:2450,7459` clone the inner transcript per candidate
  nonce and write the chosen clone back (`*t.inner_mut() = chosen_tr`, `:2520,:7491`).


### 1.2 Totals per crate (script counts)

| crate | files (Bin / prime) | absorb | chal | indirect | BYTES | VEC? | SPONGE | POW | BIGABS? |
|---|---|---|---|---|---|---|---|---|---|
| dsig-v2/dsig-agg | 6 (Bin 5, prime 1) | 44 | 13 | 2 | 22 | 8 | 1 | 0 | 7 |
| dsig-v2/dsig-binfield | 14 (Bin 12, prime 2) | 149 | 101 | 0 | 40 | 46 | 5 | 12 | 13 |
| dsig-v2/dsig-certs | 2 (Bin 0, prime 2) | 4 | 1 | 0 | 1 | 0 | 2 | 0 | 0 |
| dsig-v2/dsig-sidecar | 4 (Bin 0, prime 4) | 27 | 10 | 0 | 23 | 0 | 0 | 2 | 2 |
| dsig-v2/dsig-compress | 7 (Bin 7, prime 0) | 131 | 43 | 0 | 96 | 11 | 31 | 2 | 34 |
| dsig-v2/dsig-dark-coord | 2 (Bin 0, prime 2) | 56 | 23 | 0 | 23 | 14 | 0 | 2 | 4 |
| dsig-v2/dsig-field | 4 (Bin 0, prime 4) | 22 | 19 | 18 | 11 | 8 | 1 | 2 | 1 |
| dsig-v2/dsig-hypergraph | 10 (Bin 0, prime 10) | 125 | 64 | 40 | 43 | 29 | 2 | 0 | 18 |
| dsig-v2/dsig-keccak-gkr | 6 (Bin 6, prime 0) | 32 | 22 | 6 | 7 | 14 | 0 | 0 | 1 |
| dsig-v2/dsig-lattice-pcs | 10 (Bin 0, prime 10) | 129 | 34 | 0 | 84 | 12 | 5 | 3 | 5 |
| dsig-v2/dsig-piop | 11 (Bin 0, prime 11) | 82 | 71 | 3 | 30 | 35 | 9 | 0 | 14 |
| dsig-v2/dsig-realcrypto | 1 (Bin 0, prime 1) | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| dsig-v2/dsig-ring-switch | 12 (Bin 7, prime 5) | 96 | 51 | 7 | 52 | 25 | 21 | 0 | 18 |
| dsig-v2/dsig-satkat | 1 (Bin 0, prime 1) | 7 | 1 | 0 | 2 | 3 | 0 | 0 | 0 |
| dsig-v2/dsig-sheetpan | 9 (Bin 9, prime 0) | 87 | 126 | 103 | 12 | 52 | 13 | 0 | 2 |
| dsig-v2/dsig-slab | 24 (Bin 24, prime 0) | 291 | 206 | 113 | 57 | 109 | 41 | 0 | 22 |
| dsig-v2/dsig-twist | 7 (Bin 7, prime 0) | 66 | 34 | 25 | 16 | 37 | 3 | 0 | 2 |
| dsig-v2/dsig-vulkan | 1 (Bin 1, prime 0) | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| dsig-v2/dsig-whir | 7 (Bin 0, prime 7) | 48 | 42 | 0 | 16 | 23 | 2 | 3 | 3 |
| dsig-v2/dsig-calltree | 1 (Bin 0, prime 1) | 4 | 0 | 0 | 4 | 0 | 1 | 0 | 1 |
| hfhss/hfhss-wire | 1 (Bin 0, prime 1) | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 |
| panzk/panzk-passkey | 1 (Bin 1, prime 0) | 4 | 1 | 2 | 1 | 0 | 0 | 0 | 0 |
| panzk/panzk-xorand | 3 (Bin 3, prime 0) | 25 | 16 | 10 | 4 | 13 | 4 | 0 | 1 |
| panzk/panzk-zkvm | 6 (Bin 5, prime 1) | 4 | 4 | 0 | 4 | 0 | 5 | 0 | 1 |

Crates with at least one `Bin` file: 87 `Bin` files; their crates total 929 absorb, 618 challenge and 268 indirect call sites (a crate's prime-field files are included in its row).

Files the search patterns hit that do **not** use `dsig_field::Transcript` or `BinTranscript` (own transcript type, raw `Sponge`, or the word only in a comment), left out of the table: `dsig-v2/crates/dsig-dark-coord/src/gr128_flow_fba.rs`, `dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs`, `dsig-v2/crates/dsig-solana-wire/src/slab.rs`, `hfhss/crates/dark-pouw/src/threshold_service.rs`, `hfhss/crates/hfhss-wire/src/erasure.rs`. Also left out: files whose `.absorb(` is on a raw `Sponge`/hasher (`dsig-agg/src/envelope.rs`, `dsig-dark-coord/src/{committee,dark_dispatch,poseidon2}.rs`, `dsig-field/src/{keccak,merkle,rng}.rs`, `dsig-whir/src/merkle.rs`, `dsig-realcrypto/src/mldsa65.rs`, `dsig-solana-wire/src/{prover,transcript}.rs`, `panzk-voleith/src/{lib,collab,ro,vole}.rs`) and files whose `next_u64` is an RNG. `panzk/crates/panzk-zkvm/src/sem_vm_transcript_tests.rs` is a mirror (section 2.2), not a speaker.

### 1.3 Per file (one row per file; `dsig-slab/src/*.rs` are the coprocessor verifiers, one row each)

Known miscounts in the rows below: a call `x.absorb(LABEL, t)` where `x` is a descriptor that takes the transcript
as an argument is counted as one absorb and shows up as a `BYTES` entry with data `t` (`dsig-slab/src/channel.rs:1248,1252,2323,2327`,
whose real absorbs are the six `u64`s at `:260-266`; `dsig-slab/src/twist.rs:566`; `dsig-twist/src/protocol.rs:176`).
`Bin+inner` rows mix calls on the wrapper and on the inner transcript. Test modules inside a source file are counted with it.

### dsig-v2/dsig-agg

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/batch.rs | Bin | 4 | 1 | 0 | **BYTES**(4): 81 50-byte digest b"envelope-binding"; 105 50-byte digest b"envelope-binding"; 135 50-byte digest b"root" … |
| src/guardrail_envelope.rs | prime | 8 | 1 | 0 | **BYTES**(3): 545 b"context" <- `context`; 551 b"tool" <- `&[terms.tool]`; 562 b"context" <- `context` / **VEC?**(3): 546 b"root" <- `root`; 547 b"nullifier" <- `nullifier` … |
| src/leanxmss.rs | Bin | 5 | 0 | 0 | **BYTES**(3): 407 50-byte digest b"anchor"; 410 b"claim" <- `&claim_bytes(c)`; 414 b"hint" <- `&h.to_bytes()` / **BIGABS?**(1): 414 b"hint" <- `&h.to_bytes()` |
| src/quasi.rs | Bin | 4 | 0 | 0 | **BYTES**(3): 728 b"quasi/committee" <- `&committee.digest()`; 729 b"quasi/statement" <- `statement`; 732 b"quasi/signers" <- `&bytes` / **BIGABS?**(2): 729 b"quasi/statement" <- `statement`; 732 b"quasi/signers" <- `&bytes` |
| src/symphony_tick.rs | Bin+inner | 13 | 4 | 2 | **BYTES**(7): 609 50-byte digest b"tick-statement"; 611 b"tick-hints" <- `hint_bytes`; 1066 b"commitment" <- `&c.bytes` … / **VEC?**(1): 1144 b"line" <- `q` / **SPONGE**(1): 1220 .inner_mut() / **BIGABS?**(3): 610 b"tick-hints" <- `&hint_bytes.len().to_le_bytes()`; 611 b"tick-hints" <- `hint_bytes`; 1072 b"eval" <- `&e.value.to_bytes()` |
| src/wiring.rs | Bin | 10 | 7 | 0 | **BYTES**(2): 643 b"wiring/lean-descriptor" <- `rel.pin()`; 648 PROTOCOL <- `&dsig_field::keccak::hash_leaf(&bytes)` / **VEC?**(4): 954 b"wiring/family-evals" <- `&family_evals`; 1037 b"wiring/hi-round" <- `&rp` … / **BIGABS?**(1): 648 PROTOCOL <- `&dsig_field::keccak::hash_leaf(&bytes)` |

### dsig-v2/dsig-binfield

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| examples/binpcs_plan_table.rs | Bin | 1 | 1 | 0 | **SPONGE**(1): 194 .inner() |
| src/ext.rs | prime | 0 | 1 | 0 |  |
| src/gf64.rs | prime | 0 | 1 | 0 |  |
| src/pcs.rs | Bin | 19 | 14 | 0 | **BYTES**(7): 1371 b"binpcs/params" <- `&params.descriptor()`; 1372 50-byte digest b"binpcs/root0"; 1868 b"binpcs/ext_pow" <- `&ext` … / **VEC?**(5): 1375 b"binpcs/point" <- `z`; 1898 b"binpcs/lanes" <- `&s_vec` … / **SPONGE**(2): 1840 .inner(); 2890 clone / **POW**(5): 1841 b"binpcs/pow"; 1868 b"binpcs/ext_pow"; 2206 b"binpcs/pow" … / **BIGABS?**(1): 1371 b"binpcs/params" <- `&params.descriptor()` |
| src/pcs_fiber_pads.rs | Bin | 2 | 3 | 0 | **VEC?**(2): 300 b"binpcs/lanes" <- `&proof.lane_evals[0]`; 305 b"binpcs/final" <- `&proof.final_coeffs` |
| src/transcript.rs | Bin+inner | 4 | 5 | 0 | **BYTES**(2): 29 label <- `data`; 44 50-byte digest label / **VEC?**(2): 34 label <- `values`; 39 label <- `values` |
| src/zk_basefold.rs | Bin+inner | 36 | 29 | 0 | **BYTES**(8): 2483 b"zkbf/params" <- `&params.descriptor()`; 2484 b"zkbf/root0" <- `commitment.root.as_bytes()`; 2591 b"zkbf/inner-root" <- `root.as_bytes()` … / **VEC?**(12): 2487 b"zkbf/point" <- `z`; 2578 b"zkbf/fold-sc" <- `msg` … / **POW**(3): 2602 b"zkbf/pow"; 3095 b"zkbf/pow"; 3697 b"zkbf/pow" / **BIGABS?**(2): 2483 b"zkbf/params" <- `&params.descriptor()`; 3150 b"zkbf-trace/params" <- `&params.descriptor()` |
| src/zk_bitpcs.rs | Bin | 5 | 1 | 0 | **BYTES**(2): 388 b"zkbitpcs/params" <- `&params.descriptor()`; 389 50-byte digest b"zkbitpcs/root" / **VEC?**(2): 371 b"zkbitpcs/lanes" <- `lanes`; 390 b"zkbitpcs/point" <- `z` / **BIGABS?**(1): 388 b"zkbitpcs/params" <- `&params.descriptor()` |
| src/zk_ligero.rs | Bin | 38 | 28 | 0 | **BYTES**(5): 1114 b"zkligero/params" <- `&params.descriptor()`; 1115 b"zkligero/root" <- `commitment.root_bytes()`; 1760 b"zktrace/params" <- `&params.descriptor()` … / **VEC?**(11): 1301 b"zkligero/z-blind" <- `&z_blind`; 1345 b"zkligero/weights" <- `weights` … / **POW**(3): 1306 b"zkligero/pow-nonce"; 1398 b"zkligero/pow-nonce"; 2516 b"zkligero/pow-nonce" / **BIGABS?**(4): 1114 b"zkligero/params" <- `&params.descriptor()`; 1115 b"zkligero/root" <- `commitment.root_bytes()`; 1760 b"zktrace/params" <- `&params.descriptor()` … |
| src/zk_ligero_salt_tests.rs | Bin | 6 | 4 | 0 | **VEC?**(2): 66 b"zkligero/weights" <- `weights`; 78 b"zkligero/z-blind" <- `&proof.z_blind` / **POW**(1): 80 b"zkligero/pow-nonce" |
| src/zk_pcs.rs | Bin | 17 | 7 | 0 | **BYTES**(9): 424 b"zkpcs/weight-ring" <- `&bytes`; 431 b"zkpcs/weight-eq" <- `&bytes`; 435 b"zkpcs/weight" <- `&bytes` … / **VEC?**(4): 632 b"zkpcs/fold-sc" <- `&msg`; 656 b"zkpcs/final" <- `&final_coeffs` … / **BIGABS?**(4): 424 b"zkpcs/weight-ring" <- `&bytes`; 431 b"zkpcs/weight-eq" <- `&bytes`; 435 b"zkpcs/weight" <- `&bytes` … |
| src/zk_sumcheck.rs | Bin | 16 | 6 | 0 | **BYTES**(4): 477 50-byte digest b"masks"; 509 50-byte digest b"masks"; 521 50-byte digest b"masks" … / **VEC?**(6): 233 label <- `&msg`; 241 b"zk-sumcheck/mask-evals" <- `&mask_evals` … |
| tests/zk_bitpcs.rs | Bin | 0 | 0 | 0 | **SPONGE**(2): 157 clone; 186 clone |
| tests/zk_pcs_weight_chosen_after_beta.rs | Bin | 5 | 1 | 0 | **BYTES**(3): 46 50-byte digest b"root"; 53 b"zkpcs/params" <- `&params.descriptor()`; 54 50-byte digest b"zkpcs/root" / **BIGABS?**(1): 53 b"zkpcs/params" <- `&params.descriptor()` |

### dsig-v2/dsig-certs

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/nfa_absence.rs | prime | 0 | 0 | 0 | **SPONGE**(2): 180 clone; 419 clone |
| src/tu_sos.rs | prime | 4 | 1 | 0 | **BYTES**(1): 665 label <- `&buf` |

### dsig-v2/dsig-sidecar

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/basefold.rs | prime | 6 | 5 | 0 | **BYTES**(4): 820 b"cbf/params" <- `&params.descriptor()`; 821 b"cbf/root" <- `&state.tree.root()`; 963 b"cbf/params" <- `&params.descriptor()` … / **POW**(2): 913 b"cbf/pow_nonce"; 1004 b"cbf/pow_nonce" / **BIGABS?**(2): 820 b"cbf/params" <- `&params.descriptor()`; 963 b"cbf/params" <- `&params.descriptor()` |
| src/ecdsa.rs | prime | 14 | 1 | 0 | **BYTES**(12): 1791 b"stmt/qx" <- `qx`; 1792 b"stmt/qy" <- `qy`; 1793 b"stmt/e" <- `e` … |
| src/fp256.rs | prime | 4 | 4 | 0 | **BYTES**(4): 1651 label <- `&stack[..vals.len() * 32]`; 1657 label <- `&buf`; 1762 label <- `&stack[..vals.len() * 64]` … |
| src/quad_gkr.rs | prime | 3 | 0 | 0 | **BYTES**(3): 1245 b"root" <- `&com.root`; 1256 b"root" <- `&com.root`; 1264 b"root" <- `&com.root` |

### dsig-v2/dsig-compress

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| examples/bench_wrap.rs | Bin | 6 | 5 | 0 | **BYTES**(1): 157 b"dsig-compress/params" <- `&params.descriptor()` / **SPONGE**(1): 185 .inner_mut() / **BIGABS?**(1): 157 b"dsig-compress/params" <- `&params.descriptor()` |
| src/bridge.rs | Bin+inner | 5 | 1 | 0 | **BYTES**(2): 553 b"dsig-compress/bridge-blinded" <- `&head`; 554 b"dsig-compress/bridge-counts" <- `&pack_blinded_counts(counts)` / **VEC?**(3): 337 b"dsig-compress/weight-point" <- `&self.r_u`; 338 b"dsig-compress/weight-eta" <- `&self.eta` … / **SPONGE**(2): 555 .inner_mut(); 573 .inner_mut() |
| src/labinius71.rs | Bin+inner | 98 | 29 | 0 | **BYTES**(77): 1078 LABEL_RS_LAMBDA <- `&[]`; 1104 LABEL_RS_ROUND <- `&pack_gf162_slice(&msg)`; 1121 LABEL_RS_FINAL <- `&pack_gf162_slice(&[final_val])` … / **VEC?**(8): 1077 LABEL_RS_S <- `&s_evals`; 1141 LABEL_RS_S <- `&proof.s_evals` … / **SPONGE**(17): 2450 .inner(); 2520 .inner_mut(); 2611 .inner_mut(); 2765 .inner_mut() … / **POW**(2): 2451 LABEL_ROW_FOLD_NONCE; 7460 LABEL_AGG_ROW_FOLD_NONCE / **BIGABS?**(23): 2115 LABEL_PARAMS <- `&params.descriptor()`; 2383 LABEL_OPEN <- `&params.descriptor()`; 2653 LABEL_PARAMS <- `&params.descriptor()` … |
| src/slab_circuit_slbz.rs | Bin | 2 | 0 | 0 | **BYTES**(2): 203 SLAB_CIRCUIT_SLBZ_DOMAIN <- `&[tier as u8]`; 280 SLAB_CIRCUIT_SLBZ_DOMAIN <- `&[tier as u8]` |
| src/wrap.rs | Bin | 14 | 0 | 0 | **BYTES**(12): 383 b"dsig-compress/params" <- `&params.descriptor()`; 431 b"dsig-compress/params" <- `&params.descriptor()`; 621 LABEL_SPINE_PARAMS <- `&params.descriptor()` … / **SPONGE**(5): 408 .inner_mut(); 448 .inner_mut(); 688 .inner_mut(); 745 .inner_mut() … / **BIGABS?**(8): 383 b"dsig-compress/params" <- `&params.descriptor()`; 431 b"dsig-compress/params" <- `&params.descriptor()`; 621 LABEL_SPINE_PARAMS <- `&params.descriptor()` … |
| tests/labinius71.rs | Bin+inner | 0 | 4 | 0 |  |
| tests/wrap.rs | Bin | 6 | 4 | 0 | **BYTES**(2): 205 b"dsig-compress/params" <- `&params.descriptor()`; 393 b"dsig-compress/params" <- `&params.descriptor()` / **SPONGE**(6): 227 .inner_mut(); 426 .inner_mut(); 448 .inner_mut(); 464 .inner_mut() … / **BIGABS?**(2): 205 b"dsig-compress/params" <- `&params.descriptor()`; 393 b"dsig-compress/params" <- `&params.descriptor()` |

### dsig-v2/dsig-dark-coord

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/dark_fba.rs | prime | 20 | 5 | 0 | **BYTES**(12): 267 &m.order <- ``; 1001 50-byte digest b"batch"; 2152 b"share-commitment" <- `digest.as_bytes()` … / **BIGABS?**(2): 2364 b"coin" <- `&self.joint_ext5_coin().to_bytes()`; 2536 b"coin" <- `&self.joint_ext5_coin().to_bytes()` |
| src/proof.rs | prime | 36 | 18 | 0 | **BYTES**(11): 635 50-byte digest b"statement"; 636 b"whir-desc" <- `&schedule_descriptor(&sched)`; 637 b"parties" <- `&[p.parties]` … / **VEC?**(14): 653 b"v_lro" <- `&p.v_lro`; 661 b"s00" <- `&p.s00` … / **POW**(2): 640 b"nonce"; 1224 b"nonce" / **BIGABS?**(2): 636 b"whir-desc" <- `&schedule_descriptor(&sched)`; 1220 b"whir-desc" <- `&schedule_descriptor(&sched)` |

### dsig-v2/dsig-field

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/field.rs | prime | 0 | 2 | 0 |  |
| src/libra.rs | prime | 5 | 3 | 5 | **VEC?**(3): 210 DEFAULT_ROUND_LABEL <- `&msg`; 217 b"sumcheck/libra-evals" <- `&mask_evals` … |
| src/sumcheck.rs | prime | 3 | 3 | 13 | **VEC?**(3): 51 label <- `&msg`; 67 label <- `msg` … |
| src/transcript.rs | prime | 14 | 11 | 0 | **BYTES**(11): 37 domain <- `protocol`; 60 label <- `&bytes`; 74 label <- `digest` … / **VEC?**(2): 65 label <- `values`; 70 label <- `values` / **SPONGE**(1): 241 clone / **POW**(2): 242 b"whir/pow"; 247 find_pow_nonce / **BIGABS?**(1): 60 label <- `&bytes` |

### dsig-v2/dsig-hypergraph

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| examples/bench.rs | prime | 1 | 2 | 0 | **VEC?**(1): 93 b"table" <- `&table` |
| src/chained_training.rs | prime | 17 | 3 | 0 | **BYTES**(12): 148 b"chain/link" <- `&cs.link.canonical_bytes()`; 151 b"chain/commitment" <- `&c.to_bytes()`; 154 b"chain/aux" <- `&c.to_bytes()` … / **VEC?**(1): 160 label <- `w` / **BIGABS?**(3): 151 b"chain/commitment" <- `&c.to_bytes()`; 154 b"chain/aux" <- `&c.to_bytes()`; 497 b"chain/carry" <- `&carry.to_bytes()` |
| src/kernel_receipt.rs | prime | 2 | 0 | 0 | **BYTES**(2): 152 b"kernel" <- `kernel`; 153 b"context" <- `context` |
| src/optic_adjoint.rs | prime | 24 | 14 | 10 | **BYTES**(6): 227 b"adjoint/graph" <- `&hg.canonical_bytes()`; 228 b"adjoint/commitment" <- `&commitment.to_bytes()`; 487 b"graph" <- `&hg.canonical_bytes()` … / **VEC?**(5): 229 b"adjoint/outputs" <- `outputs`; 591 b"adjoint-zk/outputs" <- `outputs` … / **BIGABS?**(3): 228 b"adjoint/commitment" <- `&commitment.to_bytes()`; 587 b"adjoint-zk/layout" <- `&layout.bytes()`; 589 b"adjoint-zk/commitment" <- `&c.to_bytes()` |
| src/optic_shout.rs | prime | 13 | 20 | 4 | **BYTES**(3): 225 b"optic-shout/graph" <- `&hg.canonical_bytes()`; 228 b"optic-shout/cut_comm" <- `&cut_comm.to_bytes()`; 230 b"optic-shout/shout_comm" <- `&sc.to_bytes()` / **VEC?**(2): 226 b"optic-shout/pub_in" <- `public_prefix`; 227 b"optic-shout/outputs" <- `outputs` / **BIGABS?**(2): 228 b"optic-shout/cut_comm" <- `&cut_comm.to_bytes()`; 230 b"optic-shout/shout_comm" <- `&sc.to_bytes()` |
| src/shout_lookup.rs | prime | 19 | 14 | 12 | **BYTES**(2): 147 b"shout/params" <- `&desc`; 150 b"shout/commitment" <- `&commitment.to_bytes()` / **VEC?**(12): 148 b"shout/table" <- `table`; 149 b"shout/values" <- `values` … / **SPONGE**(1): 273 clone / **BIGABS?**(1): 150 b"shout/commitment" <- `&commitment.to_bytes()` |
| src/ternary_bonsai.rs | prime | 40 | 9 | 12 | **BYTES**(13): 507 b"signs" <- `&sign_bytes`; 517 b"trit_masks" <- `&mask_bytes`; 580 b"bonsai-pub/layer" <- `layer_digest` … / **VEC?**(7): 508 b"scales" <- `&self.scales_g128`; 583 b"bonsai-pub/y" <- `&y` … / **BIGABS?**(6): 582 b"bonsai-pub/x_comm" <- `&x_commitment.to_bytes()`; 618 b"bonsai-pub/x_comm" <- `&proof.x_commitment.to_bytes()`; 749 b"bonsai-wit/x_comm" <- `&x_commitment.to_bytes()` … |
| src/veiled_region.rs | prime | 8 | 1 | 0 | **BYTES**(5): 508 b"program" <- `program`; 509 b"context" <- `context`; 511 b"pre" <- `&c.canonical_bytes()` … / **VEC?**(1): 698 b"umem-veil/link-value" <- `&[receipt.link_values[j]]` / **BIGABS?**(3): 508 b"program" <- `program`; 514 b"post" <- `&c.to_bytes()`; 517 b"carry" <- `&c.to_bytes()` |
| tests/chained_training.rs | prime | 1 | 1 | 2 |  |
| tests/reverse_ad_grad.rs | prime | 0 | 0 | 0 | **SPONGE**(1): 159 clone |

### dsig-v2/dsig-keccak-gkr

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/layer.rs | Bin | 8 | 6 | 0 | **VEC?**(7): 651 LABEL_PRODUCT <- `&product`; 716 LABEL_POSITION <- `&[h[0], h[2], h[3]]` … |
| src/power.rs | Bin | 0 | 1 | 0 |  |
| src/prover.rs | Bin | 6 | 2 | 0 | **BYTES**(3): 79 b"keccak-bin-gkr/params" <- `&[variant.tag(), log_instances as u8]`; 80 b"keccak-bin-gkr/statement-boundary" <- `boundary_statement`; 156 b"keccak-bin-gkr/target" <- `&[target.transcript_tag()]` / **VEC?**(2): 220 b"keccak-gkr/top" <- `&top`; 285 LABEL_INPUT_VALUES <- `&below` / **BIGABS?**(1): 80 b"keccak-bin-gkr/statement-boundary" <- `boundary_statement` |
| src/tests.rs | Bin | 0 | 2 | 0 |  |
| src/verifier.rs | Bin | 4 | 2 | 0 | **BYTES**(1): 209 b"keccak-bin-gkr/target" <- `&[target.transcript_tag()]` / **VEC?**(3): 93 b"keccak-gkr/top" <- `&proof.top`; 135 LABEL_INPUT_ROUND <- `c` … |
| src/zk.rs | Bin | 14 | 9 | 6 | **BYTES**(3): 1255 b"keccak-zk-batch/params" <- `&[variant.tag(), log_b as u8, table_vars as u8, `; 1256 50-byte digest b"keccak-zk-batch/table"; 1257 50-byte digest b"keccak-zk-batch/masks" / **VEC?**(2): 711 b"keccak-zk/finals" <- `&finals`; 887 b"keccak-zk/finals" <- `&lp.finals` |

### dsig-v2/dsig-lattice-pcs

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/fold_ring71.rs | prime | 29 | 3 | 0 | **BYTES**(26): 322 b"fold71/crs/a-hdr" <- `&hdr`; 330 b"fold71/crs/a" <- `&buf`; 451 b"fold71/plan" <- `&plan.transcript_bytes()` … / **BIGABS?**(1): 469 b"fold71/lane" <- `&bytes` |
| src/jl.rs | prime | 1 | 4 | 0 | **BYTES**(1): 174 b"lab/jl" <- `&round_label(rnd, rep)` |
| src/lnp_lite.rs | prime | 8 | 5 | 0 | **BYTES**(4): 915 label <- `&e.to_wire_bytes()`; 924 label <- `&buf`; 1326 LABEL_SHAPE <- `&shape.descriptor()` … / **VEC?**(2): 1337 LABEL_TAU <- `&cm.tau`; 1700 LABEL_TAU <- `&proof.tau` / **SPONGE**(3): 1332 clone; 1373 clone; 1461 clone / **BIGABS?**(2): 1326 LABEL_SHAPE <- `&shape.descriptor()`; 1698 LABEL_SHAPE <- `&shape.descriptor()` |
| src/outer_lab.rs | prime | 42 | 4 | 0 | **BYTES**(36): 496 domain <- `&buf`; 505 domain <- `&hdr`; 513 domain <- `&buf` … / **SPONGE**(1): 1560 clone / **POW**(1): 924 b"olab/fold-nonce" |
| src/pcs_tests.rs | prime | 13 | 0 | 0 | **VEC?**(1): 278 b"outerlab71/test-eq-point" <- `&self.point` |
| src/prover.rs | prime | 18 | 5 | 0 | **BYTES**(10): 67 b"outerlab71/params" <- `&params.transcript_descriptor()`; 68 b"outerlab71/kind" <- `&[kind.tag()]`; 69 b"outerlab71/root" <- `&root.to_wire_bytes()` … / **VEC?**(4): 70 b"outerlab71/point" <- `point`; 84 b"outerlab71/dense-weights" <- `self` … / **SPONGE**(1): 318 clone / **POW**(1): 319 b"outerlab71/row-fold-nonce" / **BIGABS?**(2): 67 b"outerlab71/params" <- `&params.transcript_descriptor()`; 98 b"outerlab71/params" <- `&params.transcript_descriptor()` |
| src/ring71.rs | prime | 4 | 10 | 0 | **BYTES**(4): 874 domain <- `label`; 945 domain <- `label`; 1011 b"ring71/uniform" <- `label` … |
| src/sumcheck.rs | prime | 4 | 2 | 0 | **VEC?**(3): 109 b"outerlab/sc_round" <- `&msg.0`; 111 b"outerlab/sc_p4" <- `&[evals[4]]` … |
| src/ternary_bonsai.rs | prime | 4 | 0 | 0 | **BYTES**(1): 411 b"bonsai-tiled/root" <- `&r.to_wire_bytes()` / **VEC?**(1): 413 b"bonsai-tiled/point" <- `full_point` |
| src/verifier.rs | prime | 6 | 1 | 0 | **BYTES**(2): 200 b"outerlab71/u_v" <- `&e.to_wire_bytes()`; 202 b"outerlab71/row-fold-nonce" <- `&[proof.row_fold_nonce]` / **VEC?**(1): 193 b"outerlab71/row_evals" <- `&proof.row_evals` / **POW**(1): 202 b"outerlab71/row-fold-nonce" |

### dsig-v2/dsig-piop

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/ir/loader/tests.rs | prime | 0 | 1 | 0 |  |
| src/logup.rs | prime | 0 | 6 | 0 |  |
| src/proof.rs | prime | 4 | 0 | 0 | **BYTES**(2): 49 label <- `bytes`; 90 label <- `&bytes` / **VEC?**(2): 42 label <- `values`; 80 label <- `&values` / **BIGABS?**(1): 90 label <- `&bytes` |
| src/protocol.rs | prime | 4 | 0 | 0 | **BYTES**(2): 211 LABEL_STATEMENT <- `desc.pin()`; 214 LABEL_DEFERRED <- `&list` / **VEC?**(2): 219 LABEL_PUBLIC <- `&cols[ti][ci]`; 232 LABEL_SECOND_PUBLIC <- `&cols[ti][ci]` |
| src/prover.rs | prime | 0 | 6 | 0 |  |
| src/sumcheck.rs | prime | 0 | 2 | 0 |  |
| src/verifier.rs | prime | 0 | 6 | 0 |  |
| src/zk.rs | prime | 42 | 22 | 0 | **BYTES**(16): 1872 LABEL_PHASE2_EXTERNAL <- `external`; 1939 LABEL_PHASE2_COMMIT <- `&commit.to_bytes()`; 2038 b"dsig-piop/zk/batch-commit" <- `&batch_commit.to_bytes()` … / **VEC?**(16): 1577 b"dsig-piop/zk/sc-round" <- `&msg`; 1589 b"dsig-piop/zk/libra-evals" <- `&mask_evals` … / **SPONGE**(8): 1770 clone; 2522 clone; 2556 clone; 2567 clone … / **BIGABS?**(8): 1939 LABEL_PHASE2_COMMIT <- `&commit.to_bytes()`; 2038 b"dsig-piop/zk/batch-commit" <- `&batch_commit.to_bytes()`; 2046 b"dsig-piop/zk/batch-rem-commit" <- `&rc.to_bytes()` … |
| src/zk/ring71_tail.rs | prime | 7 | 4 | 0 | **BYTES**(5): 168 b"dsig-piop/zk/ring71-tail-form/v1" <- `&self.binding_digest`; 235 b"dsig-piop/zk/ring71-tail/v1" <- `&[plan.outerlab.shape.num_vars as u8]`; 236 b"dsig-piop/zk/ring71-crs" <- `&plan.outerlab.transcript_descriptor()` … / **BIGABS?**(1): 236 b"dsig-piop/zk/ring71-crs" <- `&plan.outerlab.transcript_descriptor()` |
| src/zk/unified.rs | prime | 25 | 23 | 3 | **BYTES**(5): 641 b"dsig-piop/zk/psi-commit" <- `&comm.to_bytes()`; 1740 super::LABEL_OPEN_PAIR_PHASE2 <- `&[]`; 1830 b"dsig-piop/zk/batch-commit" <- `&proof.batch_commit.to_bytes()` … / **VEC?**(15): 1050 b"dsig-piop/zk/collapse-bus" <- `msg`; 1063 b"dsig-piop/zk/collapse-bus-y" <- `&factor_evals` … / **SPONGE**(1): 1739 clone / **BIGABS?**(4): 641 b"dsig-piop/zk/psi-commit" <- `&comm.to_bytes()`; 1830 b"dsig-piop/zk/batch-commit" <- `&proof.batch_commit.to_bytes()`; 1838 super::LABEL_PHASE2_COMMIT <- `&p2_open.commit.to_bytes()` … |
| tests/piop_zk_verifier_kat.rs | prime | 0 | 1 | 0 |  |

### dsig-v2/dsig-realcrypto

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/p256_link.rs | prime | 0 | 2 | 0 |  |

### dsig-v2/dsig-ring-switch

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| examples/bench_bitz_zk_components.rs | Bin | 0 | 0 | 2 |  |
| src/bitz_bridge.rs | Bin | 19 | 5 | 0 | **BYTES**(10): 508 b"bitz/params" <- `&params.descriptor()`; 511 b"bitz/claim" <- `&bytes`; 517 b"bitz/integers" <- `&bytes` … / **VEC?**(5): 540 label <- `&msg`; 574 label <- `&msg0` … / **BIGABS?**(3): 508 b"bitz/params" <- `&params.descriptor()`; 511 b"bitz/claim" <- `&bytes`; 517 b"bitz/integers" <- `&bytes` |
| src/bitz_bridge/zk.rs | Bin | 9 | 1 | 0 | **BYTES**(8): 386 b"bitz-zk/layout" <- `&layout.descriptor()`; 388 50-byte digest b"bitz-zk/root"; 465 b"bitz-zk/layout" <- `&layout.descriptor()` … / **VEC?**(1): 248 b"bitz-zk/bank-values" <- `&values` / **SPONGE**(3): 393 clone; 401 clone; 415 clone / **BIGABS?**(3): 386 b"bitz-zk/layout" <- `&layout.descriptor()`; 465 b"bitz-zk/layout" <- `&layout.descriptor()`; 835 b"bitz-zk/layout" <- `&layout.descriptor()` |
| src/bitz_bridge/zk_leaf.rs | Bin | 6 | 5 | 2 | **BYTES**(2): 186 b"bitz-zk-leaf/shape" <- `&d`; 1011 b"bitz-zk-leaf/shape" <- `&d` / **VEC?**(3): 188 b"bitz-zk-leaf/point" <- `&c.point`; 663 b"bitz-zk-leaf/values" <- `&values` … / **SPONGE**(1): 720 clone |
| src/bitz_gkr.rs | Bin | 26 | 18 | 2 | **BYTES**(13): 349 label <- `&[batch_vars as u8, prod_vars as u8]`; 424 label <- `&[batch_vars as u8, prod_vars as u8]`; 723 b"bitz-gkr-zk" <- `label` … / **VEC?**(10): 350 b"bitz-gkr/outputs" <- `&outputs`; 363 b"bitz-gkr/round" <- `&msg` … |
| src/libra.rs | prime | 3 | 1 | 1 | **VEC?**(3): 90 ROUND_LABEL <- `&msg`; 109 b"dsig-rs/libra-limbs" <- `&libra_limb_evals` … |
| src/prover.rs | prime | 5 | 9 | 0 | **BYTES**(1): 172 b"dsig-rs/aux-comm" <- `&aux_commit.to_bytes()` / **VEC?**(1): 334 b"dsig-rs/aux-evals" <- `&aux_evals` / **BIGABS?**(1): 172 b"dsig-rs/aux-comm" <- `&aux_commit.to_bytes()` |
| src/seam.rs | Bin | 7 | 1 | 0 | **BYTES**(5): 136 C_P_LABEL <- `&c_p.0.to_bytes()`; 142 C_BIN_LABEL <- `&[1]`; 143 C_BIN_LABEL <- `&bp.descriptor()` … / **SPONGE**(3): 116 .inner_mut(); 170 .inner_mut(); 200 .inner_mut() / **BIGABS?**(2): 136 C_P_LABEL <- `&c_p.0.to_bytes()`; 143 C_BIN_LABEL <- `&bp.descriptor()` |
| src/tables.rs | prime | 8 | 0 | 0 | **BYTES**(6): 199 b"dsig-rs/geom" <- `&gbytes`; 200 b"dsig-rs/b-whir" <- `&params.b_whir.descriptor()`; 201 b"dsig-rs/aux-whir" <- `&params.aux_whir.descriptor()` … / **VEC?**(1): 203 b"dsig-rs/r-p" <- `&claim.r_p` / **BIGABS?**(5): 199 b"dsig-rs/geom" <- `&gbytes`; 200 b"dsig-rs/b-whir" <- `&params.b_whir.descriptor()`; 201 b"dsig-rs/aux-whir" <- `&params.aux_whir.descriptor()` … |
| src/verifier.rs | prime | 5 | 9 | 0 | **BYTES**(1): 37 b"dsig-rs/aux-comm" <- `&proof.aux_commit.to_bytes()` / **VEC?**(1): 105 b"dsig-rs/aux-evals" <- `&proof.aux_blinded_evals` / **BIGABS?**(1): 37 b"dsig-rs/aux-comm" <- `&proof.aux_commit.to_bytes()` |
| tests/ring_switch.rs | prime | 1 | 0 | 0 | **BYTES**(1): 388 b"session" <- `b"replay-nonce"` |
| tests/seam.rs | Bin | 7 | 2 | 0 | **BYTES**(5): 224 b"dsig-rs-seam/c-p" <- `&c_p.0.to_bytes()`; 226 b"dsig-rs-seam/c-bin" <- `&[1]`; 227 b"dsig-rs-seam/c-bin" <- `&bp.descriptor()` … / **SPONGE**(14): 61 .inner_mut(); 83 .inner_mut(); 95 .inner_mut(); 264 .inner_mut() … / **BIGABS?**(3): 224 b"dsig-rs-seam/c-p" <- `&c_p.0.to_bytes()`; 227 b"dsig-rs-seam/c-bin" <- `&bp.descriptor()`; 245 b"dsig-rs-seam/c-p" <- `&c_p.0.to_bytes()` |

### dsig-v2/dsig-satkat

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/agg.rs | prime | 7 | 1 | 0 | **BYTES**(2): 203 b"context" <- `CONTEXT`; 209 b"tool" <- `&[t.public.terms.tool]` / **VEC?**(3): 204 b"root" <- `&t.public.root`; 205 b"nullifier" <- `&t.public.nullifier` … |

### dsig-v2/dsig-sheetpan

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/bshout.rs | Bin | 9 | 11 | 4 | **VEC?**(5): 303 LABEL_BS_K <- `&msg`; 341 LABEL_BS_PROD_FIN <- `&prod_finals` … / **SPONGE**(4): 338 .inner_mut(); 369 .inner_mut(); 421 .inner_mut(); 431 .inner_mut() |
| src/circuit_layout.rs | Bin | 0 | 4 | 84 |  |
| src/fft_gkr.rs | Bin | 18 | 14 | 1 | **BYTES**(1): 289 LABEL_FFT_BIND <- `&buf` / **VEC?**(9): 223 label <- `&msg`; 244 label <- `&msg` … / **SPONGE**(1): 504 .inner_mut() |
| src/gadgets.rs | Bin | 1 | 1 | 2 | **VEC?**(1): 2194 b"r" <- `&msg` / **SPONGE**(1): 2200 .inner_mut() |
| src/keccak_gkr.rs | Bin | 8 | 6 | 0 | **BYTES**(2): 701 b"keccak-bin-gkr/params" <- `&[1u8, log as u8]`; 702 b"keccak-bin-gkr/statement-boundary" <- `b"st"` / **VEC?**(6): 662 b"keccak-gkr/product" <- `&lp.product`; 671 b"keccak-gkr/pack" <- `c` … / **SPONGE**(3): 661 clone; 699 clone; 729 clone |
| src/ring_frob_gkr.rs | Bin | 8 | 8 | 1 | **VEC?**(5): 448 LABEL_RF_SC0_FIN <- `&sc0_fin`; 513 LABEL_RF_LAYER <- `&msg` … / **SPONGE**(1): 626 .inner_mut() |
| src/structured.rs | Bin | 21 | 28 | 2 | **BYTES**(3): 947 LABEL_SBE_BIND <- `&self.digest`; 1852 LABEL_SW_BIND <- `&self.digest`; 2494 LABEL_SL_BIND <- `&self.digest()` / **VEC?**(14): 347 label <- `&msg0`; 367 label <- `&msg` … / **SPONGE**(2): 1383 .inner_mut(); 2238 .inner_mut() |
| src/transcript_tape.rs | Bin+inner | 5 | 13 | 7 | **BYTES**(3): 2013 b"stmt" <- `&stmt`; 2020 50-byte digest b"root"; 2023 b"const" <- `b"hello-constant"` / **VEC?**(2): 1507 LABEL_REFILL_EVAL <- `&msg`; 2042 b"sc/round" <- `&msg` / **BIGABS?**(1): 2013 b"stmt" <- `&stmt` |
| src/unified.rs | Bin | 17 | 41 | 2 | **BYTES**(3): 640 LABEL_UNI_BIND <- `&derived_spec_digest`; 641 LABEL_UNI_VK <- `&self.vk_digest`; 646 LABEL_UNI_STMT <- `&stmt_bytes` / **VEC?**(10): 649 LABEL_UNI_PRIOR <- `z`; 699 label <- `&msg0` … / **SPONGE**(1): 1554 .inner_mut() / **BIGABS?**(1): 646 LABEL_UNI_STMT <- `&stmt_bytes` |

### dsig-v2/dsig-slab

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/adjacent_link.rs | Bin | 2 | 8 | 17 | **BYTES**(1): 400 LABEL <- `&bytes` / **BIGABS?**(1): 400 LABEL <- `&bytes` |
| src/aligned_link.rs | Bin | 3 | 2 | 0 | **BYTES**(1): 167 LABEL <- `&bytes` / **VEC?**(2): 210 LABEL_VALUES <- `&vals`; 242 LABEL_VALUES <- `&hp.vals` / **BIGABS?**(1): 167 LABEL <- `&bytes` |
| src/binext_mul.rs | Bin | 26 | 27 | 6 | **BYTES**(3): 1168 LABEL_PLAIN <- `&self.digest`; 1447 LABEL_SIMD <- `&self.digest`; 1825 LABEL_ZK <- `&self.digest` / **VEC?**(11): 930 label <- `&msg`; 960 label <- `&msg` … / **SPONGE**(2): 1248 .inner_mut(); 1576 .inner_mut() |
| src/channel.rs | Bin | 52 | 19 | 5 | **BYTES**(5): 1248 LABEL_CHANNEL <- `t`; 1252 LABEL_CHANNEL <- `t`; 2320 LABEL_ZK <- `&[u8::from(self.oblivious)]` … / **VEC?**(26): 484 label <- `&msg`; 506 label <- `&msg` … / **SPONGE**(3): 1342 .inner_mut(); 1419 clone; 2516 clone |
| src/circuit.rs | Bin | 9 | 2 | 4 | **BYTES**(3): 281 LABEL <- `&self.table.digest`; 470 LABEL <- `b"zk"`; 471 LABEL <- `&self.table.digest` / **VEC?**(4): 326 LABEL_FINAL <- `&finals`; 339 LABEL_FINAL <- `&proof.finals` … / **SPONGE**(2): 323 .inner_mut(); 337 .inner_mut() |
| src/claim_batch.rs | Bin | 6 | 2 | 0 | **BYTES**(1): 207 LABEL_HEAD <- `&head` / **VEC?**(2): 209 LABEL_POINT <- `z`; 249 LABEL_ROUND <- `&msg` |
| src/claim_batch/tests.rs | Bin | 1 | 7 | 0 | **VEC?**(1): 68 LABEL_FINAL <- `&[m[0]]` |
| src/gpu.rs | Bin | 0 | 1 | 0 |  |
| src/hidden.rs | Bin | 14 | 10 | 6 | **VEC?**(14): 90 label <- `sent`; 327 label <- `&sent` … / **SPONGE**(1): 536 clone |
| src/intmul.rs | Bin | 24 | 8 | 5 | **BYTES**(2): 925 LABEL_PLAIN <- `&[mode_tag, self.mode.log_n() as u8]`; 1320 LABEL <- `&[mode_tag, self.mode.log_n() as u8]` / **VEC?**(14): 968 label <- `&msg0`; 984 label <- `&msg` … / **SPONGE**(5): 1133 .inner_mut(); 1014 clone; 1023 clone; 1526 clone … |
| src/keccak.rs | Bin | 5 | 3 | 1 | **BYTES**(1): 279 LABEL_SPONGE <- `&[tag, self.msg_bytes as u8, self.domain_byte]` / **VEC?**(1): 334 LABEL_PAD_ROUND <- `&msg` / **SPONGE**(1): 391 .inner_mut() |
| src/keccak_in_place.rs | Bin | 3 | 0 | 0 | **BYTES**(1): 199 LABEL <- `&bytes` / **VEC?**(2): 287 LABEL_VALUES <- `&flat`; 329 LABEL_VALUES <- `flat` / **BIGABS?**(1): 199 LABEL <- `&bytes` |
| src/piop.rs | Bin | 2 | 0 | 0 | **BYTES**(2): 357 LABEL_MAP <- `&self.map.descriptor(desc)`; 413 LABEL_MAP <- `&self.map.descriptor(desc)` / **SPONGE**(6): 358 .inner_mut(); 393 .inner_mut(); 394 .inner_mut(); 414 .inner_mut() … / **BIGABS?**(2): 357 LABEL_MAP <- `&self.map.descriptor(desc)`; 413 LABEL_MAP <- `&self.map.descriptor(desc)` |
| src/pointer_link.rs | Bin | 11 | 9 | 8 | **BYTES**(1): 885 LABEL <- `&bytes` / **VEC?**(4): 1146 LABEL_INDEX_FINALS <- `&t_vals`; 1240 LABEL_ROW_FINALS <- `vals` … / **SPONGE**(4): 1139 .inner_mut(); 1237 .inner_mut(); 1282 .inner_mut(); 1307 .inner_mut() / **BIGABS?**(1): 885 LABEL <- `&bytes` |
| src/pointer_link/tests.rs | Bin+inner | 5 | 13 | 4 | **VEC?**(2): 583 LABEL_INDEX_FINALS <- `&t_vals`; 627 LABEL_ROW_FINALS <- `vals` / **SPONGE**(3): 580 .inner_mut(); 624 .inner_mut(); 534 clone |
| src/pointer_link_zk.rs | Bin | 5 | 10 | 4 | **BYTES**(1): 295 LABEL <- `&bytes` / **VEC?**(2): 892 LABEL_FINALS <- `&finals`; 934 LABEL_FINALS <- `&proof.finals` / **BIGABS?**(1): 295 LABEL <- `&bytes` |
| src/pointer_link_zk/tests.rs | Bin | 1 | 0 | 1 |  |
| src/self_shout.rs | Bin | 27 | 22 | 16 | **BYTES**(2): 334 LABEL <- `&[base, self.log_k as u8, self.log_n as u8, self`; 1244 LABEL_ZK <- `&[base_tag, self.log_k as u8, self.log_n as u8, ` / **VEC?**(8): 509 LABEL_PROD_FINALS <- `&prod_finals`; 534 LABEL_OH_FINALS <- `&finals` … / **SPONGE**(8): 488 .inner_mut(); 506 .inner_mut(); 531 .inner_mut(); 548 .inner_mut() … |
| src/shout.rs | Bin | 28 | 22 | 12 | **BYTES**(4): 532 LABEL_PLAIN <- `&self.table.digest`; 533 LABEL_PLAIN <- `&[base_tag, self.log_n as u8]`; 1023 LABEL <- `&self.table.digest` … / **VEC?**(10): 336 label <- `&msg`; 358 label <- `&msg` … / **SPONGE**(4): 613 .inner_mut(); 649 .inner_mut(); 752 .inner_mut(); 769 .inner_mut() |
| src/slab.rs | Bin | 7 | 0 | 0 | **BYTES**(5): 209 LABEL_LAYOUT <- `&layout.descriptor()`; 210 LABEL_LAYOUT <- `&[pcs_params.target.transcript_tag()]`; 211 b"dsig-spine/pcs-params" <- `&pcs_params.descriptor()` … / **BIGABS?**(3): 209 LABEL_LAYOUT <- `&layout.descriptor()`; 211 b"dsig-spine/pcs-params" <- `&pcs_params.descriptor()`; 212 LABEL_STATEMENT <- `statement` |
| src/twist.rs | Bin | 7 | 0 | 0 | **BYTES**(5): 158 LABEL <- `&bytes`; 333 LABEL <- `&bytes`; 460 LABEL <- `&bytes` … / **BIGABS?**(4): 158 LABEL <- `&bytes`; 333 LABEL <- `&bytes`; 460 LABEL <- `&bytes` … |
| src/wiring.rs | Bin | 18 | 9 | 2 | **BYTES**(5): 1426 LABEL <- `&bytes`; 1501 LABEL_COMPACT <- `&bytes`; 1992 LABEL_WORD_WIRING <- `&self.digest()` … / **VEC?**(2): 1801 LABEL_PARTS <- `&sums`; 1835 LABEL_PARTS <- `&sums` / **BIGABS?**(2): 1426 LABEL <- `&bytes`; 1501 LABEL_COMPACT <- `&bytes` |
| src/word_ops.rs | Bin | 13 | 26 | 22 | **BYTES**(4): 3934 LABEL_PLAIN <- `&self.digest`; 4189 LABEL_SIMD <- `&self.digest`; 4566 LABEL_RAGGED <- `&self.digest` … / **VEC?**(2): 5197 LABEL_FINALS <- `&finals`; 5260 LABEL_FINALS <- `&proof.finals` / **SPONGE**(1): 5870 .inner_mut() |
| src/zk.rs | Bin | 22 | 6 | 0 | **BYTES**(10): 1228 LABEL_STATEMENT <- `LABEL_PCS_MODE_COSET_BASEFOLD`; 1230 LABEL_STATEMENT <- `statement`; 1231 LABEL_STATEMENT <- `&layout.descriptor()` … / **VEC?**(2): 711 label <- `&msg`; 739 label <- `&msg` / **SPONGE**(1): 1272 clone / **BIGABS?**(6): 1230 LABEL_STATEMENT <- `statement`; 1231 LABEL_STATEMENT <- `&layout.descriptor()`; 1233 LABEL_ROOTS <- `&root_bytes` … |

### dsig-v2/dsig-twist

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/layout.rs | Bin | 1 | 0 | 0 | **BYTES**(1): 136 50-byte digest b"twist/commitment" |
| src/params.rs | Bin | 8 | 0 | 0 | **BYTES**(8): 262 b"twist/umem-boundary/init-tag" <- `&[self.init_root.tag()]`; 263 b"twist/umem-boundary/init-root" <- `self.init_root.as_bytes()`; 264 b"twist/umem-boundary/final-tag" <- `&[self.final_root.tag()]` … / **BIGABS?**(1): 351 b"twist/init-image" <- `&bytes` |
| src/protocol.rs | Bin | 24 | 13 | 7 | **BYTES**(2): 175 b"twist/params" <- `&params.descriptor()`; 176 t <- `` / **VEC?**(16): 698 b"twist/lane-evals" <- `&evals`; 791 b"twist/word-evals" <- `&word_evals` … / **BIGABS?**(1): 175 b"twist/params" <- `&params.descriptor()` |
| src/reference.rs | Bin | 10 | 3 | 2 | **VEC?**(7): 156 b"twist/word-evals" <- `&word_evals`; 157 b"twist/orth-lhs" <- `&orth_lhs` … |
| src/sumcheck.rs | Bin | 0 | 0 | 1 | **SPONGE**(1): 16 .inner_mut() |
| src/zk.rs | Bin | 22 | 16 | 15 | **BYTES**(4): 356 b"twist/variant" <- `b"zero-knowledge, one-bit digits"`; 1096 b"twist/variant" <- `b"zero-knowledge-continuation, one-bit digits"`; 1098 b"twist/final-committed" <- `&[final_root.tag()]` … / **VEC?**(14): 498 b"twist-zk/first-evals" <- `&first_evals`; 523 b"twist-zk/second-evals" <- `&[&wa_evals2[..], &[inc_eval2]].concat()` … / **SPONGE**(2): 474 clone; 555 clone |
| src/zk_tests.rs | Bin | 1 | 2 | 0 | **BYTES**(1): 181 b"twist/variant" <- `b"zero-knowledge, one-bit digits"` |

### dsig-v2/dsig-vulkan

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| examples/rdna2_dsig_bench.rs | Bin | 0 | 1 | 0 |  |

### dsig-v2/dsig-whir

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/gpu.rs | prime | 3 | 2 | 0 | **BYTES**(1): 204 50-byte digest b"whir/root" / **VEC?**(2): 208 b"whir/ood" <- `&rp.next_ood`; 231 b"whir/final" <- `&coef` |
| src/pair.rs | prime | 21 | 23 | 0 | **BYTES**(9): 474 b"whir/pair" <- `&params.schedule.descriptor()`; 596 50-byte digest b"whir/root"; 676 50-byte digest b"whir/root" … / **VEC?**(11): 599 b"whir/ood" <- `&next_ood`; 679 b"whir/ood" <- `&g_ood` … / **BIGABS?**(1): 474 b"whir/pair" <- `&params.schedule.descriptor()` |
| src/prover.rs | prime | 5 | 5 | 0 | **BYTES**(1): 461 50-byte digest b"whir/root" / **VEC?**(3): 339 b"whir/ood" <- `&ood`; 465 b"whir/ood" <- `&rp.next_ood` … |
| src/round0.rs | prime | 2 | 4 | 0 | **VEC?**(1): 249 b"whir/ood" <- `ood` |
| src/sumcheck.rs | prime | 1 | 1 | 0 | **VEC?**(1): 26 b"whir/sumcheck" <- `&msg` |
| src/verifier.rs | prime | 14 | 7 | 0 | **BYTES**(3): 26 b"whir/params" <- `&params.descriptor()`; 27 b"whir/commitment" <- `&commitment.to_bytes()`; 361 50-byte digest b"whir/root" / **VEC?**(5): 30 b"whir/claim-point" <- `z`; 315 b"whir/claim-point" <- `z` … / **SPONGE**(2): 570 clone; 584 clone / **POW**(3): 72 b"whir/pow"; 96 find_pow_nonce; 577 find_pow_nonce / **BIGABS?**(2): 26 b"whir/params" <- `&params.descriptor()`; 27 b"whir/commitment" <- `&commitment.to_bytes()` |
| tests/whir.rs | prime | 2 | 0 | 0 | **BYTES**(2): 20 b"context" <- `b"caller context"`; 274 b"context" <- `b"another context"` |

### dsig-v2/dsig-calltree

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/calltree.rs | prime | 4 | 0 | 0 | **BYTES**(4): 212 b"call-id" <- `call_id`; 213 b"signer" <- `&pk.to_bytes()`; 214 b"hop" <- `&[HOP_JSON]` … / **SPONGE**(1): 346 clone / **BIGABS?**(1): 213 b"signer" <- `&pk.to_bytes()` |

### hfhss/hfhss-wire

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/keccak.rs | prime | 1 | 0 | 0 | **BYTES**(1): 71 r <- `` |

### panzk/panzk-passkey

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/zk_passkey.rs | Bin | 4 | 1 | 2 | **BYTES**(1): 350 LINEAR_CO_LABEL <- `&self.link_challenge` |

### panzk/panzk-xorand

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/lib.rs | Bin | 10 | 7 | 2 | **BYTES**(1): 627 LABEL <- `self.circuit.digest()` / **VEC?**(6): 810 label <- `&msg0`; 828 label <- `&msg` … / **SPONGE**(2): 978 .inner_mut(); 1000 .inner_mut() |
| src/simd.rs | Bin | 8 | 5 | 2 | **BYTES**(2): 226 LABEL <- `self.circuit.digest()`; 236 LABEL <- `&bytes` / **VEC?**(4): 431 LABEL_OUTER <- `&msg0`; 468 LABEL_OUTER <- `&msg` … / **SPONGE**(2): 517 .inner_mut(); 527 .inner_mut() / **BIGABS?**(1): 236 LABEL <- `&bytes` |
| src/zk.rs | Bin | 7 | 4 | 6 | **BYTES**(1): 393 LABEL_ZK <- `self.circuit.digest()` / **VEC?**(3): 620 LABEL_FINALS <- `&finals`; 661 LABEL_FINALS <- `&proof.finals` … |

### panzk/panzk-zkvm

| file | type | absorb | chal | indirect | flags |
|---|---|---|---|---|---|
| src/bundle.rs | Bin | 0 | 1 | 0 |  |
| src/layerless_spine.rs | Bin | 0 | 1 | 0 |  |
| src/sem_vm.rs | Bin | 0 | 1 | 0 |  |
| src/sem_vm_query_tests.rs | Bin | 2 | 0 | 0 | **BYTES**(2): 221 b"moved" <- `&[]`; 227 b"moved" <- `&[]` / **SPONGE**(5): 180 .inner(); 230 .inner(); 182 clone; 229 clone … |
| src/sem_vm_transcript_tests.rs | prime | 0 | 1 | 0 |  |
| src/zkml_oracle.rs | Bin+inner | 2 | 0 | 0 | **BYTES**(2): 315 b"caveat" <- `caveat_digest`; 317 b"umem-boundary" <- `&b.to_bytes()` / **BIGABS?**(1): 317 b"umem-boundary" <- `&b.to_bytes()` |


### 1.4 Flags, corrected by hand where I read the code

**BYTES (data that is not a whole number of 64-bit words).** Kinds that occur, one site each:
* 50-byte digest via `absorb_digest`: `dsig-binfield/src/pcs.rs:1372` (`binpcs/root0`), `:2016,:2178` (`binpcs/inner_root`);
  `dsig-slab/src/slab.rs:213` (`LABEL_ROOT`); `dsig-binfield/src/zk_pcs.rs:529,648,734`; `zk_bitpcs.rs:389`;
  `dsig-keccak-gkr/src/zk.rs:1256-1257`; `dsig-ring-switch/src/bitz_bridge.rs:950,1068,1138,1148,1234,1308,1312`,
  `bitz_bridge/zk.rs:388,467,837`; `dsig-twist/src/layout.rs:136`; `dsig-agg/src/{batch.rs:81,105,135,170; leanxmss.rs:407; symphony_tick.rs:609,1316,1322}`.
* a root of profile-dependent width (32 bytes `Everyday80`, 50 bytes `Standard128`) as raw bytes:
  `dsig-binfield/src/zk_basefold.rs:2484,2591,3085,3151,3687` (`root.as_bytes()`, `ZkDigest::{D32,D50}` at `:1224`),
  `zk_ligero.rs:1115,1761` (`root_bytes()`, `LigeroRoot::{D32,D50}` at `:208-209`); `dsig-twist/src/params.rs:263,265,355`, `zk.rs:1099` (`root.as_bytes()` after a 1-byte tag at `:262,264,354,1098`).
* ASCII descriptor string followed by `u64`s (14 + 8k bytes): `BinPcsParams::descriptor`, `dsig-binfield/src/pcs.rs:468-480`
  (`b"dsig-binpcs/v3"` is 14 bytes), absorbed at `:1371`; the other descriptors are the same shape
  (`zk_basefold.rs:310,916`, `zk_ligero.rs:775,1552`, `zk_pcs.rs:116`, `zk_bitpcs.rs:73`, `dsig-twist/src/params.rs:186`,
  `dsig-slab/src/layout.rs:399-421`, which also embeds segment names and a 1-byte pad tag per axis at `:416`).
* single bytes and short byte tuples: `dsig-slab/src/slab.rs:210` (`[target.transcript_tag()]`), `zk.rs:1232,1535` (`[profile.id()]`),
  `channel.rs:2320` (`[u8::from(self.oblivious)]`), `intmul.rs:925,1320` (`[mode_tag, log_n as u8]`), `keccak.rs:279`
  (3 bytes), `shout.rs:533,1024` (2 bytes), `self_shout.rs:334,1244` (4 bytes), `dsig-keccak-gkr/src/prover.rs:79,156`,
  `verifier.rs:209`, `zk.rs:1255` (4+ bytes), `dsig-ring-switch/src/bitz_gkr.rs:349,424,724,843` (2 bytes),
  `seam.rs:142,146` (`[1]`, `[0]`), `dsig-compress/src/labinius71.rs:2765,7584` (`[row_fold_nonce]`, one byte).
* ASCII strings as data: `dsig-slab/src/circuit.rs:470`, `wiring.rs:2677,2707` (`b"zk"`); `zk.rs:1228,1531`
  (`LABEL_PCS_MODE_COSET_BASEFOLD`); `dsig-twist/src/zk.rs:356,1096`, `params.rs:345` (`b"zero"`);
  `dsig-ring-switch/src/bitz_gkr.rs:723,842` (the label itself absorbed as data).
* 32-byte digests of a program or table (word-aligned, listed because they are raw bytes): `dsig-slab/src/binext_mul.rs:1168,1447,1825`,
  `word_ops.rs:3934,4189,4566,4819`, `shout.rs:532,1023`, `wiring.rs:1992` (`[u8; 32]` at `binext_mul.rs:1131`, `shout.rs:81`, `wiring.rs:1967`); `circuit.rs:281,471` absorbs `self.table.digest` (width not checked); `panzk-xorand/src/{lib.rs:627, simd.rs:226, zk.rs:393}` (`&[u8; 32]`, `lib.rs:356`).
* caller byte strings: statement `dsig-slab/src/slab.rs:212`, `zk.rs:1230,1533`; `dsig-keccak-gkr/src/prover.rs:80`;
  external proof-of-work bytes `dsig-binfield/src/pcs.rs:1868,2219`; `to_bytes()` blobs `dsig-ring-switch/src/seam.rs:136`,
  `prover.rs:172`, `verifier.rs:37`, `tables.rs:202,207`; `dsig-slab/src/twist.rs:573`.
* `u64` lengths and indices as 8 bytes (word-aligned; the common case, not flagged): e.g. `pcs.rs:1373`, `channel.rs:260-266`.

**VARLEN.** What I verified:
* `binpcs`: the claim count is absorbed (`pcs.rs:1373`) after `claims.len() <= 1024` and `z.len() == params.bit_vars`
  are checked (`:1368`); every proof vector's length is checked against the parameters before any proof data is
  absorbed (`:2120-2127`: lanes = claims, `sumcheck = word_vars`, `inner_roots = stages - 1`, `fold_terms = total_folds`,
  `final_coeffs = 2^final_vars + 1`); a lane vector is `[BinExt; 64]` (`:951`). So no `binpcs/*` absorb needs its
  length prefix, **except** `binpcs/ext_pow` (`:1868`, `:2219`): bytes of any length from an external miner. Its
  only users are in `pcs.rs` itself (entry points `:1788-1808`, `:2094`; test `:2838-2930`).
* generic rounds: `dsig_field::sumcheck::verifier_round` refuses `msg.len() != degree` before absorbing
  (`dsig-field/src/sumcheck.rs:64-67`); `hidden::verify_rounds` likewise (`dsig-slab/src/hidden.rs:121,126`);
  `zk_sumcheck::verify` checks round count, mask count and each `msg.len() == d` (`dsig-binfield/src/zk_sumcheck.rs:251-263`).
* `dsig-twist`: `proof.shape_ok(params)` before the first absorb (`protocol.rs:1069`); but `round_step` passes
  `msg.len()` as the degree (`dsig-twist/src/sumcheck.rs:16`), so the shape check is the only bound there.
* **True variable length (the prefix is the only delimiter):** caller statements (`dsig-slab/src/slab.rs:212`,
  `zk.rs:1230,1533`, `dsig-keccak-gkr/src/prover.rs:80`, `dsig-agg/src/quasi.rs:729`), `binpcs/ext_pow`, the Twist
  initial image (`dsig-twist/src/params.rs:351`), hint and claim blobs in `dsig-agg` (`symphony_tick.rs:611,1066`,
  `leanxmss.rs:410,414`), `zk_pcs` weight encodings (`dsig-binfield/src/zk_pcs.rs:424,431,435`).
* Descriptor blobs that carry their own counts inside (self-delimiting without the outer prefix): layout
  (`dsig-slab/src/layout.rs:399-421`), link descriptors (`adjacent_link.rs:384-400`, `aligned_link.rs:157-167`,
  `keccak_in_place.rs:191-199`, `pointer_link.rs:874-885`), flat wiring (`wiring.rs:1415-1426`, counts first).
* Every other `VEC?` entry in the table is a candidate I did **not** trace to its shape check.

**SPONGE.**
* raw sponge state read: `panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs:180,230` (`t.inner().sponge()`, then
  `sp.state()`, `sp.pos()` into the verifier program's statement); the accessor is `Transcript::sponge`,
  `dsig-field/src/transcript.rs:42`.
* a mid-transcript state handed elsewhere: `SemVmProgram::binpcs_opening_input` returns the `BinTranscript` as
  `pcs::verify` starts from it (`panzk/crates/panzk-zkvm/src/sem_vm.rs:3309`); the external miner closure gets
  `&BinTranscript` before the query phase (`dsig-binfield/src/pcs.rs:1854-1875`); `find_pow_nonce` clones the sponge
  (`dsig-field/src/transcript.rs:153`).
* forks (clone, replay, compare) in non-test code: `dsig-slab/src/channel.rs:1419,2516`, `intmul.rs:1014,1023,1526,1550`,
  `zk.rs:1272`, `dsig-compress/src/wrap.rs:385`, `labinius71.rs:2450,7459`, `dsig-ring-switch/src/bitz_bridge/zk.rs:393,401,415`,
  `zk_leaf.rs:720`, `dsig-twist/src/zk.rs:474,555`.
* `inner_mut()` crossings into shared code: section 1.1.

**POW.**
* `binpcs/pow`: prover `dsig-binfield/src/pcs.rs:1840-1845` (`find_pow_nonce`, absorb nonce, one `next_u64`, low bits zero);
  verifier `:2206-2210`; external `binpcs/ext_pow` `:1868-1872`, `:2219-2223`.
* hiding openings: four `next_u64` as a seed, grind off-transcript, then absorb the nonce: `zk_basefold.rs:2600-2602`
  (`zkbf/pow`), verifier `:3091-3095`, `:3693-3697`; `zk_ligero.rs:656` (`squeeze_pow_seed`), `:1305-1306`, `:1395-1398` (`zkligero/pow-nonce`).
* a rejection-sampled one-byte nonce chosen among candidate transcripts: `dsig-compress/src/labinius71.rs:2449-2520`, `:7459-7491`, verifier `:2765`, `:7584`.
* in-circuit: sheetpan carries `pow_nonce` and the squeezed word (`dsig-sheetpan/src/circuit.rs:2487-2488`); the Lean
  program checks the grinding word's low bits (`panzk/lean/PanZk/Zkvm/SemVmTranscript.lean:31-32`, `txEvents` `:129-132`).

**BIGABS (one absorb that can exceed about 1 KB).** No size is stated in the code for any of these; the formula is what I can give.
* **Program description in the statement.** At HEAD, `SemVmProgram::statement_bytes` (`git show HEAD:panzk/crates/panzk-zkvm/src/sem_vm.rs`, `:2340-2366`)
  concatenates, per region, `to_wprg_bytes()` and the field system's `to_bytes()`, and the result is one
  `t.absorb(LABEL_STATEMENT, statement)` (`dsig-slab/src/slab.rs:212`). In the working tree another lane has replaced
  that with a 32-byte book digest (`sem_vm.rs:2367-2375`, `book_tag` `:1501`; uncommitted). For scale, the emitted
  books are 0.8 KB to 2.3 MB (section 3.2).
* Twist initial memory image: `8 * words.len()` bytes, `dsig-twist/src/params.rs:346-351`.
* Flat wiring constraints: `16 + 16*|equal| + 9*|fixed|` bytes, `dsig-slab/src/wiring.rs:1415-1426` (also the only
  site that mixes `u64`s with single bytes inside one blob, `:1424`); compact form `:1501`.
* Link descriptors, 8 bytes per described word: `dsig-slab/src/adjacent_link.rs:400`, `aligned_link.rs:167`,
  `keccak_in_place.rs:199`, `pointer_link.rs:885`, `pointer_link_zk.rs:295`; Twist coprocessor `twist.rs:158,333,460`.
* Layout descriptor: `20 + 16 + sum(24 + name)` bytes plus tiling, `dsig-slab/src/layout.rs:399-421`, absorbed at
  `slab.rs:209`, `zk.rs:1231,1534`, `dsig-ring-switch/src/bitz_bridge/zk.rs:386,465,835`.
* Roots of all hiding commitments in one blob: `dsig-slab/src/zk.rs:1233,1536` (`LABEL_ROOTS`).
* `dsig-agg`: `symphony_tick.rs:611` (`hint_bytes`), `quasi.rs:732` (signer list), `leanxmss.rs:410,414`.
* `dsig-sheetpan/src/unified.rs:640-646`: spec digest, 50-byte `vk_digest`, 130-byte statement (`stmt.rs:15`): small.
* Field-vector absorbs that are large: `binpcs/final` is `2^final_vars + 1` elements (`pcs.rs:2024,2181`; up to 4097
  by the decoder's limit, `dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean:207`), `binpcs/lanes` is 64 elements = 2,560 bytes per claim (`pcs.rs:1898,2131`).

### 1.5 Round loops (a round message absorbed, then a challenge drawn)

Sizes in field elements; a `GF(2^320)` element is 5 words, so 3 elements = 15 words fit in 16 and 4 do not.
"degree d" below means the message is `encode_round_evals` of `d + 1` values, i.e. `d` elements
(`dsig-field/src/sumcheck.rs:24-30`).

| file:line | loop / label | elements per message | challenges per round |
|---|---|---|---|
| `dsig-binfield/src/pcs.rs:1601-1607` (`sumcheck_challenge`), verifier Lean `tailRound` | `binpcs/sumcheck` tail rounds (`final_vars` of them) | 2 | 1 ext |
| `dsig-binfield/src/pcs.rs:1611-1619` (`fold_challenge`) | fold rounds: `binpcs/sumcheck` then `binpcs/fold_terms`, **two absorbs** | 2 + 2 | 2 ext (`alpha`, `beta`) |
| `dsig-binfield/src/pcs.rs:1898-1903`, `:2131-2140` | `binpcs/lanes` once per claim, then `eta`, `alpha` | 64 per claim | 2 ext (once) |
| `dsig-binfield/src/pcs.rs:2041`, `:2233` | query indices | none | `queries` words (`challenge_index`), after `binpcs/final` and the PoW word |
| `dsig-binfield/src/zk_pcs.rs:625-633`, `:727-728` | `zkpcs/fold-sc` | 2 | 1 |
| `dsig-binfield/src/zk_basefold.rs:2575-2579`, `:3080-3081`, `:3682-3683` | `zkbf/fold-sc` (`&[BinExt; 2]`) | 2 | 1 |
| `dsig-binfield/src/zk_basefold.rs:2773-2775`, `:3066-3067`, `:3550-3553`, `:3667-3668` | `u-trace` (`absorb_gf64`) then `challenge_exts(320)` | `u_trace.len()` base words | 320 ext = 1600 words in one draw |
| `dsig-binfield/src/zk_ligero.rs:1207-1208`, `:1246-1247`, `:1379-1380`, `:2479-2480` | `zkligero/row-sc` | 2 | 1 |
| `dsig-binfield/src/zk_ligero.rs:2057-2058`, `:2106-2107` | `zktrace/u` then `challenge_exts(320)` | `u_trace.len()` base words | 320 ext |
| `dsig-binfield/src/zk_sumcheck.rs:228-238`, `:260-270` | masked sum-check, caller's label | `d` per round, `d` from the caller's `degrees` | 1 |
| `dsig-binfield/src/zk_bitpcs.rs:371-372` | `zkbitpcs/lanes` | `lanes.len()` | 1 |
| `dsig-field/src/sumcheck.rs:57-69`, `:73-90`, `:344-353` | shared `verifier_round / verify_rounds / transcript_channel` | `degree` (argument) | 1 |
| `dsig-slab/src/hidden.rs:129-130` (`verify_rounds`), `:154-155` (`verify_quad_rounds`), `:327,343` (`Tx::send`, `Tx::rounds`) | slab's mode-generic rounds | `degree`; quad = 2 | 1 |
| `dsig-slab/src/adjacent_link.rs:623,826` / `:649,835` | `LABEL_SHIFT` / `LABEL_LANE` | 3 / 2 | 1 |
| `dsig-slab/src/binext_mul.rs:930`; `:1248`, `:1576` | outer rounds (`LABEL_PLAIN_OUTER`, `LABEL_SIMD_OUTER`) | 3 | 1 |
| `dsig-slab/src/binext_mul.rs:960,1005,1021,1043` | inner pair rounds | 2 | 1 |
| `dsig-slab/src/channel.rs:484,506` | pair rounds | 2 | 1 |
| `dsig-slab/src/channel.rs:872,944,1047,1056` then `:958,1065` | ragged grand product: round, then `children` | 2 per round; children vector per layer | 1, and 1 after children |
| `dsig-slab/src/channel.rs:1287`, `:1342` | `LABEL_LEAF_SC` | 3 | 1 |
| `dsig-slab/src/circuit.rs:323,337` | `LABEL_ROUND`, `DEGREE = 4` (`:40`) | 4 (20 words) | 1 |
| `dsig-slab/src/claim_batch.rs:247-250` | `LABEL_ROUND` | 2 | 1 |
| `dsig-slab/src/intmul.rs:968,984` / `:1066,1133` / `:1169` | pair / `LABEL_PLAIN_BILIN` / `LABEL_PLAIN_LINEAR` | 2 / 3 / per `proof.linear` entry | 1 |
| `dsig-slab/src/keccak.rs:334`, `:391` | `LABEL_PAD_ROUND` | 2 | 1 |
| `dsig-slab/src/pointer_link.rs:1027,1051` / `:1139,1282` / `:1237,1307` | `LABEL_BATCH` / `LABEL_INDEX` / `LABEL_ROW` | 2 / 2 / `row_degree() = max(widths + 2, 3)` (`:926-928`) | 1 |
| `dsig-slab/src/self_shout.rs:488,571` / `:506,577` / `:531,589` / `:548,605` | `LABEL_K` / `LABEL_PROD` / `LABEL_OH` / `LABEL_LIN` | 2 / `d + 1` (digits + 1) / 3 / 2 | 1 |
| `dsig-slab/src/shout.rs:336,358` / `:613,752` / `:649,769` | pair / `LABEL_PLAIN_PROD` / `LABEL_PLAIN_OH` | 2 / `d + 1` / 3 | 1 |
| `dsig-slab/src/wiring.rs:1716,1843`, `:2058,2104,2132` | `LABEL_ROUND`, `LABEL_WORD_WIRING_ROUND` | 2 | 1 |
| `dsig-slab/src/word_ops.rs:3634,3679` / `:3716,3758,3773,3818` | outer (`tx.send`) / inner (`send_pair`, `verify_quad_rounds`) | 3 / 2 | 1 |
| `dsig-slab/src/word_ops.rs:4038,4295,4693` | `LABEL_{PLAIN,SIMD,RAGGED}_OUTER` | 3 | 1 |
| `dsig-slab/src/zk.rs:705-712`, `:739-740` | slab's masked sum-check | 2 | 1 |
| `dsig-keccak-gkr/src/layer.rs:634-635`, `:756-757` | `LABEL_PACK` | 2 | 1 |
| `dsig-keccak-gkr/src/layer.rs:716-717`, `:766-767` | `LABEL_POSITION` | 3 | 1 |
| `dsig-keccak-gkr/src/prover.rs:273-274`, `verifier.rs:135-136` | `LABEL_INPUT_ROUND` | 2 | 1 |
| `dsig-keccak-gkr/src/zk.rs:708,884` | `keccak-zk/main`, degrees `zk_main_degrees` (`:41-44`) | 3, last round 5 (25 words) | 1 |
| `dsig-keccak-gkr/src/zk.rs:759,927` | `keccak-zk/wire`, `zk_wiring_degrees` (`:48-50`) | 2, last round 3 | 1 |
| `dsig-keccak-gkr/src/zk.rs:1424,1574` | `keccak-zk-batch/sc` (`vec![2; table_vars]`, `:1327`) | 2 | 1 |
| `dsig-twist/src/protocol.rs:691,1145` | `twist/lane-round` | 2 | 1 |
| `dsig-twist/src/protocol.rs:897,960,1088` | `twist/main-round`: address rounds `address_round_degree()` = 2 or 3, cycle rounds `d + 2` (`params.rs:170-177`) | 2 or 3; `d + 2` | 1 |
| `dsig-twist/src/protocol.rs:1019,1123` | `twist/cycle-round`, `second_round_degree()` = `d + 2` or `max(d + 2, 3)` (`params.rs:180-182`) | `d + 2` | 1 |
| `dsig-twist/src/zk.rs:476,517,557,607,636,649` | masked: `mask_degrees` (`:136-143`) | first: 2 then `d + 2`; second: `d + 2`, last `d + 3`; lanes: 2 | 1 |
| `dsig-ring-switch/src/bitz_gkr.rs:360-365`, `:433-435` | `bitz-gkr/round` | 3 | 1, then 1 after `bitz-gkr/children` (`:371-372`) |
| `dsig-ring-switch/src/bitz_gkr.rs:736,852` | `bitz-gkr-zk/round`, `zk_layer_degrees` (`:474-477`) | 3, last round 5 | 1 |
| `dsig-ring-switch/src/bitz_bridge.rs:540-541`, `:574-575`, `:604-605` | degree-2 `(c0, c2)` | 2 | 1 |
| `dsig-ring-switch/src/bitz_bridge/zk_leaf.rs:652,743` | `bitz-zk-leaf/round`, `vec![2; n + 1]` (`:124-125`) | 2 | 1 |
| `dsig-ring-switch/src/libra.rs:90`, `prover.rs`, `verifier.rs` | prime-field (`Ext5`) ring switch on the inner transcript | not sized | 1 |
| `dsig-agg/src/wiring.rs:944,975,1037,1060` | `wiring/hi-round`, `wiring/lo-round` | 2 | 1 |
| `panzk-xorand/src/lib.rs:810,828`; `simd.rs:431,468`; verifier `lib.rs:978`, `simd.rs:517` | outer degree 3 | 3 | 1 |
| `panzk-xorand/src/lib.rs:874,909`; verifier `lib.rs:1000`, `simd.rs:527` | inner degree 2 | 2 | 1 |
| `dsig-sheetpan/src/bshout.rs:303` / `:338,421` / `:369,431` | `LABEL_BS_K` / `LABEL_BS_PROD` / `LABEL_BS_OH` | 2 / `d + 1` (the gadget is degree 8, `gadgets.rs:4`) / 3 | 1 |
| `dsig-sheetpan/src/fft_gkr.rs:223,244` / `:401,504` / `:849,913` | pair / `LABEL_FFT_LAYER` / `LABEL_R4FFT_LAYER` (`deg4_evals_to_monomial_c0234`) | 2 / 3 / 4 | 1 |
| `dsig-sheetpan/src/ring_frob_gkr.rs:427` / `:513,626` | `LABEL_RF_SC0` / `LABEL_RF_LAYER` | 2 / 3 | 1 |
| `dsig-sheetpan/src/structured.rs:347,367,389` / `:1185,1383,2050,2124,2238` / `:2591,2635` | pair / outer / `LABEL_SL_ROUND` | 2 / 3 / 2 | 1 |
| `dsig-sheetpan/src/unified.rs:699,726` / `:988,1094,1554` | pair / `LABEL_UNI_OUTER` | 2 / 3 | 1 |

Messages over 16 words in the binary system, from the rows above: the `binpcs` fold round (4 elements over two absorbs),
`circuit.rs` (4), the shout product rounds (`d + 1`; sheetpan's in-circuit chains are built for degree 8 and 9,
`dsig-sheetpan/src/gadgets.rs:4-5`), `pointer_link` rows when `widths >= 2`, Twist cycle rounds (`d + 2`, `d + 3`), the
last round of the masked Keccak and bitz GKR layers (5), `LABEL_R4FFT_LAYER` (4), and every non-round absorb of
finals, lanes, children and the final polynomial.

## 2. Mirrors of the transcript and of the 50-byte node hash that are not the Rust `Transcript`

Line estimates are mine, marked "est.".

### 2.1 Lean

| file:line | what it mirrors | framing-only lines (est.) |
|---|---|---|
| `dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean:89-136` `structure Transcript`, `absorbRaw :96`, `absorb :101`, `refill :106`, `nextU64 :111`, `challengeExt :116`, `challengeIndex :125`, `new :131` | the duplex: `len(label) | label | len(data) | data` with 8-byte LE lengths (`:101-102`), the `0x1C`/`0x80` padded copy and the `"squeeze" | block` re-absorb (`:106-108`), the 136-byte buffer, `dsig-v2/bin-transcript` domain (`:132`) | about 45 of 882 |
| same file `:565-625` `bindStatement`, `foldRound :580`, `tailRound :590`, `foldStages :596`, `sampleQueries :604`, `coins :612` | every `binpcs/*` label string and the absorb order | about 20 label uses; the order itself is protocol, not framing |
| same file `:427-429` `hashLeafGf`, `hashLeafExt`, `hashNode` | `TurboSHAKE256(.., 0x1A, 50)` leaves, `TurboSHAKE256(l ++ r, 0x1B, 50)` node | 3 |
| same file `:158-216` `Dec`, `opening :193`, `decodeProof :201` | `BinPcsProof::from_bytes`: `u32` counts, 40-byte elements, 50-byte roots and siblings (`take 50` at `:196`, `:206`), 12-byte `BPOW` trailer | proof wire format, about 60; 3 lines name 50 |
| same file `:228-239` `descriptor`, `rowOf` | `BinPcsParams::descriptor` and its byte offsets (`drop 14`, `drop 46`) | 12 |
| `dsig-v2/lean/Dsig/Spine/BinPcsVerifyEval.lean` (1171 lines) | nothing of the framing: no `absorb`, `squeeze`, `hashNode`, 50 or 136 in it (grep) | 0 |
| `dsig-v2/lean/Dsig/Spine/BinPcsVerifySound.lean:66` | names `hashNode` only as the Merkle-collision event | 0 |
| `dsig-v2/lean/Dsig/Spine/BinPcsVerifyKat.lean` (`parse :59`, `run :68`, `abstractAccepts :89`, `kats_BinPcsVerifyKat :161`) | parses the KAT lines and runs `verifyDescriptor` from `Transcript.new c.proto`; holds no bytes | 0 (re-run, not rewritten) |
| `dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean` (2.8 MB, 62 lines) | generated proof, root and descriptor bytes | all of it is data (section 3.1) |
| `dsig-v2/lean/Dsig/Emit/TurboShake.lean:13,118,126,137` `keccakRate = 136`, `absorbByteList`, `squeezeByteList`, `turboShake256List` | the byte-at-a-time sponge both Lean transcripts are built on | the format-independent permutation is `:15-90`; byte absorb and squeeze about 30 |
| `dsig-v2/lean/Dsig/Spine/SheetpanIvcBridge.lean:78-150` `encodeFramed :80`, `encodeFramed_inj :96`, `FramedXofCollision :108`, `framed_xof_binding_or_collision :119`, `unframed_concat_allows_boundary_ambiguity :130` | the length-prefixed framing as a theorem (injectivity), cited to `transcript_tape.rs` | about 70 of 229, all of it about the prefix |
| `panzk/lean/PanZk/Zkvm/SemVmTranscript.lean` (732 lines): `SB :53`, `Ev :60`, `absD :66`, `absC :70`, `TxStart :86`, `txEvents :95`, `txStream :140`, `txLanes :158`, `template :209`, `txPlan :263`, `txSrc :288`, `txBook :484`, `encodeTxPlan :497`, `emitTxArtifacts :519`, section 5 `:539-729` (`absorb_noperm :616`, `absorb_block :680`, `refill_copy :708`) | the whole byte stream `S` of `coins` for a plan row: which bytes are label and length constants, which are data, where each refill lands; one lane per 136-byte chunk; `"squeeze"` plus 136 bytes per refill (`:144`); the refill's block absorbed at byte offset `p + 7` with three conditional shifts (`:27-30`); resumed start at a byte position (`TxStart.resume`, `:86-89`, `:97-98`); 50-byte root and inner roots as `absD .. 50` (`:99`, `:124`) | sections 1, 2 and 5, about 410 of 732; the per-lane 95-word templates of section 3 are constants of the framing too |
| `panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean`: `labelData :87`, `chalPos :94`, `spongeState :179`, `spongeWords :208`, `nodeHash :216`, `streamWords :229`, `streamDigest :244`, `streamExt :252`, `rawWords :571`, `shiftWords :580`, `streamAt :590`, `residues :818`, `stmtBytes :1179`, `stmtDigest :1185`, `stmtWords :1197` | reads roots, claims, round messages and challenges out of the stream at compile-time byte offsets, shifting words by `p mod 8` (`:229-243`); 50-byte digest as seven words with the seventh masked to two bytes (`:208-213`, `:244-249`); node hash block (`:216-227`: domain constant `0x1B00000000` in word 12, `0x80` in word 16); challenge words at `refills[k] + 7 + 8 w` (`:93`); statement digest over `pre ++ root ++ six zero bytes ++ claims` (`:1179-1187`) | about 110 of 1854 |
| `panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean:3346` `digest50BlockWord`, `digest50ClimbBook` after it (to about `:3410`) | the 100-byte `left50 | right50` node block as 13 words (`r >> 48 | r << 16`), domain at byte 100, `0x80` at byte 135 | about 65 |
| `panzk/lean/PanZk/Zkvm/SortedGapNftSlabEmit.lean:771` `nodeHash`, `:951-952` (`gapBridgeCircuit 0x1A`, `0x1B`); `panzk/lean/PanZk/Authmesh/OnionStampSlabEmit.lean:153`, `CapFoldSlabEmit.lean:271`, `panzk/lean/PanZk/Bushel/PrefixSpineSlabEmit.lean:125` | application Merkle trees over the same node hash, in emitted circuits | not sized; they follow `hash_node`, not the transcript |
| `panzk/lean/PanZk/Zkvm/SemVmChaCha.lean`, `SemVmRefine.lean`, `SemVmFuelDescent.lean` | no transcript or node-hash model found (grep for `"squeeze"`, `0x1C`, `hashNode`, `stmtDigest`: only a TurboSHAKE use in `SemVmChaCha.lean`) | 0 |
| prime-field, same framing: `dsig-v2/lean/Dsig/Piop/PiopFs.lean:28-42` (`absorb`, `refill`), `PiopZkFs.lean` (159 lines) | `dsig_field::Transcript` for the PIOP verifier KATs (`PiopKatData.lean` 1.6 MB, `PiopZkKatData.lean` 2.4 MB) | changes only if the shared `Transcript` changes |

### 2.2 Rust in-circuit verifiers and native replays

| file:line | what it mirrors | framing-only lines (est.) |
|---|---|---|
| `dsig-v2/crates/dsig-sheetpan/src/transcript_tape.rs` (2435 lines): doc `:1-42`, `HK_WORDS :58`, `RATE_WORDS :61`, `hash_bytes_zeta :66`, `WitnessSpan :235`, `RefillMeta :368`, `RecordedTranscript :379`, `TranscriptRecorder :407` (`absorb_const :505`, `absorb_witness_raw :514`, `absorb_witness_exts :534`, `absorb_framed_parts :559`, refill `:635-655`), `ConstBytesTable :742`, `TranscriptCheckSpec :835`, `RefillEvalSpec :1341`, `SqueezeCheckSpec :1684` | the duplex as one byte stream: label and length bytes as constant runs, `b"squeeze" || block` (143 bytes) per refill, refill offset `P_k` in `0..136`, tail block, and the `H_zeta`/`Psi_zeta` fingerprint that checks it at arbitrary byte offsets | the file exists for the byte stream; est. all 2435, of which the offset machinery (`H_k` of 18 words, `Z_POW[0..136]`, `RefillEval`, constant-byte table) is what word alignment would remove |
| `dsig-v2/crates/dsig-sheetpan/src/circuit_layout.rs:1104-1846` `record_parent_transcript` (84 `rec.absorb_*` calls, 73 squeeze links), `ParentTranscriptTrace :923`, `build_genesis_dummy_parent :964` (`hash_node` at `:968-984`) | replays the parent verifier's transcript byte for byte: `dsig-spine/layout`, `dsig-spine/pcs-params`, `binpcs/params`, `binpcs/num_claims` as constants (`:1191-1215`), `binpcs/point`, `binpcs/sumcheck`, `binpcs/fold_terms`, `binpcs/inner_root`, the coprocessors' labels | about 740 |
| `dsig-v2/crates/dsig-sheetpan/src/circuit.rs:115-150` (`pack_hash_node_input :141`, `:148` puts the domain at bit 32 of word 12), `:670-677`, `:756`, `:804`, `:1139` (`DOMAIN_NODE` rows), `:701-704` (`DOMAIN_LEAF`), `:1143` (masked word-6 checks of 50-byte digests), `:1411-1417` (`Z_POW[0..136]`), `:2371`, `:2487-2488`, `:2522-2528` | the 100-byte node block and 50-byte digest packing as constraint rows; the absorb and squeeze-clone permutation schedule | about 60 for the packing; the schedule follows the recorder |
| `dsig-v2/crates/dsig-sheetpan/src/gadgets.rs:1-10`, `:73-165`, `:2194-2200` | sum-check chains by degree (2, Gruen, 3, 4, 8, 9): message shapes, not bytes | 0 framing; the shapes are pinned to today's degrees |
| `dsig-v2/crates/dsig-sheetpan/src/keccak_gkr.rs:659-661`, `:662-746`, `:701-704` | the transcript draws of one Keccak-GKR layer, replayed with the real `BinTranscript` (labels `keccak-gkr/product`, `pack`, `position`, `values`, `top`, `input`) | 0 of its own; follows `dsig-keccak-gkr` |
| `panzk/crates/panzk-zkvm/src/sem_vm_transcript_tests.rs:50-125` (`Duplex`: `absorb :63`, `resume :69`, 136-byte permute `:77`, `refill :94`, `b"squeeze" :100`), `:128-191` (`replay`: every `binpcs/*` absorb, `:152-189`), `TxPlan :226`, `tx_plan :241`, `arena :275` | a native re-implementation of the duplex that records the stream and refills for the Lean program's arena | about 140 |
| `panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs:176-200` (`tree_opening`, sponge at `:180`), `:305-331` (starting sponge, `stmt_digest` under `DOMAIN_SEM_STATEMENT`), `:1088` | the resumed-sponge statement of the verifier program | about 40 |
| `panzk/crates/panzk-zkvm/src/sem_vm.rs:3309` `binpcs_opening_input` | hands out the transcript at the opening's start | 0 (an interface on the state) |
| `dsig-v2/crates/dsig-vulkan/shaders/merkle_node.comp:7-8,59-73` (and the module `build.rs` compiles from it), `merkle_leaf.comp` (128 lines), `dsig-v2/crates/dsig-vulkan/src/merkle.rs:17-21,38-43` (7-word, 56-byte device stride) | `hash_node` on the GPU: `left(50) | right(50) | 0x1B | .. | 0x80`, right digest shifted by 16 bits | about 15 shader lines, plus the compiled `.spv` |
| `dsig-v2/crates/dsig-field/src/keccak/simd.rs:198` `hash_nodes_batch`; `dsig-v2/crates/dsig-binfield/src/merkle.rs:26-33` `squeeze_digest50`, `:37-130` batched leaf hashing | SIMD twins of the node and leaf hash | not sized |

### 2.3 On-chain

| crate | `dsig_field::Transcript` | `BinTranscript` | `hash_node` | `dsig_field` `Digest` | evidence |
|---|---|---|---|---|---|
| `dsig-solana-wire` | no | no | no | no | own `KeccakTranscript { state: [u8; 32], counter: u32 }` with `tag | u32 len | data` framing, `dsig-v2/crates/dsig-solana-wire/src/transcript.rs:10-13,53-62`, domain `DSIG.SOLANA.KECCAK.SLAB.v2` (`:6`); own `Digest = [u8; 32]`, `src/keccak.rs:5`; depends on `dsig-field` only for `XofRng` (`src/prover.rs:15`) and a `keccak256` cross-check in a test (`src/keccak.rs:253,258`); `Cargo.toml:11-17` |
| `dsig-solana-sbf` | no | no | no | no | depends on `dsig-solana-wire` only (`Cargo.toml:16-24`); `src/program.rs:25` uses `crate::keccak::{Digest, Keccak256Oracle, SolKeccak256}` |

## 3. Everything pinned to bytes

"Lean build re-checks" means a `lake build` of the package fails if the item is stale. The fast gate is
`scripts/fast_gate.sh`; the Lean KAT run is `python3 scripts/check_lean_spec_lock.py --kats` (`lake exe dsig-kats`,
`scripts/lean_spec_locks.json` `kat_exes`; `scripts/check_lean_spec_lock.py:285-291`), which the fast gate leaves out
(`scripts/fast_gate.sh:10-11`).

### 3.1 Known-answer data

| pinned thing | where | what regenerates it | re-checked by |
|---|---|---|---|
| `BinPcs` verifier cases: protocol label, descriptor, root, claims, proof bytes, Rust verdict; shapes `c13 c16 c17 c22 q13 q17 q18`, two `offcode` cases (at least 50 lines) | `dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean` (2,803,139 bytes) | `DSIG_WRITE_BINPCS_KAT=1` on the test `pcs::verify_kat::binpcs_verify_kat_file_is_current` (`dsig-v2/crates/dsig-binfield/src/pcs_verify_kat.rs:275-287`, `OUT :18`, `build :231`, `render :258`; module path `pcs.rs:2380-2381`) | Rust: the same test without the variable fails on a stale file (`:286-287`); it is inside the fast gate's `pcs::` filter (`scripts/fast_gate.sh:46`). Lean: `lake exe dsig-kats` (`dsig-v2/lean/KatMain.lean`, `BinPcsVerifyKat.lean:161`); a plain `lake build` compiles the data but runs no check. Also read by `panzk/crates/panzk-zkvm/src/sem_vm_transcript_tests.rs:10` and `sem_vm_query_tests.rs:15` (`include_str!`) |
| Twist proof digest (FNV-1a over `proof.to_bytes()`) | `dsig-v2/crates/dsig-twist/src/tests.rs:415-425`, `PINNED_PROOF_DIGEST = 0xc4f7_5234_2044_d8c9` | run the test; the failure message prints the new digest (`:422`) | `cargo test -p dsig-twist --lib -- proof_bytes_are_pinned`; not in the fast gate; no Lean |
| Twist KAT values at transcript-derived points: `proof.val_eval`, `proof.inc_eval2` as five hex limbs each, over `BinTranscript::new(b"lean-kat")` | `dsig-v2/crates/dsig-twist/src/tests.rs:443-461` | no generator found; the constants are literals | the same test (`lean_accepts_rs_kat_matches_verify_mode`, `:432`); not in the fast gate |
| the Lean twin of that KAT: the challenge vector `katU`, round messages, evaluations (91 lines with 64-bit hex literals) | `dsig-v2/lean/Dsig/Piop/TwistEndToEndChar2.lean:180-301`, `#guard` at `:336-337` (7 guards in the file) | no generator found in `dsig-twist` (grep for `katU`, `ofWords`); values must be taken from a Rust run | Lean build (`Dsig.lean:51` imports it; `#guard` runs at elaboration). Not spec-locked |
| plan-table rows printed by Lean and compared with Rust, including the challenge-round count `k` | `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` (`#guard_msgs` block, last lines), `BinZkShipped.lean` | section 3.5 | `dsig-v2/crates/dsig-binfield/tests/lean_binpcs_plan.rs:13`, `lean_binzk_plan.rs:15`; the first is in the fast gate (`scripts/fast_gate.sh:47`); Lean build (`#guard_msgs`); both Lean files are spec-locked |
| prime-field KATs on the shared `Transcript` (out of scope unless `dsig_field::Transcript` itself changes) | `dsig-v2/lean/Dsig/Piop/PiopKatData.lean` (1.6 MB), `PiopZkKatData.lean` (2.4 MB) | `dsig-v2/crates/dsig-piop/tests/piop_verifier_kat.rs`, `piop_zk_verifier_kat.rs` | `lake exe dsig-kats` |
| KAT files that do not hold transcript or proof bytes (checked by grep for `Transcript`, `absorb`, `hash_node`, `digest`) | `dsig-v2/crates/dsig-slab/tests/slbc_codec_kat.rs` + `tests/descriptors/slbc_codec_kat.txt` (codec, digest under `DOMAIN_GATE_TABLE`), `dsig-v2/crates/dsig-agg/src/wiring/derive_kat.rs`, `dsig-v2/lean/Dsig/BinField/Kat.lean`, `Dsig/Compiler/SlabCircuitKat.lean`, `lean/WiringKat.lean`, `Dsig/Emit/Kat.lean` (TurboSHAKE vectors) | not affected by the transcript format | |

### 3.2 Emitted artifacts

`panzk/crates/panzk-zkvm/artifacts/` holds 120 files (about 47 MB) at read time.

| files (bytes) | depends on | generator | consumers / checks |
|---|---|---|---|
| `sem_vm/tx_c13.sembook` (150,346), `tx_c13_{nob,noc,nov}.sembook` (150,344 each), `tx_c17.sembook` (200,506), `tx_c17_noc.sembook` (200,504), `tx_c22.sembook` (271,186) | the transcript byte layout (labels, lengths, refill positions) | `PanZk.Zkvm.SemVmTranscript.emitTxArtifacts` (`panzk/lean/PanZk/Zkvm/SemVmTranscript.lean:519-537`) | `include_bytes!` in `panzk/crates/panzk-zkvm/src/sem_vm_transcript_tests.rs:317-332,427-429,524` |
| `sem_vm/tx_{c13,c16,c17,c22,c27,offcode0,offcode33,q13,q17,q18,t13}.txplan` (105,960 to 220,360) | same | `encodeTxPlan` (`SemVmTranscript.lean:497`), written by `emitTxArtifacts` and `emitQpArtifacts` | `sem_vm_transcript_tests.rs`, `sem_vm_query_tests.rs` |
| `sem_vm/vp_{c13,c16,c17,c22,c27,offcode0,offcode33,q13,q17,q18,t13}.sembook` (1,118,042 to 2,293,687), the weakened `vp_c13_{noadvice,noclimb,nocount,nofcw,noleaf,nononce,noquery,noquery_nofield,nosib}.sembook`, `vp_c17_nocount.sembook`, `vp_offcode0_nofold.sembook`, and `vp_*.qpplan` (48 to 96 bytes) | transcript layout, 50-byte digest words, node block, statement digest | `PanZk.Zkvm.SemVmQueryPhase.emitQpArtifacts` (`panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean:1835`), shapes `vpShapes :1831-1833` | `include_bytes!` in `sem_vm_query_tests.rs` (45 uses) |
| how those two emitters are run | | **no CLI subcommand calls them**: the only references in the repository are their definitions and one Rust doc comment (grep `emitTxArtifacts|emitQpArtifacts`); `panzk-zkvm-emit sem-vm-artifacts` calls `emitAllSemVmArtifacts` and `emitChaChaBook` only (`panzk/lean/ZkvmEmit.lean:237-242`). `dsig-v2/notes/ports.md:630-634` says books are emitted with `lake env lean --run` (c13 about three minutes, c22 about 25) | |
| `sem_vm/digest50_climb.sembook` (8,012) | the 100-byte node block | `digest50ClimbBook` (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean` after `:3346`), list `:3658`, written by `panzk-zkvm-emit sem-vm-artifacts OUT_DIR` | `sem_vm.rs` embedded books |
| `sem_vm/book_digests.txt` (0 bytes at 14:26, untracked) | book bytes only (TurboSHAKE256, domain `0x2F`), not the transcript | `SemVmBookDigest.emitBookDigests` from the same subcommand (uncommitted edit, `ZkvmEmit.lean:240-241`) | Rust test `book_digests_are_the_lean_ones` in `sem_vm.rs` (uncommitted) |
| other `sem_vm/*.sembook`, `*.sementry`, `keccak256_64b.wprog`, `turboshake12_64b.wprog` | program circuits; no transcript bytes | `SemVmRegionsEmit.emitAllSemVmArtifacts` (`:3774`), lists `:3633-3661`; `SemVmChaCha.emitChaChaBook` (`SemVmChaCha.lean:205-210`) | |
| `conservation_k4.wprog` (28,246), `permuted_conservation_k4.slbc`, `salted_cell_op.slbc`, `tab_step.wprog` (104,446), `tab_escrow.wprog`, `sha_msg*`, `bundles/*`, `zkhol_*`, `zklean_*` | program circuits and witnesses; I did not open each generator | `panzk-zkvm-emit` subcommands (`ZkvmEmit.lean:204-234,286`), `panzk/lean/ZkLeanSlabEmit.lean:42`, `ZkLeanUpgradeEmit.lean:94`, `PanZk/ZkHol/SlabEmit.lean` | byte-length pins: `dsig-v2/crates/dsig-slab/tests/conservation_byte_identity.rs:189`, `panzk/crates/panzk-zkvm/src/bushel_host.rs:6225` |
| `dsig-v2/crates/dsig-sheetpan/artifacts/sorted_gap_nft/` (44 files with `SHA256SUMS`): `gap_bridge_leaf.slbc`, `gap_bridge_node.slbc` are built with the leaf and node domain bytes | the node and leaf hash, not the transcript | `panzk-zkvm-emit sorted-gap-nft-artifacts OUT_DIR` (`SortedGapNftSlabEmit.lean:950-954`, `ZkvmEmit.lean:234-236`) | `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs` test `pinned_descriptors_match_lean_sha256` (about `:1439`) |
| the SPIR-V of `dsig-v2/crates/dsig-vulkan/shaders/merkle_node.comp`, `merkle_leaf.comp` (in `OUT_DIR`, not stored) | the node block packing | compiled by `build.rs` with the glslang release in `shaders/GLSLANG_VERSION` | `dsig-vulkan/tests/differential.rs` |
| stored proofs or verification keys | none found (`find` for `*.proof`, `*proof*.bin`, `*vk*.bin`; no `include_bytes!` of a proof) | | sheetpan's `step_vk_digest` is computed by `StepVk::build()` (`dsig-sheetpan/src/circuit.rs:529`), not stored |

### 3.3 Tests that assert a digest, a length or a position

| file:line | what is pinned |
|---|---|
| `dsig-v2/crates/dsig-twist/src/tests.rs:425`, `:444-461` | proof digest; two evaluations (3.1) |
| `panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean:1833` | `t13` resumes at byte 62 of the rate in the working tree (23 at HEAD; another lane's uncommitted edit). The doc above it says the position "moves whenever a coprocessor's messages or the statement do". Checked by `tree_opening` (`panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs:176-200`) and `:1088` |
| `panzk/crates/panzk-zkvm/src/sem_vm_transcript_tests.rs:402`, `:445` | lane of stream byte `i` is `i / 136`; template word `25 + (i % 136) / 8` |
| `panzk/crates/panzk-passkey/tests/proof_budget.rs:14`, `:108`, `:127`, `:138` | `STANDARD128_CEILING_132 = 338_000` bytes and the 300 KiB budget: ceilings on a proof that contains binary openings; in the fast gate (`scripts/fast_gate.sh:62-63`) |
| `dsig-v2/crates/dsig-sheetpan/src/transcript_tape.rs:2057`; `circuit.rs:1187,1443,1454,1459` | at most 128 absorb plus squeeze permutations in the test trace; row budgets of 256 and 512 for regions sized by the recorded transcript |
| `dsig-v2/crates/dsig-binfield/src/pcs.rs:394-396` (`challenge_rounds_of = 4 + word_vars + num_trees + (pow_bits > 0)`), Lean `Row.challengeRounds`, printed as `k=` in `BinPcsShipped.lean` | the count of challenge rounds the QROM envelope charges |
| `dsig-v2/crates/dsig-binfield/examples/binpcs_plan_table.rs:8-10` (`time` mode) | asserts the size formula equals the measured proof bytes (doc comment; I did not read the assert) |
| `dsig-v2/crates/dsig-binfield/examples/zk_opening_profile.rs:121,149,183,215` | prints Keccak-256 of commitment and proof bytes and asserts repeated runs agree; no stored constant |
| `dsig-v2/crates/dsig-agg/src/symphony_tick.rs:1304`, `tests/symphony_tick.rs:20`, `examples/bench_tick_aggregate.rs:25` (`KECCAK_PIN`); `src/guardrail_envelope.rs:52,55` (`TURN_PIN`, `GENESIS_PIN`); `src/wiring.rs:77,1360-1368` (`WOTS_MERKLE_PIN`, five `NO_*_PIN`); `examples/guardrail_cold_turn.rs:19` | 32-byte hex pins; I did not trace what each hashes (the names say descriptors) |
| `panzk/crates/panzk-xorand/src/simd.rs:803-804`, `:942-943` | `GOLDEN_DIGEST`, `GOLDEN_ROOTS`: Keccak-256 and CRC-like roots of application data from `XofRng::from_seed([0x4D; 32])`; not transcript bytes |
| no `assert_eq!(.. .len(), <number>)` on a proof, root or challenge was found in `dsig-binfield`, `dsig-slab`, `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch`, `dsig-sheetpan`, `dsig-compress`, `dsig-agg`, `panzk/crates` (regex search; the hits are circuit sizes) | |

### 3.4 Version and descriptor strings bound into transcripts (binary-system crates)

`dsig-binfield`: `dsig-v2/bin-transcript` (`src/transcript.rs:14`), `dsig-binpcs/v3` (`pcs.rs:469`), `dsig-zkbasefold/v1`
(`zk_basefold.rs:310`), `dsig-zkbasefold-trace/v1` (`:916`), `dsig-zkligero/v3` (`zk_ligero.rs:775`), `dsig-zktrace/v1`
(`:1552`), `dsig-zkpcs/v1` (`zk_pcs.rs:116`), `dsig-zkbitpcs/v1` (`zk_bitpcs.rs:73`).
`dsig-slab`: `dsig-spine/layout/v1` (`layout.rs:400`), `dsig-spine/adjacent-link/v1` (`adjacent_link.rs:77`),
`dsig-spine/aligned-link/v1` (`aligned_link.rs:34`), `dsig-spine/channel/v2` (`channel.rs:70`), `dsig-spine/channel-zk/v2`
(`:78`), `dsig-spine/keccak-in-place/v1` (`keccak_in_place.rs:41`), `dsig-spine/pointer-link/v4` (`pointer_link.rs:98`),
`dsig-spine/pointer-link-zk/v2` (`pointer_link_zk.rs:102`), `dsig-spine/wiring/compact/v1` (`wiring.rs:49`),
`dsig-spine/wiring/parts/v2` (`:51`), `dsig-spine/zk/pcs/coset-basefold/v1` (`zk.rs:60`), `dsig-spine/zk/prover-rng/v1` (`:66`),
`dsig-slab/claim-batch/v1` (`claim_batch.rs:55`), `dsig-slab/blinded-port/v2` (`blinded_port.rs:51`),
`dsig-slab/slab-circuit/{statement,transcript,prover-rng,batch-statement,batch-transcript}/v1` (`slab_circuit.rs:60-63,1072-1073`),
`dsig-slab/umem-boundary-open/v1` (`twist.rs:571`).
`dsig-twist`: `dsig-twist/v1` (`params.rs:186`), `dsig-twist/committed/v1` (`layout.rs:135`).
`dsig-ring-switch`: `dsig-rs/bitz/v1` (`bitz_bridge.rs:364`), `dsig-rs/bitz-opening/v1` (`:1116`), `dsig-rs/bitz-zk-opening/v1` (`bitz_bridge/zk.rs:95`).
`dsig-sheetpan`: `dsig-recursion/flat-spine-ivc/v1` (`circuit_layout.rs:41`), `dsig-recursion/uni/v1` (`unified.rs:38`),
`dsig-recursion/unified-spec/v1` (`:263`), `dsig-recursion/refill-eval/v1` (`transcript_tape.rs:1269`),
`dsig-recursion/{const-bytes-table,refill-eval-spec,squeeze-check}/v1` (`:816,1447,1787`), `dsig-recursion/fft-gkr/v1`
(`fft_gkr.rs:17`), `dsig-recursion/r4fft-spec/v1` (`:714`), `dsig-recursion/bshout-spec/v1` (`bshout.rs:197`),
`dsig-recursion/rf-gkr-spec/v1` (`ring_frob_gkr.rs:200`), `dsig-recursion/{row-binext,row-binext-sys,struct-word,struct-word-sys,struct-link,struct-link-sys}/v1`
(`structured.rs:494,924,1446,1829,2290,2401`), `dsig-sheetpan/*` block labels (`block.rs:81-87`), `dsig-sheetpan/sorted-gap-nft-block/v2` (`nft_step.rs:47`).
`dsig-compress`: `dsig-compress/labinius71-crs/v1` (`labinius71.rs:96`), `-zk/v2` (`:2966`), `-agg/v1` (`:6614`),
`dsig-compress/ring71-crs/v2` (`wrap.rs:39`), `dsig-compress/slab-circuit-slbz/v2` (`slab_circuit_slbz.rs:32`).
`dsig-agg`: `dsig-agg/symphony-tick/v1`, `symphony-wired-tick/v2`, `symphony-zk-wired-tick/v2` (`symphony_tick.rs:72-74`),
`dsig-agg/wiring/v2` (`wiring.rs:74`), `dsig-agg/leanxmss-aggregate/v1` (`leanxmss.rs:337`), `dsig-agg/quasi*` (`quasi.rs:106-108`),
`dsig-agg/guardrail/*` (`guardrail_envelope.rs:425,544,747,806`; prime-field transcript).
`panzk-zkvm`: `panzk-zkvm/sem-vm/binpcs/v8`, `outerlab/v8`, `zk/v10`, `zk-oblivious/v10` (`sem_vm.rs:91-94`); the many
`bushel.*.v<n>` strings in `panzk-zkvm` are application hash labels (not listed).
`panzk-xorand`: `panzk-xorand/blake3-zk-spine/prover-rng/v1` (`blake3.rs:457`), `panzk-xorand/chacha20-poly1305-zk-spine/prover-rng/v1` (`chacha20.rs:505`).
Lean copies of these strings: `dsig-binpcs/v3` (`BinPcsVerify.lean:229`), `dsig-v2/bin-transcript` (`:132`, `SemVmTranscript.lean:97`), `binpcs-kat/<shape>` protocol labels (`SemVmTranscript.lean:526`, `SemVmQueryPhase.lean:1832-1833`).

### 3.5 Size formulas and generated tables that embed 50 (or a digest width)

| file:line | formula |
|---|---|
| `dsig-v2/crates/dsig-binfield/src/pcs.rs:444-463` `bytes_with`, `const DIGEST: f64 = 50.0` (`:445`) | inner roots and siblings of `ProofBytes`; docs `:913`, `:920` |
| `pcs.rs:1061,1064,1084,1087` | `from_bytes`: `count(.., 50)`, `take(50, ..)` |
| `dsig-v2/crates/dsig-binfield/src/pcs_plan.rs:80-95` `shortest_folds` (`* 50.0` at `:94`) | the schedule search's cost per sibling; with `8.0`/`40.0` per symbol (`:92`) it decides the folds of every row |
| `dsig-v2/crates/dsig-binfield/src/zk_pcs.rs:329-332` | `50 * inner_roots + 50 * siblings` in the proof's byte length |
| `dsig-v2/crates/dsig-binfield/src/zk_basefold.rs:421-447` `estimated_proof_bytes_core(.., digest_bytes, ..)`, callers `:530,:584`; fields `:154,:235,:700,:798`; `:2251,:2352` | profile digest width |
| `dsig-v2/crates/dsig-binfield/src/zk_ligero.rs:124-126` `digest_bytes = digest_bits / 8`, `:665-676` `octopus_est_bytes`, `:703-785`, decoder `:955-957` accepts only 32 or 50 | profile digest width |
| `dsig-v2/lean/Dsig/ConcreteSecurity/BinZkPlan.lean:62-68,91-94,134-139` | `digestBits` per target (`standard128 => ⟨128, 64, 200, 400, 20⟩`), used by the envelopes; `dsig-binfield/src/accounting.rs:63-73,660-661` take `digest_bits` as an argument |
| `dsig-v2/crates/dsig-keccak-gkr/src/zk.rs:1013` (`50 + 50`), `prover.rs:43` (`50 + 8 + ..`) | proof byte lengths |
| `dsig-v2/crates/dsig-ring-switch/src/bitz_bridge.rs:376` (`+ 50`), `:1128`, `bitz_gkr.rs:1161` (`leaves(.., 50)`) | proof byte lengths |
| `dsig-v2/crates/dsig-slab/src/zk.rs:870,2000-2001` | `digest_bytes` of the hiding trace |
| `dsig-v2/crates/dsig-sheetpan/src/stmt.rs:15` (`50 + 32 + 32 + 8 + 8 = 130`), `sorted_gap_nft.rs:62` (`12 + 50 + 8 = 70`) | statement and state preimage lengths |
| `dsig-v2/crates/dsig-vulkan/src/merkle.rs:17-19` | device stride of 7 words per digest |
| generated: `dsig-v2/crates/dsig-binfield/src/pcs_plan_rows.rs` (expected-bytes comments from `:10`) and `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` | `cost-model plan-table-write` (`dsig-v2/lean`, `Dsig.Cost.PlanTable`), from the measured table `examples/binpcs_plan_table.tsv` (`measure` mode of `examples/binpcs_plan_table.rs`, over the shapes `cost-model plan-table-shapes` lists). The Lean file is spec-locked |
| generated: `dsig-v2/crates/dsig-binfield/src/zk_basefold_plan_rows.rs` and `dsig-v2/lean/Dsig/ConcreteSecurity/BinZkShipped.lean` | `cargo run --release -p dsig-binfield --example zk_basefold_plan_table -- write` (`examples/zk_basefold_plan_table.rs:1-13`). The Lean file is spec-locked |
| `dsig-v2/crates/dsig-binfield/examples/zk_opening_profile.rs` | no 50 in it; reports proof sizes and digests of runs |
| Lean and in-circuit constants | `BinPcsVerify.lean:196,206,427-429`; `SemVmTranscript.lean:99,124`; `SemVmQueryPhase.lean:208-227,244-249`; `SemVmRegionsEmit.lean:3346`; sheetpan `circuit.rs:115-150` |

### 3.6 Gates

**`scripts/fast_gate.sh`** (line: what it touches of the above)
* `:34` `python3 scripts/check_lean_spec_lock.py --check`: SHA-256 of every spec-locked file (below), the forbidden-token scan, protected constructions.
* `:36-38` `cargo check --all-targets` of `dsig-field dsig-binfield dsig-keccak-gkr dsig-slab dsig-twist dsig-agg dsig-compress dsig-sheetpan panzk-zkvm dark-pouw`: compiles every `include_bytes!` and `include_str!` (artifact presence, not content).
* `:46` `cargo test -p dsig-binfield --lib -- pcs:: pcs_plan::`: `pcs.rs` tests, `pcs::verify_kat` (KatData currency), `pcs_plan`; the substring `pcs::` also selects `zk_pcs::` and `zk_bitpcs::` tests.
* `:47` `cargo test -p dsig-binfield --test lean_binpcs_plan`: Rust rows against `BinPcsShipped.lean`.
* `:48-50` named `dsig-slab` lib tests (`binext_mul adjacent_link keccak_in_place hidden::`, word rows); `:51` `--test slab`.
* `:52` `cargo test -p dsig-compress --test wrap`.
* `:53-55` `dsig-sheetpan` lib: `step_vk_build_and_genesis_witness_check`, `keccak_gkr::tests`, `all_compact_gadgets_match_ground_truth_verifiers`, `measure_vm_demand` (the recorder and the gadgets; the end-to-end tests are left out, `:10`).
* `:56-58` `panzk-zkvm --test sem_vm_v2`, `sem_vm_fields`, `sem_vm_ports`; `:59-61` lib `sem_vm:: perm_chain layerless_spine::tests ...`: `sem_vm::` selects the tests under `sem_vm`, which include `sem_vm_transcript_tests.rs` and `sem_vm_query_tests.rs` (declared inside `sem_vm.rs:4398-4403` by `#[path]`), except the `#[ignore]`d ones.
* `:62-63` `dsig-sidecar --test lean_concrete_security`, `panzk-passkey --test hiding`, `--test proof_budget` (3.3).
* Not in it: `dsig-twist` tests (the pinned digest), `lean_binzk_plan`, `dsig-kats`, any Lean build.

**`scripts/check_lean_spec_lock.py`**, state `scripts/lean_spec_locks.json`: 29 `spec_locks`. The ones that hold
transcript or digest-size content: `dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean`, `BinPcsVerifyEval.lean`,
`BinPcsVerifySound.lean`, `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsPlan.lean`, `BinPcsShipped.lean`, `BinZkPlan.lean`,
`BinZkShipped.lean`, `BinPcsAffine.lean`. Also locked: `Dsig/Spine/{ClaimBatch,Tiling,WiringBlocks}.lean`,
`Dsig/Piop/{KeccakRmfe,PointerLinkBatch,PointerLinkBinExt,PointerLinkMirror,PointerLinkParts,PointerLinkRows,PointerLinkRust,PointerLinkSound,PointerLinkZk}.lean`,
`panzk/lean/PanZk/Zkvm/{ExecLookup,SemVmFuelDescent,SemVmRefine}.lean`, five `panzk/lean/PanZk/Bushel/*.lean`, `veil/CommonsMind.lean`.
**Not locked:** `BinPcsVerifyKat.lean`, `BinPcsVerifyKatData.lean`, `Dsig/Emit/TurboShake.lean`, `SheetpanIvcBridge.lean`,
`TwistEndToEndChar2.lean`, `SemVmTranscript.lean`, `SemVmQueryPhase.lean`, `SemVmRegionsEmit.lean`, `SemVmBookDigest.lean`.
A locked file fails `--check` on any byte change until `--lock <relpath>` is run for it (`check_lean_spec_lock.py:4,10-13`).
`--axioms` (roots `Dsig`, `PanZk`, ...) needs built oleans; `--kats` runs `dsig-kats`.

## 4. Not checked

* Every `VEC?` and `BIGABS?` candidate in the table outside the files named in 1.4: I did not trace each vector
  absorb to the shape check that fixes its length, nor measure any blob.
* The prime-field rows are script counts only; none of their flags were read by hand.
* `dsig-compress/src/labinius71.rs` (8830 lines, 100 absorb sites on the inner transcript) beyond the nonce loop.
* `dsig-sheetpan`: I read the headers and outlines of `circuit.rs`, `circuit_layout.rs`, `gadgets.rs`, `keccak_gkr.rs`,
  `transcript_tape.rs`, not their bodies; the line estimates in 2.2 are from outlines.
* `BinPcsVerifyEval.lean` and `BinPcsVerifySound.lean`: grep only.
* Other `panzk/lean/PanZk/Zkvm/SemVm*.lean` (`SemVmRefine`, `SemVmFuelDescent`, `SemVmChaCha`): grep only.
* Which artifacts under `panzk-zkvm/artifacts/` outside `sem_vm/tx_*`, `vp_*`, `digest50_climb` contain 50-byte hashing; the other
  artifact directories (`panzk-passkey`, `panzk-xorand`, `panzk-zktls`, `panzk-zkvm/descriptors`, `dsig-*/descriptors`).
* What the `dsig-agg` hex pins hash.
* `hfhss` and `dreggference`: no file calls a `BinTranscript` or `dsig_field::Transcript` method except the spike
  `hfhss/spikes/fhe_native/xorand_ddlgn/src/main.rs:92-128` (three `BinTranscript::new(b"ddlgn")` passed to `dsig-slab`);
  `hfhss/crates/hfhss-wire/src/keccak.rs:14` re-exports `dsig_field::Transcript` (no caller found in `hfhss`);
  `dreggference` reaches the system only through `panzk_zkvm` (`dreggference-node/src/settlement.rs:48-53`). Crates outside
  the four directories that depend on `dsig-field`/`dsig-binfield` (`aikwua`, `dragons-breath`, `identity`, `keygate`, `onion`, `qsag`) were not searched, as instructed.
* Nothing was built or run, so "re-checked by" entries are read from the scripts and test sources, not observed.
