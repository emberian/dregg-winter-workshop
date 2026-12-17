# 50-byte digest inventory: who uses `dsig_field::keccak::Digest` for what

Repository `/Users/ember/dev/dregg-winter-workshop`, branch `main`, read 2026-12-12 on a shared
working tree. Read-only; no build, no test. Paths are relative to the repository root.
Four files changed under me while I read (another lane is adding a `sem_vm` book digest):
`dsig-v2/crates/dsig-field/src/keccak.rs` (`DOMAIN_SEM_BOOK = 0x2F` added, lines after 898 moved
by +4), `panzk/crates/panzk-zkvm/src/sem_vm.rs` (+131/-43),
`panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs` (moved by about +31) and
`panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean` (lines after about 1200 moved by +8). Line numbers
for those four are as re-read at the end and may move again: find the item by its name.
`dsig-binfield/src/pcs.rs` is staged-modified and is cited as the working tree had it.

Classes: **B** binary proof system Merkle, **F** another proof system sharing the type,
**A** application digest, **O** other. Counts are `grep` counts of
`DIGEST_BYTES | \bDigest\b | MerkleTree | hash_node | hash_leaf | hash_field_leaf |
root_from_opening | hash_nodes_batch | digest50 | Digest50 | [u8; 50]` in `*.rs` under
`dsig-v2/crates`, `panzk/crates`, `hfhss`, `dreggference` (no `target/`, no `archive/`),
classified per file by the rules in section 1.3. They miss class-B sites that go by another
name (`LigeroRoot`, `ZkDigest`, `UmemRoot`, `BinCommitment`, a bare `50`); those are listed by
hand in section 2.

## 1. Task 1: the use map

### 1.1 The shared definitions (dsig-field: 4 files, 123 use sites)

| file:line | definition | used by |
|---|---|---|
| `dsig-v2/crates/dsig-field/src/keccak.rs:856-857` | `DIGEST_BYTES = 50`, `type Digest = [u8; DIGEST_BYTES]` | B, F, A |
| `keccak.rs:786-797` | `digest50_framed_with_domain -> Digest` (out `[0u8; DIGEST_BYTES]`) | A only |
| `keccak.rs:804-806` | `digest50_framed -> Digest` | A only |
| `keccak.rs:810-817` | `digest50_to_words(&Digest) -> [u64; 7]`, indexes `digest[48]`, `digest[49]` | A (and the B test `sem_vm_query_tests.rs` has its own `dwords`) |
| `keccak.rs:821-828` | `words_to_digest50`, writes `out[48..50]` | A |
| `keccak.rs:832-841` | `cmp_digest50`, loop over `DIGEST_BYTES` | A |
| `keccak.rs:844-848` | `digest50_from_u64` | A |
| `keccak.rs:928-932` | `hash_leaf(data) -> Digest` (`DOMAIN_LEAF`) | A and F; no class-B caller (`dsig-binfield` has 0 hits for `hash_leaf\b`) |
| `keccak.rs:936-948` | `hash_node(&Digest, &Digest) -> Digest` (block `[..DIGEST_BYTES]`, `[DIGEST_BYTES..2*DIGEST_BYTES]`, domain at `block[2*DIGEST_BYTES]`) | B, F, A |
| `keccak.rs:976-982` | `squeeze_digest` (private, `DIGEST_BYTES`) | via `hash_node` |
| `dsig-v2/crates/dsig-field/src/keccak/simd.rs:170-182` | `load_node_state` | B, F, A via `MerkleTree` |
| `simd.rs:186-194` | `store_digest`, hard-coded `out[48]`, `out[49]` | same |
| `simd.rs:198-227` | `hash_nodes_batch(&[Digest], &mut [Digest])` | same |
| `simd.rs:662-690` | `hash_nodes_x8_avx512`: 13-word layout, `l[48]`, `l[49]`, `r[46..50]`, domain at bit 32 of word 12 | same |
| `dsig-v2/crates/dsig-field/src/merkle.rs:22-30` | `hash_field_leaf<F> -> Digest` | B (`hash_leaf_gf64`, `hash_leaf_ext`), F (WHIR `hash_leaf_ext`) |
| `merkle.rs:33-41` | `hash_leaves` (literal `[0u8; 50]` at :34) | B, F |
| `merkle.rs:44-135` | `MerkleTree` (`nodes: Vec<Digest>`; literal `[0u8; 50]` at :70, :86) | B, F, A (`dsig-calltree`) |
| `merkle.rs:142-172` | `root_from_opening` | B, F |
| `dsig-v2/crates/dsig-field/src/transcript.rs:73-75` | `Transcript::absorb_digest(&Digest)` | B, F, A |
| `keccak.rs:860-861`, `merkle.rs:176-340`, `simd.rs` `hash_nodes32_batch`, `hash_salted_nodes_batch` | 32-byte `Digest32`, `SaltedMerkleTree` | not changing |

**Would changing `DIGEST_BYTES` to 48 drag F and A along? Yes.**
- F: `dsig-whir` re-exports the constant and type (`dsig-v2/crates/dsig-whir/src/merkle.rs:8-9`:
  `pub use dsig_field::keccak::{DIGEST_BYTES, Digest}; pub use dsig_field::merkle::{MerkleTree,
  hash_leaves, root_from_opening}`), its commitment is `Commitment { root: Digest }`
  (`dsig-whir/src/proof.rs:35-38`), and its security accounting is fixed at 400 bits
  (`dsig-whir/src/schedule.rs:55` `DIGEST_BITS = 400.0`, `:79` its own `DIGEST_BYTES = 50`,
  `dsig-whir/tests/lean_concrete_security.rs:285` `assert_eq!(DIGEST_BITS, 400.0)`). WHIR roots
  would become 48 bytes while its plans still claim 400.
- A, by alias: every `Digest50` that is an alias of `Digest` follows the constant:
  `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs:53` (`pub type Digest50 =
  dsig_field::keccak::Digest`), `panzk/crates/panzk-zkvm/src/residual_membrane.rs:28`
  (`Digest as Digest50`), `panzk-zkvm/src/mmr.rs:19-21`, `spine_forks.rs:23` (through the re-export `panzk-zkvm/src/lib.rs:92`),
  `spine_sheetpan.rs:23-24`, `layerless_spine.rs:48`, `onion/crates/dregg-onion/src/stamps.rs:75`
  (`DIGEST50_BYTES = DIGEST_BYTES`), `qsag/crates/qsag-cred/src/cap_fold.rs:39`.
- A, by literal: every `Digest50 = [u8; 50]` stops compiling where it meets `Digest`:
  `panzk/crates/panzk-zkvm/src/bushel_host.rs:120` (`Digest50 = [u8; 50]`) against `:135-137`
  (`digest50` returns `digest50_framed(...)`, a `Digest`); `panzk/crates/panzk-zktls/src/provenance.rs:73`
  against `:49`; `dreggference/crates/dreggference-wire/src/spine_outbox.rs:97` against
  `:116-117` (`digest50_to_words(left)`).
- The 7-word helpers break outright: `digest50_to_words` reads bytes 48 and 49 (`keccak.rs:816`).

**Definitions that must be split so that only B changes** (each is shared today):
1. `DIGEST_BYTES` / `Digest` (`keccak.rs:856-857`): B needs its own width; F and A keep 50.
2. `hash_node` + `squeeze_digest` (`keccak.rs:936-982`) and the SIMD twins `load_node_state`,
   `store_digest`, `hash_nodes_batch`, `hash_nodes_x8_avx512` (`simd.rs:170-227`, `:662-`).
   Non-B callers of `hash_node`: sorted-gap nullifier tree (`dsig-sheetpan/src/sorted_gap_nft.rs:149`),
   the step VK digest (`dsig-sheetpan/src/circuit.rs:529`), dark-coord
   (`dsig-dark-coord/src/proof.rs:514`), and everything F and A that goes through `MerkleTree`.
3. `hash_field_leaf`, `hash_leaves`, `MerkleTree`, `root_from_opening` (`merkle.rs:22-172`):
   B (`dsig-binfield/src/merkle.rs:3`, `:9`), F (`dsig-whir/src/merkle.rs:9`, `:12`;
   `dsig-dark-coord/src/proof.rs:26-27`; `dsig-vulkan/src/cpu.rs:14`), A (`dsig-calltree/src/receipt.rs:25`, `:119`).
4. `Transcript::absorb_digest` (`transcript.rs:73`) and `BinTranscript::absorb_digest`
   (`dsig-binfield/src/transcript.rs:43-45`): typed `&Digest`, called with B roots, F roots and A digests.
5. `hash_leaf` (`keccak.rs:928`): no B caller; A and F callers only. It changes only if it stays
   typed `Digest` while `Digest` moves.
6. `digest50_*` (`keccak.rs:786-848`): A only, but typed with `Digest` / `DIGEST_BYTES`.
7. `impl Wire for Digest` (`dsig-binfield/src/zk_wire.rs:33-34`): B only, keyed on the shared type.

### 1.2 Class map per crate (files / use sites)

| crate | class | files/sites | what |
|---|---|---|---|
| `dsig-field` | defs | 4 / 123 | section 1.1 |
| `dsig-binfield` | B | 9 / 124 | `merkle.rs`, `pcs.rs`, `pcs_plan.rs`, `pcs_verify_kat.rs`, `transcript.rs`, `zk_wire.rs`, `zk_pcs.rs`, `zk_bitpcs.rs`, `zk_ligero.rs`, `zk_basefold.rs` |
| `dsig-slab` | B 2 / 7; A 3 / 26 | | B: `slab.rs`, `zk.rs` (+ `twist.rs` via `UmemRoot`, not in the grep). A: `slab_circuit.rs` (`digest50` of the SLBC bytes, `DOMAIN_GATE_TABLE`, `:259`, `:478`), `blinded_port.rs` (port anchor, `:45`, `:171`), `tests/slbc_codec_kat.rs` |
| `dsig-keccak-gkr` | B | 2 / 14 | `prover.rs`, `zk.rs`; `tests/gkr.rs:212-239` checks the GKR against `hash_node` |
| `dsig-twist` | B | 1 / 1 (+ `UmemRoot`) | `params.rs:213-284` |
| `dsig-ring-switch` | B | 2 / 6 (+ literals) | `bitz_bridge.rs`, `bitz_bridge/zk.rs`, `seam.rs`, `bitz_gkr.rs` |
| `dsig-sheetpan` | B 4 / 52; A 8 / 226 | | B: `circuit.rs`, `circuit_layout.rs`, `step.rs`, `transcript_tape.rs` (the recursive verifier of a `BinPcs` opening). A: `sorted_gap_nft.rs`, `nft_step.rs`, `receipt_step.rs`, `block.rs`, `stmt.rs`, `unified.rs` |
| `dsig-agg` | A 8 / 90; O 11 / 168 | | A: `envelope.rs`, `symphony_tick.rs`, `leanxmss.rs` (`Digest as Root`, `:30`), `batch.rs` tests; holds one B root (section 3). O: `sphincs/*`, `xmss.rs`, `quasi.rs`, `threshold.rs` use their own `pub type Digest = [u8; N]` (`sphincs/mod.rs:22`, `leanxmss.rs:42`) and `wiring.rs:68` its own `DIGEST_BYTES = 16`: hash-based signatures, not the shared type |
| `dsig-compress` | A 1 / 2 | | lattice roots (`wrap.rs:252` `root.to_wire_bytes()`), not `Digest`; `tests/leanxmss.rs:25` an anchor by `hash_leaf`; `examples/bench_wrap.rs:88` adds a literal `50` for the BinPcs root |
| `dsig-whir` | F | 12 / 82 | prime-field WHIR on the shared tree |
| `dsig-piop` | F | 1 / 2 | `zk/unified.rs:16`, `:2225` (`dsig_whir::merkle::DIGEST_BYTES`) |
| `dsig-vulkan` | F | 4 / 47 | GPU twin of `dsig_field::merkle` (`merkle.rs:17-19` `DIGEST_WORDS = 7`, stride 56), used by `dsig-whir/src/gpu.rs`; `dsig-slab/src/gpu.rs` uses only `dsig_vulkan::sumcheck`. Shaders `shaders/merkle_node.comp`, `merkle_leaf.comp` (not read) |
| `dsig-circle-p256` | F, self-contained | 1 / 1 | own `VarMerkleTree { digest_bytes }` (`basefold.rs:356-441`), literals `digest_bytes: 32 / 50` (`:108`, `:121`, `:133`, `:192`), own node hash under `DOMAIN_IDEAL_ORACLE` (`:220-222`). Does not use `Digest`; `mac_link.rs:48` a 50-byte challenge seed |
| `dsig-dark-coord` | F 1 / 24; A 9 / 71 | | F: `proof.rs` (WHIR, `:26-27`, `:604`, `:705`). A: statements by `hash_leaf` (`cce.rs:477`, `:613`, `:639`; `tape_loader.rs:385`, `:723`, `:868`; `dark_dispatch.rs:404`, `:569`; `dark_fba.rs:213`, `:280`; `circuit.rs:295`) |
| `dsig-calltree` | A | 1 / 11 | receipt tree built with `MerkleTree` (`receipt.rs:107-123`) |
| `dsig-certs` | A | 2 / 11 | `delta_spine.rs:32` (`Anchor = [u8; DIGEST_BYTES]`), `symbolic_bisim_zk.rs:40` |
| `dsig-realcrypto` | A / O | 2 / 2 | 50-byte challenge seeds (`p256_link.rs:89`), `proof_size.rs:18` `const DIGEST: usize = 50` (size model) |
| `dsig-lattice-pcs`, `dsig-hypergraph`, `dsig-catena`, `dsig-satkat` | O | 3 / 4 | no 50-byte digest (`sha2::Digest`, comments); `dsig-hypergraph/src/kernel_receipt.rs:27` holds WHIR `Commitment`s |
| `dsig-solana-wire`, `dsig-solana-sbf` | O | 8 / 104 | own `pub type Digest = [u8; 32]` (`dsig-solana-wire/src/keccak.rs:5`), own `struct MerkleTree` (`prover.rs:93`) |
| `panzk-zkvm` | A 32 / 1068; B 1 / 15 | | B: `sem_vm_query_tests.rs` (+ `sem_vm.rs:265` the climb book). A: everything else. HOLDS-COPY sites in section 3 |
| `panzk-zktls` | A | 4 / 73 | own `Digest50 = [u8; 50]` (`provenance.rs:73`), `digest50_framed as digest50` (`:49`, `session.rs:58`, `threshold_notary.rs:84`) |
| `panzk-voleith` | F, self-contained | 6 / 95 | own `ro::DIGEST_BYTES = 50`, `ro::Digest` (`ro.rs:9-10`); does not use the shared constant |
| `panzk-passkey` | A | 1 / 1 | `mac.rs:65` challenge seed `[0u8; 50]` |
| `panzk-xorand`, `panzk-passkey-wasm`, `panzk-passkey-vectors`, `panzk-app-glue` | O | 3 / 3 | `sha2::Digest`; `panzk-xorand/src/simd.rs:616` a 32-bit toy tree |
| `hfhss/*` | O | 59 / 811 | `hfhss-wire/src/keccak.rs:20` `pub type Digest = [u8; 32]`; `dark_pouw::xof::Digest` re-exports it (`dark-pouw/src/xof.rs:9`); `share-fountain/src/cluster.rs:1258`, `:1271` local 32-byte `hash_leaf`, `hash_node` |
| `dreggference-wire` | A 2 / 44; O 3 / 3 | | `spine_outbox.rs:97` own `Digest50 = [u8; 50]`, own node hash (`:106-119`), uses `digest50_to_words` (`:28`); `spine_vault.rs:1459` |
| `dreggference-node` | A 1 / 2; O 8 / 63 | | `settlement.rs:49` (`Digest50` from panzk); the rest is the 32-byte `dark_pouw::xof::Digest` |

Totals: B 21 files / 219 sites; F 25 / 251; A 74 / 1627; O 95 / 1156; definitions 4 / 123.

Outside the four trees named in the brief (not classified in depth): `onion/crates/dregg-onion/src/stamps.rs`
(A, 6 hits, uses `DIGEST_BYTES` at `:42`, `:75`), `qsag/crates/qsag-cred/src/cap_fold.rs:39` (A),
`qsag/crates/qsag-agg/src/{sponge.rs, hem_quintic.rs, hem_quintic/tree.rs}` (own literal `[u8; 50]`, 22 hits,
a separate proof system), `dragons-breath/.../dead_drop/discovery.rs:90` (1 hit).

### 1.3 Classification rule used for the counts

Per file: `dsig-field` definitions; `dsig-binfield`, `dsig-keccak-gkr`, `dsig-twist`,
`dsig-ring-switch` B; `dsig-slab` A for `slab_circuit.rs`, `blinded_port.rs`,
`tests/slbc_codec_kat.rs`, else B; `dsig-sheetpan` B for `circuit.rs`, `circuit_layout.rs`,
`step.rs`, `transcript_tape.rs`, else A; `dsig-agg` A for `envelope.rs`, `symphony_tick.rs`,
`leanxmss*`, `batch.rs`, benches, else O; `dsig-dark-coord` F for `proof.rs`, else A;
`panzk-zkvm` B for `sem_vm_query_tests.rs`, `sem_vm_transcript_tests.rs`, else A; the rest as
in the table.

## 2. Class B: every definition, field and literal whose byte width changes

### 2.1 Transparent `BinPcs` (`dsig-v2/crates/dsig-binfield/src/pcs.rs`)

| line | item |
|---|---|
| `:35`, `:42` | imports `Digest`; `MerkleTree, hash_leaf_ext, hash_leaf_gf64, root_from_opening` |
| `:445` | `const DIGEST: f64 = 50.0` in `bytes_with` (proof-size estimate) |
| `:824-826` | `BinCommitment { root: Digest }` |
| `:834`, `:843-845` | `BinProverState.tree0: MerkleTree`; `stage0_canopy -> Vec<Digest>` |
| `:940-944` | `TreeOpening.siblings: Vec<Digest>` |
| `:958` | `BinPcsProof.inner_roots: Vec<Digest>` |
| `:1061`, `:1064` | decoder: `count(&mut at, 64, 50)`, `take(50, ..)` for inner roots |
| `:1084`, `:1087` | decoder: `count(&mut at, 1 << 20, 50)`, `take(50, ..)` for siblings |
| `:1372`, `:2016`, `:2178` | transcript absorbs `binpcs/root0`, `binpcs/inner_root` |
| `:1781`, `:1817`, `:1837`, `:1861`, `:1884`, `:1964` | canopy returns `Vec<Vec<Digest>>` |
| `:2242-2248` | verifier `root_from_opening` |
| `:2416-2417` | security accounting hard-codes `400.0` digest bits (`qrom_bits(.., 400.0)`, `classical_bits(rbr, 400.0)`) |

Other files of the transparent opening: `merkle.rs:16-23` (`hash_leaf_gf64`, `hash_leaf_ext`),
`:26-33` (`squeeze_digest50`, writes `out[48]`, `out[49]`), `:37-148` (`hash_leaves_gf64_batch`,
`hash_leaves_gf64_into`, `hash_leaves_ext_batch`, `hash_leaves_ext_into`, `tree_of_gf64_fibers`,
`tree_of_ext_fibers`, all `DIGEST_BYTES`); `pcs_plan.rs:94` (plan search cost `* 50.0` per
sibling), `:289` (`[0u8; 50]`); `pcs_verify_kat.rs:85`, `:142` (`[0u8; 50]`);
`transcript.rs:43-45`; `accounting.rs:119` (`400.0`), `:725` (`STANDARD128 .. digest_bits: 400`).

### 2.2 Hiding openings: which carry 400 bits, which 256

| file | 400-bit only | both, by `BinZkProfile` |
|---|---|---|
| `zk_pcs.rs` | `ZkCommitment { root: Digest }` (`:250-252`), `leaf_digest -> Digest` (`:267-273`), `ZkProverState.tree: MerkleTree` (`:264`), `ZkStage0Opening.siblings` (`:305`), `ZkInnerOpening.siblings` (`:311`), `ZkPcsProof.inner_roots` (`:319`), `byte_len` literals `50 *` (`:329`, `:331`, `:332`), absorbs (`:529`, `:648`, `:734`), `root_from_opening` (`:772`, `:797`) | none |
| `zk_bitpcs.rs` | `ZkBitCommitment(pub ZkCommitment)` (`:181`), `bind` absorbs `zkbitpcs/root` (`:387-389`) | none |
| `zk_wire.rs` | `impl Wire for Digest { MIN = DIGEST_BYTES }` (`:33-34`); `fields!` of `ZkInnerOpening`, `ZkStage0Opening`, `ZkPcsProof` (`:92-94`) | none |
| `zk_ligero.rs` | | profile: `Everyday80` 32 bytes, `Standard128` 50 bytes (`:95-102`); const assert ties `STANDARD128.digest_bits` to `8 * DIGEST_BYTES` (`:104-106`); `digest_bytes()` (`:124-126`); `LigeroRoot::{D32(Digest32), D50(Digest)}` (`:207-210`, `byte_len` `:230-235`); `hash_leaf_gf64_32` / `hash_leaf_gf64_50` (`:241-263`); `LigeroMerkle::{M32(MerkleTree32), M50(MerkleTree)}` (`:265-268`, build `:343-362`, open `:379`, verify `:413-422`); `ZkLigeroCommitment { profile, root: LigeroRoot }` (`:795-798`); proof `digest_bytes: u8` + flat `siblings: Vec<u8>` (`:856-858`), decoder accepts only 32 or `DIGEST_BYTES` (`:955-957`) |
| `zk_basefold.rs` | | `ZkDigest::{D32, D50}` (`:1224-1254`); `hash_stage0_leaf`, `hash_inner_leaf` by profile (`:1256-1302`); `store_state_d50` (`:1424-1431`, `out[48]`, `out[49]`); `ZkMerkleTree::{M32, M50}` (`:1433-1436`, `:1449-1453`, `:1500-1522`, `:1555-1573`, `:1590`, `:1616-1628`); `ZkBaseFoldCommitment { profile, root: ZkDigest }` (`:2103-2106`); `ZkBaseFoldProof.inner_roots: Vec<ZkDigest>` (`:2237`); wire `d_bytes = profile.digest_bytes()` (`:2251-2257`, `:2352-2370`); params `digest_bytes` (`:154`, `:235`, `:700`, `:798`) |

The 256-bit side is `Digest32`, `MerkleTree32`, `hash_node32`, `root_from_opening32`
(`dsig-binfield/src/merkle.rs:161-300`) and `hash_nodes32_batch`: not on `DIGEST_BYTES`.

### 2.3 Crates on top

| file:line | item |
|---|---|
| `dsig-v2/crates/dsig-slab/src/slab.rs:127-131` | `SlabOpening { commitment: BinCommitment, .. }` |
| `slab.rs:136-142`, `:148`, `:160-161` | wire `SPO2`: `byte_len` uses `DIGEST_BYTES`; root written and read at that width |
| `slab.rs:208-214` | `bind` absorbs `commitment.root` |
| `slab.rs:338` | canopy `Vec<Vec<Digest>>` |
| `dsig-slab/src/zk.rs:853-858` | hiding slab wire: `LigeroRoot::D50(take(.., DIGEST_BYTES))` |
| `zk.rs:941-946` | `ZkDigest::D50(take(.., DIGEST_BYTES))` |
| `zk.rs:870` | `trace.ligero.digest_bytes == profile.digest_bytes()` |
| `dsig-slab/src/twist.rs:391`, `:404`, `:527`, `:537` | `UmemRoot` fields (section 3) |
| `dsig-v2/crates/dsig-keccak-gkr/src/prover.rs:33-37` | `BatchCommitProof { commitment: BinCommitment, .. }` |
| `prover.rs:43`, `:53-57` | wire literals: capacity `50 + 8 + ..`, `bytes.len() < 58`, `bytes[..50]`, `bytes[50..54]`, offset `54` |
| `dsig-keccak-gkr/src/zk.rs:1001-1009` | `ZkBatchCommitProof { table_commitment: ZkBitCommitment, mask_commitment: ZkCommitment, .. }` |
| `zk.rs:1013` | `byte_len`: `50 + 50` |
| `zk.rs:1256-1260` | both roots absorbed and appended to the statement bytes |
| `dsig-v2/crates/dsig-twist/src/params.rs:213-218` | `UmemRoot::{D32([u8; 32]), D50([u8; 50])}` |
| `params.rs:223-226` | wire tag byte equals the length: `D50 => 50` |
| `params.rs:246-247`, `:275-278` | decoders `50 => bytes.get(1..51)`, `50 => 51` |
| `dsig-twist/src/umem.rs:96-110`, `:243`, `:266` | `ZkDigest::D50 <-> UmemRoot::D50`; `UmemRoot::D50(pcs.commitment().0.root)` |
| `dsig-twist/src/layout.rs:134-136` | transparent Twist transcript absorbs `commitment.root` |
| `dsig-twist/src/zk.rs:1095-1100` | statement binding absorbs `final_root.tag()` and bytes |
| `dsig-v2/crates/dsig-ring-switch/src/bitz_bridge.rs:388`, `:1121` | `mask_commitment: BinCommitment`, `commitment: BinCommitment` |
| `bitz_bridge.rs:376`, `:1128` | `proof_bytes`, `byte_len`: literal `+ 50` |
| `bitz_bridge.rs:950`, `:1068`, `:1138`, `:1148`, `:1234`, `:1308`, `:1312` | root absorbs |
| `dsig-ring-switch/src/bitz_bridge/zk.rs:142`, `:335` | `byte_len` `+ DIGEST_BYTES`; `root: Option<Digest>` |
| `dsig-ring-switch/src/seam.rs:133`, `:144`, `:188` | `c_bin: Option<(&BinPcsParams, &BinCommitment)>`, absorb |
| `dsig-ring-switch/examples/bench_bitz_zk_components.rs:131`, `:160`, `:234`, `:288` | size arithmetic `+ DIGEST_BYTES` |
| `dsig-v2/crates/dsig-compress/examples/bench_wrap.rs:88` | `kib(50 + proof.pcs.to_bytes().len())` |
| `dsig-v2/crates/dsig-agg/src/envelope.rs:18` | `SphincsBatch { boundary_root: Digest, .. }` (section 3) |

### 2.4 The recursive verifier (`dsig-v2/crates/dsig-sheetpan`), a circuit over the 50-byte node

| file:line | item |
|---|---|
| `src/circuit.rs:138-150` | `pack_hash_node_input(left: &[u64; 7], right: &[u64; 7])`: left in words 0..6 (16 bits of word 6), right shifted by 16 bits, `DOMAIN_NODE` at bit 32 of word 12 |
| `circuit.rs:670-677` | Keccak region rules for `hash_node` padding and the `0x1B` domain on `k_merkle` (`m_tot * q` rows), `k_canopy01 + 2` (510 rows), `k_p_vk` (1 row) |
| `circuit.rs:701`, `:704` | leaf rules (`DOMAIN_LEAF` at word 13 of block 3; at word 12 of block 4) |
| `circuit.rs:756`, `:804`, `:1139` | further `DOMAIN_NODE` shift constants (`<< 32`, `<< 16`) |
| `circuit.rs:3370-3501` | witness: `[Digest; STEP_MERKLE0_LEVELS]`, `[Digest; STEP_MERKLE1_LEVELS]`, `[[0u8; 50]; ..]` (`:3378`, `:3424`), `hash_node` replay (`:3381`, `:3427`, `:3501`) |
| `circuit.rs:309`, `:316`, `:3551`, `:3553` | `[0u8; 50]` dummy digests |
| `src/circuit_layout.rs:202` | `ParentProofInput.canopies: [Vec<Digest>; 2]` |
| `circuit_layout.rs:964-985` | `build_genesis_dummy_parent`: `hash_node` chains for `root0`, `root1`, canopies |
| `circuit_layout.rs:1060` | `BinCommitment { root: root0 }` |
| `src/step.rs:45`, `:82`, `:135-143` | `SheetpanStepProof.canopies: [Vec<Digest>; 2]`, wire at `DIGEST_BYTES` |
| `src/transcript_tape.rs:2016-2020` | test root `[u8; 50]` absorbed |

No Lean file under `dsig-v2/lean` or `panzk/lean` mentions `canopy`, `k_merkle` or the node
packing (`grep -rlE 'canopy|kMerkle|k_merkle|packHashNode'` returned nothing): this layout is
in Rust only. The same file computes an application digest with `hash_node`
(`circuit.rs:529`, section 4).

### 2.5 The `BinPcs` verifier as a `sem_vm` program

| file:line | item |
|---|---|
| `panzk/lean/PanZk/Zkvm/SemVmTranscript.lean:100`, `:125` | `absD "binpcs/root0" 50`, `absD "binpcs/inner_root" 50` |
| `panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean:100` | `labelData s "binpcs/root0" 50 ++ labelData s "binpcs/inner_root" 50` |
| `SemVmQueryPhase.lean:110-118` | arena layout: siblings and queue items are seven words, the seventh two bytes |
| `SemVmQueryPhase.lean:176-213` | `spongeState`, `spongeWords` (digest = 6 words + word 6 masked `0xFFFF`) |
| `SemVmQueryPhase.lean:215-225` | `nodeHash` (13 body words, domain `0x1B00000000`) |
| `SemVmQueryPhase.lean:243-249` | `streamDigest` (7 words) |
| `SemVmQueryPhase.lean:1176-1187`, `:1197-1207` | `stmtBytes`, `stmtDigest`, `stmtWords` (section 3) |
| `panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean:3344-3358` | `digest50BlockWord` |
| `SemVmRegionsEmit.lean:3360-3423` | `digest50ClimbBook` (`0x1B`, 7 carried words) |
| `panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs:13` | imports `hash_node`, `Digest` |
| `sem_vm_query_tests.rs:244-248` | `dwords`: `b[..50]` into seven words |
| `sem_vm_query_tests.rs:257-276` | `queue_climb` with `hash_node` |
| `sem_vm_query_tests.rs:322-333` | `stmt_digest` |

### 2.6 Lean models and accounting of class B

| file:line | item |
|---|---|
| `dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean:196` | `vec (2 ^ 20) 50 (take 50)` (siblings) |
| `BinPcsVerify.lean:206` | `Dec.vec 64 50 (Dec.take 50)` (inner roots) |
| `BinPcsVerify.lean:427-429` | `hashLeafGf`, `hashLeafExt`, `hashNode`: `turboShake256List .. 50` |
| `dsig-v2/lean/Dsig/Spine/Batch.lean:1919-1930` | `classicalRomEnvelope` (`2 ^ 400`), `qromEnvelope` |
| `dsig-v2/lean/Dsig/ConcreteSecurity/BinZkPlan.lean:67-68`, `:91`, `:94`, `:207` | `standard128 => ⟨128, 64, 200, 400, 20⟩`, envelopes at 400 |
| `dsig-v2/lean/Dsig/ConcreteSecurity/SecurityTier.lean:63-65` | `tierBudget` with `2 ^ 400` (not checked whether B, F or both use it) |
| `dsig-v2/lean/Dsig/Spine/SheetpanIvcBridge.lean: sheetpan_q_query_union_bound` | IVC budget, now `4 Q_ro^2 / 2^384` (48-byte proof-system digests; was `2^400`) |

Lean `Dsig.Digest50` (`dsig-v2/lean/Dsig/Digest50.lean:31`, `abbrev Digest50 := BitVec 400`) is
not used by any of these: the class-B Lean model works on `Bytes` with literal `50`s. `Digest50`
appears in 31 Lean files (682 hits), all application (`PanZk/Layerless/Mmr.lean` 77,
`SpineTransition.lean` 75, `Bushel/Meta.lean` 58, `UmemPcm.lean` 45, `FutamuraSlabEmit.lean` 44, ...).

## 3. Task 2: commitment roots stored, copied or pinned outside a discarded proof

### 3.1 MUST-CHANGE

| # | file:line | bytes, and the function that computes them |
|---|---|---|
| M1 | `dsig-v2/crates/dsig-twist/src/params.rs:213-218`, `:255-258` | `UmemRoot::D50([u8; 50])` and `UmemBoundary { init_root, final_root }`: the root of the hiding commitment to a memory snapshot. From `ZkBitPcs`: `UmemRoot::D50(pcs.commitment().0.root)` (`umem.rs:243`); from `ZkBaseFold`: `root_from_basefold` (`umem.rs:96-101`). Wire: tag byte `50` then 50 bytes (`params.rs:223-226`, `:246-247`, `:275-278`) |
| M2 | `dsig-v2/crates/dsig-slab/src/twist.rs:391`, `:404`, `:527`, `:537` | `UmemTwistSlabProof.final_root`, `UmemTwistZk.final_root`, `UmemTurnProof.boundary`, `UmemChainProof.roots`: the roots a turn chain carries from one proof to the next |
| M3 | `panzk/crates/panzk-zkvm/src/prefix_umem.rs:287-291`, `:303-309` | `UmemRegionSlot::RwTwistPage { twist_root: Option<UmemRoot>, .. }`: the vat memory tree leaf keeps the Twist root verbatim (`from_twist_root`) |
| M4 | `panzk/crates/panzk-zkvm/src/prefix_umem.rs:648` | `BlindFrameSpine.active_twist_boundary: Option<TwistUmemBoundary>` |
| M5 | `panzk/crates/panzk-zkvm/src/zkml_oracle.rs:138`, `:242` | `ZkMlBonsaiCaveat.required_umem_boundary`, `VerifiedBonsaiLayerReceipt.umem_boundary` (`dsig_twist::UmemBoundary`) |
| M6 | `panzk/crates/panzk-zkvm/src/bushel_host/agent.rs:32-34`; `agent_continuation.rs:187-191`, `:208-211`, `:368-370` | host state `AgentSlot.boundary` holds a `PrefixRadixUmem` whose `RwTwistPage` keeps M3; `over_twist_root`; `boundary()` returns `chain.roots.first/last` |
| M7 | `dsig-v2/crates/dsig-agg/src/envelope.rs:18`, `:129`, `:166` | `EnvelopeClaim::SphincsBatch.boundary_root: Digest`, in the claim and on the envelope wire. It is `comm.root` of `dsig_binfield::pcs::commit` (`batch.rs:73-76`) and is turned back into `BinCommitment { root: *boundary_root }` (`batch.rs:103`, `:171`) |
| M8 | `dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean:9-61` | 53 pinned cases, each with a 50-byte commitment root and the proof bytes; written by `dsig-binfield/src/pcs_verify_kat.rs` (`:18`, `:260-287`; the Rust test fails when the file is stale) |
| M9 | `panzk/crates/panzk-zkvm/artifacts/sem_vm/`: `vp_*.sembook` (22), `vp_*.qpplan` (11), `tx_*.txplan` (11), `tx_*.sembook` (7), `digest50_climb.sembook` (1) | Lean-emitted programs and plans with the 50-byte root offsets and the 7-word node (`emitQpArtifacts`, `SemVmQueryPhase.lean:1835-1857`; `SemVmTranscript.lean:527-534`). Included by `sem_vm_query_tests.rs` (44 `include_bytes!`, `:43-892`) and `sem_vm_transcript_tests.rs` (10) |
| M10 | `panzk/crates/panzk-zkvm/src/sem_vm.rs:265-266` | `DIGEST50_CLIMB_SEMBOOK` and its pinned SHA-256 `b143e542..` |
| M11 | `dsig-v2/crates/dsig-sheetpan/src/step.rs:45`; `circuit_layout.rs:202` | `SheetpanStepProof.canopies` / `ParentProofInput.canopies`: 2 x 256 Merkle nodes kept from one step's proof for the next step's prover (`step.rs:33-34` says the external verifier does not consume them) |
| M12 | `dsig-v2/crates/dsig-binfield/src/pcs_verify_kat.rs:142`; `pcs_plan.rs:289`; `dsig-field/src/merkle.rs:349`, `:373` | test constants `[0u8; 50]` used as Merkle digests |

### 3.2 HOLDS-COPY

| # | file:line | bytes, and why the content or input changes |
|---|---|---|
| H1 | `panzk/crates/panzk-zkvm/src/prefix_umem.rs:277-280` | `digest50_of_umem_root(root) = digest50(b"bushel.umem.twist_root.v1", &[&[root.tag()], root.as_bytes()])`: an application digest of the tag byte and the class-B root. It is the `page_commit` of `RwTwistPage` (`:289`, `:306`) and is recomputed for comparison at `:588-591`, `:757-758` |
| H2 | `prefix_umem.rs:317-321`, `:406-413`; `agent_continuation.rs:214-219`; `bushel_host/agent.rs:61-63` | values above H1: `leaf_digest`, `PrefixRadixUmem::root`, `UmemBoundary::root`, `agent_open_message`. Each is a `digest50` over the one below; their inputs change only through H1 |
| H3 | `panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean:1176-1187`; mirror `panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs:322-333` (`stmt_digest`) | `stmtDigest = TurboSHAKE256(pre ++ root ++ 0^6 ++ claims, 0x2E, 32)`: a 32-byte digest whose input is the BinPcs root padded with six zero bytes to seven words. It is what an accepting query-phase run exposes as `SemVmStatement.settled_root` (`sem_vm_query_tests.rs:915`, `:1022`; field at `sem_vm.rs:891`) |
| H4 | `dsig-v2/crates/dsig-agg/src/envelope.rs:35-63`, `:111-120` | `EnvelopeClaim::statement_digest` absorbs `boundary_root` (`:41`); `BoundEnvelope::binding_digest` absorbs that digest; the binding is absorbed into the proof transcript (`batch.rs:81`, `:105`, `:170`) |
| H5 | `dsig-v2/crates/dsig-sheetpan/src/block.rs:150-152`, `:173`, `:228-233`, `:188` | `step_proof_digest = digest50_framed(.., &[&proof.to_bytes()])`, a digest of whole step-proof bytes (roots, siblings, canopies). Kept in `VerifiedBlockBundle.step`, folded into `binding` and exported in `SpineHeader.binding` |
| H6 | `panzk/crates/panzk-zkvm/src/zkml_oracle.rs:313-318` | `bonsai_receipt_transcript` absorbs `UmemBoundary::to_bytes()` (two tagged roots) |
| H7 | `panzk/crates/panzk-zkvm/src/zkml_oracle.rs:131`, `:355-356`, `:381-382` | `expected_input_commitment: Option<Digest50>` is compared with `receipt.optic_proof.x_commitment.root`: a copy of a WHIR root, class **F** not B. It changes only if F moves with the constant |

Inside-proof uses that hash a root into statement bytes, for reference (not stored):
`dsig-keccak-gkr/src/zk.rs:1259-1260`.

### 3.3 MAY-STAY, but computed by a class-B function today

These are application values. They hold no BinPcs root, yet they are produced by `hash_node`,
`hash_leaf` or `MerkleTree`, so they follow those functions unless the functions are split.

| file:line | bytes |
|---|---|
| `dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs:141-150`, `:153-161` | the sorted-gap nullifier tree: `GapLeaf::hash = hash_leaf(100 bytes)`, `hash_merkle_node = hash_node`. Its leaves are two 400-bit keys, so a leaf is 100 bytes. Its root goes into `NftStateDigest` (`:58`, `:76-92`, 70-byte preimage `12 + 50 + 8`) and `SpineHeader.nft_state` (`block.rs:185`) |
| `dsig-v2/crates/dsig-sheetpan/artifacts/sorted_gap_nft/*.slbc`; `panzk/lean/PanZk/Zkvm/SortedGapNftSlabEmit.lean:42-60`, `:523`, `:771`, `:952` | the Lean-emitted gap circuits: 7-word digests, 13-word `a ‖ b`, domains `0x1A` / `0x1B`, `gap_bridge_node.slbc`; pinned by `SHA256SUMS` (`sorted_gap_nft.rs:475-492`, `:1439`) |
| `dsig-v2/crates/dsig-sheetpan/src/circuit.rs:529`; `stmt.rs:29`, `:16`, `:44`, `:19` | `step_vk_digest = hash_node(&spec_digest, &prog_digest)`, the first 50 of the 130 statement bytes (7 of 17 words), checked in the circuit by one node permutation (`circuit_layout.rs:1887`, rule `circuit.rs:677`) |
| `dsig-v2/crates/dsig-agg/src/envelope.rs:91-100`, `:35`, `:111` | VK digests `hash_leaf(b"dsig-v2/vk/..")`; statement and binding digests squeezed under `DOMAIN_LEAF` at `DIGEST_BYTES` |
| `dsig-v2/crates/dsig-agg/src/symphony_tick.rs:167-173`, `:609`; `wiring.rs:648` | tick statement digest `hash_leaf(&bytes)`; a wiring descriptor digest by `hash_leaf` |
| `dsig-v2/crates/dsig-dark-coord/src/{cce.rs:477, 613, 639; tape_loader.rs:385, 723, 868; dark_dispatch.rs:404, 569; dark_fba.rs:213, 280; circuit.rs:295; active.rs:186}` | statement digests and an admission-root fold by `hash_leaf`; `proof.rs:514` combines three digests with `hash_node` |
| `dsig-v2/crates/dsig-calltree/src/receipt.rs:71-123`; `calltree.rs:215` | receipt hop roots: `MerkleTree::new(leaves).root()` over 50-byte leaf digests. `tests/kat/calltree_kat.txt` not read |

### 3.4 MAY-STAY (application digests; no class-B digest inside)

Items the brief named, each followed one or two calls:

| item | file:line | computed by |
|---|---|---|
| page commitment of an open page | `panzk/crates/panzk-zkvm/src/catena_umem.rs:160-162`, `:164-169` | `digest50(b"bushel.umem.catena.page.v1", [kind, log_words], words)`; `twist_root: None` |
| learner weights page | `catena_umem.rs:757-759`, `:799-803` | `digest50(b"bushel.umem.catena.weights.v3", ..)` |
| Lean page commitment | `panzk/lean/PanZk/Bushel/PrefixUmem.lean:264-275`, `:288-294` | `rwTwistPage (logWords) (pageCommit : Digest50)`: abstract; the hash is the abstract `UmemHash` |
| umem branch hash | `prefix_umem.rs:342-369` | `word_hash50(UMEM_NODE_TAG, ..)` = `turboshake256(.., DOMAIN_IDEAL_ORACLE, 50)` over the 7-word forms; not `hash_node` |
| umem leaf digests | `prefix_umem.rs:317-336` | `digest50(b"bushel.umem.leaf.*", ..)` (value changes through H1 for a Twist page) |
| snapshot | `panzk/crates/panzk-zkvm/src/spined/snapshot.rs:41-47` | checksum `digest50_framed(b"panzk-spined/snapshot/v1", ..)`; fixed sizes `8 + 50 + 8 + 50` |
| MMR | `panzk/crates/panzk-zkvm/src/mmr.rs:25-52` | own node hash under `DOMAIN_MMR = 0x1D`; sized by the shared `DIGEST_BYTES` (`:19`) |
| layerless spine hashes | `panzk/crates/panzk-zkvm/src/layerless_spine.rs:633`, `:650`, `:677`, `:1999`, `:2016` | `turboshake256(.., DOMAIN_SPINE_HASH, ..)`; sized by the shared `DIGEST_BYTES` (`:48`) |
| turn `proof_digest` | `layerless_spine.rs:1014-1020`, `:1049-1056`, `:1237-1239`, `:2065`, `:2640` | a digest of the turn's statement (anchor root, target, legs), not of proof bytes. Read for 2 of the 8 `TurnProof` variants |
| cap-fold | `panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs:57` | `turboshake256(message, 0x1F, ..)` |
| receipts | `dsig-v2/crates/dsig-sheetpan/src/receipt_step.rs:139-151`, `:183-188` | `BushelReceipt { vk_digest, prev_commit, post_commit, nullifier }`; chain root is `[u64; 4]` |
| `vk_digest` of a receipt | `dsig-sheetpan/src/block.rs:681`; `dsig-slab/src/slab_circuit.rs:478`, `:524` | `circuit.digest50()` = `turboshake256(SLBC bytes, DOMAIN_GATE_TABLE)` |
| seal `vk_digest`, obligation tag | `block.rs:391-402` | `digest50_framed` over circuit statement bytes (`slab_circuit.rs:875-877`: tag, `digest50`, `pub_io`, context) |
| admitted VK root, bundle binding | `block.rs:136-145`, `:223`, `:230-233` | `digest50_framed` (the binding also takes H5) |
| step statement | `dsig-sheetpan/src/stmt.rs:27-38` | `genesis_state`, `current_state` are 32 bytes; `step_vk_digest` in 3.3 |
| sem_vm statement | `panzk/crates/panzk-zkvm/src/sem_vm.rs:882-891`, `:2018` | `settled_root: [u64; 4]` = `post_root` or `pre_root` (32-byte arena hash); for the query-phase books see H3 |
| blinded port anchor | `dsig-v2/crates/dsig-slab/src/blinded_port.rs:45`, `:171`, `:227` | salted `TurboShake12` anchor; `BLIND_PORT_ANCHOR_BYTES = DIGEST_BYTES` |
| zkTLS digests | `panzk/crates/panzk-zktls/src/provenance.rs:49`, `:73` | `digest50_framed` |
| outbox, vault | `dreggference/crates/dreggference-wire/src/spine_outbox.rs:97-134`, `:152`; `spine_vault.rs:1459-1505` | own `hash50` / `node_digest` over 7-word forms |
| onion stamps | `onion/crates/dregg-onion/src/stamps.rs:42`, `:75`, `:79`, `:671-676` | word hashes; wire `8 + 8 + 50 + 2420 + 50 + 4` |
| on-chain | `dsig-v2/crates/dsig-solana-wire/src/keccak.rs:5`; `prover.rs:15`, `:93`; `keccak.rs:253` | 32-byte Keccak-256 digests, own tree; `dsig_field` is used only for `XofRng` and a `keccak256` cross-check test. `dsig-solana-sbf/Cargo.toml:19` depends only on `dsig-solana-wire`. No `BinCommitment`, `hash_node` or 50-byte value in either crate's `src` |

MAY-STAY counts by area (files / grep use sites, class A of section 1.2): `panzk-zkvm` 32 / 1068;
`dsig-sheetpan` 8 / 226; `dsig-agg` 8 / 90; `panzk-zktls` 4 / 73; `dsig-dark-coord` 9 / 71;
`dreggference-wire` 2 / 44; `dsig-slab` 3 / 26; `dsig-certs` 2 / 11; `dsig-calltree` 1 / 11;
others 6 / 9; Lean `Digest50` 31 files / 682 hits; `onion` 1 / 6.

### 3.5 UNSURE

| file:line | what I read |
|---|---|
| `dsig-v2/crates/dsig-twist/src/tests.rs:415-425` | `PINNED_PROOF_DIGEST`: FNV-1a over `proof.to_bytes()` of the transparent Twist `prove` on `BinTranscript::new(b"test")`. I did not read `prove` to see whether those bytes hold a Merkle digest or a root-derived challenge |
| `dsig-v2/lean/Dsig/ConcreteSecurity/SecurityTier.lean:63-65` | `tierBudget` uses `2 ^ 400`; callers not read |
| `dsig-v2/crates/dsig-hypergraph/src/kernel_receipt.rs:27`, `:366-382` | a kernel receipt holds WHIR `Commitment`s (class F); only these lines read |

## 4. Surprises

1. `hash_node` and `hash_leaf` build an application tree: the sorted-gap nullifier tree
   (`dsig-sheetpan/src/sorted_gap_nft.rs:142`, `:149`), whose keys are 400-bit digests.
2. `hash_node` computes a verification-key digest (`dsig-sheetpan/src/circuit.rs:529`), and the
   recursive circuit checks it with the same node rule as the Merkle climb (`circuit.rs:675-677`).
3. A class-B root is typed as an application value in two places: verbatim in the vat memory
   leaf (`prefix_umem.rs:290`) and in a signature-batch claim (`dsig-agg/src/envelope.rs:18`).
4. `UmemRoot`'s wire tag is the digest length (`dsig-twist/src/params.rs:223-226`): tag `50`.
5. A WHIR (class F) root is stored as an application `Digest50` (`zkml_oracle.rs:131`, `:355-356`).
6. There are two unrelated `Digest50` types in Rust: aliases of `Digest` and literal `[u8; 50]`
   (section 1.1). They agree only while `DIGEST_BYTES == 50`.
7. Proof systems that would not notice a change of `DIGEST_BYTES`: `dsig-circle-p256`
   (`basefold.rs:108-133`), `panzk-voleith` (`ro.rs:9-10`), `qsag-agg`, the Solana verifier,
   all of `hfhss` (32-byte). `dsig-whir`, `dsig-piop`, `dsig-dark-coord`, `dsig-vulkan` would.
8. The BinPcs plan search prices a sibling at 50 bytes (`dsig-binfield/src/pcs_plan.rs:94`), and
   BinPcs accounting hard-codes 400 digest bits (`pcs.rs:2416-2417`, `accounting.rs:119`,
   `:725`; Lean `Batch.lean:1921-1922`, `BinZkPlan.lean:68`).
9. `STANDARD128.digest_bits` is tied to `8 * DIGEST_BYTES` by a const assert
   (`dsig-binfield/src/zk_ligero.rs:104-106`).
10. The Lean class-B model does not use `Dsig.Digest50`; it has literal `50`s
    (`BinPcsVerify.lean:196`, `:206`, `:427-429`).

## 5. Not checked

- Tests and benches that assert a proof size or a size ceiling (they move with 2 bytes per digest).
- `dsig-vulkan` shaders and its `ligero.rs`; `dsig-whir`, `dsig-piop` internals beyond the lines cited.
- `hfhss/lean`, `dreggference/lean`, `qsag/lean`, `lean/Spec/Dispute58.lean` (10 grep hits for `0x1A` / `0x1B` / node hashing, unread).
- `panzk/lean/PanZk/Bushel/*` beyond `PrefixUmem.lean`; `PanZk/Authmesh/{CapFoldSlabEmit, OnionStampSlabEmit}.lean`; `PrefixSpineSlabEmit.lean`.
- `panzk-zkvm` files not opened: `co_receipt.rs`, `residual_membrane.rs`, `spine_forks.rs`, `spine_sheetpan.rs`, `settlement_wire.rs`, `dark_batch.rs`, `zktls_oracle.rs`, `floor_checker.rs` (only `:205-222`, `:269`), `zk.rs`, `zkhol*.rs`, `zklean.rs`, `bundle.rs`; searched by grep for proof roots and proof bytes only.
- The contents of `*.slbc`, `*.sembook`, `*.qpplan`, `*.txplan`, `SHA256SUMS`, `tests/kat/*.txt` files (binary or unread); which of the 88 `*.slbc` includes embed a 7-word digest layout.
- `dsig-binfield` tests, examples, benches; `zk_opening_profile.rs` and `pcs_fiber_pads.rs` (changed in the working tree).
- Documentation and notes (`*.md`), Python and JS (`dreggference/tests`), `aikwua`, `identity`, `keygate`, `tee-verify`, `veil`, `dark-pouw` (top level).
- Whether any state already written to disk or to a chain holds these values.
