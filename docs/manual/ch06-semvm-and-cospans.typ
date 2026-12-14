#import "_style.typ": *
#import "_diagrams.typ": *

= The semantic virtual machine <ch-semvm>

The capability operating system of Chapters 2–5 rests on one cryptographic execution engine: *`sem_vm`*. Rather than emulating a general-purpose flat register machine inside an arithmetic circuit, `sem_vm` compiles verified multi-region semantic programs directly from Lean 4 into compact binary-field coprocessor books, proves private turns with hiding `ZKU1` openings and `DagPcd` causal-cone recursion, and links heterogeneous proof engines across salted `48 B` `DRGLINK/BUS/v1` cospan ports. Readers unfamiliar with sumcheck, Reed–Solomon proximity testing, LogUp, or Twist & Shout may consult #link(<app-iops-proximity>)[Appendix B] alongside this chapter.

== Multi-region coprocessor execution

Emulating a standard RISC-V CPU inside a zero-knowledge circuit pays an instruction-fetch, decode, and 32-register RAM lookup penalty on every single executed cycle—and when one rare instruction (such as a 1-block Keccak permutation or a 128-bit multiply) needs wide witness rows, a flat single-table CPU circuit pads every ordinary `ADD` row out to that maximum width.

`sem_vm` removes both taxes by turning a Lean-verified program (`SemVmProgram` / `SVB6` `.sembook`) directly into a multi-region coprocessor fabric:

Each static region (`R_0 .. R_(K-1)`) is a Lean-compiled straight-line 64-bit word constraint system (`WordSystem`) with typed semantic effects (`SemEffect`): subcalls, immutable arena reads and allocations, 1-block `TurboShake12`/`Keccak256` sponges, $64 times 64 -> 128$-bit `IntMul`, and `GF(2^320)` binary extension arithmetic. The Rust prover and verifier contain *zero* circuit compiler; they load Lean-emitted `.sembook` bytes and authenticate their `48 B` `SemVmBookDigest`.

Regions called zero times during a turn allocate zero witness rows and zero prover or verifier work. Active regions ($n_k > 0$, padded to $2^("lane_vars")$ with `en = 0` on unused lanes) are proved together by one `RaggedSimdWordAndCo` in $O(sum_k 2^(w_k))$ work without padding narrow regions up to a global maximum width, followed by a rank-1 inner sumcheck collapse so the verifier checks each active static region once in $O(|R_k| + log n_k)$ independent of call depth.

Every call port reads its callee's 8-word record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` through a committed one-hot pointer (`PointerLinkCo`, #link(<appB-lookups>)[Appendix B.3]). Because every region charges `cost >= 1` and every subcall decreases fuel (`books_fuel_strict`), infinite loops are unsatisfiable; exhausting fuel branches to `SemOutcome::OutOfFuel` and reverts `settled_root = (outcome == Ok) ? post_root : pre_root`.

Cons cells `(fst, snd)` and 256-bit hash records `(cell p, cell p^1)` live in one immutable arena queried via `PointerLinkCo`, so only the $O("visited")$ hash compressions touched during execution enter `KeccakSponge1BlockCo`. Under `StateRegime::ExistentialHeap`, the entry circuit certifies $exists "heap"$ consistent with all arena reads and wires `pre_root` solely into the revert mux; books requiring input-state authentication hash their arena root explicitly inside the book. When legacy C or Rust binaries must execute inside `sem_vm`, the 9-region `rv64im_gpt_mmap.sembook` translates every memory access through an explicit KeyKOS `GptCNode` guarded page table (#link(<appA-confused-deputy>)[Appendix A.1], `gptTranslate_capability_no_ambient_authority`, zero ambient RAM) and reflects zero-copy `MmapVerifiedProofData` (`48 B` `mmapObjDigest48`) into `.zolean` predicates and native accelerators via `MmapSemanticPortal`.

== Whole-book verification and hiding ZKU1 openings

Checking large multi-region constraint systems by hand invites subtle wiring bugs—for instance, forgetting to assert `cnt <= 2^depth` when freezing a read-only pointer table lets a malicious prover forge out-of-range arena indices (`CertifiedTable` closes this via `certifiedTable_of_tree_freeze`). `SemBookWP` verifies entire multi-region books formally by assigning each region a relational contract `Spec_r(mem, arg0, arg1, carry, ret) : Prop` and discharging whole-book soundness (`prove_sembook_sound`, `prove_sembook_entry_circuit_sound`) automatically via two backward weakest-precondition engines (`SemBWP` over `SemDsl` and `OpsBWPEnv` over raw `List SOp`). Internally, `OpsBWPEnv` uses an $O(N log N)$ binary-trie `ValEnv` so wide SWAR circuits avoid exponential `BitVec` let-unfolding blowup. A companion static check, `checkBookAnchors`, enforces unique region IDs, single-port chains, and unconditionally active row-0 anchoring (`callRow0`) across peek/shift chained regions while forbidding unanchored jumps into chained tables.

=== Statistical zero knowledge in characteristic two

Transparent `sem_vm` proofs open through `BinPcs` (Lin–Chung–Han additive-subspace Reed–Solomon + ring-switching affine BaseFold; #link(<appB-rs-whir>)[Appendix B.2]) or compressed `SlabAkitaProof`. Private execution inside `Lair`s requires hiding *`ZKU1`* (`ZkPcsMode::Uniform`, `UniformPlan`, `J = 16` packing, `pad_null = 2^"pad_bits" - "queries" >= 5`), which solves two characteristic-2 pitfalls that break prime-field zero-knowledge recipes.

First, Libra's standard prime-field sumcheck mask polynomial sums to zero over ${0, 1}^m$ by placing opposite signs at complementary points. In characteristic 2 ($1 + 1 = 0$), that symmetric construction collapses to the zero polynomial identically (`falsifier_libra_mask_vanishes_char2`), stripping all hiding from sumcheck round polynomials! `ZKU1` replaces it with a characteristic-2 masked sumcheck (`Char2Mask`) whose blind terms remain nonzero over $FF_(2^(320))$.

Second, suppose a `ZKU1` layout reserves too few padding rows (`pad_null = 2^pad_bits - queries < 5`). Because each opened claim-coupling equation constrains 5 `GF(2^64)` limbs of `GF(2^320)`, rank-nullity guarantees a nonzero pad-invariant linear functional $L$ whenever fewer than 5 degrees of freedom remain in the padding nullspace—leaking witness differences with maximal total-variation distance. Pinning `pad_null >= 5` across every deployed `ZKU1` plan closes this leak completely (`shipped_uniform_plans_pad_null_ge_five`). On a Vulkan RX 6750 XT GPU, full hiding `ZKU1` proves in `358 ms`.

#invariant-box(
  "Whole-proof statistical HVZK with zero retry leakage",
  [Over `(openedStage0Pads, claimCouplingExt5, sumcheckRoundPolys, foldChallengeFibers)`, `UniformZkWholeProofHvzk.lean` constructs an explicit involutive affine bijection `uniform_whole_proof_two_witness_bijection` between valid openings of any two witnesses $w_0, w_1$, establishing zero `pRHL` total-variation distance and zero retry or timing leakage (`uniform_whole_proof_zero_retry_leakage`).],
  src: "Dsig/Crypto/UniformZkWholeProofHvzk.lean (uniform_whole_proof_prhl_zero_dist)",
)

#counterexample-box(
  "Insufficient ZKU1 pad nullspace leaks witness coupling",
  [Over any field, whenever `2^pad_bits - queries < 5` on a 1-data-row layout, rank-nullity yields a nonzero pad-invariant functional $L$ that fails to span all 5 `GF(2^64)` limbs of `GF(2^320)`, distinguishing valid witnesses $w_0 != w_1$ with maximal total-variation distance. Every deployed `ZKU1` profile therefore requires `pad_null >= 5`.],
  src: "Dsig/Crypto/UniformZkWholeProofHvzk.lean",
)

== Folding, sharding, and causal-cone recursion

Linear incrementally verifiable computation ($h -> h + 1$) handles a single sequential chain well, yet breaks down when parallel peer histories or diamond-shaped `Soonvar<T>` dependency graphs reconverge. `sem_vm` therefore separates recursive scaling into three specialized gears.

For folding parallel claims within one step, *in-circuit claim folding* (`recursive_claim_fold.sembook`) replays the `0x30` `TurboSHAKE12` word-duplex Fiat–Shamir transcript inside `sem_vm`, checks $K$ deferred child `GF(2^320)` sumchecks, and combines their `CarriedMatrixClaim`s via random linear combination into one parent `SemVmZkProof` plus one deferred `PendingMatrixClaims::decide` per distinct public matrix.

For long sequential traces, *horizontal sharding* (`megacircuit_shard.sembook`) splits continuations that share a read-only `env_root` (`0` extra committed table bits) across $S$ parallel $2^k$-row shards linked associatively by `40 B` `BinExt` grand products $product_s Delta_s (alpha, gamma) = 1$, avoiding inter-shard Merkle re-hashing.

For arbitrary acyclic dependency graphs, *causal-cone `DagPcd`* (`dag_pcd_node.sembook`) verifies $m >= 0$ parent proofs—covering sources, chains, and reconvergent diamonds—linked across salted `48 B` `DRGLINK/BUS/v1` commitments (`DAG_PCD_BUS_SCHEMA = "DAGPCD\0\0"`). Under the post-quantum QROM union bound (#link(<appB-qrom-vole>)[Appendix B.4]) across a causal cone of $M <= 2^(20) = 1,048,576$ proofs, per-node extraction errors accumulate as $epsilon_"tree" <= M dot epsilon_"node"$. Raising each internal node's soundness budget by `max_log2_cone_nodes = 20` bits to `BinZkProfile::Qrom148` (`285` RBR bits, `ZERO_LOSS_128_1M`) guarantees $epsilon_"tree" <= 2^(-128)$ across the entire million-node cone with zero security degradation (`14.67 ms` diamond verification). Finally, `fixed_point_semvm_verifier.sembook` closes the recursion loop by verifying `UniformPlan` shape (`J = 16`, `pad_null >= 5`, `Qrom148` budget), child statements, and `vpBook` `DRGLINK/BUS/v1` port links inside one constant-arity fixed-point statement (`DOM_FP_VK = "SEMFPVK1"`, `DOM_FP_SETTLED = "SEMFPST1"`, @fig-dagpcd-diamond).

#figure(
  diagram(
    spacing: (14pt, 14pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 5.5pt, corner-radius: 4pt, width: 132pt)[
      #set par(justify: false, leading: 0.42em)
      *Genesis / Source Node*\
      #text(size: 7.2pt)[`Qrom148` (`285`b RBR)\ `m = 0` base leaf]
    ],
    node((0, 1), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *Branch Node A*\
      #text(size: 7.2pt)[`dag_pcd_node.sembook`\ `Qrom148` (`DAGPCD\0\0`)]
    ],
    node((2, 1), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *Branch Node B*\
      #text(size: 7.2pt)[`dag_pcd_node.sembook`\ `Qrom148` (`DAGPCD\0\0`)]
    ],
    edge((1, 0), (0, 1), "->", label-side: left, label: text(size: 7.0pt)[`48 B` port]),
    edge((1, 0), (2, 1), "->", label-side: right, label: text(size: 7.0pt)[`48 B` port]),
    node((1, 2), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *Diamond Merge Node (`m = 2`)*\
      #text(size: 7.2pt)[Reconverges A & B (`14.67 ms` verify)\ Union bound: $M <= 2^(20)$ nodes]
    ],
    edge((0, 1), (1, 2), "->"),
    edge((2, 1), (1, 2), "->"),
    node((1, 3), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 220pt)[
      #set par(justify: false, leading: 0.42em)
      *`fixed_point_semvm_verifier.sembook`*\
      #text(size: 7.2pt)[Checks `UniformPlan` (`J=16`, `pad_null>=5`, `Qrom148`),\ `SEMFPVK1`/`SEMFPST1` $->$ $epsilon_"tree" <= 2^(-128)$]
    ],
    edge((1, 2), (1, 3), "->", stroke: 0.9pt + rgb("#2f6b3c"), label-side: right, label: text(size: 7.1pt, fill: rgb("#2f6b3c"))[fixed-point fold]),
  ),
  caption: [`DagPcd` causal-cone diamond recursion. Raising internal node soundness by `20` bits to `Qrom148` (`285`b RBR) pays the union bound across up to $2^(20)$ nodes so the closed fixed-point receipt retains full $128$-bit post-quantum security.],
) <fig-dagpcd-diamond>

== Blinded 48-byte cospan cuts

DreggOS spans heterogeneous proof systems across distinct finite fields: binary-tower `sem_vm` and `MicroVoleith`, `Ring71` lattice proofs (`Phi71LnpLiteZk`), `Fp61/Ext5` quantized zkML sumchecks, and `pqtlsn` web attestations. Embedding one verifier inside another field's circuit incurs steep non-native arithmetic overhead.

Instead, DreggOS composes heterogeneous proofs horizontally along hiding algebraic cuts (`OpenPiop` and `BlindedPortZk`). Categorically, each open proof module denotes a relation on boundary wire valuations; gluing two modules along shared wires forms a cospan whose semantics is a pullback, checked algebraically via Kirchhoff fractional-sum cancellation (`openPiop_kirchhoff_sound`, degree bound $|"poles"| - 1$).

Two naive shortcuts destroy security on a horizontal cut. First, hashing the shared boundary witness $y_"port"$ without a random blind lets any observer dictionary-attack low-entropy witnesses such as payment amounts or leaf indices (`falsifier_unsalted_port_leaks_witness`). Second, letting a prover absorb the port commitment *after* drawing round-0 Fiat–Shamir challenges lets an adversary adaptively splice two unrelated proofs (`falsifier_postChallenge_anchor_allows_splicing`).

DreggOS therefore binds shared boundary wires into a salted `48 B` (`384`-bit `Digest48`, injectively embedded into `50 B` `Digest50`) `DRGLINK/BUS/v1` commitment (@fig-cospan-cut):
$ "sh" &= H("domA", "domB", "schema", "salt"_(0..3), 6), \
  "lo" &= H("sh"_(0..3), "payload"_(0..3)), \
  "hi" &= H("domA" xor 1, "schema", ("payload" xor "salt")_(0..3), "lo"_0, "lo"_1), \
  C_"48" &= ("lo"_(0..3), "hi"_0, "hi"_1) in {0,1}^(384), $
where `domA = "DRGLINK/"`, `domB = "BUS/v1\0\0"`, and `salt != 0` is a 256-bit CSPRNG blind. Both provers absorb `(C_48, sideRole)` into their Fiat–Shamir transcripts before drawing round-0 challenges.

#example-box("Welding Alice's Cell (7, 1) payout to a zero-wait Proof-of-Innocence")[
  When Alice's `Cell (7, 1)` spends a shielded `DRGPOOL5` note (`500` units of `AssetId = 7`), two separate proof engines collaborate without recursive field emulation:
  1. `sem_vm` (under hiding `ZKU1`) proves the `Bushel #7` state transition on `p_active = [0, 1]`, commits to `(note_cm, deposit_leaf_idx, pool_scope)` using a fresh 256-bit `salt` into `C_48 = 0x4d8e...`, and absorbs `(C_48, Export)` before round 0.
  2. `MicroVoleithProver` (Chapter 8, `1.88 ms` native) proves `CleanInclusion ∧ BadGapExclusion` for the same private witness and absorbs `(C_48, Import)` before round 0.
  Any verifier checks both receipts independently and confirms their public `48 B` ports match (`0x4d8e...`), learning neither the deposit leaf index nor any byte of `Cell (7, 1)`'s `4 GiB` archive.
]

#figure(
  kind: image,
  stack(dir: ttb, spacing: 10pt,
    diagram(
      spacing: (10pt, 10pt),
      node-stroke: 0.7pt + luma(60),
      edge-stroke: 0.85pt + rgb("#1f4e78"),
      node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
        #set par(justify: false, leading: 0.42em)
        *Left Proof Engine $Pi_A$*\
        #text(size: 7.2pt)[
          `Pool5JoinSplit` · `R_lrat_rup`\
          `pqtlsn` TLS · `Four-Russians`\
          _Absorbs `(C_48, Export)` pre-r0_
        ]
      ],
      node((1, 0), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
        #set par(justify: false, leading: 0.42em)
        *Blinded Cospan Cut*\
        #text(size: 7.2pt)[
          `DRGLINK/BUS/v1` $C_"48"$\
          Hides witness $y_"port"$\
          `0` cross-field recursion
        ]
      ],
      node((2, 0), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
        #set par(justify: false, leading: 0.42em)
        *Right Proof Engine $Pi_B$*\
        #text(size: 7.2pt)[
          `MicroVoleith` PoI · `.zolean`\
          `CoReceipt` · `Phi71LnpLiteZk`\
          _Absorbs `(C_48, Import)` pre-r0_
        ]
      ],
      edge((0, 0), (1, 0), "->"),
      edge((2, 0), (1, 0), "->"),
    ),
    bitfield-ruler((
      (32, [`lo[0..3]` (`H(sh || payload)`)], [`256b core hash`], rgb("#eaf0f6")),
      (16, [`hi[0..1]` (`H(domA^1, ...)`)], [`128b QROM128 tail`], rgb("#fdf8f2")),
    ), unit-name: "B", total-width-cm: 15.8),
  ),
  caption: [Blinded two-prover cospan welding over the `48 B` `DRGLINK/BUS/v1` commitment. Both engines commit to the hidden boundary witness $y_"port"$ and absorb `(C_48, sideRole)` before round-0 challenges.],
) <fig-cospan-cut>

#spec-card(
  "DRGLINK/BUS/v1 blinded cospan cut and ZKU1 opening",
  tag: "DRGLINK/BUS/v1 (48 B) · ZKU1 (UniformPlan)",
  purpose: [Compose heterogeneous proof systems across hidden boundary witnesses without non-native recursive verification, and prove `sem_vm` books with statistical zero knowledge.],
  inputs: [64-bit `schema`, 256-bit `payload` (boundary witness digest), non-zero 256-bit CSPRNG `salt`, and prover `sideRole` (`Export` or `Import`).],
  outputs: [`48 B` (`384`-bit) `Digest48` commitment `C_48` (injectively packed into `50 B` `Digest50`) welded identically across both accepting proofs.],
  law: [(1) `blindedPort_compose_or_collision`: two accepting proofs sharing `C_48` deterministically return either a composed witness $(x_A, y_"port", z_B)$ or an explicit finite `CollisionAmong H` (zero global hash-injectivity axioms); (2) `blindedPort_rom_salt_hiding`: at most $Q$ of $2^(256)$ salts collide against a $Q$-query ROM adversary.],
  refusals: [All-zero salt (leaks witness), post-challenge port absorption (allows adaptive splicing), or `pad_null < 5` in `ZKU1`.],
  proof: [Dsig/Category/OpenPiop.lean · Dsig/Category/BlindedPortZk.lean · PanZk/Bushel/Spec.lean (drglinkBusCommit48_or_collision)],
)

== Field and ring substrates

Forcing symmetric hashes, lattice encryption, and quantized matrix algebra into one compromise prime field penalizes every workload. DreggOS assigns each subsystem to the algebraic substrate whose native operations match its arithmetic (#link(<appC-cyclotomics>)[Appendix C.1]). Note in particular the distinction between the NTT-friendly prime $p_(61) = 2^(61) - 2^(54) + 1$ (2-adicity 54, powering `Ring71`, `Akita`, and `Four-Russians`) and the Mersenne prime $M_(61) = 2^(61) - 1$ (powering `MaliciousTreeRam` DORAM and 4-prime CRT Horner).

#manual-table(
  (88pt, 126pt, 62pt, 1fr),
  [*Substrate*], [*Field / ring definition*], [*Size / NTT*], [*Deployed subsystems and algebraic niche*],
  [*Binary tower*\ (`dsig-binfield`)],
  [$FF_(2^64) = FF_2 [X] slash (X^64 + X^4 + X^3 + X + 1)$;\ $E = FF_(2^64)[Y] slash (Y^5 + Y^2 + 1)$],
  [$|E| = 2^(320)$\ (char 2)],
  [`sem_vm`, `ZKU1`, `.zolean`, `MicroVoleith`, `DRGPOOL5`, `ObliviousNaming`, `StreamingVole`. Free `XOR`, single-cycle `PCLMULQDQ`/`PMULL`, 64-wide SWAR bit-slicing (`~51x` cheaper Keccak/ChaCha20); $2^(320)$ clears `Qrom148` (`285`b RBR) with zero grinding.],
  [*Pure-quintic Goldilocks*\ (`qsag`)],
  [$p_"GL" = 2^(64) - 2^(32) + 1$;\ $E_"GL" = FF_(p_"GL")[X] slash (X^5 - 3)$],
  [$|E_"GL"| > 2^(319.998)$\ ($2^(32)$ NTT)],
  [`QSAGHQM2`, `zk-Hem v2` (`QSAGZKH2`/`ZKS2`), `QSAGIVC2`. Prime extension degree 5 has zero proper subfields; diagonal Frobenius $sigma(X) = zeta_5 X$ in 4 base muls enables $5 times 5$ Vandermonde OOD blinding and clears `Qrom128` (`264.5`b RBR) with zero grinding.],
  [*NTT `Fp61`, `Ring71`, & Mersenne `M61`*],
  [$p_(61) = 2^(61) - 2^(54) + 1 = 127 dot 2^(54) + 1$;\ $"Ext"_5 = FF_(p_(61))[X] slash (X^5 - X - 5)$;\ $"Ring"_(71) = ZZ_(p_(61))[X] slash Phi_(71)(X) tilde.equiv FF_(p_(61)^(70))$;\ ($M_(61) = 2^(61) - 1$ for DORAM/CRT)],
  [$|"Ext"_5| approx 2^(304.94)$\ ($2^(54)$ NTT)],
  [`Akita` PCS, `DRGWIBE1`, `DRGBLE1`, `pq_ptlc`, `RLWE-IPFE`, `coAkita71`, `Ternary Bonsai`, `Four-Russians`, `LogUp-GKR`; `MaliciousTreeRam` ($M_(61)$). Shift-only mul-free reduction (`reduce122`); irreducible $Phi_(71)$ makes `Ring71` a *field* so every nonzero $Delta_g$ is a unit (constant-norm PTLCs, blinded WIBE, Cuckoo roommate isolation).],
  [*Small-prime & Matrix-FHE companions*],
  [`BabyBear` ($p_"BB" = 15 dot 2^(27) + 1$, `Ext4`/`Ext10`);\ $C_(127)^((7))$ ($cal(O)_W [X] slash (X^(512)+1)$, $N = 9,216$);\ $"GR"(2^(128), 5)$; `Pikku` $ZZ_(q_(49))[X] slash (X^(256)+1)$],
  [$|E_(10)| approx 2^(309.07)$;\ $q_(49)$ 4-lane SWAR],
  [Companion `zkml-research` (`MXFP4` `EinSumcheck`, `D1b` LogUp-GKR, `ZK1`); `C127` 0-council Matrix-FHE LoRA; `GR128` Dark CoW FBA; EVM `PikkuFoldVerifier` (4-lane 256-bit EVM SWAR).],
)

== On-chain EVM sub-verifiers

Ethereum's Cancun EVM supplies 256-bit unsigned integer multiplication (`MUL`) without hardware carryless multiplication (`PCLMULQDQ`). To check binary-tower primitives byte-for-byte on Ethereum without Solidity or `solc`, `Zku1SemVmVerifier.bin` is authored single-source in Lean 4 `EvmDsl` and refined directly against `Jaune`.

Its carryless multiplier (`gf64Mul`, lifted to `extMul` over `GF(2^320) = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`) splits each 64-bit operand into 5 residue classes of bit positions modulo 5 and multiplies them with ordinary EVM `MUL`. Because at most 13 product terms collide at any output bit position, binary carries never escape the 4 zero spacer bits separating adjacent classes; a two-step high-half reduction yields the reduced `GF(2^64)` product. Alongside field multiplication, the contract exposes `keccakP12` (`Keccak-p[1600, 12]`), `duplexRun` (word-duplex Fiat–Shamir absorb/draw/align), addressed `48 B` `TurboSHAKE256` leaf (`0x1A` `binHashLeaf`) and node (`0x1B` `binHashNode`) hashes, `binPathRoot` / `binVerifyPath`, and `binPcsRoundChain` (replaying fold and tail sumcheck rounds), all checked against Rust-generated KAT vectors inside `EvmProg.eval`.

#example-box("Why mod-5 bit spacing turns EVM integer MUL into exact carryless GF(2^64) multiplication")[
  Ordinary integer multiplication propagates carries between adjacent bits, corrupting binary polynomial products (`(1 + x)(1 + x) = 1 + x^2` over $FF_2$, whereas integer `3 * 3 = 9` is lucky, `7 * 7 = 49 = 0b110001` carries into bit 4 instead of giving `0b10101`). Splitting a 64-bit word into 5 bit-masks `M_r` keeping only bit positions $i equiv r mod 5$ places `4` zero spacer bits between consecutive active bits of each slice (`0, 5, 10, ..., 60` has `13` bits). When EVM `MUL` multiplies two masked slices `a_r * b_s`, at most `13` single-bit partial products accumulate at any output bit position $5 k + r + s$: because $13 < 2^4 = 16$, the binary carry uses at most `4` bits and *never* reaches the next active position `5` bits away! Masking out the spacer bits and XORing the 25 partial products recovers the exact 127-bit carryless product using standard EVM `MUL` instructions alone.
]

#rationale("Block-gas scope of Zku1SemVmVerifier.bin")[
  `Zku1SemVmVerifier.bin` intentionally exposes pure `STATICCALL`-safe *sub-verifiers* and does not implement a monolithic `verifyReceipt` entrypoint for raw `ZKU1` receipts. Checking a full `ZKU1` opening on Ethereum would require shipping complete receipt calldata plus running thousands of `Keccak-p[1600, 12]` permutations and hundreds of thousands of `GF(2^320)` products—exceeding a single Ethereum block's gas limit. Single-transaction Ethereum settlement therefore routes through `PikkuFoldVerifier.bin` (`12.77M–15.34M` gas via 4-lane 49-bit SWAR) or `KeccakReceiptVerifier.bin`, while `Zku1SemVmVerifier.bin` supports modular dispute checks and byte-for-byte on-chain verification of individual `BinPcs` rounds and Merkle paths.
]

#spec-card(
  "EVM binary-tower sub-verifier suite",
  tag: "Zku1SemVmVerifier.bin (Jaune-refined STATICCALL)",
  purpose: [Provide byte-for-byte Cancun EVM sub-verifiers for `Keccak-p[1600, 12]`, `Duplex`, `GF(2^64)`/`GF(2^320)`, `0x1A`/`0x1B` `48 B` `BinPcs` Merkle openings, and `BinPcs` sumcheck round chains.],
  inputs: [Pure `STATICCALL` calldata matching Rust `dsig-binfield` and `dsig-field` wire encodings (`keccakP12`, `duplexRun`, `gf64Mul`, `extMul`, `binHashLeaf`, `binHashNode`, `binPathRoot`, `binVerifyPath`, `binPcsRoundChain`).],
  outputs: [Deterministic field elements, `48 B` Merkle roots, path booleans, or final `BinPcs` round-chain claims verified against Rust KAT fixtures.],
  law: [Bit-for-bit parity with `GF2_64::mul`, `BinExt::mul`, `Dsig.Emit.Duplex`, and `Dsig.Spine.BinPcsVerify`; explicitly bounded to single-substep verification (no single-block monolithic `ZKU1` `verifyReceipt`).],
  refusals: [Exceeding `maxOps = 4096` in `duplexRun`, exceeding `hwCap = 256` sponge input words, or malformed calldata/path lengths revert cleanly.],
  proof: [Dreggference/Evm/Zku1SemVmVerifier.lean · Dreggference/Evm/Zku1SemVmVerifierKatData.lean],
)
