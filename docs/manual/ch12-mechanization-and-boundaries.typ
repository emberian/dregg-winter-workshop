#import "_style.typ": *
#import "_diagrams.typ": *

= Formal verification and trust boundaries <ch-verification>

Following Dijkstra's distinction between properties proved inside a formal mathematical model and unproved assumptions of its physical or cryptographic embedding, this chapter catalogs the mechanized claims across Chapters 1 through 11, separates definitional identities from substantive theorems, records the outer implementation and cryptographic trust boundaries, and collects the bibliography for both the main text and Appendices A–D.

== Verification methodology and axiom discipline

Every primary Lean 4 verification module across DreggOS builds against Lean `v4.37.0` with *zero Mathlib dependencies*, *zero `sorry` placeholders*, and *zero custom axioms*. Automated `#assert_std_axioms` and `AxiomGate` checks enforce at compile time that every proved theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three methodological rules govern every claim in this manual. First, *definitional versus substantive tags* (`[Mech-Def]` vs. `[Mech]`) keep structural identities that hold by definition of ID assignment—such as `meta_is_instance_of_itself` in Chapter 3—separate from substantive inductive, algebraic, or cryptographic security theorems. Second, *paired refutation counterexamples and mutation checks* guard against vacuous premises: every major invariant is paired with constructive Lean counterexamples—and, in `CommonsMindModel.lean` for the *Public Operatorless Agent*, exhaustive compile-time BFS model checks with three deliberate protocol mutations—demonstrating that dropping a guard opens a concrete exploit. Third, *Rogaway explicit reductions* avoid global hash-injectivity axioms: because no total function from $512$ bits to $256$ bits can be injective, binding and cospan-composition theorems return a constructive sum in `Type` yielding either the composed witness or an explicit finite `CollisionAmong H` (or short normal-form Module-SIS vector).

== Chapter-by-chapter mechanization ledger

#{
  set text(size: 8.0pt)
  show raw.where(block: false): it => {
    let s = it.text
      .replace("_", "_\u{200b}")
      .replace("/", "/\u{200b}")
      .replace(".", ".\u{200b}")
      .replace("::", "::\u{200b}")
      .replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
    text(font: "DejaVu Sans Mono", size: 7.0pt, fill: luma(28), hyphenate: false, s)
  }
  manual-table(
    (78pt, 126pt, 1fr, 124pt),
    [*Chapter / scope*], [*Primary Lean 4 modules*], [*Mechanized claims (`[Mech]` / `[Mech-Def]` / counterexamples)*], [*Explicit outer trust boundaries*],
    [*Ch. 1–2*\ `Lair`, `Cell`, `BeltLatch`, `PrefixRadixUmem`],
    [`PanZk/Bushel/`: `Lair.lean`, `PrefixUmem.lean`, `UmemPcm.lean`, `CapTpVatMesh.lean`],
    [`[Mech]` `BeltLatch.emit_preserves_historyUnique`, `slashBond_full_worker_loss`, `disjoint_iff_diverges`, `blindFrame_root_invariant`; constructive refuters blocking unexported `SwissCap`s, unauthorized cell freezes, and sub-page `rwTwistPage` slicing.],
    [Rust host (`lair.rs`) and browser `Cipherclerk` WASM (`prf_custody.rs`) mirror Lean transitions; hardware `WebAuthn prf` security and OS CSPRNG entropy.],
    [*Ch. 3*\ `Bushel`, `MetaBushel`, `MeasureRatchet`],
    [`PanZk/Bushel/`: `Meta.lean`, `TabFloorInstance.lean`, `ProtocolClassElab.lean`],
    [`[Mech-Def]` `meta_is_instance_of_itself`; `[Mech]` `upgrade_keeps_identity`, `vk_derived_id_forks`, `dead_code_refines_every_floor`, `unilateral_floor_exit_survives_any_upgrade`, `spatial_floor_exit_layout_free`, `ratchet_strictly_decreases_measure`, `ratchet_chain_finite_bounded_by_initial_measure`; refuters blocking Goodhart feature lobotomy and zero-drop ratchet griefing.],
    [`FloorTheory` is abstract and instantiated per protocol class (`TabFloorInstance`, `RatchetDemo`); circuit-compilation faithfulness for user classes relies on `protocol_class` + `SemBookWP`.],
    [*Ch. 4*\ `Soonvar<T>` & Reactivity],
    [`PanZk/Bushel/`: `Soonvar.lean`; `Dsig/Crypto/`: `StreamingVoleAndKkt.lean`],
    [`[Mech]` `soonPortHeader_binding_or_collision`, `IntervalBound.join_assoc`, `join_comm`, `join_idem`, `triggersLowerGuard_sound`, `resolve_prevents_second_resolve`, `evictExpiredAndCascade_preserves_settledIds`, `fireOnEvent_stays_active_and_blocks_replay`, `sliding_bitmap_at_most_once_sound`; 4 `Soonvar` attack refuters.],
    [Binding reduces to explicit finite `CollisionAmong H`; Rust `soonvar.rs` mirrors Lean `SoonTable` state machine.],
    [*Ch. 5*\ Anchors, Migration, `Anchorcall` & `Powercall`],
    [`PanZk/Layerless/`: `NecessityLaws.lean`, `SpineTransition.lean`; `Dsig/Spine/`: `StatelessGapAndClockWheel.lean`; `Dreggference/Evm/`: `DreggPortal.lean`, `VaultRefine.lean`],
    [`[Mech]` `tier0_order_free`, `live_local_rule_double_spends`, `nf_reorg_invariant`, `price_path_independent`, `stateless_delta_ring_fastforward_sound`, `clock_wheel_level_routing_exact_and_o1_eviction_safe`, `no_dual_spend_window_across_anchors`, `multiCell_freeze_preserves_siblings`, `one_phase_migration_double_spends`, `dreggPortal_refine_entered`, `rotate_chained`; unchained foreign-root rotation refuter.],
    [`FinalityReceipt` source-anchor authentication assumed by `migStep`; consensus finality and honest-work assumptions live in outer `dark-pouw` layer; Solana `SBPFv3` Rust program verified by LiteSVM tests rather than bytecode refinement.],
    [*Ch. 6*\ `sem_vm`, `ZKU1`, `DagPcd`, Cospans, EVM Sub-Verifiers],
    [`PanZk/Zkvm/`: `SemBookWP.lean`, `SemVmRefine.lean`, `Rv64ImGptMmap.lean`; `Dsig/Crypto/`: `UniformZkWholeProofHvzk.lean`, `ZkSumcheckChar2.lean`; `Dsig/Category/`: `OpenPiop.lean`, `BlindedPortZk.lean`; `Dreggference/Evm/`: `Zku1SemVmVerifier.lean`],
    [`[Mech]` `prove_sembook_sound`, `certifiedTable_of_tree_freeze`, `uniform_whole_proof_prhl_zero_dist`, `openPiop_kirchhoff_sound`, `blindedPort_compose_or_collision`, `blindedPort_rom_salt_hiding`, `gptTranslate_capability_no_ambient_authority`, `Zku1SemVmVerifier` KAT parity; refuters for uncertified depth overflow and `pad_null < 5` witness coupling leaks.],
    [HVZK proved for interactive ideal commitments (Fiat–Shamir & salted Merkle hiding outside interactive bijection); `[CWYZ26]`/`[DKT26]`/`[CDHZ25]` proximity/QROM bounds as named hypotheses; `ExistentialHeap` `pre_root` rule; `Zku1SemVmVerifier.bin` covers sub-verifiers only (no single-block `verifyReceipt`).],
    [*Ch. 7*\ `.zolean`, `Swar128` Inductives & Tactics],
    [`PanZk/ZkLean/`: `SemVmBook.lean`, `InductiveKernelCheck.lean`, `ZkLeanStructuralSound.lean`, `ZkLeanInductiveSound.lean`, `ReflectiveTacticBooks.lean`, `ReflectiveTacticLratU64.lean`],
    [`[Mech]` `level_leq_iff_swar128Leq`, `inductiveCheck_strict_positivity_sound`, `inductiveCheck_prop_large_elim_guard_sound`, `recursorSynth_iota_sound`, `zlCheckStructuralSrc_eval_sound`, `lratRupBook_u64_roundtrip_forall_sound`, `farkasLiaBook_sound`, `pacMergeBook_sound`, `ccBook_sound`; refuters blocking `sorryAx`, cyclic derivations, `R_10` hash mismatch, and `R_14` `Nat.mul` high-word overflow.],
    [Offline `lean4export` parser (`zolean_export.rs`) and `ProofCompiler` are untrusted witness generators; soundness rests solely on `zklean_semvm.sembook` pinned by its `48 B` digest in `SemVmBookPins.lean` and the `ZKU1`/`BinPcs` opening envelope.],
    [*Ch. 8*\ `DRGPOOL5`, PoI, Flash `CoReceipt`, Dark CoW, Tabs],
    [`PanZk/Bushel/`: `Pool5CellBridge.lean`; `Dsig/Crypto/`: `MicroVoleithAndFoldSound.lean`, `GaloisRingRlweFba.lean`; `Dreggference/Evm/`: `DreggFiVault.lean`, `VaultRefine.lean`],
    [`[Mech]` `Pool5Note.preimageBytes_eq_135`, `pool5_cell_port_delta_conservation`, `gr128_all_31_points_pairwise_diffs_invertible`, `shamir_gr128_reconstruct_exact`, `monotone_step_curve_no_spoof`, `per_order_complementary_slackness_prevents_surplus_theft`, `farkas_cert_global_gap_sound`, `dreggFiVault_refine_entered` + EIP-1153 `TSTORE` reentrancy proofs; cross-asset laundering refuter.],
    [Solana `coreceipt_flash.rs` and `pool5_payword.rs` verified via LiteSVM integration tests and Rust parity suites; EVM contracts refined directly against `Jaune` (`dreggFiArtifacts_refine_entered`).],
    [*Ch. 9*\ `ObliviousNaming`, `EpochPIR`, `DRGDISC2`/`RABE1`/`WIBE1`/`BLE1`],
    [`Dreggference/`: `ObliviousNaming.lean`; `Dsig/Crypto/`: `SecGatedRelease.lean`, `WitnessKemAndPolicyRabe.lean`, `CuckooModuleBleRbe.lean`, `Phi71LnpLiteZk.lean`, `PikkuFoldSound.lean`],
    [`[Mech]` `zero_reveal_name_syntax_and_gap_uniqueness_sound`, `pir_query_zero_leak_pRHL`, `rabe1_wire_bytes_exact_and_le_4096`, `shipped_wibe1_ring71_noise_lt_p61_div_32`, `honest_seat_never_slashed`, `ble_arity_cost_minimized_at_ternary`, `cuckoo_ble_ind_cpa_security_bound`, `ble_leaf_corrupted_roommate_hop`, `cuckoo_tree_binding_extracts_short_msis`, `da_proof_intermediated_ble_grief_free_sound`; 4 key-distribution counterexamples.],
    [ADPS16 BKZ Core-SVP estimates checked computationally in `lwe_estimator.rs`; Module-LWE / Module-SIS hardness and `[BBL+26]` modular JL projection cited; `pRHL` security reductions operate in ideal MLWE hybrids.],
    [*Ch. 10*\ `Ring71` PQ-PTLCs & `dregg-onion` SURBs],
    [`Dsig/Crypto/`: `PqPtlcUnboundedHops.lean`, `RlweIpfeAndPqAdaptor.lean`; `Dreggference/`: `InterchainConservation.lean`],
    [`[Mech]` `ptlc_unbounded_hop_norm_const`, `ptlc_post_settlement_prhl_zero_loss_256`, `ptlc_signed_bit_decomp_exact`, `ptlc_atomic_extract_or_msis`, `shipped_ipfe_profiles_noise_valid`, `multichain_value_conserved`; mutual exclusion of target fill vs. origin refund and 3 naive-PTLC refuters.],
    [`dregg-onion` (`hornet.rs`, `coded.rs`) and `pq_ptlc.rs` 3-phase persistence verified via end-to-end Rust test suites (`dreggfi_onion_and_pqtlsn_fiat_e2e.rs`) and standard `ML-KEM-768` / `Decaf448` / `POLYVAL` assumptions.],
    [*Ch. 11*\ Physics, zkML, Confidential AI & Public Operatorless Agent],
    [`Dsig/Crypto/`: `StreamingVoleAndKkt.lean`, `CoAkita71.lean`; `Dreggference/`: `FlappyRunSlabEmit.lean`, `ZivCanonicalMatmul.lean`; `Dsig/Category/`: `HypergraphOptic.lean`; `Hfhss/`: `C127OutputSwitch.lean`, `MaliciousTreeDoram.lean`; `PanZk/Bushel/`: `CommonsMindModel.lean`],
    [`[Mech]` `kkt_contact_certificate_conserves_momentum_and_nonpenetration`, `hadamard_selfAdjoint`, `ziv_cross_hardware_bit_deterministic`, `no_mod_p61_wrap_of_bounded_shares`, `ext5_pre_open_randomized_check_unconditional`, Public Operatorless Agent (`openWeights_unique_next_thought`, `immutable_constitution_never_changes`, `timelocked_upgrade_respects_delay` + exhaustive BFS & 3 mutation `#guard`s).],
    [`StreamingVole` hiding assumes fresh uniform masks (not LPN expansion); `hfhss` lacks a single monolithic run-level malicious UC theorem; companion `zkml-research` MXFP4/ZK1 results live in a separate research tree; `frontierZkTls` production mode requires `NotaryAccessStructure::TeeAndCommittee`.],
  )
}

== Outer trust boundaries

For system auditors deploying DreggOS in production, six outer boundaries sit deliberately outside the Lean 4 kernel proofs and must be monitored operationally:

1. *Cryptographic hardness and QROM envelopes:* Post-quantum soundness rests on Module-LWE and Module-SIS over `Ring71`, FIPS 203 `ML-KEM`, FIPS 204 `ML-DSA`, `TurboSHAKE128/256` random-oracle behavior, and the cited Reed–Solomon proximity and QROM bounds (`[BCIKS20]`, `[CDHZ25]`, `[CWYZ26]`, `[DKT26]`).
2. *Interactive-to-Fiat–Shamir gap:* `ZKU1` statistical HVZK (`UniformZkWholeProofHvzk.lean`) is proved in the interactive ideal-commitment model; non-interactive transcript hiding relies on salted Merkle openings and the Fiat–Shamir heuristic.
3. *Host runtime lowering:* While all five Ethereum Cancun EVM contracts (`KeccakReceiptVerifier.bin`, `DreggPortal.bin`, `PikkuFoldVerifier.bin`, `DreggFiSpineBridge.bin`, `DreggFiVault.bin`) are refined directly from Lean 4 `EvmDsl` against `Jaune`, the Rust `Lair` runtime, `dregg-onion`, and Solana `SBPFv3` program rely on single-source Lean-emitted `.sembook`/`.slbc` artifacts paired with Rust parity and LiteSVM test suites rather than full machine-code refinement.
4. *EVM single-block gas scope:* `Zku1SemVmVerifier.bin` verifies modular `ZKU1` sub-steps (`keccakP12`, `duplexRun`, `gf64Mul`, `extMul`, `0x1A`/`0x1B` Merkle paths, `binPcsRoundChain`) and intentionally omits a monolithic single-block `ZKU1` `verifyReceipt`; single-transaction Ethereum settlement routes through `PikkuFoldVerifier.bin` (`12.77M–15.34M` gas) or `KeccakReceiptVerifier.bin`.
5. *Untrusted witness generators versus pinned books:* Offline `.export` parsing (`zolean_export.rs`), `ProofCompiler`, and hardware GPU provers are untrusted; verifier soundness depends solely on matching the `48 B` `SemVmBookDigest` pins checked in `SemVmBookPins.lean`.
6. *Companion research lanes:* Experimental `BabyBear` `MXFP4` `EinSumcheck` and `ZK1` Qwen results cited in Chapters 6 and 11 reside in the companion `zkml-research` repository rather than the primary deployed Rust workspace.

== Bibliography

#{
  set text(size: 8.6pt)
  set par(justify: false, leading: 0.44em, spacing: 4.2pt, hanging-indent: 1.8em)
  let refs = (
    [[ACFY25] G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, "WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification", EUROCRYPT 2025 (IACR ePrint 2024/1586).],
    [[ADPS16] E. Alkim, L. Ducas, T. Pöppelmann, P. Schwabe, "Post-quantum Key Exchange—A New Hope", USENIX Security 2016.],
    [[AES+26] M. Arzaki, M. F. Esgin, M.-J. O. Saarinen, A. Sakzad, R. Steinfeld, "LaTSEC: Lattice-Based Threshold Signatures with Native Non-Interactive Identifiable Abort and Compact Per-Party Storage", arXiv:2611.30063, 2026.],
    [[Bae26] S. Baek, "Verifying Deployed Bytecode Against Executable EVM Semantics, with Exact Gas and No Added Axioms", arXiv:2610.19764, 2026.],
    [[BBL+26] B. Biasioli, M. Bolboceanu, V. Lyubashevsky, A. Merino-Gallardo, M. Osadnik, G. Seiler, P. Steuer, "A Toolkit for Succinct Lattice-Based Zero Knowledge Proofs", IACR ePrint 2026/1289, 2026.],
    [[BCG+19] E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, "Efficient Pseudorandom Correlation Generators: Silent OT Extension and More", CRYPTO 2019.],
    [[BCIKS20] E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, "Proximity Gaps for Reed–Solomon Codes", FOCS 2020 (J. ACM 2023).],
    [[BCS16] E. Ben-Sasson, A. Chiesa, N. Spooner, "Interactive Oracle Proofs", TCC 2016.],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", #link("https://eprint.iacr.org/2025/2166")[IACR ePrint 2025/2166], 2025.],
    [[CWYZ26] A. Chiesa, G. Weissenberg, E. Yogev, K. Z. Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", IACR ePrint 2026/2863, 2026.],
    [[Dia25] B. E. Diamond, "Zero-Knowledge Polynomial Commitment in Binary Fields", IACR ePrint 2025/1015, 2025.],
    [[DKT26] Q. Dao, S. D. Kominers, J. Thaler, "Reed–Solomon Codes Beyond Johnson: Efficient Decoding and Smaller Cryptographic Proofs", #link("https://eprint.iacr.org/2026/2056")[IACR ePrint 2026/2056], 2026.],
    [[DP24] B. E. Diamond, J. Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers (Binius)", IACR ePrint 2024/504, 2024.],
    [[DTW26] Q. Dao, J. Thaler, R. Wambsgans, "Hotwire: Linking zkVM Tables without Fingerprints", IACR ePrint 2026/3226, 2026.],
    [[EMA25] A. Evans, N. Mohnblatt, G. Angeris, "ZODA: Zero-Overhead Data Availability", IACR ePrint 2025/034, 2025.],
    [[FIPS203] NIST FIPS 203, "Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)", 2024.],
    [[FIPS204] NIST FIPS 204, "Module-Lattice-Based Digital Signature Standard (ML-DSA)", 2024.],
    [[FIPS205] NIST FIPS 205, "Stateless Hash-Based Digital Signature Standard (SLH-DSA)", 2024.],
    [[FKdP23] D. Fiore, D. Kolonelos, P. de Perthuis, "Cuckoo Commitments: Registration-Based Encryption and Key-Value Map Commitments for Large Spaces", ASIACRYPT 2023.],
    [[GGJ+25] S. Garg, A. Goel, A. Jain, B. Roberts, S. Sekar, "Malicious Security in Collaborative zk-SNARKs: More than Meets the Eye", IACR ePrint 2025/1026, 2025.],
    [[GHMR18] S. Garg, M. Hajiabadi, M. Mahmoody, A. Rahimi, "Registration-Based Encryption: Removing Private-Key Generator from IBE", TCC 2018.],
    [[Gir87] J.-Y. Girard, "Linear Logic", Theoretical Computer Science 50(1), pp. 1–101, 1987.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, 2025.],
    [[HA20] J. M. Hellerstein, P. Alvaro, "Keeping CALM: When Distributed Consistency Is Easy", Commun. ACM 63(9), pp. 72–81, 2020.],
    [[Hab22] U. Haböck, "Multivariate Lookups Based on Logarithmic Derivatives", IACR ePrint 2022/1530, 2022.],
    [[Har85] N. Hardy, "The KeyKOS Architecture", ACM SIGOPS Operating Systems Review 19(4), pp. 8–25, 1985.],
    [[Har88] N. Hardy, "The Confused Deputy (or why capabilities might have been invented)", ACM SIGOPS Operating Systems Review 22(4), pp. 36–38, 1988.],
    [[HKB17] M. J. H. Heule, M. Kiesl, A. Biere, "Short Proofs Without New Variables (LRAT)", CADE 2017.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, 2026.],
    [[JLC+26] Y. Jiang, L. Liu, Z. Liu, R. Chen, B. Sun, Y. Xue, Y. Luo, S. Fu, "Efficient Three-Party Function Secret Sharing for Secure Transformer Inference", arXiv:2612.16294, 2026.],
    [[KAE+09] G. Klein, K. Elphinstone, G. Heiser, J. Andronick, D. Cock, P. Derrin, D. Elkaduwe, K. Engelhardt, R. Kolanski, M. Norrish, T. Sewell, H. Tuch, S. Winwood, "seL4: Formal Verification of an OS Kernel", SOSP 2009.],
    [[KBF26] H. Khodaiemehr, K. Bagheri, C. Feng, "Ziv Meets Sumcheck: Zero-Knowledge Proofs of Floating-Point LLM Inference", arXiv:2611.29188, 2026.],
    [[KLST26] I. Keidar, A. Lewis-Pye, E. Shapiro, N. Talmon, "Constitutional Consensus for Democratic Governance", arXiv:2505.19216, 2026.],
    [[Kul13] U. W. Kulisch, "Computer Arithmetic and Validity: Theory, Implementation, and Applications", 2nd ed., De Gruyter, 2013.],
    [[Kup14] L. Kuper, R. R. Newton, "LVars: Lattice-Based Data Structures for Deterministic Parallelism", FHPC 2013 / POPL 2014.],
    [[LCH14] S.-J. Lin, W.-H. Chung, Y. S. Han, "Novel Polynomial Basis and Its Application to Reed–Solomon Erasure Codes", FOCS 2014.],
    [[LFKN92] C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic Methods for Interactive Proof Systems", J. ACM 39(4), pp. 859–868, 1992.],
    [[LHJ26] J. Lee, G. Hanrot, S. Jeon, "One Algebra to Multiply Them All: Fast Homomorphic Linear Algebra in Every Encoding", IACR ePrint 2026/3066, 2026.],
    [[LS18] V. Lyubashevsky, G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018.],
    [[Mil06] M. S. Miller, "Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control", PhD Thesis, Johns Hopkins University, 2006.],
    [[Mil09] R. Milner, "The Space and Motion of Communicating Agents", Cambridge University Press, 2009.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[PH23] S. Papini, U. Haböck, "Improving Logarithmic Derivative Lookups using GKR", IACR ePrint 2023/1284, 2023.],
    [[RFC9861] B. Viguier, D. Wong, G. Van Assche, Q. Dang, J. Daemen, "KangarooTwelve and TurboSHAKE", #link("https://www.rfc-editor.org/rfc/rfc9861")[IETF RFC 9861], 2025.],
    [[Rog06] P. Rogaway, "Formalizing Human Ignorance: Collision-Resistant Hashing without the Keys", VIETCRYPT 2006 (IACR ePrint 2006/281).],
    [[SP800-185] NIST SP 800-185, "SHA-3 Derived Functions: cSHAKE, KMAC, TupleHash and ParallelHash", 2016.],
    [[ST25] S. Setty, J. Thaler, "Twist and Shout: Faster Memory Checking Arguments via One-Hot Addressing and Increments", IACR ePrint 2025/105, 2025.],
    [[Var87] G. Varghese, T. Lauck, "Hashed and Hierarchical Timing Wheels: Data Structures for the Efficient Implementation of a Timer Facility", SOSP 1987.],
    [[Win86] G. Winskel, "Event Structures", Advances in Petri Nets, LNCS 255, pp. 325–392, 1986.],
    [[XLC+26] Y. Xue, L. Liu, R. Chen, Y. Jiang, Y. Luo, B. Sun, S. Fu, "Actively Secure Two-Party Function Secret Sharing with Dynamic Cross-Phase Verification", IACR ePrint 2026/1697, 2026.],
    [[YSWW21] K. Yang, P. Sarkar, C. Weng, X. Wang, "QuickSilver: Efficient and Affordable Zero-Knowledge Proofs for Circuits and Polynomials over Any Field", ACM CCS 2021.],
    [[ZLW+26] Z. Zhou, J. Liu, W. Wang, L. Li, S. Li, X. Tang, "Argand: Graph Compilation and Level-Aware Key-Switching for Complex-Packed CKKS Nonlinear Evaluation", IACR ePrint 2026/3271, 2026.],
  )
  for r in refs {
    par(r)
  }
}
