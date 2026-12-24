# Theorem chains: do the statements say what we need, and do they compose?

Audit of 2026-11-29. Trees read: dsig-v2 around `f557175`..`865560f`, panzk around `438a876`, hfhss `dev` at
`169c4de`..`21e8c90`, qsag `83bc76f0`. Line numbers are for those trees and will drift; the
theorem names will not.

For every end-goal claim this file lists each link with its file:line and its statement copied
from the source, plus a status:

- **proved**: a kernel-checked theorem with axioms ⊆ {propext, Classical.choice, Quot.sound}.
- **tested only**: Rust or `#guard` evidence, no theorem.
- **missing**: no statement exists.
- **broken**: the statement exists but does not mean what the chain needs.

A link composes only if its conclusion is literally the next link's hypothesis: the same Lean
constant, about the same object, in the same encoding.

## Action list (P0/P1, plus the P2s that were routed)

Status as of 2026-11-29 18:40 EST: **fixed** (commit), **in progress** (uncommitted work seen
in the owner's tree), or **open** (no commit since the finding was sent). The repository is
given only where it is not dsig-v2. Rows 3 and 4 reflect the theorem statements on 2026-12-02.

| # | sev | owner | where | corrected statement or change needed | status |
|---|---|---|---|---|---|
| 1 | P0 | panzk kernel | panzk `articles/`, `lean/PanZk/OpenTheory` | Vendor the HOL4 `panSem` article pinned by hash, and prove `∃ r, checkText panSemArticle = .ok r ∧ hol4EvaluateEqns ⊆ r.exports` | **partly done** (checked 2026-12-17): `articles/pancake/` vendors 101 articles including `panSem.ot.art.xz`; `checkText` and `checkPanSemEvaluateExact` on export `[139]` run in `panzk-art --check-port`, a runtime check. No Lean theorem states `checkText` of the vendored bytes |
| 2 | P0 | panzk kernel | panzk `HolMeta/EndToEnd.lean:133` ↔ `Pancake/CompileProof.lean:108` | `pan_evaluate_port`: `Pan.evaluate p s = .ok (res,s1) ↔ M.const holEvaluate … (E.prog p, E.state s) = E.res (res,s1)` under `noShMem p` and a deterministic FFI (full form in claim 1 findings) | **stated, conditional** (checked 2026-12-17): `linked_article_pan_evaluate_port` (`HolMeta/PanSemArticleBridge.lean`) is the `↔`, and `hol_linked_article_panSem_entry_sound` (`HolMeta/CompilerBridge.lean`) composes it with `pan_sound`. Both assume a `PanSemArticleModel` (its fields interpret HOL4 `eval`, `lookup_code`, `mem_stores`, ... as the Lean `Pan` helpers) and `Sat` of the residual axioms `residualOpenF Dx u`; neither is instantiated anywhere in the tree. The entry theorem still takes the HOL4 run (`hhol`) and `res ≠ Error` as hypotheses |
| 3 | P0 | dsig-piop | `lean/Dsig/Piop/PiopZkSoundMain.lean` | `piop_zk_sound` covers validated evaluation checks under `SatEval`. Its two-phase counterpart counts the challenges that satisfy the merged statement. | Both Lean bounds are proved. Refinement of the deployed Rust verifier is open. |
| 4 | P0 | binary zkVM | `lean/Dsig/Spine/Batch.lean`, `lean/Dsig/Spine/Circuit.lean` | `binPcs_opening_sound` bounds false openings in the modeled protocol. `circuit_contract_on_table` derives `RowSat` from the row defects, copy constraints and pinned input rows. | Both statements are proved for the Lean model. |
| 5 | P0 | certificates | `crates/dsig-certs/src/nfa_absence.rs:1`, `Emit/CertDescriptorsSound.lean` | Bind the word to a public commitment (`WordCommitment`, 4-limb `244`-bit width-16 `Poseidon2` commitment `nfaWordCommit`) and conclude `Commit (nfaWord σ logRows w) = pubCommit pub → ¬ A.Lang (nfaWord …)` | **fixed** (`NfaAbsenceCircuit` binds the private word to a public 4-limb `Poseidon2` `WordCommitment`) |
| 6 | P0 | dsig-piop | `crates/dsig-piop/src/zk.rs:1` | The doc says "Composed Honest-Verifier Zero-Knowledge" and no composed theorem exists. Say per component what is proved, as `3075ec9` did for the ring switch | open |
| 7 | P0-risk | hfhss D_LWE | hfhss `crates/dark-pouw/src/compact_mlwe.rs:28` | Do not move `D_LWE` to 2048 at Q_PT6: d2048 (`ConcreteSecurity/Shipped/Falsifiers.lean:23`) gives a 111.5-bit attack | not changed (still 2560) |
| 8 | P1 | realcrypto | `Emit/P256EcdsaSound.lean:306` | `ecdsaP256Verify (qx,qy) e (sigR pub w) (sigS pub w) = true` | **fixed** `b017eab` (the Lean RFC 6979 falsifier is open: there is no Lean witness builder) |
| 9 | P1 | realcrypto | `Emit/MlDsa65Sound.lean:319` | Discharge `KeccakPermutationRelation` by a Keccak-GKR proof over `kin.bit`/`kout.bit`; tie `hA`/`hT`/`hmu` to code | obligation named and hypotheses tied to code, `e7acb6f`; honest KAT passes `verify_zk` (`tests/mldsa65_circuit.rs:85`); **discharge open** |
| 10 | P1 | panzk compiler | panzk `Compile/PanCorrect.lean:88`, `Compile/Artifact.lean:503` | Add a decidable `PanSafe` checked by the emitter and conclude `∃ v s1, Pan.evaluate prog s = .ok (some (.Return v), s1) ∧ …` instead of assuming `hev`, `hres` | **fixed** (checked 2026-12-17): `PanSafe`/`panSafeB` (`Compile/PanSafe.lean`), `pan_sound_strong`; `buildPanArtifact_safe` shows the emitter refuses entries failing it, and `emitted_pan_sound` (`Artifact.lean:792`) now concludes the strong form. `pan_sound` itself keeps `hev`/`hres` |
| 11 | P1 | binary zkVM | panzk `Zkvm/BinaryCircuit.lean:34-87` vs `crates/dsig-spine/src/circuit.rs` | Move `GateRow`/`RowSat` into dsig-v2 Lean as the spec the Rust spine verifier refines | open |
| 12 | P1 | dsig-piop | `crates/dsig-piop/src/ir/loader.rs:84` vs `Ir/UnifiedSatAndDcbor.lean:508` | A refinement from the Rust loader and constraint interpreter to `Sat`, or at least `sat` KAT lines for every pinned descriptor on honest and mutated witnesses | **KAT done, refinement open.** `crates/dsig-satkat`: every pinned `PiopDescriptor` (`every_pinned_descriptor_is_registered`; dark-coord R1CS tapes and hypergraph bundles are not descriptors) has an honest witness from its crate's own fill and at least two mutations naming the constraint they break. `lake exe dsig-satcheck` (`lean/SatCheck.lean`) decodes the pinned bytes and evaluates `checkSatBool`, compiled through the proved `checkSatBool_eq_fast` (`Ir/SatFast.lean`, linear-time); `kat/*.txt` holds Lean's verdict, failing constraints, witness hash and the pin of the descriptor without the failing constraints. `tests/sat_kat.rs` regenerates each witness (hash-checked), requires the Rust prove/verify/discharge verdict to equal Lean's, and requires the Lean-pinned weakened descriptor to accept every rejected case. Not covered: Keccak calls are outside `Sat` (gap 3 below); `keccak_calls/flipped_output_bit` is accepted by Lean and the Rust descriptor check, refused only by the ideal Keccak discharge. The refinement theorem itself is open |
| 13 | P1 | (no live owner) | `Emit/GuardrailTurnSound.lean:550` | Prove the perm / `hash_io` / `merkle_chain` part (`decodeState w` is the leaf under `root`), then induct `Inv` from genesis | open |
| 14 | P1 | zero-knowledge | `Crypto/ZkBaseFold.lean:184` | The docstring named a nonexistent `ZkBaseFoldPads`; it must say Lemma 4.4 (`RightInverse S Ainv`) is a hypothesis | **fixed** `e753a0a` (the lemma is still unproved) |
| 15 | P1 | zero-knowledge | all ZK components | One composed statement for one shipped protocol: sumcheck ZK + PCS hiding + coin distribution as a distributional equality | open. Partial: `zk_bitpcs_simulator` (`Crypto/ZkBitPcs.lean:137`, `c19d9a3`) composes the lane blinding with the BaseFold simulator into a fixed-coin bijection of the bit-table opening view for any two tables. It takes Lemma 4.4 (`RightInverse S Ainv`) and the ring-switch identity `hring` as hypotheses, and neither is instantiated for the real packing. Its `view` is the lanes plus the BaseFold `View` (opened symbols, mask claim, combined oracle). It leaves out the Merkle roots, salts and siblings, and the fold messages, all of which `zk_pcs::verify` reads (`zk_pcs.rs:256-264`). No shipped prover is composed with it yet |
| 16 | P1 | hfhss fhe-active | hfhss `lean/Hfhss/ActiveFhe.lean:296`, `crates/dark-pouw/src/coheld5/fp.rs:30` | The Z_Q5 fingerprint bound: of the `Q5^8` key tuples at most `(Q5/229)^8` accept a deviation with `e_j ≢ 0 (mod Q5)` | **fixed** hfhss `ab35872`: `fingerprint_tau8_forgery_zq5` (count ≤ `(Q5/229)^8` of `Q5^8`), composed through `crt5_nonzero` and `fingerprint_forgery_mod_prime`. The inhabitant is `e = [1]`; the falsifier is fingerprint zq5 multiple (`e = [Q5]` is accepted by every key) |
| 17 | P1 | hfhss | hfhss `AuthenticatedShares.lean:225`, `ActiveFhe.lean` | An execution model in which the corrupt custodian's view is independent of `Δ_p`, `η`, `ξ`, and a union over a run of the per-check bounds | open |
| 18 | P1 | hfhss | hfhss `AuthenticatedShares.lean:196,206`; `VerifiedGates.lean:91`; `DarkPouw.lean:875` | State "≤ 2/p61 per sacrificed tuple", the two-dealer argument behind `range_check_sound`, and the p61, k = 2 instance of in-MPC Freivalds | open |
| 19 | P1 | hfhss | hfhss `subring_ct_pt.rs:416` | The default `pt6()` path at K > 688 relies on a float Hoeffding bound that is not in Lean; prove it, or restrict to `worstcase_3c` | open |
| 20 | P1 | qsag | qsag `ZkHemV2PackedFiberCerts.lean:1261` | Construct `SeededScheduleCert env n` for n ∈ 16..28, plus a refinement from the Rust v2 `verify` to `succinctFsAccept (whirOracleIop …)` | open; docstring corrected `07092060`, `fa290dd5` |
| 21 | P1 | qsag | qsag `crates/qsag-agg/src/zk_hem/v2/params.rs:98-101` | A Lean whole-schedule budget for tags 18-19, or the decoders reject them | open |
| 22 | P2 | dsig-piop | `guardrail_envelope.rs`, `sha256_circuit.rs`, `p256_ecdsa_circuit.rs`, `aes128_gcm_circuit.rs`, `nfa_absence.rs`, `farkas_circuit.rs`, `tropical_circuit.rs`, `dsig-calltree/tests/tamper_matrix.rs` | `verify_zk_closed` returning `Err(UndischargedKeccak)` when obligations remain, with a falsifier on a descriptor that carries calls | **fixed** (all call sites now invoke `verify_zk_closed` and reject undischarged Keccak obligations) |
| 23 | P2 | realcrypto | `Emit/Aes128GcmSound.lean:350` | `aes128GcmTag (keyOf m pub w) iv aad ct = tag` | **fixed** `746bc1b` |
| 24 | P2 | this audit | `Emit/Sha256CompressSound.lean:288` | `sha256Compress hin (block pub wit) = hout` | **fixed** `3e7f7ed`, `f45f962` |
| 25 | P2 | hfhss | hfhss `bonsai27b_full_layer0_3proc/mpc.rs:23` | Cite `mac_stream_forgery_fp61`, not the nonexistent `mac_forgery_le_inv_card` | **fixed** `0093478` |
| 26 | P2 | panzk compiler | panzk `Compile/Artifact.lean:480` | One `example` with `buildArtifact … = .ok a` on a small vector, so `emitted_sound` is visibly non-vacuous | **fixed** (checked 2026-12-17): `emitted_sound_inhabited`, `emitted_pan_sound_inhabited`, `emitted_pan_params_sound_inhabited` (`Artifact.lean:1258+`) |
| 27 | P2 | panzk kernel | panzk `HolMeta/Complete.lean:220` | `hasDNE_of_choice_eta (hsel : selectAx ∈ axs) (heta : etaAx ∈ axs) : HasDNE axs`, stated with the HOL4 constant spellings in the articles | **fixed** (checked 2026-12-17): `hasDNE_of_choice_eta` (`HolMeta/Diaconescu.lean:598`) takes HOL4's `SELECT_AX` and the `bool_defs` definitions of `T`, `==>`, `!`, `/\`; `hasDNE_of_boolDefs` takes the 13 `bool_defs.ot.art` axioms |
| 28 | P1 | qsag | qsag `ZkHemV2ComposedZkAndCerts.lean:1345` | A simulator for the full Thm V2.Z view: front rounds 1–5, LogUp sumchecks, Merkle and leaf hiding, Stage ≥ 1, the abort/retry of G1–G3, and the programmable-ROM Fiat–Shamir step | open |
| 29 | P1 | qsag | qsag `ZkHemV2.lean` vs `protocol.rs:758` | The Lean simulators take coins as monomial coefficients, while Rust samples hypercube cells. Prove the Lemma V2.1 bridge, and refine the Lean messages to `pcs.rs::stage0_reduce_with` | open |
| 30 | P1 | qsag | qsag `ZkHemV2Migration.lean:222` | The docstring said the wire view is simulated independently of `sk`; it is three separate coin bijections | **fixed** qsag `51a0652b`, `97e967bd` (docstring); SECURITY.md split-share hiding and the FS-ZK loss are labelled `[open]` |
| 31 | P2 | panzk compiler | panzk `lean/lakefile.toml` | Move panzk onto the dsig revision where `compileRegion_sound` wraps the word backend `compileRegionW_sound`, with the descriptor, statement, witness, port map and cost bound moved to the word layout | **fixed** panzk `01fb1b6` (pins dsig `06953a2`; `emitted_sound`/`emitted_pan_sound` re-established, plus `_decode` forms). Machine-checked at panzk `84f825d` (dsig `6605fe8`): `emitted_sound`, `emitted_pan_sound` and their `_decode` forms elaborate with axioms {propext, Classical.choice, Quot.sound}. panzk `5776276` adds a descriptor-tamper falsifier for `emitted_sound` |
| 32 | P1 | panzk authmesh | panzk `Authmesh/CapFoldSlabEmit.lean:652,739,766` (same pattern `Authmesh/OnionStampSlabEmit.lean:367`) | `TurboShakeCollision := ∃ tag, Nonempty (Digest50.Collision (wordDigest tag))` holds outright: `wordDigest tag` maps every `List (BitVec 64)` to a 50-byte digest, so a collision exists by counting. `regMember_sound` and `capFold_registry_sound` had it as a disjunct of their conclusions, so neither said anything; the onion-stamp batch and nullifier theorems likewise. (It is provable outright: the one-block hash reads only the first 200 bytes, so two 27-word messages differing in the last word collide.) | **fixed** (2026-12-17): `TurboShakeCollision`, `EmptyPreimage` and `wordDigest` are gone from both files. The escape is now `QueryCollision qs`, two distinct messages with equal `wordHash` both drawn from a finite list of calls fixed by the trace and the registry: `pathQueries` (the path's node messages and the tree's beside them), and for the registry the hop's leaf message and the registry's leaf at the slot reached (`regPathQueries`, `RegPathEscape`), plus the trace's own leaf hashing to the empty leaf. `capFold_registry_sound` names the hop (`∃ i < D`) and uses that hop's slot word, grant id and path from `w` (`HopMember`, `capFoldSlabCircuit_sat_implies_hopAttenuation`). `capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation` never used the escape; its statement is unchanged. Every collision the proofs build comes from those listed calls; no message layout was changed. The pool spends had the weaker form of the same pattern: `PoolSpendSlabEmit.PathCollision` quantified the path (`∃ ps`) and the pool theorems quantified the opening, so the escape named no call of the trace. Fixed the same day: `PathCollision` is gone. `poolSpendCircuit_sound` (`DRGPOOL4`) now concludes about the trace's own note `(seedOf w, saltOf w)` and its own path `pathOf w quadDepth` (the steps its masks select, `poolSpendCircuit_sat_implies_path`), with escape `TraceCollision (pathQueries ...)` on that path's calls. For `DRGPOOL5`, `SlotResolved` now reads: some path reaches the root at the slot and every such path, the trace's own included, has two colliding calls among its own `2 * d` node calls (`PathsCollide`, from `paths_collide_of_ne`); `pool5SpendCircuit_sound` also states that each input's commitment and leaf index are the trace's words (`w4 w (inB d i + 972)`, `w (inB d i + 21)`). `SlotResolved.occupied` takes the explicit path. The JoinSplit, consolidate, pay-word, co-receipt and blind-VC theorems that conclude `SlotResolved` get the stronger escape with no statement change. Openings tied to trace words (2026-12-17, `Pool5Spend.SlabAt.SlabSoundAt`: soundness from a fixed builder state, so a postcondition can name allocated words): the EVM JoinSplit (`EvmJsInputAt`; words 48 and `evmJsIn1Base`, table words 48 and 400 in the JSP1/JSP2 port circuits) the TurboSHAKE JoinSplit, flat and banked (`JsInputAt`; word 47 and `jsIn1Base`), and the association proof (`PoiOpeningAt`: deposit note, leaf indices, bus salt and gap bounds at fixed offsets from word `18 + 325 * poiKeccakSlotCount d`, the gap words past the `20 * d` climb words; positions from `SlabAt.Adv`, the words each builder step allocates), and the 8-to-1 consolidation (`ConsolidateOpeningAt w 48`: shared key, guard root and asset at words `48 ..< 60`, slot `k`'s enable mask, asset, amount, app tag, salt and leaf index from `consInBase 48 d k = 710 + k * (665 + 345 * d)`, the output salt after the slots), and the PayWord settlement (`PayWordOpeningAt w 26`: the channel note's asset, deposit, salt, leaf index, channel secret, pay root, tick bounds, owners, `k`, tick preimage, refund, payee salt and settler key at words `26 ..< 70`; the four teeth now take their hypotheses on those words instead of on replayed builder handles), and the co-receipt fill (`CoReceiptOpeningAt w 50`: maker owner root, spend key, guard root, note salt, leaf index, fill secret, remainder, refund salt, bus mask and bus salt at words `54 ..< 87`), and the blind credential (`VcOpeningAt` from word `47 + 325 * keccakSlotCount`: attributes, holder blind and credential leaf index, the scope mask, the root capability, every delegation hop's mask, grant and resulting capability (`VcChainAt`, `HopStepAt`, hop `h` from `vcHopBase`), the leaf capability as the last hop's selected record, the bus mask, schema and salt; positions from `capFoldHopW_adv` and `foldRangeM_soundAt`). `uniformBlindVcCircuit_sound` also states the chain hop by hop against the registry leaves (`VcChainAt` with `RegResolved`). The cap-fold circuit (`CapFoldSlabEmit`, its own hop layout) states its chain on the trace's words too (2026-12-17): `capFoldSlabCircuit_sat_implies_hopAttenuation` concludes `ChainAt` (root record `recOf w 0`, leaf record `recOf w D`, and for every hop `i < D` `HopStepAt`: mask word `w (mW i)` all ones with grant record `grantOf w i` attenuating `recOf w i`, admitted through hop `i`'s own slot word and path (`HopAdmits`), and equal to `recOf w (i + 1)`, or mask word zero with `recOf w (i + 1) = recOf w i`), and `capFold_registry_sound` concludes `ChainAt` against `InRegistry reg`; `ChainAt.valid` gives the earlier `ValidUnrevokedAttenuation`, whose theorem is unchanged. The EVM JoinSplit states membership against the public `poolRoot` with no pool-relative escape; that statement needs `DreggFiVault`'s tree (dreggference) |
| 33 | P1 | panzk sem_vm | panzk `Zkvm/SemVmRefine.lean:2315,2590`, `Zkvm/SemVmLinks.lean`, `Zkvm/SemVmLinkChecks.lean` | `book_sound` / `entry_sound` take the link facts (`hExec`, `hArena`, `hHash`, `hTable`) as hypotheses; `book_sound_ports` derives them from `AdjFact`, `StaticFact`, `AlignedFact`, `TableFact` and the lookup facts, which are what the `dsig-slab` pointer-link, shift, aligned and table checks are meant to certify. Until 2026-12-17 no theorem connected those facts to the `dsig-slab` checks, and the sponge was a free relation | **partly** (2026-12-17). Derived: `SemVmLinks` builds every link `sem_vm.rs` runs as a function of `compile src`'s port lists and a committed trace (`execLink` by record width at the Rust placement, `arenaLink`, `hashLink`, `adjLink`, `staticLink`, `tableLink`, `AlignedOk`), and `links_book_sound` / `links_entry_sound` are `book_sound_ports` / `entry_sound` with every link fact derived from the links holding (`Link.Ok`); the heap is the committed arena (`heapOf`) and the sponge the committed sponge tables (`Trace.spongeRel`), no longer free. `SemVmLinkChecks.trace_sound`: for every book with `LinksWF` (decidable; `allSemBooks_linksWF` for the 14 pinned books) and every trace whose lanes satisfy their circuits, either every enabled lane's record and the entry's are in `BookSem`, or some check of `Trace.checks` (the same links under `rowsDefect`, `PortChecks.groupDefect` per region (the one group of `AdjacentLinkCo` on its segment, since 2026-12-19), `alignedVal`) is zero on at most `coins / \|S\|` of its coin tuples (`rows_lookup_rejects`, `group_defect_rejects`, `aligned_link_rejects`; the 64-bit range premises discharged from `BitVec 64`). `sponge_row_real`, `trace_sound_real`: a sponge record of a witness of `keccakSponge64Circuit` is the one-block Keccak-p sponge of its inputs. Remaining: (a) that an accepting verifier means each defect is zero at the coins it drew (`group_check_sound`, which derives its sum-check from the prover's tables, `LaneBatch.adjacent_lane_batch_sound`, `aligned_link_sound`, `lambda_separation`, `claim_batch_sound` and the opening are not composed into a statement about `PointerLinkCo::verify` or `AdjacentLinkCo::verify`); (b) the one-hot check of the committed pointer chunks (`rows_onehot_rejects`): `trace_sound` takes a pointer to be a word; (c) `hSat`, from the region coprocessors; (d) the sponge coprocessors (`KeccakSponge1BlockCo`, `KeccakInPlaceCo`) giving `trace_sound_real`'s three hypotheses; (e) the hiding mode's masking |

## Summary

| claim | verdict | the first missing or broken link |
|---|---|---|
| 1. panzk: a Pancake program proved in ZK really ran under HOL4 semantics | **does not compose** | (2026-12-17) The `panSem` article is vendored and checked at run time, and the port equation is stated, but only for a `PanSemArticleModel` and residual-axiom `Sat` that nothing instantiates (rows 1, 2). No theorem relates a Rust verifier accepting to `Sat` on either back end; `piop_sound` is about the Lean model `verify`. |
| 2. dsig-v2: a satisfied descriptor means the relation holds | **Lean half holds; verifier half missing** | Six pins were recomputed in Lean and equal the Rust pins. There is no theorem that `dsig_piop::verify_zk` accepting implies `Sat`. Separately, NFA absence is vacuous for its application, P-256's conclusion is implied by the key alone, and ML-DSA-65's Keccak hypothesis is not discharged by any theorem (its Rust verifier returns the obligations as `KeccakPending`). |
| 3. zero-knowledge | **no composed ZK theorem for any shipped protocol** | Only sumcheck, GKR-layer and one-message components exist, all at fixed verifier coins (honest verifier). The sumcheck and GKR results are bijections with no distributional statement; the BitZ masked round has a counting statistical-distance bound over its finite mask space. PCS hiding is not stated (WHIR) or is conditional on an undischarged hypothesis (BaseFold stage 0). |
| 4. hfhss: malicious security and correctness of the 3-custodian pipeline | **islands** | The per-check bounds (MAC 1/p61, sacrifice, fingerprint, settlement, mask binding) are proved and instantiated at the Rust constants, but nothing composes them over a run or models the adversary's view. The fingerprint bound is over GF(229), while the check runs over Z_Q5. |
| 5. qsag: SECURITY.md soundness (ZK half: claim 5b) | **islands, honestly labelled** | The only composed QROM theorem assumes its round-by-round certificate, and no inhabitant of it is constructed at the deployed sizes (whether one exists is open). It is stated over a Lean WHIR model, not the Rust verifier. Tags 18-19 have no Lean budget. |

### Gaps that cut across claims

1. **PIOP soundness for `dsig-piop`** (claims 1 path A and 2): `verify_zk` accepts ⇒ ∃ w, `Sat d pub w`
   except with probability ε. Every descriptor theorem in claim 2 and
   `emitted_pan_sound` in claim 1 stop at `Sat`. The required statement is written out in the
   claim 1 findings (`piop_sound`). (2026-12-17: `piop_sound` in `lean/Dsig/Piop/PiopSoundSat.lean:1306`
   now bounds, for the Lean model `verify` with no deferred columns, the accepting runs whose output
   claims hold on the committed tables `C` when `¬ Sat d pub C`; `piop_zk_sound` is the hiding-mode
   form (row 3). Both take the opening claims holding on `C` as part of the counted event, so PCS
   binding is a separate obligation, and no theorem relates the Rust `verify_zk` to the Lean model.)
2. **Rust interprets the descriptor bytes differently from Lean, as far as anything proves.** The
   TurboSHAKE pin and `--check` make the *bytes* equal. Nothing ties the Rust decoder and the
   zerocheck/LogUp constraint interpreter to `Dsig.Ir.Sat` (`lean/Dsig/Ir/UnifiedSatAndDcbor.lean:508`).
   The cross-language `sat` KATs cover only the piop fixtures.
3. **`Sat` ignores `keccakCalls`.** Rust `verify_zk` returns `KeccakObligation`s, and the realcrypto,
   guardrail and NFA verifiers drop them with `.map(|_| ())`. That is safe today only because those
   descriptors have none. ML-DSA-65 depends on a Keccak relation outside `Sat`.
4. **Existential conclusions that hide the extraction map.** `sha256Compress_sound` (`∃ m`),
   `aes128GcmDescriptor_sound` (`∃ key`) and `p256Ecdsa_sound` (`∃ r s`) are true of almost
   every statement (P-256's always holds for an on-curve key). Their content is knowledge,
   which only an explicit witness-function form expresses. `mlDsa65_sound_witness` and
   `sha256Compress_sound_block` (`lean/Dsig/Emit/Sha256CompressSound.lean`) show that form.
5. **The binary path (spine + BinPcs) has no opening soundness.** `Dsig/Spine/Batch.lean:19` says so,
   and the gate-row semantics `RowSat` lives only in panzk Lean and in a hand-written Rust mirror
   (`crates/dsig-spine/src/circuit.rs`).

### Which link each existing theorem closes

- `compileRegion_sound` ⇒ `pan_sound` ⇒ `emitted_pan_sound`: closes *descriptor `Sat` ⇒ conditional
  panLang result* (claim 1 path A, links 4A to 6A). The theorems take `Pan.evaluate … = .ok` and
  `res ≠ some .Error` as hypotheses, so they do not say the program ran.
- `binary_compile_sound`: closes *GF(2) `RowSat` ⇒ crepLang fragment run* (claim 1 path B). It is
  not connected to `compile_prog_correct`.
- The claim 2 soundness theorems close *`Sat` of the pinned descriptor ⇒ spec relation* for one
  object each. The spec coverage of each one is in its claim 2 section.
- The ZK components close the round-message part of HVZK for one sumcheck or one GKR layer stack,
  relative to a shared `final = f(r)`.

### Changes made in this audit

- dsig-v2 `3e7f7ed`: `sha256Compress_sound_block` concludes `sha256Compress hin (block pub wit) = hout`.
  The existential `sha256Compress_sound` is now its corollary.
  `lean/Dsig/Emit/Sha256CompressExtract.lean` evaluates the extractor on the honest SHA-256("abc")
  witness (it returns `abcBlock`) and shows that a one-row-late extractor does not.
- qsag `07092060`: the docstring of `zkHemV2_deployed_succinct_qrom_soundness_128` lists the
  hypotheses it does not discharge. SECURITY.md no longer cites a theorem that does not exist
  (`multidepth_recursive_qrom_lt_2_neg_128`) and says which multi-depth statement is arithmetic
  and which is the union bound.

The other findings are in files that are being edited elsewhere. They were sent to their owners
with a proposed statement and are listed in each claim's Findings below.

### Moved since the claim 2 reading

`crates/dsig-realcrypto/src/mldsa65_circuit.rs` now has a verifier for the ML-DSA-65 descriptor
that returns the undischarged Keccak obligations as `KeccakPending` (`:628`). The claim 2 text
that says the descriptor "is loaded nowhere" predates it. The Keccak hypothesis of
`mlDsa65_sound` is still not discharged by a theorem.

## Claim 1 (panzk): "a Pancake program proved in ZK means it really ran under upstream HOL4 semantics"


### Verdict

**The claim is not established, and the chain as stated in the audit brief does not compose.** Three separate things go wrong.
1. **No HOL4 Pancake semantics is imported, and nothing connects the HOL kernel model to the Lean Pancake evaluator.** The vendored articles are HOL4 core theories (num, marker, one, combin, sum, option, pair) plus a toy `panZkArticle` (`pz_if`, `pz_seq`, ...). There is no `panSem` article. `checkText_sound` concludes `SeqTrue M …` about HOL terms in an abstract `Model`. `compile_prog_correct` assumes `Pan.evaluate … = .ok …`, where `Pan.evaluate` is a hand-written Lean evaluator (`lean/PanZk/Pancake/Pan.lean:163`). The two theorems share no constant. The port equation is not stated anywhere, and README.md:49 admits this.
2. **Below the compiler there are two disjoint back ends, and the chain conflates them.**
 - Path A, the F_p descriptor through WHIR: Pan → `compile_prog_correct` → `pan_sound` → `emitted_pan_sound` → `compileRegion_sound`, then dsig-piop in Rust.
 - Path B, the GF(2) gate table through dsig-spine/BinPcs: `binary_compile_sound`. Path B is about the crepLang fragment `FStmt` only. It never goes through `compile_prog_correct`.

 So "binary_compile_sound / emitted_sound → … → BinPcs" is not one chain. BinPcs/spine/sumcheck soundness bears only on path B. Path A's proof system is WHIR and dsig-piop, not BinPcs.
3. **Nothing ties an accepting Rust verifier to Lean `Sat`, on either back end.**
 - `spine_sound` and `sumcheck_sound` are abstract algebraic counting lemmas.
 - The `BinPcs` opening is explicitly unproved (`Dsig/Spine/Batch.lean:19`).
 - WHIR security is conditional on paper theorems passed as hypotheses.
 - The Rust gate-row interpreter and the descriptor loader are hand mirrors of Lean defs. They are tested, not proved.

What *is* solid: every Lean link that exists is proved with only `propext`, `Classical.choice` and `Quot.sound` (machine-checked below), and it has real falsifiers. The emitted descriptor bytes are tied to the Lean theorems by `buildArtifact_spec` / `buildPanArtifact_spec` plus the TurboSHAKE pin and `panzk-emit --check`.

### Links

| # | theorem | file:line | status | last commits |
|---|---|---|---|---|
| 0 | HOL4 `panSem` article, checked (`checkText panSemArt = .ok r`) | none | **missing** (only core theories and the toy `panZkArticle` are vendored) | — |
| 1 | `checkText_sound` | panzk lean/PanZk/HolMeta/EndToEnd.lean:133 | proved | (commits 1a9444d, 156e0c3) |
| 1' | `completeness_classes` (not on the soundness path) | lean/PanZk/HolMeta/Complete.lean:220 | proved, conditional on `HasDNE` | (2ef7fa4) |
| 2 | port equation: HOL4 `panSem$evaluate` read in a model = `Pan.evaluate` | none | **missing** (README.md:49, docs/SEMANTIC_ZKVM.md:437 row 1) | — |
| 3 | `compile_prog_correct` | lean/PanZk/Pancake/CompileProof.lean:108 | proved, about the Lean port | (0624ad1, e50f4fc) |
| 4A | `pan_sound` | lean/PanZk/Compile/PanCorrect.lean:88 | proved | (d48a0c7, 0624ad1) |
| 5A | `emitted_pan_sound` / `emitted_sound` | lean/PanZk/Compile/Artifact.lean:503 / :480 | proved | (155354f) |
| 6A | `compileRegion_sound` (dsig; panzk pinned 6d2edc5 at the audit, 6605fe8 as of panzk 84f825d) | Compile.lean:243 at 6d2edc5; Compile.lean:71 since 06953a2, a wrapper of `compileRegionW_sound` (WordCompile.lean:632) | proved | dsig-v2 |
| 7A | dsig-piop (WHIR) accepts ⟹ ∃ wit, `Sat d pub wit` | none | **missing** in Lean; tested (crates/panzk-prove/tests/examples.rs:60,74,89,102) | none (SEMANTIC_ZKVM.md row 14: "not proved in Lean") |
| 4B | `binary_compile_sound` | lean/PanZk/Zkvm/BinaryCompile.lean:142 | proved, about a panzk-local GF(2) row model | (b7c582c) |
| 5B | Rust `dsig_spine::circuit` checks the same `RowSat` | dsig-v2 crates/dsig-spine/src/circuit.rs:1-17,296 | **mirror**, tested only | — |
| 6B | `spine_sound`, `sumcheck_sound` | dsig-v2 lean/Dsig/Spine/Batch.lean:124; lean/Dsig/Piop/TwistSumcheck.lean:337 | proved, abstract; not imported by panzk | — |
| 7B | `BinPcs` accepts ⟹ batched opening statement | none (Batch.lean:19 says so); ZkBaseFold.lean proves only ZK | **missing** | — |
| 8 | Fiat–Shamir | none | **missing** (SEMANTIC_ZKVM.md row 21) | none |

### Per link

#### 1. `checkText_sound` (EndToEnd.lean:133)

```lean
theorem checkText_sound {text : String} {r : Report}
 (h : checkText text = .ok r)
 {th : Thm} (hth : th ∈ r.exports) (C : MClass)
 (hax : ∀ M, C.mem M → ∀ hs c, (hs, c) ∈ thAxs th.axioms th.defs → SeqTrue M hs c) :
 ∀ M, C.mem M → SeqTrue M (th.hyps.map eraseTm) (eraseTm th.concl) :=
```
Key defs: `def SeqTrue (M : Model) (hs : List Term) (c : Term) : Prop := (∀ h, h ∈ hs → Holds M h) → Holds M c` (Deriv.lean:99). `def Holds (M : Model) (t : Term) : Prop := ∃ w : Wt [] t (boolAt 0), holds M w ` (Deriv.lean:68). `structure Model` has `var`, `op`, `const`, `fvar` and `eqStd` (primitive `=` is Lean `=`) (Sem.lean:96).

- **Vacuity.** The hypotheses are satisfiable: `checkText_tdModel` (TypeDefSat.lean:99) and `checkText_tdModel_closed` (:131) build a concrete model `tdModel B V` that discharges `defs`. The toy guards (`OpenTheory/Falsifier.lean:73 #guard okPp example1 == some ["|- T"]`) show `checkText` accepts real text. `hax` is discharged only when `th.axioms = []` (`checkText_tdModel_closed`). For the vendored HOL4 core articles, each `axiom` is an ancestor theorem (README in articles/hol4). No Lean proof discharges `Sat (th.axioms.map axSeq) M` for them. The question "does `Linked`/`linkReports` help?" has a negative answer: Link.lean:28-30 says linking is "an executable check only".
- **Conclusion vs claim.** The theorem is honest: it is soundness of a Lean model of the OpenTheory kernel w.r.t. Lean-valued HOL models. It says nothing about Pancake.
- **Composition with the next link.** **None.** Its output is `SeqTrue M` over `PanZk.OpenTheory.Term`. Link 3's input is `Pan.evaluate p s = .ok (res, s1)` over `PanZk.Pancake.Pan.Prog` / `PanState`. They share no constant, type or encoding. Bridging needs: (i) the panSem article; (ii) a specific model `M` in which the HOL4 types (`α word`, `panSem$state`, `ffi_state`, finite maps) and constants are given Lean meanings, with `Sat` for the article's axioms; (iii) the port equation (link 2).
- **Axioms.** Machine-checked: `[propext, Classical.choice, Quot.sound]`.
- **Falsifiers.**
 - HolMeta/Falsifiers.lean:72 `eqMp_needs_alpha` and :190 `sat_needs_instances` show the weakened statements are false.
 - OpenTheory/Falsifier.lean rejects `badEqMp`, `openDef` and `offInstance`.

#### 1'. `completeness_classes` (Complete.lean:220) and `HasDNE`

```lean
theorem completeness_classes {axs : List (List Term × Term)} (hdne : HasDNE axs)
 (haxb : ∀ q, q ∈ axs → IsBool q.2 ∧ ∀ h, h ∈ q.1 → IsBool h)
 (haxc : ∀ q, q ∈ axs → CleanSeq q.1 q.2)
 {hs : List Term} {c : Term} (hc : IsBool c) (hb : ∀ h, h ∈ hs → IsBool h)
 (hcl : CleanSeq hs c)
 (hvalid : ∀ C : FClass,
 (∀ F, C.mem F → ∀ hs' c', (hs', c') ∈ axs → GSeqTrue F hs' c') →
 ∀ F, C.mem F → GSeqTrue F hs c) :
 Deriv axs hs c :=
```
```lean
def HasDNE (axs : List (List Term × Term)) : Prop :=
 ∀ (H : Term → Prop) (t : Term), IsBool t → Proves axs H (neg (neg t)) → Proves axs H t
-- neg t := semEqTerm t tmF bTy ; tmF := (λp. p) = (λp. T) (Consistent.lean:139)
```
- **Current state.** `HasDNE` is discharged only by `hasDNE_of_axiom (h : dneAxiom ∈ axs)` (Witness.lean:48) and its instance `dne_hasDNE : HasDNE [dneAxiom]` (Complete.lean:279).
 - `dneAxiom := ([neg (neg p)], p)` is a panzk-invented sequent stated with the term encoding `tmF`. It is not a HOL4 axiom. No HOL4 article contains it: HOL4's `F` is the constant `HOL4.bool.F` and `¬` is a constant, so the term never appears verbatim.
 - So for any axiom list actually produced by `checkText` on a vendored article, **`completeness_classes` is still conditional on `HasDNE`.**
 - The live HolLogic.lean (438a876, "Diaconescu ... from Hilbert choice", HolLogic.lean:10-11) is building connectives toward deriving DNE from choice. No `HasDNE` theorem exists there yet (grep: no `HasDNE` in HolLogic.lean).
- **Satisfiable?** Yes, non-vacuously. `dne_consistent : Consistent [dneAxiom] (fun _ => False)` (Complete.lean:265) and `exists_derivModel_dne` (Complete.lean:283) give a consistent theory with a general model that has `HasDNE`. Whether `HasDNE []` (the ten rules alone) holds is open; Witness.lean:16 says "not proved here".
- **Relevance.** `completeness_classes` has **no users** (grep over PanZk/ and the exe roots) and is the converse direction. It is not on the path of claim 1. It carries no P0 for this claim.
- **Axioms.** Checked: `[propext, Classical.choice, Quot.sound]`.

#### 2. Port equation (missing)

grep for `panSem` across the Lean tree: zero hits. The HOL4 side exists only as `hol4/pancakeVectorScript.sml`, which EVALs `panSem$evaluate` to produce vectors/pan.sexp (32 `pan-eval` vectors) and vectors/crep.sexp (47 `crep-eval`). `Pancake/Check.lean` replays them against `Pan.evaluate` / `Crep.evaluate`, and `PancakeTooth.lean` mutates them. That is **tested only, on 79 finite points**. Known structural divergences, each of which the equation would have to carry:
- `Pan.evaluate` returns `.error` on `ShMemLoad`/`ShMemStore` (Pan.lean:312).
- The FFI is a fixed `deterministicOracle` (Pan.lean:306), not HOL4's parametric `ffi_state`.
- Words are fixed at 64 bits.
- Finite maps are association lists.
- No `semantics` (the clock limit, divergence) is defined (CompileProof.lean:36-40).

**Answer to (b): yes, it is a hand mirror.** `PanZk.Pancake.Pan` is written by hand and is not derived from any import.

#### 3. `compile_prog_correct` (CompileProof.lean:108)

```lean
theorem compile_prog_correct (code : List (Name × Pan.Function)) (start : Name)
 (s : PanState) (t : CrepState) (res : Option PanResult) (s1 : PanState)
 (hs : state_rel s t) (hsc : s.code = code) (htc : t.code = compileToCrep code)
 (hsl : s.locals = [])
 (hloc : ∀ item ∈ code, localisedProg item.2.body = true)
 (hsize : (progEvents code).length < 2 ^ 64)
 (hdom : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome)
 (hev : Pan.evaluate (.Call none start []) s = .ok (res, s1)) (hres : res ≠ some .Error) :
 ∃ res1 t1, Crep.evaluate (.Call none start []) t = .ok (res1, t1) ∧
 state_rel s1 t1 ∧ res_rel (progCtxt code) t s1 t1 res res1 := by
```
- **Vacuity.** Inhabited by the PanTooth example (`code7`, PanTooth.lean:31-79) and the 6 compile vectors.
- **Conclusion vs claim.** This is a faithful port of upstream `pan_to_crep` at one clock, between two *Lean* evaluators, with the restrictions its docstring lists (no globals, no shared memory, no `semantics`). It is not about HOL4.
- **Composition.** The input `Pan.evaluate` is not the output of link 1 (see link 1). The output feeds `pan_sound` literally: PanCorrect.lean:110 applies it to `crepOf s code`.
- **Axioms.** Checked: `[propext, Classical.choice, Quot.sound]`.
- **Falsifiers.** CompileProof/Falsifier.lean:
 - `not_locals_rel_bad` (:77) and `wrong_map_caught` (:105): a wrong variable map is caught.
 - `error_not_preserved` (:122): `hres` is necessary.
 - `global_not_preserved` (:136): `localisedProg` is necessary.
 - `old_call_continues` (:179).

#### 4A. `pan_sound` (PanCorrect.lean:88)

```lean
theorem pan_sound (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) (body : Stmt)
 (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
 (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
 (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
 (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
 (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
 (s : PanState) (hready : PanReady code s) (hholds : Holds L sIn s)
 (res : Option PanResult) (s1 : PanState)
 (hev : Pan.evaluate (.Call none start []) s = .ok (res, s1)) (hres : res ≠ some .Error) :
 ∃ v, res = some (.Return v) ∧
 ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
 (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
 s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
 s1.clock = sOut.m.clock.toNat := by
```
`def Holds L sIn s := s.memaddrs = addrsFrom L.base sIn.m.mem.length ∧ s.memory = memFrom L.base sIn.m.mem ∧ s.clock = sIn.m.clock.toNat`.
- **Vacuity.** Inhabited: PanTooth.lean builds every hypothesis for `body7`.
- **Conclusion vs claim.** It is **weaker than "it really ran"**. It is conditional on `hev ∧ hres`: *if* the panLang run succeeds and does not raise `Error`, *then* it returned `sOut`. A satisfying witness does not imply that the source run succeeds; the run may raise `Error` or throw. This is upstream's `pan_to_crep` restriction, inherited, and README.md:44 states it honestly. For an end-to-end ZK claim it means a proof can be accepted for a program whose source semantics is `Error`. Contrast `emitted_sound` (crepLang), whose conclusion is an unconditional `Crep.evaluate prog initial = .ok (none, …)`.
- **Composition.** It uses `compile_prog_correct` and dsig's `compileRegion_sound` on the same constants (PanCorrect.lean:103,110). Good.
- **Axioms.** Checked: clean.
- **Falsifier.** PanTooth.lean:56 pan wrong return unsat and :79 pan needs ok.

#### 5A. `emitted_sound` (Artifact.lean:480) / `emitted_pan_sound` (Artifact.lean:503)

```lean
theorem emitted_sound {name : String} {prog : Crep.Prog} {initial : CrepState}
 {er : Option CrepResult} {ef : CrepState} {a : Artifact}
 (h : buildArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
 (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
 ∃ (p : FStmt) (base : Word) (sIn : MSt),
 FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
 d = compileDescriptor (layoutOf base sIn) p ∧
 ∀ (sOut : MSt) (wit : TableAssignment), sOut.Shaped (layoutOf base sIn) →
 Sat d (statementOf (layoutOf base sIn) p sIn sOut) wit →
 Crep.evaluate prog initial = .ok (none, sOut.toCrep initial base) := by
```
```lean
theorem emitted_pan_sound {name : String} {prog : Pan.Prog} {initial : PanState}
 {er : Option PanResult} {ef : PanState} {a : Artifact}
 (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
 (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
 ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout) (sIn : Proc.St),
 prog = .Call none start [] ∧ Proc.panEntry initial.code start initial.clock = some body ∧
 MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
 L = panLayout body base m ∧ sIn = panInput body m ∧ d = Proc.panDescriptor L body ∧
 Proc.PanReady initial.code initial ∧ Proc.Holds L sIn initial ∧
 ∀ (sOut : Proc.St) (wit : TableAssignment), sOut.m.Shaped L → sOut.m.ok = true →
 Sat d (Proc.panStatement L body sIn sOut) wit →
 ∀ (s : PanState), Proc.PanReady initial.code s → Proc.Holds L sIn s →
 ∀ (res : Option PanResult) (s1 : PanState), Pan.evaluate prog s = .ok (res, s1) →
 res ≠ some .Error →
 ∃ v, res = some (.Return v) ∧
 ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
 (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
 s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
 s1.memory = memFrom L.base sOut.m.mem ∧ s1.clock = sOut.m.clock.toNat := by
```
- **Vacuity.** `h` is inhabited only by running the emitter (artifacts in crates/panzk-prove/artifacts). There is no Lean `example` with `buildArtifact … = .ok a`, so the inhabitant is tested, not proved. P2.
- **Conclusion vs claim.**
 - The crep version is strong: the run evaluates to the claimed state.
 - The pan version inherits the conditional `Pan.evaluate … = .ok ∧ res ≠ Error` (see 4A).
 - Both fix the descriptor to *the program and the input state read from a vector* (`initial`). The statement is "this program from this public input reaches sOut", not a program-generic verifier.
- **Composition with the Rust verifier (answer to (c), path A).**
 - Bytes: the Lean theorem quantifies over `d` decoded from `a.cbor`. Rust loads `a.cbor` under a TurboSHAKE256 pin (`PiopDescriptor::from_canonical_dcbor`, dsig-v2 crates/dsig-piop/src/ir/loader.rs:87). `panzk-emit --check` (Emit.lean:24,37) compares the bytes on disk with the Lean output. **The bytes are the same.**
 - Decode and meaning: Rust's decode, `build` and constraint checking of those bytes, and the WHIR prover/verifier, are not proved to implement Lean `Dsig.Ir.Sat` (UnifiedSatAndDcbor.lean:508). The loader comment claims backing by "bijection theorems", but those are Lean encode/decode round-trips. No theorem is stated about the Rust code.
 - Revisions (at the audit; since panzk 01fb1b6 the Lean dep has moved to the word backend, 6605fe8 as of 84f825d): the Lean dep is dsig 6d2edc5 (lakefile.toml). `panzk-prove` uses 1c693e2 and `panzk-zkvm` uses bac5013. I checked that `crates/dsig-piop/src` and `lean/Dsig/Ir` have no diff between 1c693e2 and 6d2edc5, so this is not a live mismatch today. Still, three pins is a drift hazard (P2).
- **Axioms.** Checked: clean, for both.
- **Falsifiers.**
 - Lean: Artifact.lean:587 prev clock, :608 no wf; Compile/Falsifier.lean:34 wrong final value unsat, :66 no exit check.
 - Rust: examples.rs:60 tampered public output, :74 different output, :89 tampered witness bit, :102 changed descriptor fails the pin.

#### 6A. `compileRegion_sound` (dsig-v2 Compile.lean:243 at 6d2edc5; since 06953a2 it is a wrapper of `compileRegionW_sound` at Compile.lean:71, and panzk 01fb1b6 pins 06953a2)

```lean
theorem compileRegion_sound {a b : Nat} (r : Region a b) (hr : r.IsWord) (hfit : regionCost r ≤ 2 ^ 24)
 (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64)
 (wit : TableAssignment) (hsat : Sat (compileRegion r) (regionStatement r ins outs) wit) :
 outs = r.eval ins := by
```
- **Status.** Proved, axioms clean (checked).
- **Composition.** It is used on the same constants by `pan_sound` (PanCorrect.lean:103). At 6d2edc5 panzk used the bit backend. Since panzk 01fb1b6, `compileRegion` is the word backend (`Compile.lean:40-48`), with the same `outs = r.eval ins` conclusion; see action row 31.

#### 4B. `binary_compile_sound` (BinaryCompile.lean:142)

```lean
theorem binary_compile_sound (L : Layout) (amb : CrepState) (p : FStmt) (hwf : p.WF L)
 (hb : p.BoundsWord) (o x y : Nat → Bool)
 (hsat : RowSat (rows (regionGates (fragRegion L p))) o o x y)
 (hokIn : decodeWords o 0 (nPorts L) (okPort L) = 1)
 (hokOut : outputWords o (regionGates (fragRegion L p)).length (nPorts L) (okPort L) = 1) :
 Crep.evaluate p.toCrep ((decodeState L (decodeWords o 0 (nPorts L))).toCrep amb L.base) =
 .ok (none, (decodeState L (outputWords o (regionGates (fragRegion L p)).length (nPorts L))).toCrep amb L.base) := by
```
```lean
def RowSat (rs : List GateRow) (pin : Nat → Bool) (o x y : Nat → Bool) : Prop :=
 ∀ (r : Nat) (h : r < rs.length),
 x r = o rs[r].opx ∧ y r = o rs[r].opy ∧
 (if rs[r].live then o r = rs[r].rhs (x r) (y r) else o r = pin r)
```
- **Vacuity.** `pin = o` makes the input-row clause trivially true, which is the intended "no public statement" form. The other hypotheses are inhabited by `rowSat_complete` / honest wires (BinaryCircuit.lean:268 honest and).
- **Conclusion vs claim.** It covers the crepLang *fragment* `FStmt` with effects externalized. It is not about panLang and does not go through `compile_prog_correct`. The source the slice actually proves (`sliceK`) is linked to it only via `run_sound` / `slice_sound` and the open rows 5, 7, 8 of SEMANTIC_ZKVM.md §9.
- **Composition (answer to (c), path B).**
 - `GateRow`, `rows` and `RowSat` are a **panzk-local Lean model** (BinaryCircuit.lean:34-87).
 - dsig-v2 has no Lean definition of the spine circuit check: grep for `GateRow`/`RowSat` over dsig-v2/lean returns 0 hits.
 - `crates/dsig-spine/src/circuit.rs` is a hand-written Rust mirror. Its comments cite `PanZk.Zkvm.BinaryCircuit.GateRow.rhs` (circuit.rs:2,296).
 - The table bytes come from `panzk-zkvm-emit gates`. `slice.rs:36 the_generated_wires_are_the_emitters` checks wires, not a proof.
 - So the conclusion concerns a separate Lean model, joined to the Rust checker by tests only.
- **Axioms.** Checked: clean.
- **Falsifiers.**
 - BinaryCircuit.lean: false output rejected (:271), uncopied operands accept false output (:282), xor is not or (:293).
 - slice.rs: forged result (:194) and others.

#### 6B/7B. Spine, sumcheck, BinPcs

```lean
theorem spine_sound (m : List Bool → R) (cops : List (Coprocessor R))
 (contract : ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.Holds m) → c.relation)
 (failed : ∃ c ∈ cops, ¬ c.relation) (S : List R) (hS : S.Nodup) :
 (S.filter fun η => decide (OpeningHolds m (allClaims cops) η)).length ≤
 (allClaims cops).length - 1 := by
```
```lean
theorem sumcheck_sound (S : List R) (hS : S.Nodup) (N : Nat) (degAt : Nat → Nat)
 (Tsum : List R → R) (G : List R → UniPoly R)
 (hG : ∀ pref r, pref.length < N → (G pref).eval r = Tsum (pref ++ [r]))
 (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
 (hsum : ∀ pref, pref.length < N → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
 (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ Tsum []) :
 ((tuples S N).filter
 (fun rs => decide (scRun P degAt [] claim rs = some (Tsum rs)))).length * S.length
 ≤ degSum degAt 0 N * S.length ^ N := by
```
- **Contracts.** `spine_sound` takes each coprocessor's contract as a hypothesis (`contract`). No theorem instantiates `Coprocessor` with `relation := RowSat (rows …) …` and the zero-check's claims, so the contract for the circuit coprocessor is unproved. SEMANTIC_ZKVM.md row 16b says the same: "tested; open in Lean".
- **`OpeningHolds`.** It is an algebraic statement about `m`. That an accepted `BinPcs` proof implies it is "not proved here" (Batch.lean:19).
- **ZkBaseFold.lean.** It proves only the ZK simulator bijection, not soundness.
- **Imports.** panzk does not import `Dsig.Spine`; `#print axioms Dsig.Spine.spine_sound` from panzk fails with Unknown constant.
- **WHIR.** `Dsig/ConcreteSecurity/WhirShipped.lean:164+` gives bounds under hypotheses `BCIKS20_Thm1_4_UniqueDecoding U`, `ACFY24_Thm5_2_RbrTerms U`, which are paper theorems assumed, not proved.

#### Axiom check

The command was `lake env lean <scratch file>` in panzk/lean, using the existing oleans. TypeDefSat's olean is older than its source (being edited), so I did not import it directly; EndToEnd imports it transitively from its built olean. Every name below depends on `[propext, Classical.choice, Quot.sound]` only: `checkText_sound`, `checkText_sat`, `completeness_classes`, `exists_derivModel_dne`, `compile_prog_correct`, `binary_compile_sound`, `emitted_sound`, `emitted_pan_sound`, `Proc.pan_sound`, `compileRegion_sound`.

### Findings

- **P0 — no HOL4 panSem import exists.** articles/ (articles/hol4/README.md table; articles/panzk/panZkArticle.thms.txt). The vendored articles are 7 core theories plus a toy `pz_*` article, so link 0 is absent. Needed:
 ```lean
 def panSemArticle : String := … -- bin/build --otknl of src/…/panSemScript, pinned by sha256
 theorem panSemArticle_checks : ∃ r, checkText panSemArticle = .ok r ∧ hol4EvaluateEqns ⊆ r.exports
 ```
 (Accepting it at runtime and pinning the bytes would be acceptable, as long as that is stated.)
- **P0 — `checkText_sound` and `compile_prog_correct` do not compose: the port equation is missing.** EndToEnd.lean:133 vs CompileProof.lean:108; README.md:49. `Pan.evaluate` (Pan.lean:163) is a hand mirror checked on 79 EVAL vectors. Missing theorem, with the encodings made explicit:
 ```lean
 structure PanInterp (M : Model) where
 prog : Pan.Prog → semTy M.var M.op holPanProgTy
 state : PanState → semTy M.var M.op holPanStateTy
 res : Option PanResult × PanState → semTy M.var M.op holPanResTy
 inj : Function.Injective res
 theorem pan_evaluate_port {r : Report} (hck : checkText panSemArticle = .ok r)
 (M : Model) (hM : ∀ th ∈ r.exports, Sat (thAxs th.axioms th.defs) M) (E : PanInterp M)
 (p : Pan.Prog) (s : PanState) (res : Option PanResult) (s1 : PanState)
 (hshm : noShMem p) (hffi : E.oracleIsDeterministic) :
 Pan.evaluate p s = .ok (res, s1) ↔
 M.const holEvaluateName .undef holEvaluateTy (E.prog p, E.state s) = E.res (res, s1)
 ```
 Here `hshm` and `hffi` record the shared-memory error and the fixed FFI oracle. The `↔` (not `→`) matters for `pan_sound`'s `hev`. Note also that `checkText_sound` only discharges models where every recorded axiom holds. For the HOL4 axioms (BOOL_CASES_AX, ETA, SELECT, INFINITY and ancestor theorems), a `Sat` proof for the chosen model is itself an obligation. No instance exists for any non-empty `th.axioms`.
- **P0 — no theorem joins an accepting verifier to `Sat`, on either back end.** Path A (dsig-piop/WHIR) is SEMANTIC_ZKVM.md row 14, "not proved in Lean". Path B (spine + BinPcs) is Batch.lean:19 plus rows 16b, 17, 20. The circuit coprocessor's `contract` for `spine_sound` is not instantiated. Missing, for path A:
 ```lean
 theorem piop_sound (d : CanonicalDescriptor) (pub : TableAssignment) (P : PiopProver) :
 Pr[(ch : Challenges) ↦ verifyPiop d pub (P.run ch) ch = true] > εPiop d →
 ∃ wit, Sat d pub wit
 ```
 with `verifyPiop` a Lean definition that the Rust `dsig_piop::verify` refines (differential tests are acceptable if stated as such). Missing, for path B:
 ```lean
 theorem circuit_contract (gs : List Gate) (m : List Bool → BinExt320) :
 (∀ cl ∈ (circuitCo gs m).claims, cl.Holds m) →
 RowSat (rows gs) (wiresOf m) (wiresOf m) (xOf m) (yOf m)
 theorem binPcs_opening_sound (vk) (proof) (cls : List (Claim BinExt320)) (η) :
 BinPcs.verify vk cls η proof = true → OpeningHolds (committedTable vk) cls η -- up to ε
 ```
- **P1 — the chain as stated conflates two back ends.** BinaryCompile.lean:142 vs Artifact.lean:503. `binary_compile_sound` is about `FStmt` (crepLang fragment) and the GF(2) table; `compile_prog_correct` feeds only the F_p path (`pan_sound`, PanCorrect.lean:110). There is no panLang → binary-table theorem. Either state `binary_pan_sound` (panLang entry → `RowSat` → `Pan.evaluate`), or restrict claim 1 to path A and drop BinPcs from it.
- **P1 — `pan_sound` / `emitted_pan_sound` do not say the program ran.** PanCorrect.lean:96 and Artifact.lean:522-524. The conclusion is conditional on `Pan.evaluate … = .ok (res, s1) ∧ res ≠ some .Error`. A satisfying witness is compatible with a source run that errors (for example a shape mismatch the compiled crep code does not see), or with `.error` (shared memory). For "really ran", one needs either a static check proved to exclude `Error`, or the strengthened conclusion:
 ```lean
 … Sat d (Proc.panStatement L body sIn sOut) wit → ∀ s, PanReady … s → Holds L sIn s →
 PanSafe prog s → -- decidable, checked by the emitter, proved sufficient
 ∃ v s1, Pan.evaluate prog s = .ok (some (.Return v), s1) ∧ …
 ```
 `emitted_sound` (crepLang) already has the strong form.
- **P1 — the GF(2) gate-row semantics is a panzk-local Lean model mirrored by hand in Rust.** panzk BinaryCircuit.lean:34-87 vs dsig-v2 crates/dsig-spine/src/circuit.rs:4-17,63-65,95-137. dsig-v2's Lean has no `RowSat`. The parse and check rules (`live == (r < inputs)`, operand ordering) exist only in Rust, and they are tested. Move `GateRow`/`RowSat` into dsig-v2 Lean as the spec the spine verifier refines, and have panzk import it.
- **P1 — the Rust descriptor decoder/interpreter is not proved to agree with Lean `decodeDescriptorBytes` / `Sat`.** dsig-v2 crates/dsig-piop/src/ir/loader.rs:84-103 vs lean/Dsig/Ir/UnifiedSatAndDcbor.lean:508. The pin and `--check` guarantee identical *bytes*, not identical *meaning*. This is distinct from the PIOP soundness gap.
- **P2 — `HasDNE` discharge.** Complete.lean:220, Witness.lean:34,48. It is discharged only for theories containing the panzk-invented `dneAxiom`, never for a `checkText` axiom list. It is off claim 1's path (`completeness_classes` has no users). The target statement for the HolLogic work:
 ```lean
 theorem hasDNE_of_choice_eta {axs} (hsel : selectAx ∈ axs) (heta : etaAx ∈ axs) : HasDNE axs
 ```
 It should be stated with the HOL4 constant spellings that actually appear in the articles, or with an explicit bridge from `tmF` to `HOL4.bool.F` under its definition.
- **P2 — three dsig revisions are pinned.** panzk lean/lakefile.toml pins 6d2edc5; crates/panzk-prove/Cargo.toml 1c693e2; crates/panzk-zkvm/Cargo.toml bac5013. There is no relevant diff today (checked `crates/dsig-piop/src`, `lean/Dsig/Ir`), but nothing enforces the agreement. Add a check that the Rust and Lean revisions match, or a hash of the `Ir`/loader sources.
- **P2 — the `buildArtifact … = .ok a` hypothesis has no Lean inhabitant.** Artifact.lean:480,503. It is inhabited only by running the emitter. Add one `example` on a small vector so that `emitted_sound` is visibly non-vacuous.
- **P2 — the README's chain table claims "dsig-piop … loads under a pin" as part of the verified compiler story without flagging the gap.** README.md:5-12. The real state is in docs/SEMANTIC_ZKVM.md §9 (rows 1, 14, 20, 21), which is the accurate one; README.md:49-54 covers only the evaluator gap.


## Claim 2: a satisfied descriptor means the relation holds

Per theorem:

- guardrailTurn_sound: composes but spec partial
- sha256Compress_sound: composes to pinned bytes + correct spec (one compression only)
- compileHedgeTreeAutDescriptor_tree_sound: composes to pinned bytes + correct spec (test-only consumer)
- mlDsa65_sound(_witness): composes but spec partial
- p256Ecdsa_sound: composes but spec partial
- aes128GcmDescriptor_sound: composes to pinned bytes + correct spec (tag check only)
- compileNfaAbsenceDescriptor_sound: composes but spec partial (the relation it states is trivially true)
- compileWotsMerkleWiringDescriptor_sound: composes but spec partial. PIOP link "verify_zk accepts => Sat": missing (tested only) for every one.

### Verdict

The descriptor half of claim 2 holds as far as Lean goes. For every named theorem, the descriptor in the theorem's `Sat` hypothesis is the same Lean constant the emitter serializes. I recomputed `descriptorCborBytesAndPin` in Lean for six of them (sha256_compress, guardrail_turn, treeaut_bool, p256_ecdsa, aes128_gcm_m2, mldsa65_verify), and each pin is byte-for-byte the hex constant in the Rust `include_bytes!` loader (`PiopDescriptor::from_canonical_dcbor` checks TurboSHAKE256 before it decodes). All top theorems have clean axioms (`propext, Classical.choice, Quot.sound`). No Rust verifier I traced replaces the descriptor with a hand-written relation. `dsig-agg/src/wiring/relation.rs` is a second *interpreter* of the pinned wiring descriptor, not a mirror. Its descriptor-to-GF(2) translation is tested, not proved.

The verifier half of claim 2 ("the verifier accepting means the descriptor is satisfied") is **not mechanised for any of them**. No Lean theorem connects `dsig_piop::verify_zk` (per-table zerocheck, LogUp-GKR / masked fractional sumcheck over Fp61/Ext5, Libra masks, WHIR) to `Sat`. The Lean sumcheck and PCS files are about other protocols or other properties:
- `Piop/Twist*`: the Twist memory argument.
- `Crypto/ZkSumcheckChar2`, `BitzZkGkr*`, `ZkBaseFold`: zero-knowledge simulators in characteristic 2 (not soundness).
- `ConcreteSecurity/Whir*`: error arithmetic only, with the coding and WHIR theorems taken as hypotheses.

Commit df90af6 says so itself: "verify_zk reaches it only through the PIOP's own soundness error, which is not mechanised".

On the spec side:
- **SHA-256 and AES-GCM** are against faithful transcriptions with KATs.
- **ML-DSA-65** covers Algorithm 8 steps 8–13 on decoded inputs. Its Keccak hypothesis is not discharged by anything that runs.
- **P-256** is stated as `∃ r s, verify …`. For a prime-order curve that is a theorem about the key alone.
- **Guardrail** covers the arithmetic transition but not the state commitment.
- **NFA-absence** proves a statement that the empty word already satisfies.

### Links

| # | theorem | file:line | status | last commits |
|---|---|---|---|---|
| 0 | `Sat` (semantics; ignores `keccakCalls`) | lean/Dsig/Ir/UnifiedSatAndDcbor.lean:508 | def | — |
| 1 | `guardrailTurn_sound` | lean/Dsig/Emit/GuardrailTurnSound.lean:406 | proved (Sat ⇒ TurnRel) | ede8e3d/1e79284 |
| 1b | `guardrailTurn_step` | lean/Dsig/Emit/GuardrailTurnSound.lean:550 | proved, hyp `hS` undischarged | same |
| 2 | `sha256Compress_sound` | lean/Dsig/Emit/Sha256CompressSound.lean:288 | proved | 840250d |
| 3 | `compileHedgeTreeAutDescriptor_tree_sound` | lean/Dsig/Emit/Relations.lean:3099 | proved | 1035087/ab96a13 |
| 4 | `mlDsa65_sound_witness` / `mlDsa65_sound` | lean/Dsig/Emit/MlDsa65Sound.lean:319 / :389 | proved under an undischarged Keccak hypothesis; satisfiability not shown | e16d2c3/516247e |
| 5 | `p256Ecdsa_sound` (via `ECfg.ecdsa_sound`) | lean/Dsig/Emit/P256EcdsaSound.lean:306 (:112) | proved; statement weak | baecccd/d425be0 |
| 6 | `aes128GcmDescriptor_sound` (+`_open`) | lean/Dsig/Emit/Aes128GcmSound.lean:350 (:360) | proved | 6e5a3f9 |
| 7 | `compileNfaAbsenceDescriptor_sound` (+`nfaAkia_sound`, `nfaKthFromEnd_sound`) | lean/Dsig/Emit/CertDescriptorsSound.lean:959 (:1003, :1007) | proved; the relation is vacuous for the application | 5582bc1 |
| 8 | `compileWotsMerkleWiringDescriptor_sound` | lean/Dsig/Emit/WotsMerkleWiring.lean:245 | proved; Rust re-derivation tested only | 82aa1ad/03a130e |
| 9 | PIOP: `verify_zk` accepts ⇒ ∃ w, Sat (w.h.p.) | crates/dsig-piop/src/zk.rs:958 | **missing** (tested only) | — |
| 10 | emitter bytes = on-disk bytes = Rust pin | lean/Main.lean, crates/dsig-realcrypto/src/pinned.rs:51-80, crates/dsig-agg/src/guardrail_envelope.rs:51-55, crates/dsig-piop/tests/common/mod.rs:13-30 | checked (6 pins recomputed in Lean); `dsig-emit --check` timed out | — |

#### Pin evidence (link 10)
I ran `lake env lean` on scratch files that `#eval (descriptorCborBytesAndPin <def>).2`. Results:

| def | Lean pin | Rust pin constant |
|---|---|---|
| `sha256CompressDescriptor` | 36d0ff34…f29565 | pinned.rs:54 identical |
| `guardrailTurnDescriptor` | 29445584…0e8d26 | guardrail_envelope.rs:52 identical |
| `treeAutBoolDescriptor` (= `compileHedgeTreeAutDescriptor boolHedgeTreeAutSpec 4 4 3 4`) | eb4839d7…19229d | tests/common/mod.rs:14 identical |
| `p256EcdsaDescriptor` | d65eabbd…2ea247 | pinned.rs:74 identical |
| `aes128GcmDescriptor 2` | b36a2954…e7dcb4 | pinned.rs:58 identical |
| `mlDsa65Descriptor` | f25a4b78…fbe38e | pinned.rs:78 identical |

`.lake/build/bin/dsig-emit --check ..` (read-only mode) did not finish within 600 s and was killed, so I did not machine-check the full set (aes m4/m7, p256_modmul, nfa, wots). The `.olean` for GuardrailTurnSound (04:19) is older than its source (04:40, docs commit ede8e3d). The axiom result for link 1 is therefore of the built version.

Axioms (machine-checked): every theorem in the table, plus `emitted_turn`, prints `[propext, Classical.choice, Quot.sound]`. The P-256 side conditions use `decide +kernel`, not `native_decide`.

---

### Link 0: `Sat`

```lean
def Sat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Prop :=
 (∀ g ∈ d.polyGates, polyGateSat d pub w g = true) ∧
 (∀ p ∈ d.logupPulls, logupPullSat d pub w p = true) ∧
 (∀ b ∈ d.linmemBuses, linmemBusSat d pub w b = true) ∧
 (∀ bb ∈ d.beforeBounds, beforeBoundSat d pub w bb = true)
```
- `CanonicalDescriptor` has a sixth field, `keccakCalls`, which `Sat` does not mention. Rust `verify_zk` returns those as `Vec<KeccakObligation>` for the caller. Every realcrypto, guardrail and NFA verifier drops the result with `.map(|_| )`. That is harmless only because those descriptors have `keccakCalls := []`. Rust checks this only with `debug_assert!(keccak.is_empty)` on the prover side (sha256_circuit.rs:232, p256_ecdsa_circuit.rs:693, aes128_gcm_circuit.rs:499).
- The Rust loader's semantics match Lean on the points I checked: preprocessed columns must have exactly `2^log_rows` values (loader.rs:355 vs `validateTable`), and the LogUp/LinMem sums are over Fp61. This is a second implementation of the `Sat` semantics. No Lean statement relates it to `checkSatBool`; `lean_kat.txt` has 11 `sat` lines for the piop fixtures only, none for the realcrypto, guardrail or NFA descriptors.

### Link 1: `guardrailTurn_sound` / `guardrailTurn_step`

```lean
theorem guardrailTurn_sound {pub w : TableAssignment} {tool : Nat}
 (hαF : pubNat pub "alpha_f" ≤ 65536) (hαS : pubNat pub "alpha_s" ≤ 65536)
 (htool : ToolOneHot pub tool) (h : Sat guardrailTurnDescriptor pub w) :
 TurnRel (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost") tool
 (pubNat pub "tier") (decodeWitness pub w) := by
```
```lean
theorem guardrailTurn_step {pub w : TableAssignment} {tool : Nat}
 (hP : (decodePolicy pub).WF) (hscore : pubNat pub "score" < 2 ^ 16)
 (hcost : pubNat pub "cost" < 2 ^ 40) (htool : ToolOneHot pub tool)
 (hS : (decodeState w).Inv) (h : Sat guardrailTurnDescriptor pub w) :
 ∃ S' : State, step (decodePolicy pub) (decodeState w) (pubNat pub "score") (pubNat pub "cost")
 tool = some S' ∧ ...
 S'.Inv ∧ pubNat pub "tier" = tierOf (decodePolicy pub) S'.ewmaFast := by
```
`ToolOneHot pub tool := ∀ k, k < 32 → pub "turn" s!"tool_{k}" 0 = Fp61.ofNat (if k = tool then 1 else 0)` (GuardrailTurnSound.lean:247).
- **Vacuity.** `hαF`/`hαS` are discharged by Rust `Policy::is_well_formed` (`alpha < 2^16`), which `verify_turn` checks (guardrail_envelope.rs:781). `htool` is discharged by `set_turn_public` (:671-673), which sets `tool_k = (k == tool)`. `hscore`/`hcost`: `public.terms.in_range` (:785). The Rust honest-turn tests accept proofs, so `Sat` is inhabited under the Rust semantics. In Lean, satisfiability rests on the falsifiers only.
- **Conclusion vs claim.** `TurnRel` is the field-level transition relation. It does not mention the `perm` table, the `hash_io`/`merkle_chain` buses or the slash line, which the module doc admits. So the predecessor `decodeState w` is whatever the prover committed: nothing proved binds it to the public `root`/commitment. `guardrailTurn_step` needs `hS : (decodeState w).Inv`, which the verifier does not check (the turn gates do not range-check the predecessor). The doc says that carrying it across turns "needs the hash_io bus and the binding of the commitment, which this file does not prove."
- **Composition.** `emitted_turn : guardrailEmittedDescriptors.lookup "guardrail_turn" = some guardrailTurnDescriptor := rfl`. The pin matches (above). Rust `verify_turn` calls `verify_zk` on that descriptor.
- **Falsifiers.** [shaved fast average rejected](https://github.com/emberian/dregg-winter-workshop/blob/64f4a27d5/dsig-v2/lean/Dsig/Emit/GuardrailTurnSound.lean) (:589) and [threshold crossing rejected](https://github.com/emberian/dregg-winter-workshop/blob/64f4a27d5/dsig-v2/lean/Dsig/Emit/GuardrailTurnSound.lean) (:605). Rust tests at guardrail_envelope.rs:1102-1212 (`a_shaved_risk_average_is_rejected`, `a_state_outside_the_accumulator_is_rejected`, …).

### Link 2: `sha256Compress_sound`

```lean
theorem sha256Compress_sound (pub wit : TableAssignment) (hin hout : Vector UInt32 8)
 (hpubIn : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hin{i}" 64 = Fp61.ofNat (hin[i]).toNat)
 (hpubOut : ∀ (i : Nat) (hi : i < 8), pub "round" s!"hout{i}" 64 = Fp61.ofNat (hout[i]).toNat)
 (hsat : Sat sha256CompressDescriptor pub wit) :
 ∃ m : Vector UInt32 16, sha256Compress hin m = hout := by
```
- **Spec.** `sha256Compress` (RealCryptoDescriptors.lean:110) is FIPS 180-4 §6.2.2:
 - K constants §4.2.2 (:64-72, first 0x428a2f98, last 0xc67178f2);
 - Σ0 = rotr 2/13/22, Σ1 = 6/11/25, σ0 = 7/18/shr3, σ1 = 17/19/shr10, all correct;
 - Ch and Maj correct, schedule correct.
 
 The KAT is `#guard sha256Compress shaH0 abcBlock == ba7816bf…` (:118), i.e. SHA-256("abc"). It is evaluated by the compiler, not proved in the kernel. Padding, the fixed IV and multi-block chaining are out of scope: this is one compression with a free `hin` and an **existential, private** block.
- **Vacuity.** The Lean witness generator `Sha256CompressFalsifiers.lean:143` `#guard accepts sha256CompressDescriptor honest.1` is evaluated on the full descriptor. Rust `honest_abc_block_proves_fips_digest` passes.
- **Hypotheses.** `hpubIn`/`hpubOut` are discharged by `Sha256Circuit::public_inputs` (sha256_circuit.rs:214), which writes `h_in`/`h_out` at `FIN_ROW` = 64 via `io_column`.
- **Conclusion.** `∃ m` hides the extraction map. The proof uses `block pub wit` (:294). For a random-like compression, almost every `(hin, hout)` has some preimage block, so the Prop alone says little; knowledge content needs the explicit form (P2 below).
- **Composition.** The pin matches. Rust `Sha256Circuit::get` loads `Pinned::Sha256Compress` and `verify` calls `verify_zk` on it (no mirror).
- **Falsifiers.** Sha256CompressFalsifiers.lean:151-187 (schedule word, sched pop, chain, round_a, round_e: each rejected, and accepted with the gate removed). Rust sha256_circuit.rs:68-139 (`regression_wrong_public_h_out_rejected`, `regression_forged_schedule_word_rejected`, `regression_padding_row_acting_as_round_rejected`, …).

### Link 3: `compileHedgeTreeAutDescriptor_tree_sound`

```lean
theorem compileHedgeTreeAutDescriptor_tree_sound (A : HedgeTreeAutSpec)
 (logNodes logSteps logHtab logVtab : Nat) (pub wit : TableAssignment) (root : OrderedTree)
 (hEmb : TreeEmbeddedIn A logNodes logSteps pub root)
 (hSat : Sat (compileHedgeTreeAutDescriptor A logNodes logSteps logHtab logVtab) pub wit) :
 evalHedgeTree A root = 1 := by
```
```lean
def TreeEmbeddedIn (A : HedgeTreeAutSpec) (logNodes logSteps : Nat)
 (pub : TableAssignment) (root : OrderedTree) : Prop :=
 (1 <<< logNodes) < p61 ∧ (1 <<< logSteps) < p61 ∧
 (∀ hb < A.numH, ∀ q < A.numQ, A.hstep hb q < A.numH) ∧
 (∀ sym, ∀ hf < A.numH, A.vstep sym hf < A.numQ) ∧
 A.numH < p61 ∧ A.numQ < p61 ∧ (∀ s ∈ A.symbols, s < p61) ∧ A.padSym < p61 ∧
 0 < A.numH ∧
 pub "node" "is_root" root.id = Fp61.ofNat 1 ∧
 SubtreeValidOn logNodes logSteps pub root
```
- **Vacuity.** treeaut embedded true tree accepts (Relations.lean:3230) exhibits an embedded tree and a satisfying witness, for parameters `1 1 3 4`. The emitted instance is `4 4 3 4` (Generators.lean:711). The theorem is parametric, so it covers the emitted instance.
- **Hypotheses.** `SubtreeValidOn` (an embedding of the public node/hstep tables as a tree) is a verifier-side obligation. No Rust code checks it: treeaut_bool's only consumer is `crates/dsig-piop/tests/automata.rs:187-203`.
- **Spec.** `evalHedgeTree` is the repository's own hedge-automaton semantics. There is no external standard to compare it to.
- **Composition.** The pin matches; the consumer is test-only.
- **Falsifiers.** treeaut unbound child label forges (:3244): the mutant without `child_label` accepts a forged witness, and under the real descriptor no witness exists. Rust `treeaut_tampered_child_label_rejected_by_label_bus`.

### Link 4: `mlDsa65_sound_witness` / `mlDsa65_sound`

`variable {pub wit : TableAssignment} (hsat : Sat D pub wit)` with `abbrev D := mlDsa65Descriptor` (MlDsa65Sound.lean:100, SoundNtt.lean:16).
```lean
theorem mlDsa65_sound_witness (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
 (hkeccak : KeccakPermutationRelation pub wit)
 (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
 verifyDecoded 1 aHat t1 mu (ctildeOf pub wit) (zOf pub wit) (hintOf pub wit) = true := by
```
```lean
theorem mlDsa65_sound (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
 (hkeccak : KeccakPermutationRelation pub wit)
 (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
 ∃ (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool),
 verifyDecoded 1 aHat t1 mu ctilde z h = true :=
```
```lean
def KeccakPermutationRelation (pub wit : TableAssignment) : Prop :=
 ∀ p, p < 8 → ∀ n, n < 1600 →
 rowZ (d := mlDsa65Descriptor) pub wit koutTable (2048 * p + n) "bit" =
 if laneBit (keccakF (kinState pub wit p)) n then 1 else 0
```
- **Spec coverage.** `verifyDecoded` (MlDsa/Spec.lean:271) is FIPS 204 Algorithm 8 steps 8–13 on **decoded** inputs: SampleInBall, NTT/w′_approx, UseHint, w1Encode, the c̃ hash check, ‖z‖∞, hint weight. The parameters are correct for ML-DSA-65 (q = 8380417, d = 13, τ = 49, γ1 = 2^19, γ2 = 261888, k = 6, l = 5, β = 196, ω = 55, λ/4 = 48).
 
 Out of the circuit: `pkDecode`, `sigDecode` (including HintBitUnpack's canonical-ordering check), `ExpandA(ρ)`, `tr = H(pk)` and `μ = H(tr‖M′)`. `A_hat`, `t1` and `μ` are public and "checked outside the circuit by the verifier". **No Rust verifier exists for this descriptor**: `Pinned::MlDsa65Verify` has no user outside pinned.rs, so nothing checks them.
 
 `sampleInBall 1` reads one SHAKE256 block and returns `none` (reject) if it runs out. That is sound with respect to FIPS 204, but the claim that a sufficient prefix equals FIPS is a docstring, not a theorem. The byte-level `verify` has an OpenSSL KAT (MlDsa/Kat.lean:19-25, `#guard`).
- **Hypotheses.** `hkeccak` is not part of `Sat` (link 0) and no running code discharges it. The doc names `IdealOracle::keccak_relation` (oracle.rs:148, an ideal functionality used in tests) or "a Keccak-GKR proof". `hA`/`hT`/`hmu` have no verifier.
- **Vacuity.** There is no satisfying assignment of the full descriptor, in Lean (MlDsa65Falsifiers.lean:17 says the descriptor is "too large for the evaluator"; the `#guard`s are on 1–4-row sub-descriptors) or in Rust (no prover). The joint satisfiability of `hsat ∧ hkeccak ∧ hA ∧ hT ∧ hmu` is **not demonstrated**.
- **Composition.** The pin matches. There is no consumer.
- **Falsifiers.** MlDsa65Falsifiers.lean:71-151 (sub-descriptors).

### Link 5: `p256Ecdsa_sound`

```lean
theorem p256Ecdsa_sound (pub w : TableAssignment) (h : Sat p256EcdsaDescriptor pub w) (qx qy e : Nat)
 (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) (he : e < 2 ^ 256)
 (hpec : ∀ r < 512, PubNum pub "ec" "qx" 8192 20 r qx ∧ PubNum pub "ec" "qy" 8192 20 r qy)
 (hpkey : PubNum pub "key" "qx" 8192 20 0 qx ∧ PubNum pub "key" "qy" 8192 20 0 qy)
 (hpfin : PubNum pub "fin" "e" 8192 20 0 e) :
 ∃ r s, ecdsaP256Verify (qx, qy) e r s = true := by
```
`PubNum pub tbl nm B L row x := (limbCols nm L).map (fun c => pub tbl c row) = (digits B L x).map Fp61.ofNat` (P256/ModMul.lean:279).
- **Spec.** `ecdsaVerify` (P256/Spec.lean:174) checks Q on the curve, `1 ≤ r, s < n`, then `u1 = e·w`, `u2 = r·w`. R is computed by the Shamir double-and-add ladder (`shamir`) on affine `pointAdd`, with `x_R mod n = r`. `e` is the integer digest; there is no truncation, which is correct for SHA-256 with P-256. Two caveats: the "spec" is itself the ladder algorithm (no statement that `shamir … = u1·G + u2·Q`), and key validation omits order n, which baecccd states. KAT: RFC 6979 A.2.5 (:206).
- **Conclusion vs claim (P1).** P-256 has prime order (cofactor 1). For any on-curve Q ≠ O and any e, a valid (r, s) exists mathematically: Q = dG, pick k, set r = (kG).x mod n and s = k⁻¹(e + rd), avoiding the zero cases. So once `Sat` gives "Q on curve" (it does, via `key_row`), the conclusion follows from the curve alone. As stated, the theorem does not say the witness contains a signature. The proof does construct one (`r = xc mod n`, `s` from the committed `s`).
- **Hypotheses.** `hpec`/`hpkey`/`hpfin` are discharged by Rust `public_inputs` (p256_ecdsa_circuit.rs:670-688): limbs on every `ec` row, and on rows 0–1 of `fin`/`key`. U256 inputs discharge the `< 2^256` bounds. `ECfg.WF`/`Pre` are by `decide +kernel` (:260, :286).
- **Composition.** The pin matches. `Pinned::P256Ecdsa.load` is at p256_ecdsa_circuit.rs:449; `verify` calls `verify_zk`.
- **Falsifiers.** P256/EcdsaKeyFalsifiers.lean:120, :131 (toy curve; the file is untracked/new). Rust `ecdsa_regression_wrong_digest_rejected` (tests/p256_ecdsa_circuit.rs:145) and `ecdsa_regression_scalar_plus_n_rejected` (:167).

### Link 6: `aes128GcmDescriptor_sound` / `_open`

```lean
theorem aes128GcmDescriptor_sound (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (pub w : TableAssignment)
 (iv aad ct tag : List Nat) (hlen : (ghashInput aad ct).length = 16 * m)
 (hivb : ∀ b ∈ iv, b < 256) (htag : tag.length = 16) (htagb : ∀ b ∈ tag, b < 256)
 (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
 (hsat : Sat (aes128GcmDescriptor m) pub w) :
 ∃ key : List Nat, key.length = 16 ∧ (∀ b ∈ key, b < 256) ∧ aes128GcmTag key iv aad ct = tag :=
```
- **Spec.** FIPS 197 AES-128: the S-box table is `#guard`ed (Aes128GcmDescriptor.lean:98), with the key schedule and cipher KATs (FIPS 197 App. A/C.1, :178-183). SP 800-38D GHASH/GCTR with a 96-bit IV only. GCM test cases 1, 2 and 4 seal/open are `#guard`ed (:264-278). The circuit checks the **tag only** (H = E_K(0), E_K(J0), GHASH). The plaintext is not computed in the circuit; `_open` derives it in the spec. The key is existential and unbound to anything (P2).
- **Hypotheses.** `hxb` is discharged by Rust `public_inputs`, which computes `ghash_input(aad, ct)` itself (aes128_gcm_circuit.rs:486-493). `iv: &[u8;12]` and `tag: &[u8;16]` are typed. The pinned shapes are m ∈ {2, 4, 7}.
- **Vacuity.** `#guard honestOk` (Aes128GcmFalsifiers.lean:185) is on the full m = 2 descriptor.
- **Falsifiers.** Aes128GcmFalsifiers.lean:198-226 (key schedule, S-box, state, Z, stateIn, tag, booleanity).

### Link 7: `compileNfaAbsenceDescriptor_sound`

```lean
theorem compileNfaAbsenceDescriptor_sound {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat)
 (hRows : logRows ≤ 60) (hSize : (σ + 1) * n < p61)
 (pub w : TableAssignment) (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) :
 ¬ A.Lang (nfaWord σ logRows w) := by
```
`def nfaWord (σ logRows : Nat) (w : TableAssignment) : List (Fin σ) := (List.range (1 <<< logRows)).filterMap (nfaLetterAt σ w)` (:822).
- **Conclusion vs application (P0 for any use as a certificate about a particular word; the Lean is correct).** The module doc promises only knowledge of *some* private word outside `L(A)`, and that relation is decidable from public data (it holds iff `L(A)` does not contain every word of length ≤ 2^logRows), so the proof tells the verifier nothing it could not compute. The word is read off the **witness** and drops the padding letters. `NfaAbsenceCircuit::verify` (crates/dsig-certs/src/nfa_absence.rs:371) passes `PublicInputs::new(&self.desc)` with **no public columns**. The statement a verifier learns is therefore "∃ word of length ≤ 2^logRows with word ∉ L(A)". For `kthFromEndNfa 20` and `akiaNfa`, the empty word (all rows padding) already satisfies it. The proof carries no information about any particular document. No user in the crate binds the word to a commitment (the only users are tests/nfa_absence.rs and tests/regex.rs).
- **Composition.** The theorem composes to the pinned descriptor (via `nfaAkia_sound`/`nfaKthFromEnd_sound`). I did not recompute the pin.
- **Falsifier.** nfa missing close forges absence (:1028).

### Link 8: `compileWotsMerkleWiringDescriptor_sound`

```lean
theorem compileWotsMerkleWiringDescriptor_sound (logRows : Nat) (pub wit : TableAssignment)
 (hDigestUnique : DigestDestinationUnique logRows pub)
 (hSpongeUnique : SpongeDestinationUnique logRows pub)
 (hSat : Sat (compileWotsMerkleWiringDescriptor logRows) pub wit) :
 DigestCopiesCorrect logRows pub wit ∧ SpongeCopiesCorrect logRows pub wit ∧
 BoundaryBitsCorrect logRows pub wit := by
```
- **Hypotheses.** The destination-uniqueness hypotheses are enforced by the Rust statement compiler: `WiringError::Matching("two pops with one key" | "two pushes with one key")` (relation.rs:687). The Keccak permutation itself is outside `Sat` (the doc says so).
- **Composition.** Rust loads the pinned bytes (wiring.rs:70-80, pin ca5a5e1a…). It then turns the descriptor into GF(2) equations by enumeration (relation.rs) and proves those with its own sumcheck. That translation is a second interpreter. `compileWotsMerkleWiringDescriptor_complete` (:748) and `wiringKinRow_iff`/`wiringKoutRow_iff` (:393, :401) characterise the rows in Lean. No theorem says the Rust-eliminated system is equivalent to `Sat`: tested only (mutant descriptors at wiring.rs:1122-1129).

### Link 9: PIOP/PCS (verifier accepts ⇒ descriptor satisfied)
- **Rust.** `verify_zk` (crates/dsig-piop/src/zk.rs:958) runs the per-table zerocheck, the inverse-check and one Libra-masked global fractional sumcheck, with WHIR openings (zk.rs:1-35, lib.rs:19-33).
- **Lean.** Nothing about this protocol. What exists:
 - `ConcreteSecurity/Whir.lean`: error arithmetic. It "mirrors the soundness calculator", and BCIKS20/ACFY24 enter as hypotheses about `Unmodelled` quantities.
 - `Crypto/ZkBaseFold`, `BitzZkGkr*`, `ZkSumcheckChar2`: zero-knowledge simulators for a different (binary-field) backend.
 - `Piop/Twist*`: soundness of the Twist memory argument (another protocol).
 
 None is about the descriptor encoding `dsig-piop` uses.
- **Status.** Missing; tested only, by the honest/falsifier pairs in crates/dsig-realcrypto/tests/{sha256_circuit,p256_ecdsa_circuit,aes128_gcm_circuit}.rs, crates/dsig-agg/src/guardrail_envelope.rs tests, crates/dsig-piop/tests/automata.rs and crates/dsig-certs/tests/nfa_absence.rs.

---

### Findings

- **P0** crates/dsig-certs/src/nfa_absence.rs:371 with lean/Dsig/Emit/CertDescriptorsSound.lean:959. The NFA-absence relation is vacuous for its application: the word is witness-only and the verifier has no public input, so `¬ A.Lang (nfaWord σ logRows w)` is met by the all-padding witness (ε ∉ L(kthFromEnd 20), ε ∉ L(akia)). Fix: bind the word to a public commitment or public column, e.g. `(hbind : Commit (nfaWord σ logRows w) = pubCommit pub) → ¬ A.Lang (nfaWord …)`, with the commitment opened in the descriptor. Or state and document the relation as "∃ word ∉ L(A)" and stop presenting it as a document certificate.
- **P1** lean/Dsig/Emit/MlDsa65Sound.lean:319/:389. `KeccakPermutationRelation` is outside `Sat` (UnifiedSatAndDcbor.lean:508 ignores `keccakCalls`), and nothing that runs discharges it. `PublicAHat` = ExpandA(ρ), μ = H(H(pk)‖M′) and the decodes have no verifier: `Pinned::MlDsa65Verify` is loaded nowhere. The joint satisfiability of the hypotheses with `Sat` of the full descriptor is not shown. To close it: a Rust verifier that recomputes A_hat/μ/t1 and discharges the Keccak obligation, plus one evaluated honest witness for the full descriptor. Optionally a `Sat`-with-Keccak predicate that includes `keccakCalls`.
- **P1** lean/Dsig/Emit/P256EcdsaSound.lean:306. The conclusion `∃ r s, ecdsaP256Verify (qx,qy) e r s = true` holds for every on-curve key of the prime-order curve, so as stated the theorem only says "Q is on the curve". Fix: `ecdsaP256Verify (qx, qy) e (sigR pub w) (sigS pub w) = true` with `sigR := xc mod n` and `sigS := committed s mod n` as named defs (the proof already builds these).
- **P1** (all descriptors) crates/dsig-piop/src/zk.rs:958. No mechanised "verify_zk accepts ⇒ ∃ w, Sat d pub w except with probability ε". The Lean PIOP and PCS results are for other protocols (Twist), are ZK-only (BaseFold/Bitz), or are arithmetic under assumed theorems (WHIR). Claim 2's verifier half is tested only.
- **P1** lean/Dsig/Emit/GuardrailTurnSound.lean:550. `guardrailTurn_step` assumes `(decodeState w).Inv`, and no proved statement binds the predecessor state to the public root/commitment (the perm table and the hash_io/merkle_chain buses are unproved). A prover may commit any predecessor state, e.g. reset averages, as far as the theorems go. Fix: prove the perm/hash_io/merkle_chain part (`decodeState w` is the leaf under `root`), then induct `Inv` from genesis.
- **P2** (SHA-256 half fixed in `3e7f7ed`) lean/Dsig/Emit/Sha256CompressSound.lean:288 and Aes128GcmSound.lean:350. The `∃ m` / `∃ key` conclusions hide the extraction map. The statements are true for most random statements, so their content is knowledge, which the Prop does not express. Expose `sha256Compress hin (block pub wit) = hout` and `aes128GcmTag (aBlk m pub w 0 "k") iv aad ct = tag`. `mlDsa65_sound_witness` already does this.
- **P2** lean/Dsig/Emit/P256/Spec.lean:174. The ECDSA "spec" is the Shamir ladder over `pointAdd`. There is no lemma that it equals `u1·G + u2·Q` under the group law, and order-n key validation is not proved (baecccd). The RFC 6979 KAT is the only external check.
- **P2** lean/Dsig/Emit/MlDsa/Spec.lean:11-13. The claim that a sufficient one-block prefix of SampleInBall agrees with unbounded FIPS 204 is a docstring, not a theorem. The direction is sound (exhaustion rejects).
- **P2** crates/dsig-realcrypto/src/{sha256_circuit.rs:242,p256_ecdsa_circuit.rs:698,aes128_gcm_circuit.rs:505}, crates/dsig-agg/src/guardrail_envelope.rs:792. `verify_zk(...).map(|_| )` discards the `KeccakObligation`s instead of asserting they are empty. It is safe today only because the pinned descriptors have none, and the prover side checks this with a `debug_assert!`.
- **P2** Relations.lean:3099. `TreeEmbeddedIn`/`SubtreeValidOn` is a verifier obligation that no Rust code implements, and treeaut_bool has only test consumers.
- **P2** The Rust descriptor interpreter (dsig-piop zerocheck/LogUp) is a second implementation of `Sat`. Cross-language `sat` KATs (lean_kat.txt, 11 lines) cover only the piop fixtures, not realcrypto/guardrail/certs.
- **Process.** `dsig-emit --check` exceeded 600 s and was killed, so the remaining pins (aes m4/m7, p256_modmul, nfa, wots, mutants) are not recomputed here. GuardrailTurnSound.olean predates its last source edit (docs-only commit ede8e3d).
- **Remaining pins, checked 2026-11-29 18:30 at `4dc94fb`.** `#eval (descriptorCborBytesAndPin d).2` after `lake build` of the defining modules: `aes128GcmDescriptor 4` = `004f75f3…`, `aes128GcmDescriptor 7` = `aa540684…`, `p256ModmulDescriptor` = `8705f59a…`, `nfaKthFromEndDescriptor` = `9193f6b1…`, `nfaAkiaDescriptor` = `5589a77d…`, `wotsMerkleWiringDescriptor` (= `compileWotsMerkleWiringDescriptor 18`) = `ca5a5e1a…`. Each equals its Rust constant (`dsig-realcrypto/src/pinned.rs`, `dsig-certs/src/pinned.rs`, `dsig-agg/src/wiring.rs:71`). All 12 production pins that this audit names are now recomputed. The full `lake build Dsig` at `e11026b` (which includes `Sha256CompressExtract`) returned 0, and so did `dsig-emit --check`, which compares every emitted descriptor with its committed bytes.


## Claim 3: zero-knowledge


### Verdict

No protocol that ships has a machine-checked zero-knowledge theorem. What Lean proves are **component** statements: (a) for fixed verifier coins, a translation of the mask space carries one witness's sumcheck transcript onto another witness's transcript when both have the same `(claim, final)`. This holds for the char-2 product mask (`char2_masked_sumcheck_simulator_bijection`) and for Libra's mask in odd characteristic (`libra_masked_sumcheck_simulator_bijection`). (b) The same kind of bijection for the GKR layer triples, composed over all layers of the ZK grand-product GKR (`gkr_zk_composition`). (c) A genuine statistical-distance bound against a simulator that reads only the statement, for the BitZ masked integer round (`bitz_masked_round_abort_distance`).

All of these are honest-verifier only: the coins are fixed, and the bijection depends on every coin, including later ones. None of them is stated as a distributional equality. The step "translation, so uniform masks give equal distributions" is valid, but it lives only in prose: there is no probability space in Lean. The char-2 file defines no simulator, and neither the char-2 file nor the Libra file proves that a dummy witness exists for public data.

Every sumcheck result is ZK *relative to* `final = f(r)`, which is witness-dependent. Hiding that value is the job of the PCS layer (column blinding plus a hiding commitment), and Lean states nothing about that layer. `ConcreteSecurity/Whir.lean:57` says it outright: "hiding is not stated". zk_pcs points to [Dia25, Thm 4.3] as a paper proof. A stage-0 Lean component, `ZkBaseFold.basefold_simulator_bijection`, landed at 56d60a6 during this audit; it is conditional on an undischarged Lemma 4.4 hypothesis and is composed with nothing. The bridge's leaf blinding needs Lemma S, which is unproved.

The composition of sumcheck-ZK with PCS hiding exists nowhere in Lean, for any protocol. qsag is the closest: it has a proper simulator predicate (`CoinBijectionSimulated`, where the simulator does not read the witness) and partial joint views of Stage 0. Its own SECURITY.md says the full composition (Thm V2.Z) is a paper proof.

The BitZ bridge and the panzk zkVM are explicitly not ZK. This is confirmed in code and docs: the bridge calls the non-ZK `bitz_gkr::prove`, and the zkVM uses deterministic `BinPcs`. The descriptor-proof route (`dsig-piop::prove_zk`, used by panzk-prove, realcrypto, calltree and certs) is advertised as "Composed Honest-Verifier Zero-Knowledge" with no composed theorem behind it.

### Composition table

| protocol (ships?) | composed ZK theorem? | pieces proved (Lean) | pieces missing | owner |
|---|---|---|---|---|
| BitZ bridge `dsig-ring-switch::bitz_bridge` (ships, non-ZK) | **none**; doc says "not HVZK" (bitz_bridge.rs:55) | masked integer round: `bitz_masked_round_abort_distance` (statistical distance, real simulator from statement) | the bridge uses plain `bitz_gkr::prove` (bitz_bridge.rs:856, 878), not `prove_zk`; leaf reductions with blinding cells (needs Lemma S, unproved); ZK BaseFold for packed bit tables (not built); ring-switch lane blinding (Lemma S); composed bridge (not built). Status table: bitz_zk.rs:~227-237 | hiding bit-table commitment in progress |
| ZK grand-product GKR `bitz_gkr::prove_zk` (built, used only in tests/bench) | `gkr_zk_composition` (bijection at fixed coins, all layers; triples plus sumcheck transcripts) | `layer_mask_bijection`, `layer_triple_bijective`, `char2_masked_sumcheck_simulator_bijection` | mask commitment/opening hiding (zk_pcs, paper only); the leaf claim and its reduction; union bound over per-layer bad events (prose, BitzZkGkrCompose.lean:22-24); probability statement | — |
| char-2 ZK sumcheck `dsig-binfield::zk_sumcheck` (library) | component only | `char2_masked_sumcheck_simulator_bijection`, `zero_challenge_count`, closed forms (`maskPoly_round`, `roundCoeff_eval_is_cube_sum`) | the simulator itself (no Lean def; no lemma that a consistent dummy `W'` exists); hiding of `f(r)`; mask commitment (zk_pcs, paper) | as above |
| hiding PCS `dsig-binfield::zk_pcs` (library) | component only, **landed during this audit** (commit 56d60a6, 16:19): `ZkBaseFold.basefold_simulator_bijection` / `simulator_view` | the stage-0 view (opened symbols of both codewords at *fixed* query points, `s'`, all of `G`) for two messages with the same claim, under the hypothesis `RightInverse S Ainv` | `Ainv` (Dia25 Lemma 4.4; docstring points to `Dsig.Crypto.ZkBaseFoldPads`, **which does not exist**); Merkle roots over unopened leaves and salts (ROM); the zk_pcs.rs:41 doc still says "not mechanised here" | — |
| panzk semantic zkVM `panzk-zkvm` (ships, non-ZK) | **none**; panzk/docs/SEMANTIC_ZKVM.md:79-82: "The proof is not zero-knowledge ... **Open.**" | none for this route | hiding BinPcs, masked sumchecks, ZK bridge | — |
| descriptor proofs `dsig-piop::prove_zk` (ships: panzk-prove lib.rs:116, dsig-realcrypto p256/sha256/aes circuits, dsig-calltree, dsig-certs) | **none**, though zk.rs:1 is titled "Composed Honest-Verifier Zero-Knowledge" | Libra sumcheck component: `libra_masked_sumcheck_simulator_bijection` (models ring-switch `LibraMaskBank::prove_sumcheck`, libra.rs:69; same math as `dsig_field::libra`, but the model is not tied to the zk.rs call site) | WHIR hiding (Whir.lean:57 "hiding is not stated"); 2-bit column blinding (no Lean); LogUp/psi channel blinding (no Lean); the composition | — |
| Fp61 WHIR ring switch `prove_ring_switch` (ships) | **none**; lib.rs:8 and bitz_zk.rs:200 call it "statistical HVZK" / "already HVZK" | Libra bijection (component), `coupled_libra_bridge_affine_bijection` (one affine 2-value map), kronecker hides what limb openings reveal | WHIR hiding, 1-bit column blinding, composition | (unclaimed) |
| qsag zk-Hem v2 (ships) | **partial joint**: `shared_tape_four_view_simulation`, `all_fold_projected_four_view_sim` (Stage-0 views, `CoinBijectionSimulated`); full Thm V2.Z is a "paper proof" (qsag/crates/qsag-agg/SECURITY.md:205-208) | Lemmas V2.2-V2.4 in Lean (ZkHemV2.lean) | full-view simulator composition; FS-ZK is classical ROM prose; quantum FS reprogramming **[open]** | qsag (audited in claim 5b) |

### Links

| # | theorem | file:line | status | last commits |
|---|---|---|---|---|
| 1 | `char2_masked_sumcheck_simulator_bijection` | dsig-v2/lean/Dsig/Crypto/ZkSumcheckChar2.lean:376 | proved (component, fixed coins; no probability) | commits baf653a, cb8ef2b |
| 2 | `zero_challenge_count` | ZkSumcheckChar2.lean:488 | proved (counting only; not connected to link 1) | same |
| 3 | `libra_masked_sumcheck_simulator_bijection` | dsig-v2/lean/Dsig/Crypto/HalfDimRingSwitch.lean:848 | proved (component) | — |
| 4 | `layer_mask_bijection`, `layer_triple_bijective` | dsig-v2/lean/Dsig/Crypto/BitzZkGkr.lean:55, :77 | proved | 5876904, fadc18e |
| 5 | `gkr_zk_composition` | dsig-v2/lean/Dsig/Crypto/BitzZkGkrCompose.lean:143 | proved (GKR only, fixed coins) | f557175 |
| 6 | `masked_round_statistical_distance` / `bitz_masked_round_distance` / `bitz_masked_round_abort_distance` | dsig-v2/lean/Dsig/Crypto/BitzMaskedRound.lean:418 / :523 / :629 | proved (one message) | 9308149, df90af6 |
| 7 | `basefold_simulator_bijection`, `simulator_view` (zk_pcs stage 0) | dsig-v2/lean/Dsig/Crypto/ZkBaseFold.lean:184, :226 | proved conditional on the undischarged `RightInverse S Ainv`; not composed | (56d60a6) |
| 8 | WHIR hiding | dsig-v2/lean/Dsig/ConcreteSecurity/Whir.lean:57 | missing ("hiding is not stated") | — |
| 9 | sumcheck-ZK composed with PCS hiding, any protocol | — | missing | — |
| 10 | qsag Stage-0 joint simulation | qsag/lean/Qsag/Protocol/Aggregation/ZkHemV2ComposedZkAndCerts.lean:494, :1345 | proved (partial view); full view paper | qsag |

#### Link 1: `char2_masked_sumcheck_simulator_bijection`

```lean
theorem char2_masked_sumcheck_simulator_bijection (h2 : (2 : F) = 0) (hrho : rho * rhoInv = 1)
 (hdeg : ∀ k, 1 ≤ deg k) (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
 (hW : Consistent n deg r W claim final) (hW' : Consistent n deg r W' claim final) :
 (∀ G : Nat → Nat → F,
 transcript n deg r rho W G =
 transcript n deg r rho W' (addMask G (delta n deg r rhoInv pinv W W'))) ∧
 (∀ G : Nat → Nat → F,
 addMask (addMask G (delta n deg r rhoInv pinv W W')) (delta n deg r rhoInv pinv W W') = G) := by
```
Key definitions (ZkSumcheckChar2.lean:200-218):
```lean
structure Transcript (F : Type) (n : Nat) where
 maskSum : F
 rounds : Fin n → Nat → F
 maskEvals : Fin n → F

def transcript (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F) (W G : Nat → Nat → F) :
 Transcript F n :=
 ⟨maskSum n deg G,
 fun k c => if c ≤ deg k.val then roundCoeff n deg r rho W G k.val c else 0,
 fun k => ev (deg k.val) (G k.val) (r k.val)⟩

structure Consistent (n : Nat) (deg : Nat → Nat) (r : Nat → F) (W : Nat → Nat → F)
 (claim final : F) : Prop where
 top : 0 < n → ev (deg 0) (W 0) 0 + ev (deg 0) (W 0) 1 = claim
 chain : ∀ k, k + 1 < n →
 ev (deg (k + 1)) (W (k + 1)) 0 + ev (deg (k + 1)) (W (k + 1)) 1 = ev (deg k) (W k) (r k)
 last : ∀ k, k + 1 = n → ev (deg k) (W k) (r k) = final
```
- **What is simulated.** The mask hypercube sum `G`, every round polynomial (coefficient form, `c ≤ deg k`), and every mask value `e_k = g_k(r_k)`. **Not simulated:** the commitment to the mask and its opening proof (module doc, line 42: "Not modelled: the commitment that binds the mask ... and how the reduced value `f(r)` is used afterwards"), the challenges (fixed parameters), and `final = f(r)`, which is a *hypothesis shared by both witnesses*. So this is "the transcript depends on the witness only through `(claim, final)`", not ZK of anything that reveals or opens `f(r)`.
- **Distribution.** None in Lean. The mask space is `Nat → Nat → F`, which is infinite, so "uniform" only makes sense on the finitely many coordinates `transcript` reads (`G k c`, `k < n`, `c ≤ deg k`). `delta` is a constant translation there, so it preserves the uniform product measure on `F^{Σ(deg k+1)}`. The prose inference in the docstring is valid, and `F` is meant to be `BinExt = GF(2^320)`. The Rust mask matches: `Char2Mask::random` samples exactly `deg k + 1` coefficients per round (zk_sumcheck.rs:72).
- **Map fixed by public data?** No, and it does not need to be: `delta` depends on `W, W'` (witness) and on *all* coins `r, rhoInv, pinv`. For an *equality of distributions* at fixed coins, any `G`-independent measure-preserving bijection is enough. Because `delta` reads every coin, including `r_k` for rounds after the message it shifts, the argument needs the coins to be independent of `G`. That means **honest verifier only**: an adaptive (malicious) verifier, whose `r_k` depends on earlier messages, is not covered. Fiat-Shamir is prose ("inherits it in the random-oracle model", zk_sumcheck.rs:47).
- **Simulator.** The char-2 file has no simulator definition. The Rust `simulate` (zk_sumcheck.rs:291) runs the honest prover on `dummy_rounds` (:304). Lean never proves that a `Consistent` dummy `W'` exists for every `(claim, final, r)`. It is easy (in char 2 a linear `a + bX` has `sum01 = b`), but missing.
- **Vacuity.** Satisfiable in principle. No Lean inhabitant for the char-2 version: there is no `example` of two distinct `Consistent` witnesses over a char-2 ring with units. Contrast the Libra file's simulator hypotheses satisfiable. The Rust test `mask_translation_maps_transcripts` (zk_sumcheck.rs:526) builds one concrete instance: real Product3 rounds against a dummy, with the Lean `delta` formula reimplemented, and checks that the Rust transcripts are equal.
- **Composition.** The output is the input of link 5, and the same Lean constant is used (`gkr_zk_composition` calls it with `.1`). Its tie to Rust is by differential test (closed forms brute-forced in `mask_closed_forms_match_brute_force` plus the test above), not by proof: Lean uses coefficient form, Rust uses evaluations at nodes `0,2,..,d` with `s(1)` implied by the claim, so the information is equivalent.
- **Axioms (checked).** `[propext, Classical.choice, Quot.sound]`.
- **Falsifiers (ZK).** zero challenge unmasks (:414; needs `r_0 ≠ 0`), libra mask vanishes char2 (:426; the Libra mask leaks in char 2), Rust `regression_additive_mask_leaks_in_characteristic_two` (zk_sumcheck.rs:585). **Not a ZK falsifier:** `regression_adaptive_cheater_is_caught_only_by_the_mask_opening` (zk_sumcheck.rs:455, commit 24744a5) is a *soundness* falsifier: an adaptive prover passes `verify` and only the mask opening catches it. It says nothing about leakage.

#### Link 2: `zero_challenge_count`

```lean
theorem zero_challenge_count (q : Nat) : ∀ n : Nat,
 countTuples n q (fun t => t.any (· == 0)) * q ≤ n * q ^ n
```
- It counts lists over `{0..q-1}` that contain `0`. It is not linked to link 1: nothing relates `countTuples` to the hypotheses `hrho`/`hpinv`, and nothing turns it into a statistical-distance statement. The bound `n / 2^320` is prose. Proved; axioms checked (std three).

#### Link 3: `libra_masked_sumcheck_simulator_bijection`

```lean
theorem libra_masked_sumcheck_simulator_bijection (hrho : rho * rhoInv = 1) (h2 : 2 * inv2 = 1)
 (hW : SumcheckConsistent m r W claim final) (hW' : SumcheckConsistent m r W' claim final) :
 (∀ G : Nat → Poly F d,
 transcript m rho r W G =
 simulate m rho r W' (addMask G (maskShift m rhoInv inv2 r W W'))) ∧
 (∀ G : Nat → Poly F d,
 addMask (addMask G (maskShift m rhoInv inv2 r W W')) (maskShift m rhoInv inv2 r W' W) = G) ∧
 (∀ G : Nat → Poly F d,
 addMask (addMask G (maskShift m rhoInv inv2 r W' W)) (maskShift m rhoInv inv2 r W W') = G) := by
```
with `def simulate (m) (rho) (r) (W' G) := transcript m rho r W' G` (:668).
- Same shape as link 1, for odd characteristic. `simulate` is the honest prover on `W'`; it takes the dummy witness as an argument, not the public data. Vacuity: simulator hypotheses satisfiable (:1037, over `Fin 7`). This is a decided example, but over `Z/7` with one round only.
- Honest verifier only ("Challenges are fixed in advance (honest verifier)", module doc :26-27). The module doc (:9) states: "nothing here covers the hiding of the polynomial commitment itself".
- Models ring-switch `LibraMaskBank::prove_sumcheck` (dsig-ring-switch/src/libra.rs:69). The power-point mask in `dsig_field::libra` gives uniform coefficients up to `2^ell - 1`, consistent with `Poly F d` for `d = 2^ell - 1`. No test ties this Lean model to `dsig-piop/src/zk.rs`'s use.
- Axioms checked (std three). Falsifiers: `known_mask_transcript_determines_witness_rounds` (:867; a known mask reveals the witness), kronecker hides what limb openings reveal (:1010).

#### Link 4: GKR layer triple

```lean
theorem layer_mask_bijection (κ kinv yw x0 xw sinv V0 V1 V0' V1' : F)
 (hk : κ * kinv = 1) (hs : (xw - yw) * sinv = 1) :
 ∀ a b c : F,
 layerTriple κ yw x0 xw V0 V1 a b c =
 layerTriple κ yw x0 xw V0' V1'
 (a + (layerShift kinv sinv yw x0 V0 V1 V0' V1').1)
 (b + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1)
 (c + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2) := by

theorem layer_triple_bijective (κ kinv yw x0 xw sinv V0 V1 : F)
 (hk : κ * kinv = 1) (hs : (xw - yw) * sinv = 1) :
 (∀ A B C : F,
 layerTriple κ yw x0 xw V0 V1 (layerPreimage kinv sinv yw x0 V0 V1 A B C).1
 (layerPreimage kinv sinv yw x0 V0 V1 A B C).2.1 (layerPreimage kinv sinv yw x0 V0 V1 A B C).2.2 =
 (A, B, C)) ∧
 (∀ a b c a' b' c' : F,
 layerTriple κ yw x0 xw V0 V1 a b c = layerTriple κ yw x0 xw V0 V1 a' b' c' →
 a = a' ∧ b = b' ∧ c = c') := by
```
- A real bijection of `F^3`, so a uniform `(a, b, c)` gives a uniform triple. Hypotheses are satisfiable (any field with `κ ≠ 0` and `xw ≠ yw`). Rust conventions were checked against `prove_zk` (bitz_gkr.rs:381-438): `κ = vanish(y*_last)`, `yw = y*_0`, `prev_lde = R(y**_0, y**_1)`. Falsifiers: boolean point unmasks (:104) and equal coordinates leak (:110) are ZK falsifiers. Rust `regression_plain_children_identify_the_witness` (bitz_gkr.rs:623) is a ZK falsifier. Axioms checked.

#### Link 5: `gkr_zk_composition`

```lean
theorem gkr_zk_composition (h2 : (2 : F) = 0) (L : Nat) (c : Coins F) (out : F)
 (kinv sinv rhoInv : Nat → F) (pinv : Nat → Nat → F)
 (hk : ∀ m, m < L → c.κ m * kinv m = 1) (hs : ∀ m, m < L → (c.xw m - c.yw m) * sinv m = 1)
 (hrho : ∀ m, m < L → c.rho m * rhoInv m = 1) (hdeg : ∀ m k, 1 ≤ c.deg m k)
 (hpinv : ∀ m k, m < L → k < c.n m → pre (c.r m) k * pinv m k = 1)
 (w w' : Witness F) (hw : Honest c out L w) (hw' : Honest c out L w') :
 (∀ R G, view c L w R G =
 view c L w' (shiftR c kinv sinv w w' R) (shiftG c kinv sinv rhoInv pinv w w' R G)) ∧
 (∀ R G, shiftR c kinv sinv w' w (shiftR c kinv sinv w w' R) = R ∧
 shiftG c kinv sinv rhoInv pinv w' w (shiftR c kinv sinv w w' R)
 (shiftG c kinv sinv rhoInv pinv w w' R G) = G) := by
```
`Honest` (:85): `∀ R m, m < L → Consistent (c.n m) (c.deg m) (c.r m) (w.W R m) (claimOf c out (triples c w R) m) (finalOf c (triples c w R) m)`.
- A genuine composition: link 4 and link 1 are used as the same constants, and the claims and final values of layer `m` are literally `claimOf`/`finalOf` of the triples, matching `verify_zk`. The map is a shear `(R, G) ↦ (R + a, G + δ(R))`, so it preserves the uniform measure (in prose).
- **Weaker than "ZK GKR".** `Witness` is abstract: `V0, V1` and `W : (Nat → F×F×F) → …` are not tied to any circuit, table or `halve`. The view omits the leaf claim (`ZkLeafClaim`, bitz_gkr.rs:293), the last mask's `C` (opened by a leaf reduction that is not built), and every PCS/mask-commitment message. Bad events are summed in prose (:22-24). Coins are fixed, so honest verifier only.
- **Vacuity.** `Honest` for `L ≥ 1` is satisfiable in principle, but there is no inhabitant in the tree.
- Axioms checked (std three). Falsifiers: those of links 1 and 4. Rust `zk_transcripts_of_twin_witnesses_agree_in_distribution` (bitz_gkr.rs:652) calls itself a "sanity check, not a falsifier", correctly.

#### Link 6: BitZ masked integer round

```lean
theorem bitz_masked_round_abort_distance (p l1 l2 s : Nat) (hp : p ≤ 2 ^ 61)
 (M : List (List Nat)) (mu : List Int)
 (hM : ∀ row ∈ M, ∀ r ∈ row, r ≤ p)
 (hmu : ∀ x ∈ mu, 0 ≤ x ∧ x ≤ ((p * 2 ^ l1 : Nat) : Int))
 (hn : mu.length ≤ 2 ^ (l2 + 3))
 (D : Option (List Int) → Bool) :
 let kb := 61 + l1 + s
 let ke := 64 + l1 + l2 + s
 let Kb := List.replicate mu.length (2 ^ kb)
 let Ke := List.replicate M.length (2 ^ ke)
 let total := (2 ^ kb) ^ mu.length * (2 ^ ke) ^ M.length
 let real := accepts Kb Ke (realView p M mu) (fun x => D (some x))
 let sim := accepts Kb Ke (simView p M (statement p M mu)) (fun x => D (refuseNegative x))
 real * 2 ^ s ≤ sim * 2 ^ s + (mu.length + M.length) * total ∧
 sim * 2 ^ s ≤ real * 2 ^ s + (mu.length + M.length) * total := by
```
- This is the one real ZK-shaped statement in dsig-v2. There is a simulator `simView` built from the statement `(p, M, v)` alone. The bound holds for every test `D` and is a count over uniform coins, i.e. a statistical-distance bound. Only the `(hat, R)` message is covered (the doc says so, :30-31 and bitz_bridge.rs:52-53).
- Parameters match Rust (`bitz_bridge.rs:332-334`: `kb = 61 + l1_vars + 80`, `ke = 64 + log_n + 80`, where `log_n = l1 + l2` by `with_split`). The model is `realView`/`simView`, a list re-model of `masked_round`/`simulate_masked_round`. The Rust test `masked_round_is_simulatable` (bitz_bridge.rs:1213) checks it differentially.
- Axioms checked **from source**: std three. The `.olean` in `.lake` is **stale** (03:10, source 15:03), so `bitz_masked_round_abort_distance` is "Unknown constant" when imported from the build. Falsifiers (ZK): unmasked round separates (:664), short mask separates (:673).

#### Link 7: zk_pcs hiding (component landed at 56d60a6, during this audit)

```lean
theorem basefold_simulator_bijection (Ainv : (Nat → F) → Nat → F) (hA : RightInverse S Ainv)
 (t₁ t₂ : Nat → F) (hclaim : query S t₁ = query S t₂) (α : F) (c : Coins F) :
 view S α t₁ c.p c.a c.b =
 view S α t₂ (phi S Ainv α t₁ t₂ c).p (phi S Ainv α t₁ t₂ c).a (phi S Ainv α t₁ t₂ c).b := by
```
- `view` (ZkBaseFold.lean:~91) consists of the opened symbols of `Enc(t,p)` and `Enc(a,b)` at the `q` fixed query points, `s' = λ(a)`, and all of `G = α(t,p) + (a,b)`. Revealing all of `G` is conservative. The query points are fields of `Shape`, so they are fixed in advance (honest verifier). The result is again relative to the claim (`hclaim`), i.e. to `s = f(r)`; see P1-a.
- Vacuity: `hA : RightInverse S Ainv` is Dia25 Lemma 4.4. The docstring says `Dsig.Crypto.ZkBaseFoldPads` constructs it, but no such file exists. There is a toy discharge, [one pad right inverse](../lean/Dsig/Crypto/ZkBaseFold.lean) (:279, over `Int`, one point). There is no theorem that the shipped domain or basis satisfies it.
- Axioms checked from source: std three. Falsifiers (ZK): [no pads reveals message](../lean/Dsig/Crypto/ZkBaseFold.lean) (:257), mask without message shift leaks (:273; renamed [coin map must shift mask](../lean/Dsig/Crypto/ZkBaseFold.lean): it is a falsifier of the coin map, not a leak).
- Not composed with link 1 or 5. Not modelled: the Merkle roots over unopened leaves and the salts.

Older doc, zk_pcs.rs:30-45, verbatim: "Simulator: \[Dia25, Thm. 4.3\] (paper; not mechanised here). An opening consumes the prover state: a second opening of the same `P''` would not be zero knowledge (the verifier cannot detect one ...)". ZK falsifier: `regression_unpadded_fibers_identify_the_message` (zk_pcs.rs:647). `zk_pcs_twin_messages_agree_in_distribution` (:683) is a sanity check, and it says so.

#### Link 8: WHIR hiding (missing)

Whir.lean:57, verbatim: "Zero knowledge: the blinding cells and `ZK_OOD` are mirrored as data; hiding is not stated." WhirShipped.lean:235 likewise excludes the ZK OOD samples ("a hiding requirement and are not covered by this falsifier").

#### Link 9: composition (missing everywhere)

No Lean file in dsig-v2 or panzk mentions a joint view that includes PCS openings. panzk's only "simulation" files (`PanZk/Compile/FragmentSim*.lean`) are compiler forward/backward simulations, not ZK. Other grep hits that are *not* proof-ZK: `Policy/StatefulGuardrail.lean:682` `single_use_tag_distribution_independent_of_base` (MAC-tag hiding), `CallTree/CallTree.lean:109+` `zk_spec_*` (spec facts, `decide`), `Coalgebra/BisimUpTo`, `Compiler/LcnfToRvsdg` (program simulation), and `OuterLab71LatticePcs.lean:1499` unmasked quotient leaks hamming weight (a ZK falsifier with no positive ZK theorem paired to it).

#### Link 10: qsag (component plus partial joint; not audited deeply)

`CoinBijectionSimulated real sim := ∀ w, ∃ Φ : SimpleEquiv R C, ∀ r, real w r = sim (Φ.toFun r)` (qsag/lean/Qsag/Protocol/Aggregation/ZkHemV2.lean:44). This is the right shape: the simulator does not take `w`. `shared_tape_four_view_simulation` (ZkHemV2ComposedZkAndCerts.lean:494) and `all_fold_projected_four_view_sim` (:1345) give joint Stage-0 views, under the hypothesis that the mask-line claim, openings and fold offset are public functions of the disclosed prefix. `shared_polynomial_views_obstruct_full_sim` (:447) is a ZK falsifier (complete residues leak). SECURITY.md:205-208: "The composition of these results into a simulator for the complete interactive view is a paper proof." Axioms not machine-checked in this audit.

### Falsifiers: ZK versus soundness

- **ZK falsifiers (a non-masked or degenerate transcript leaks):** Lean zero challenge unmasks, libra mask vanishes char2, boolean point unmasks, equal coordinates leak, unmasked round separates, short mask separates, `known_mask_transcript_determines_witness_rounds`, kronecker hides what limb openings reveal, OuterLab71LatticePcs unmasked quotient leaks hamming weight. Rust `regression_additive_mask_leaks_in_characteristic_two` (zk_sumcheck.rs:585), `regression_plain_children_identify_the_witness` (bitz_gkr.rs:623), `regression_unpadded_fibers_identify_the_message` (zk_pcs.rs:647), and the negative control in `distinct_witnesses_for_same_public_statement_produce_indistinguishable_uniform_round_polys` (dsig-piop/tests/zk_piop.rs:123: unmasked `prove` separates `w_a`/`w_b`). The positive half of that test uses 8 runs and 16-bin chi-square, which is a sanity check despite the "indistinguishable" name.
- **Soundness falsifiers, not ZK:** `regression_adaptive_cheater_is_caught_only_by_the_mask_opening` (zk_sumcheck.rs:455, commit 24744a5), `zk_gkr_with_committed_masks` (bitz_gkr.rs:688), `zk_pcs_rejects_false_values_and_tampering`.
- **Missing ZK falsifier:** no test or `example` shows that revealing `f(r)` (the shared `final` hypothesis), or opening the witness table through a non-hiding PCS, separates two witnesses with the same `(claim)`. That is the channel every composed claim depends on.

### Findings

- **P0-a. No composed ZK theorem for any shipped protocol** (dsig-v2 BitZ bridge, panzk zkVM, dsig-piop descriptor proofs, Fp61 ring switch). The descriptor and ring-switch routes are *advertised* as HVZK: `crates/dsig-piop/src/zk.rs:1` "Composed Honest-Verifier Zero-Knowledge ... for any [`PiopDescriptor`]", `crates/dsig-ring-switch/src/lib.rs:8` "statistical **HVZK**", `bitz_zk.rs:200` "which is already HVZK". Lean has only the Libra sumcheck component, and WHIR hiding is "not stated" (Whir.lean:57). Proposed target statement: `CoinBijectionSimulated (fun w coins => fullView desc w coins) (simOf pub)` (qsag's predicate) over the complete `ZkPiopProof` (all sumchecks, `committed_evals`, `psi_evals`, WHIR openings), with the bad events bounded. Until then the docs should say "HVZK sumcheck component; PCS hiding and composition unproved".
- **P1-a. Sumcheck simulators are relative to `final = f(r)`, and the channel that would hide it is unproved.** ZkSumcheckChar2.lean:376 and HalfDimRingSwitch.lean:848 both take the same `final` as a hypothesis on both witnesses. The bridge's blinding cells need Lemma S (bitz_zk.rs §7, unproved). dsig-piop's 2-bit column blinding has no Lean statement. Proposed statement: for a uniform blinding half `B` and a top coordinate `b* ≠ 0`, the leaf value `(1 + b*) T~(r) + b* B~(r)` is uniform (for the char-2 bit case, conditional on Lemma S).
- **P1-b. No simulator definition or dummy-witness existence for the char-2 sumcheck.** ZkSumcheckChar2.lean has no `simulate`. Neither file proves `∀ claim final r, ∃ W', Consistent n deg r W' claim final`, which is what makes "simulator = honest prover on a dummy" a simulator from public data. The Rust `dummy_rounds` (zk_sumcheck.rs:304) is unverified. Proposed statement: `theorem dummy_consistent : Consistent n deg r (dummyRounds claim final r) claim final` plus `transcript … W G = transcript … (dummyRounds …) (addMask G δ)`.
- **P1-c. Honest-verifier and fixed-coin only, with no distributional statement.** All bijection theorems (links 1, 3, 5) fix the coins, and `delta` reads future coins. There is no Lean probability or counting statement that turns the bijection into equal distributions. `zero_challenge_count` (:488) is not connected to the theorem's hypotheses. Proposed statement: a counting form like BitzMaskedRound's `accepts`, i.e. `∀ D, accepts(real W) = accepts(real W')` over the finite mask coordinates, and a joint count over coins that includes the zero-challenge event.
- **P1-d. GKR composition is over an abstract witness and omits the leaf and the PCS.** BitzZkGkrCompose.lean:73-77 (`Witness` is free) and `view` (:91) exclude `ZkLeafClaim` and the openings. There is no inhabitant of `Honest` for `L ≥ 1`.
- **P1-e. Models are tied to Rust by differential tests, not proofs.** `transcript`/`roundCoeff` vs `zk_sumcheck::transcript_with_coins` (test `mask_translation_maps_transcripts`, zk_sumcheck.rs:526). `realView`/`simView` vs `masked_round`/`simulate_masked_round` (test bitz_bridge.rs:1213). The Libra `transcript` vs `LibraMaskBank::prove_sumcheck` has no differential test found tying it to `dsig-piop::zk` at all. Status: tested only.
- **P2-a. Stale build.** `lean/.lake/build/lib/lean/Dsig/Crypto/BitzMaskedRound.olean` (03:10) predates the source (15:03, commit df90af6). Importing gives "Unknown constant `bitz_masked_round_abort_distance`". The source checks with std axioms.
- **P2-b. No char-2 vacuity example.** There is no Lean example with two distinct `Consistent` witnesses over a char-2 ring with units, unlike HalfDimRingSwitch.lean:1037. A small one over `GF(4)` or a `BinExt` literal would close it.
- **P2-c. Mask space is `Nat → Nat → F`.** The docstring's "uniform distribution" over the mask space has no meaning over an infinite function type. It should be stated over the finite coordinates `k < n, c ≤ deg k`.
- **P1-f. `ZkBaseFold.basefold_simulator_bijection` (ZkBaseFold.lean:184) rests on an undischarged `RightInverse S Ainv`.** The docstring names `Dsig.Crypto.ZkBaseFoldPads` as its construction, and that module does not exist. Until it does, the theorem holds only for shapes nobody has shown to be the shipped one. Proposed statement: `theorem shipped_pads_right_inverse (params : ZkPcsParams) (Q : distinct stage-0 fibers) : RightInverse (shapeOf params Q) (ainvOf params Q)`.
- **P2-d. In flight:** 's `crates/dsig-binfield/src/zk_bitpcs.rs` is untracked, and `ZkBaseFold.lean` landed (56d60a6) while this audit ran. The zkVM stays non-ZK, as panzk/docs/SEMANTIC_ZKVM.md:79-82 states. `zk_pcs.rs:41` still says "not mechanised here", so it is now stale in the other direction (stage 0 is partly mechanised).


## Claim 4 (hfhss, branch `dev`): malicious security and correctness of the 3-custodian pipeline

Audited tree: `hfhss` at `169c4de`..`21e8c90`. HEAD moved during the audit. `d6b4089` changed ThreeCustodianNoise and `70566d9` deleted the `wf_extract_nowrap` path from ActiveFhe; line numbers below are for `21e8c90`. Lean `v4.36.0`. Read-only; nothing in the repo was written.

### Verdict

**Claim 4 is not established as one end-to-end statement.** Nowhere in `lean/Hfhss/` is there a theorem of the form "if every custodian follows the protocol, the output is f(x) with probability ≥ 1-ε; if one deviates, it is caught except with probability ≤ δ". There is no execution or adversary model, no view or simulator, and no statement that composes the per-check bounds over a run.

What does exist is a set of islands. Each is a correct, kernel-checked algebraic or counting lemma about one check. Most of them faithfully transcribe the Rust formula they cite, and most are instantiated at the parameters the Rust ships.

- **Strongest chain: honest worst-case correctness of the joint rounding** (`ThreeCustodianNoise`). Here `unwrap_exact` and `lowstep_exact` feed `joint_round_exact`, which feeds `worstcase_correct`, which is instantiated at `Q_PT6` and Δ = 2^20 / 2^21 / 2^23. These are the values `JointRoundParams::worstcase_3c` selects for the qwen35 widths K = 1024 and K = 3584. That chain covers a **semi-honest** path (`notes/dark-pouw-real-qwen35-e2e.md:26`).
- **The malicious-security half is a set of disconnected per-check bounds**:
 - MAC forgery ≤ 1/p61, sacrifice, fingerprint ≤ 229^-8, two-prime settlement ≤ 1/M61^3, mask binding, verified-gate arithmetic.
 - Their hypotheses are not discharged by any other theorem.
 - In particular, nothing proves that the corrupt custodian's view is independent of the key part D (Δ_p, ξ, η) that each bound treats as uniform.
 - The composition links (Z_Q5 → GF(p) for the fingerprint, the union over a run, the two-dealer argument, Freivalds inside the MPC) are prose in the notes and Rust docs only.

No P0 mirror was found in the chains I checked:
- `round_entry`, `lift_*`, `trunc_lin`, `mask_binding_target`, `settle_integer_gemm` and `reduce_p61_lt_2p61sq` match their Lean models line by line.
- p61, M61, Q_PT6, Q5, Δ, the INT8 bound, the noise bound, the 516 / 2^14 / 2^51 lift constants and `OMEGA_4096` are all equal between Rust and Lean.

All checked axioms are clean.

### Links

| # | theorem | file:line | status | last commits |
|---|---|---|---|---|
| 1 | `unwrap_exact` | ThreeCustodianNoise.lean:50 | proved | `d6b4089` / `443efbe`  |
| 2 | `lowstep_exact` | ThreeCustodianNoise.lean:75 | proved | same |
| 3 | `joint_round_exact` | ThreeCustodianNoise.lean:128 | proved | same |
| 4 | `worstcase_correct` | ThreeCustodianNoise.lean:177 | proved | same |
| 5 | `pt6_3c_worstcase_correct`, `_delta21`, `_delta23` | ThreeCustodianNoise.lean:206, 272, 286 | proved, instantiated | same |
| 5' | default `JointRoundParams::pt6` path at K > 688 (Hoeffding `dec_noise_tail_log2`) | subring_ct_pt.rs:416, compact_mlwe.rs:329 | **tested only (not mechanized)** | same |
| 6 | `lift_carry_exact`, `lift_exact` | ValidationLiftAndRounding.lean:77, 96 | proved | `fa71ca0` / `3e9e4a4` |
| 7 | `readout_exact`, `readout_worstcase`, `readout_d128/256` | ValidationLiftAndRounding.lean:134, 144, 153, 160 | proved | same |
| 8 | `mac_forgery_le_one`, `mac_stream_forgery_le_one`, `mac_stream_forgery_fp61` | AuthenticatedShares.lean:129, 155, 225 | proved (per check, key-independent errors) | `2188546` |
| 9 | `mac_many_streams`, `_bits` | ConcreteSecurity/Combinatorial.lean:245, 266 | proved (non-adaptive) | `fb07c74` |
| 10 | `sacrifice_t_le_one`, `sacrifice_tau_le_one` | AuthenticatedShares.lean:196, 206 | proved separately; "≤ 2/p61 per tuple" **missing** | `2188546` |
| 11 | `fingerprint_residual_indep` | ActiveFhe.lean:126 | proved | `70566d9` / `9f458b8` |
| 12 | `fingerprint_tau_forgery_count`, `fingerprint_tau8_forgery_f229` | ActiveFhe.lean:243, 273 | proved over GF(229) | same |
| 12' | Z_Q5 fingerprint → GF(p_i) reduction (with `crt5_nonzero` ActiveFhe.lean:305) | – | **missing** | same |
| 13 | `known_auth_forgery_fp61`, `msg_components_sum`, `phase_wrap`, `wrap_decode_window` | ActiveFhe.lean:458, 575, 503, 522 | proved | same |
| 14 | `flood_round_correct` | ActiveFhe.lean:343 | proved, generic only, no shipped instance | same |
| 15 | `two_prime_settlement_sound`, `settle_integer_gemm_sound`, `settle_q5_lift_sound`, `_error_lt_2pow_neg182` | SettlementSoundness.lean:295, 335, 372, 396 | proved (random oracle not mechanized) | `bbbd58e` / `24b99df` |
| 16 | `mask_binding_sound`, `mask_binding_sound_fp61`, `mask_binding_batch_sound` | MaskBinding.lean:181, 304, 239 | proved | `84f560f` |
| 17 | `trunc_lin_exact`, `range_check_sound`, `range_out_of_domain_hi/lo`, `carry_classes`, `root_poly_zero` | VerifiedGates.lean:69, 91, 118, 143; 190 | proved; two-dealer argument **missing** | `983d480` / `7ea99cb` |
| 18 | Mode B in-MPC Freivalds `≤ 1/p61^2` per row | generic `public_freivalds_k_sound_ratProb` DarkPouw.lean:875 | generic proved, **no instance, not composed with the MAC zero test or the coin toss** | – |
| 19 | concrete-security rows (planes5 = Q5/2048, planes6 = Q_PT6/2560) | ConcreteSecurity/Shipped/*.lean | proved in a cost model; planes5 quantum < 128 | `420fab9` constructs `RealLog` |
| 20 | end-to-end "one malicious custodian ⇒ abort or correct output" | – | **missing** | – |

---

#### 1–5. Joint rounding, worst case (ThreeCustodianNoise)

```lean
theorem unwrap_exact (h r_lo bit X : Int) (_hh : 0 < h) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h)
 (hb : bit = 0 ∨ bit = 1) (hx0 : 0 ≤ X) (hx1 : X < h) :
 unwrapOut h r_lo bit X = X := by
theorem lowstep_exact (half r b x_low : Int) (hh : 0 < half) (hr0 : 0 ≤ r) (hr1 : r < half)
 (hb : b = 0 ∨ b = 1) (hx0 : 0 ≤ x_low) (hx1 : x_low < half) :
 lowOut half r b x_low = x_low := by
theorem joint_round_exact (h quarter bias m e r_lo bit r b : Int) (hq : 0 < quarter)
 (he0 : -quarter ≤ e) (he1 : e < quarter)
 (hm0 : 0 ≤ m + bias) (hm1 : 4 * quarter * (m + bias) + 2 * quarter ≤ h)
 (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h) (hbit : bit = 0 ∨ bit = 1)
 (hl0 : 0 ≤ r) (hl1 : r < 2 * quarter) (hb : b = 0 ∨ b = 1) :
 jointOut h quarter bias r_lo bit r b (offsetPhase quarter bias m e) = m := by
theorem worstcase_correct (h quarter bias : Int) (E W K : Nat) (hq : 0 < quarter)
 (hside : ((K * (E * W) : Nat) : Int) < quarter)
 (l : List (Int × Int)) (hlen : l.length ≤ K) (hb : ∀ p ∈ l, p.1.natAbs ≤ E ∧ p.2.natAbs ≤ W)
 (m : Int) (hm0 : 0 ≤ m + bias) (hm1 : 4 * quarter * (m + bias) + 2 * quarter ≤ h)
 (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h) (hbit : bit = 0 ∨ bit = 1)
 (hl0 : 0 ≤ r) (hl1 : r < 2 * quarter) (hbb : b = 0 ∨ b = 1) :
 jointOut h quarter bias r_lo bit r b (offsetPhase quarter bias m (noiseSum l)) = m := by
theorem pt6_3c_worstcase_delta21 (l : List (Int × Int)) (hlen : l.length ≤ 1376)
 (hb : ∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127)
 (m : Int) (hm0 : -d21Bias ≤ m) (hm1 : m ≤ 20874497)
 (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < hPt6) (hbit : bit = 0 ∨ bit = 1)
 (hl0 : 0 ≤ r) (hl1 : r < 2 ^ 20) (hbb : b = 0 ∨ b = 1) :
 jointOut hPt6 (2 ^ 19) d21Bias r_lo bit r b (offsetPhase (2 ^ 19) d21Bias m (noiseSum l)) = m := by
```

- **Vacuity:** none. The hypotheses are satisfiable, and the instances are discharged by `decide` (`hPt6_value = 87553987462305`).
- **Parameters:** every one matches the Rust.
 - `hPt6` comes from `primeOzaki6 = [251,241,239,233,229,227]`, which is `PRIMES6_PT`.
 - E = 3 is `DEC_3C_NOISE_ABS_MAX`, the sum of three per-custodian ±1 draws in `sample_noise` and `encrypt_3custodian_shares`. W = 127 is `DEC_INT8_ABS_MAX`.
 - `pt6Bias = 40000000` is `DEC_M_BIAS`, and `pt6MsgMax = 43497988` matches `DEC_MSG_MAX`.
 - The window values below come from my Python recomputation of `worstcase_3c`:

 | Δ | window | bias | K bound |
 |---|---|---|---|
 | 2^21 | 41748994 | 20874497 | 1376 |
 | 2^23 | 10437248 | 5218624 | 5504 |

 All agree with `d21Bias`, `d23Bias`, `dec_worstcase_max_k`, and the Rust test `subring_ct_pt.rs:806-810`.
- **Mirror:** `jointOut` and `round_entry` (subring_ct_pt.rs:519-575) agree term by term.
 - Pads: `pad_q = r_lo + bit (h+1)` and `r_low < half`, `b_low`.
 - Coefficient: `k_coeff = -(h+1) if z ≥ h else h`.
 - Low step: `u_low + half·(z_top ? 1-b : b) - r_low`.

 Two differences remain. Lean sums the custodians' split integer masks into one `r_lo` and `bit`, and divides by Δ over ℤ, where Rust multiplies by Δ⁻¹ in Fp61. The `d6b4089` docstring now says so; the equivalence is argued, not proved (P2).
- **Composition:** each link's conclusion is literally the next link's input (same constants).
- **Axioms:** checked by `lake env lean` on a scratch file. `worstcase_correct`, `_delta21` and `_delta23` use [propext, Quot.sound]; the k689 falsifier uses [propext].
- **Falsifiers:**
 - lowstep top bit set :117.
 - pt6 3c side condition k689.
 - pt6 3c k689 counterexample :229.
 - pt6 3c qwen35 counterexamples :252: at Δ = 2^20, K = 1024 and K = 3584 decode wrongly.
 - raised delta tight.
- **5' (the shipped default path is not covered):** `JointRoundParams::pt6` (Δ = 2^20) is the default of `encrypt_3custodian_shares` and `distributed_decrypt_*` (subring_ct_pt.rs:595, 652; compact_mlwe.rs:110, 313).
 - At K > 688 it relies on `assert_dec_noise_budget` / `dec_noise_tail_log2`, a float Hoeffding bound with no Lean counterpart.
 - The repo's own Lean falsifier shows that this path is not worst-case correct.
 - Only callers that pass `worstcase_3c` (the qwen35 e2e driver, `qwen35_dark_pouw_e2e.rs:281, 691, 760, 796`) are covered.

#### 6–7. validation/ lift and readout

```lean
theorem lift_exact (y0 y1 y2 u κ rl bl : Int)
 (hy0 : 0 ≤ y0 ∧ y0 < p61) (hy1 : 0 ≤ y1 ∧ y1 < p61) (hy2 : 0 ≤ y2 ∧ y2 < p61)
 (hu0 : -(29 * 2 ^ 54) - 3 ≤ u + 2 ^ 51) (hu1 : u + 2 ^ 51 ≤ 32 * 2 ^ 54 - 3)
 (hS : y0 + y1 + y2 = u + 2 ^ 51 + κ * p61)
 (hr : 0 ≤ rl ∧ rl < 2 ^ 15) (hb : bl = 0 ∨ bl = 1) :
 liftLow y0 y1 y2 rl bl = u % 2 ^ 27 := by
theorem readout_worstcase (d W : Nat) (hside : ((d * (1 * W) : Nat) : Int) < 2 ^ 25)
 (l : List (Int × Int)) (hlen : l.length ≤ d) (hl : ∀ p ∈ l, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ W)
 (m r b : Int) (hr : 0 ≤ r ∧ r < 2 ^ 26) (hb : b = 0 ∨ b = 1) :
 readoutNum m (noiseSum l) r b = 2 ^ 27 * m := by
```

- **Parameters:** `p61 = 127·2^54+1` is `validation/src/lib.rs:13 P`, and Δ = 2^27 is `DELTA`. The constants `516`, `2^14` and `BIAS51 = 2^51` match `custody.rs:264-317`. The instances `readout_d128` and `readout_d256` exist.
- **Mirror:**
 - Rust does the lift arithmetic in Z_{2^43} (`MASK43`); Lean does it over ℤ. This is equivalent because |X| ≪ 2^43, but that is not proved (P2).
 - Rust guards the readout with an **ℓ1** row check (`readout_budget_ok`, custody.rs:1469), used only in `run_scaling_suite.rs:447, 469`. The Lean instances are stated as d·‖S‖∞. The step "noise ≤ ℓ1" is only a Rust test (custody.rs:1658).
 - The lift window `LIFT_W_MIN` / `LIFT_W_MAX` is never checked at runtime outside tests.
- **Axioms:** [propext, Quot.sound].
- **Falsifiers:** lift high edge :114, lift low edge :122, readout d256, lift open16 needs top bit.
- **Scope:** this is an honest-execution correctness result. It says nothing about malicious custodians.

#### 8–10. MACs and sacrifice (Bonsai 3-process path, mpc.rs)

```lean
theorem mac_forgery_le_one (K ε ε' : E) (hε : ε ≠ F.zero) :
 finCount F.card (fun x => macResidual F K ε ε' (F.ofFin x) == F.zero) ≤ 1 := by
theorem mac_stream_forgery_fp61 (K : Fp61) (errs : List (Fp61 × Fp61)) (p : Fp61 × Fp61) (hp : p ∈ errs)
 (hbad : p.1 ≠ fp61Field.zero ∨ p.2 ≠ fp61Field.zero) :
 finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs) ≤ 1 ∧
 RatProb.le (finUniformProb p61 p61_pos (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs))
 ⟨1, p61, p61_pos⟩ := by
theorem mac_many_streams (K : Fp61) : ∀ L : List (List (Fp61 × Fp61)), (∀ s ∈ L, BadStream s) →
 finCount p61 (fun x => anyStreamAccepts K (fp61Field.ofFin x) L) ≤ L.length
theorem sacrifice_t_le_one (δ δ' : E) (hδ : δ ≠ F.zero) :
 finCount F.card (fun x => F.sub (F.mul (F.ofFin x) δ) δ' == F.zero) ≤ 1 := by
theorem sacrifice_tau_le_one (v rest : E) (hv : v ≠ F.zero) :
 finCount F.card (fun x => F.add (F.mul (F.ofFin x) v) rest == F.zero) ≤ 1 := by
```

where `macResidual F K ε ε' D := F.sub ε' (F.mul (F.add K D) ε)`.

- **The 1/p61 bound:** p61 is 2^61 - 2^54 + 1, not 2^61 - 1. That matches `field61.rs:7 P61`. `mac_stream_forgery_fp61` is a concrete Fp61 instance.
- **Conclusion vs claim:**
 - The bound counts the D values that accept, for errors (ε, ε') **fixed independently of D**.
 - Rust's `flush` compares TurboSHAKE128 digests of the two streams; Lean models entrywise equality, so a hash collision (≈ 2^-128) is outside the model.
 - The notes' "< 2^-56 over 17 stage checks" (bonsai27b-3proc-malicious.md, soundness errors) would need `mac_many_streams_bits` at k = 5. That gives 2^-55, and no instance is written.
 - The bound needs D = Δ_p to be uniform **conditional on the corrupt custodian's view**. Nothing proves it. The custodian holds MAC shares such as `(Δ_a+Δ_b)(α) - μ + Δ_d α_b` (`dealt_mac_sum`), masked by μ, and no lemma states that its view is independent of Δ_p. Adaptivity across stages is not modelled.
- **Sacrifice:** "a bad triple passes with probability ≤ 2 |F|" (AuthenticatedShares.lean docstring) is not a theorem. The two per-variable bounds are never combined.
- **MAC algebra:** `dealt_mac_sum`, `auth_pair_mac_sum`, `auth3_mac_sum` and `beaver_mac_sum` are `grind` identities that transcribe mpc.rs.
- **Axioms:** checked. [propext, Classical.choice, Quot.sound] for the Fp61 instances and `mac_many_streams`; [propext, Quot.sound] for the sacrifice lemmas. Neither AuthenticatedShares nor VerifiedGates is in `AuditAxioms.lean`. Their own `#print axioms` lines are not pinned by `#guard_msgs`, and the local audit checks only the declaration's own value.
- **Falsifiers:** `forgery_with_known_key` :191 and mac check discriminates :238. In Rust, the suite rows in bonsai27b-3proc-malicious.md §3 are tested only.
- **Stale citation:** mpc.rs:23 cites `mac_forgery_le_inv_card`. That name does not exist in the Lean tree; it was the only dangling Lean reference my grep found in Rust or the notes.

#### 11–14. Co-held fingerprints and Mode B (coheld5, ActiveFhe)

```lean
theorem fingerprint_residual_indep (a : E) (u m e ξ : List E) (hq hr : E)
 (hu : u.length = m.length) (he : e.length = m.length)
 (htag : F.add hq hr = dot F (honestRow F a u m) ξ) :
 checkResidual F (vadd F (honestRow F a u m) e) ξ hq hr = dot F e ξ := by
theorem fingerprint_tau8_forgery_f229 (e : List (Fin 229)) (ξ : Fin 8 → List (Fin 229))
 (c : Fin 8 → Fin 229) (j : Nat) (he : e.getD j f229.zero ≠ f229.zero)
 (hj : ∀ k, j < (ξ k).length) :
 finCount (f229.card ^ 8) (fun idx =>
 allFinBool 8 (fun k => dot f229 e ((ξ k).set j (decodeVecE f229 8 idx k)) == c k)) ≤ 1 ∧
 2 ^ 62 < f229.card ^ 8 :=
theorem crt5_nonzero (e : Int) (h : e % 771400770593 ≠ 0) :
 e % 251 ≠ 0 ∨ e % 241 ≠ 0 ∨ e % 239 ≠ 0 ∨ e % 233 ≠ 0 ∨ e % 229 ≠ 0 := by
theorem flood_round_correct (Δ q m e B φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ : Int)
 (hΔ : Δ = 4 * q) (hq : 0 < q)
 (hb : (e.natAbs : Int) + 6 * B < q)
 (h1 : (φ₁.natAbs : Int) ≤ B) (h2 : (φ₂.natAbs : Int) ≤ B) (h3 : (φ₃.natAbs : Int) ≤ B)
 (h4 : (φ₄.natAbs : Int) ≤ B) (h5 : (φ₅.natAbs : Int) ≤ B) (h6 : (φ₆.natAbs : Int) ≤ B) :
 roundQ Δ q (Δ * m + e + (φ₁ + φ₂ + φ₃ + φ₄ + φ₅ + φ₆)) = m := by
```

- **Parameters:** τ = 8 is `fp.rs:41 TAU`, and 229 is the smallest prime factor of Q5 (`q5_factorisation`). `msg_component_check` / `msg_components_sum` work modulo 2287828610704211969 = p61, as the Rust does. `WRAP_SHIFT = 107_374_182_400` and `WRAP_SCALE = 38` match `wrap_decode_window` (coheld5.rs:40-43).
- **Composition gap (12'):**
 - Rust checks `Y·key == half_q + half_r` over **Z_Q5** with `key` uniform in Z_Q5^{K×τ} (fp.rs:312, 372). The Lean bound is over the field GF(229).
 - Two steps are missing:
 1. Acceptance mod Q5 implies acceptance mod p_i.
 2. `key mod p_i` is uniform, so the bound is ≤ p_i^-8 ≤ 229^-8.
 - `crt5_nonzero` is proved, but no theorem uses it. The fingerprint instance exists only for p = 229, while the other four primes are needed in the case e ≡ 0 (mod 229).
 - The Rust doc (fp.rs:30-31) cites the two theorems as if they composed.
- **`htag` hypothesis:** it assumes honest co-holder halves. A malicious co-holder sending a bad half is a selective-abort channel, not modelled.
- **`flood_round_correct`:** generic only. Shipped `ActivePlan::for_weight` (dark-fhe-active/src/decrypt.rs:67) picks Δ by a float tail bound (`coheld::noise_tail_log2`). There is no worst-case Lean instance at the chosen Δ or B; the only instance is the falsifier at Δ = 1024.
- **Window instance:** `wrap_decode_window_covers_plan` is instantiated only at Δ = 2^16. Rust re-checks at runtime (`wrap_decode_ok`, coheld5.rs:69), which is adequate.
- **Axioms:** checked; [propext, Classical.choice, Quot.sound].
- **Falsifiers:** fingerprint known key :253, fingerprint discriminates, msg check without range :588, wrap decode without gap, `postcheck_depends_on_noise` :371.
- **In-flight (now committed `70566d9`):** `wf_extract_nowrap`, `coheld_binding_*`, `trit_of_zerocheck*` and `digits8_bound` are deleted, together with their AuditAxioms pins.

#### 15. Two-prime public settlement

```lean
theorem two_prime_settlement_sound {m l n : Nat} (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n)
 (hD : ∃ i j, X i j ≠ (A * W) i j ∧ (X i j - (A * W) i j).natAbs < p61 * m61) :
 settleAcceptCount A W X * m61 ^ 3 ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := by
theorem settle_integer_gemm_sound {m l n : Nat} (amax : Nat) (A : Mat Int m l) (W : Mat Int l n)
 (X : Mat Int m n) (hA : ∀ i t, (A i t).natAbs ≤ amax) (hW : ∀ t j, (W t j).natAbs ≤ 127)
 (hX : ∀ i j, (X i j).natAbs ≤ l * (amax * 127)) (hB : 2 * (l * (amax * 127)) < p61 * m61)
 (hne : ∃ i j, X i j ≠ (A * W) i j) :
 settleAcceptCount A W X * m61 ^ 3 ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := by
```

- **Mirror:** `hA`, `hW`, `hX` and `hB` are exactly the runtime rejects of `settle_integer_gemm` (proof_freivalds.rs:563-577). M61 = 2^61 - 1 (`proof_freivalds.rs:29`) and `m61_is_prime` comes from a Lucas certificate. **Dual-prime p61·M61 Freivalds is already in the committed tree.**
 - The one B61Ext5 probe is modelled as five independent Fp61 probe vectors. This relies on `add` / `scale_base` being coordinatewise, which is prose only (P2).
 - The Fiat–Shamir (random-oracle) step is explicitly not mechanized.
- **No concrete instance at the shipped (K, a_abs_max):** `hB` is trivially true and checked at runtime, so this is acceptable.
- **Axioms:** checked; [propext, Classical.choice, Quot.sound].
- **Falsifiers:** one prime leg accepts every probe :411 and range check needed :452.
- **Scope:** this bounds a cheating **miner**, not a custodian.

#### 16. Mask binding (dark-nonlin spline keys)

```lean
theorem mask_binding_sound_fp61 (n : Nat) (hn : n + 1 ≤ 12) (u : List Fp61) (α rTop : Nat)
 (hα : α < 2 ^ (n + 1)) (hr : rTop < 2 ^ (n + 1)) (h1 : u.getD α fp61Field.zero = fp61Field.one)
 (hz : ∀ i, i ≠ α → u.getD i fp61Field.zero = fp61Field.zero) :
 bindResidual fp61Field u (omegaK (n + 1)) (2 ^ (n + 1)) rTop fp61Field.one = fp61Field.zero ↔
 α = (2 ^ (n + 1) - rTop) % 2 ^ (n + 1) :=
```

- **Mirror:** `bindTarget = (ω^(K-1))^rTop` is exactly `mask_binding_target` (spline3pc.rs:146). `omega4096 = 549255990970919638` is `OMEGA_4096`. K_BUCKETS = 4096 = 2^12 satisfies `hn`.
- **Conclusion:** the hypothesis "u = e_α" is the output of the one-hot check (`ScalarOneHot`), a separate island.
- **Trust assumption:** `W` is trusted preprocessing (Rust doc, spline3pc.rs:43). So this binds a malicious key dealer only under a trusted preprocessor.
- **Axioms:** checked; [propext, Classical.choice, Quot.sound].
- **Falsifier:** shifted alpha passes one hot fails binding :321.
- **Scope:** this path (qwen35 / bonsai e2e) is documented as semi-honest.

#### 17–18. Verified gates and Mode B

```lean
theorem trunc_lin_exact (p H V u z w h d : Int) (hp : p = 2 * H + 1) (hH : 0 < H) (hV0 : 0 ≤ V) (hV : V < H)
 (hu0 : 0 ≤ u) (hu : u < p) (hz0 : 0 ≤ z) (hz : z < p) (hw : w = 0 ∨ w = 1) (hrel : V + u = z + p * w)
 (hd : 0 < d) :
 let U := u - p * (if H < u then (if z < H then 1 else 0) else 0)
 (z + h) / d - U / d = (V + h) / d ∨ (z + h) / d - U / d = (V + h) / d + 1 := by
theorem range_check_sound (W d m y1 y2 c : Int) (hd : 0 < d) (h1 : 0 ≤ y1 ∧ y1 ≤ m)
 (h12 : y1 - y2 ≤ 1 ∧ y2 - y1 ≤ 1) (hc : c = 0 ∨ c = 1) (hy2 : y2 = W / d + c) :
 -2 * d ≤ W ∧ W < (m + 2) * d := by
```

- **Mirror:** `U` is exactly the `fl` / `fh` selection of `trunc_lin` (vgates.rs:199-203, 243). The other constants also match:
 - `range_out_of_domain_hi`'s `off = 2^58` and `d ≤ 2^55` are `trunc_v_inner(w, 58, k - j)` with `k ≤ 56`.
 - `H ≥ 2^59` holds for HQ = (p61 - 1)/2.
- **Missing links:**
 - `range_check_sound` takes "y2 is the honest run" and "|y1 - y2| ≤ 1" as **hypotheses**. They come from the two-dealer argument plus `root_poly_zero` on the field difference, and no theorem supplies them.
 - `carry_classes` has no consumer.
 - Mode B's "≤ 1/p61^2 per row" rests on the generic `public_freivalds_k_sound_ratProb`. It has no p61 / k = 2 instance and is not composed with the MAC-only zero test or the commit-reveal coin toss.
- **Axioms:** checked; [propext, (Classical.choice,) Quot.sound].
- **Falsifier:** range tuple sacrifice :238.
- **Disclosed opens:** selective failure in `trunc_v` (≈ 5.2 bits), bounded slack (one unit per truncation, about 3·dmax per spline), and unauthenticated conversion steps in Mode B (bonsai27b-3proc-malicious.md §5).

#### 19. Parameters (D_LWE, σ, q)

- **What the samplers fix:**
 - The CompactMLWE samplers (`next_mod(6)` for the key, ±1 with probability 1/8 each for noise) are transcribed, and `SamplerLink` joins them to the views. One-corrupt σ_s² = 2/3 and σ_e² = 1/2; joint σ_s² = 1 and σ_e² = 3/4.
 - `D_LWE = 2560` (compact_mlwe.rs:28) is `planes6`.
 - `D_LWE5 = 2048` with Q5 (bonsai_ternary_pouw.rs:53) is `planes5`.
- **planes5 is below 128 bits quantum:** the proved quantum hybrid bound is ≥ 123.3 bits, under 128. Rust says "125.9 bits quantum … below 128" (bonsai_ternary_pouw.rs:17). So the active Mode B parameter set is under 128-bit quantum in both the Lean cost model and the estimate.
- **`q5n2048Joint` row:** it models the semi-honest `Mlwe5Key`, not the coheld5 key. coheld5's sum of 6 components has σ_s² = 2 and σ_e² = 3/2 (`fp.rs:47 NOISE_VAR = 1.5`). The one-corrupt view coincides, as the notes argue (P2).
- **In-flight (D_LWE → 2048):** at Q_PT6 this contradicts d2048 (ConcreteSecurity/Shipped/Falsifiers.lean:23). That falsifier is a 111.5-bit primal attack (BKZ-382, m = 1856), and the Rust doc (compact_mlwe.rs:12) itself says "D_LWE = 2048 fails 128-bit". Only a change of modulus (e.g. Q5, i.e. planes5) avoids that, and planes5 is itself < 128 quantum. The current tree still has 2560.

### Dependency graph (by name; → means "conclusion used as hypothesis or term")

```
lowstep_exact ──┬→ joint_round_exact → worstcase_correct → pt6_3c_worstcase_correct / _delta21 / _delta23
unwrap_exact ───┘ ↑ noiseSum_natAbs_le
lowstep_exact → lift_carry_exact → lift_exact (validation/, shared lemma only)
lowstep_exact → readout_exact → readout_worstcase → readout_d128 / readout_d256
affine_roots_le_one → mac_forgery_le_one → mac_stream_forgery_le_one → mac_stream_forgery_fp61
 └→ mac_many_streams → mac_many_streams_bits
affine_roots_le_one → sacrifice_t_le_one (island; never combined with ↓)
affine_roots_le_one → sacrifice_tau_le_one (island)
fingerprint_key_unique → fingerprint_forgery_le_one → fingerprint_tau_forgery_count → fingerprint_tau8_forgery_f229
crt5_nonzero (island: no consumer)
fingerprint_residual_indep (island)
leg_count_mul_le → two_prime_settlement_sound → settle_integer_gemm_sound → _error_lt_2pow_neg182
 └→ settle_q5_lift_sound
pow_eq_bindTarget_iff → mask_binding_sound → mask_binding_sound_alpha → mask_binding_sound_fp61
floor_sub_carry + opening_unwrap → trunc_lin_exact (island w.r.t. range_check_sound)
range_check_sound, range_out_of_domain_hi/lo, carry_classes, root_poly_zero (islands)
flood_round_correct, smudging_infeasible, phase_wrap, wrap_decode_window, msg_components_sum,
known_auth_forgery_fp61 (islands)
public_freivalds_k_sound_ratProb (island, no instance)
```

**Islands relative to claim 4:** every chain above ends in a leaf that nothing consumes. No theorem has a run, an adversary or a protocol output as its subject.

### Docs vs Lean

- **No `ASSURANCE.md` in hfhss.**
- **README.md:74 is stale.** It says "686 theorems … 148 … pinned by `#guard_msgs` in `AuditAxioms.lean`". The current count is 898 `theorem`/`lemma` declarations and 190 `#print axioms` (191 `#guard_msgs`) in AuditAxioms (P2).
- **The notes are frank about what is unproved:** selective abort, slack, semi-honest qwen35. But they cite Lean names as if they composed, e.g. "`fingerprint_tau8_forgery_f229`, `crt5_nonzero`" and "≤ 2/p61 per tuple (`sacrifice_t_le_one`, `sacrifice_tau_le_one`, …)". Those compositions are not mechanized (see P1).

### AuditAxioms.lean

- **What it pins:** 190 `#print axioms` pinned by `#guard_msgs`, covering Riesel61, TracedMatrixHss, CarryRounding, CryptanalysisFalsifiers, DarkPouw, DeepSoundness, C127OutputSwitch, ThreeCustodianNoise, ReceiverRerandomisation, ActiveFhe, ValidationLift, Settlement, ScalarOneHot, VectorSpline and CompactMlweDistributions.
- **Run:** `lake env lean Hfhss/AuditAxioms.lean` produced no output, so every pin matches. The first attempt raced a concurrent rebuild of `ActiveFhe.olean`; the retry was clean.
- **What it does not import:** MaskBinding, AuthenticatedShares, VerifiedGates, SilentPcgAndRevocation and ConcreteSecurity. MaskBinding and SilentPcg pin their own axioms; AuthenticatedShares and VerifiedGates do not.
- **My own run:** scratch files cover all 34 top theorems above. Every one uses only ⊆ {propext, Classical.choice, Quot.sound}: no `sorryAx`, no `Lean.ofReduceBool`. Grep found no `axiom`, `sorry`, `native_decide` or `implemented_by` in `lean/Hfhss/`; `decide +kernel` is used and is fine.
- **Stale umbrella olean:** `.lake/build/lib/lean/Hfhss.olean` predates `Hfhss.lean` importing `Hfhss.MaskBinding`, and `import Hfhss` does not expose MaskBinding. The umbrella has not been rebuilt since `84f560f`, so the whole-tree build is unverified (P2).

### Findings

**P0**
- *None in the current committed tree.* No Lean model of a shipped Rust check differs from the Rust. I checked `round_entry`, `lift_*`, `extract`, `trunc_lin`, `range_check`, `mask_binding_target`, `settle_integer_gemm`, `reduce_p61_lt_2p61sq`, the wrap decode and the samplers.
- **P0-risk (in-flight change "D_LWE=2048"):** if the compact-MLWE `D_LWE` (compact_mlwe.rs:28) moves to 2048 at Q_PT6, it ships the parameter that d2048 (ConcreteSecurity/Shipped/Falsifiers.lean:23) proves has a 111.5-bit primal attack under the repo's own cost model. The Rust doc agrees (compact_mlwe.rs:12). The change must also change the modulus as well (to planes5 = Q5, which is itself < 128 quantum), or not make this change.

**P1**
1. **No end-to-end theorem (claim 4 itself).** Proposed statement: for a protocol model `Run` with one corrupt custodian strategy `A`, `Pr_{keys,coins}[¬abort ∧ out ≠ f(x)] ≤ Σ_checks δ_i`. It should be proved from `mac_many_streams`, the sacrifice bounds, `fingerprint_tau_forgery_count` and `two_prime_settlement_sound`, plus a lemma that `A`'s view is independent of its unknown key part.
2. **The MAC / fingerprint bounds assume D is uniform given the adversary's view, and nothing proves it** (AuthenticatedShares.lean:225, ActiveFhe.lean:243, Combinatorial.lean:245). Errors are fixed in advance, which is non-adaptive. A view-independence lemma for Δ_p, η and ξ is needed, for example: "the corrupt custodian's transcript is a function of its pair seeds and masked values uniform independent of Δ_p".
3. **The Z_Q5 → GF(p) fingerprint reduction is missing** (ActiveFhe.lean:273, 305; fp.rs:30). Proposed: `e mod Q5 ≠ 0 → (count of key ∈ Z_Q5^{n×8} accepting) · 229^8 ≤ Q5^{8n}`, using `crt5_nonzero` and uniformity of the CRT projection.
4. **The default 3-custodian decryption at Δ = 2^20 for K > 688 rests on an unmechanized float Hoeffding bound** (`dec_noise_tail_log2`, subring_ct_pt.rs:416). The repo's own Lean falsifier (pt6 3c qwen35 counterexamples, ThreeCustodianNoise.lean:252) shows it is not worst-case correct. Either default to `worstcase_3c`, or mechanize the tail bound.
5. **Sacrifice "≤ 2/p61 per tuple" is not a theorem** (AuthenticatedShares.lean:196, 206). Neither is the two-dealer argument that supplies `range_check_sound`'s hypotheses `h12` and `hy2` (VerifiedGates.lean:91). Neither is the Mode B in-MPC Freivalds `≤ 1/p61^2` (only the generic `public_freivalds_k_sound_ratProb` exists, DarkPouw.lean:875, with no p61 / k = 2 instance).
6. **planes5 (Q5, d = 2048, one-corrupt) is under 128-bit quantum:** hybrid ≥ 123.3 bits in `#concrete_security_audit` (ConcreteSecurity/Audit.lean). This is the active Mode B parameter set (bonsai_ternary_pouw.rs:17, disclosed).

**P2**
- mpc.rs:23 cites a non-existent `mac_forgery_le_inv_card`; it should be `mac_stream_forgery_fp61`.
- README.md:74 theorem and pin counts are stale (686/148 vs 898/190).
- AuthenticatedShares and VerifiedGates `#print axioms` are not `#guard_msgs`-pinned and not in AuditAxioms. Both local audit commands check only the declaration itself.
- The umbrella `Hfhss.olean` is stale relative to `Hfhss.lean` (MaskBinding import), so the full `lake build Hfhss` is unverified.
- Several equivalences are argued, not proved:
 - `jointOut`'s ℤ-division vs Rust's Fp61 Δ⁻¹;
 - Lean's integer lift vs Rust's Z_{2^43};
 - one B61Ext5 probe vs five Fp61 probes;
 - the summed custodian masks in the Lean model.
- The readout guard is ℓ1 in Rust but d·‖S‖∞ in the Lean instances. The "noise ≤ ℓ1" step is tested only, and the lift window is never checked at runtime.
- `q5n2048Joint` models the semi-honest `Mlwe5Key`, not the coheld5 key (σ_s² = 2, σ_e² = 3/2); the one-corrupt row coincides.
- `flood_round_correct` and `settle_*_sound` have no instance at the shipped Δ / B / (K, a_abs_max); the Rust checks these at runtime.


## Claim 5 (qsag): SECURITY.md soundness argument vs. the Lean theorems behind it

Repo `qsag`, branch `main`, HEAD `83bc76f0`. Documents read in full:
`crates/qsag-agg/SECURITY.md` (548 lines), `ASSURANCE.md`, and the soundness paragraph of
`crates/qsag-migrate/SECURITY.md` (lines 82-88, which only defers to the agg document).

### Verdict

There is **no composed end-to-end soundness statement for any deployed zk-Hem v2 profile**. What exists is islands:

- **(a) BEEP DEEP-list.** A real, general Lean proof of BEEP Theorem 3.4 and its Reed-Solomon instance, wrapped in a per-fold-level stage certificate plus a distinct-fiber query count.
 - It certifies a protocol the Rust does not implement: no DEEP rounds, and a linear fold where Rust uses the CWYZ affine fold.
 - SECURITY.md §2.3.2 says so correctly.
- **(b) AboveJohnsonWhir.** Combinatorial lemmas and kernel-checked arithmetic for the rate-1/2 Stage-0 query count. The protocol-level `step` lift is a hypothesis.
- **(c) Packed-fiber budgets.** Kernel-checked arithmetic over transcribed CDHZ25/DKT26/CWYZ26 error terms, for the rate-1/4 tags 16-17 only.
- **(d) A conditional QROM theorem.** It is about a Lean model of the WHIR verifier (`whirOracleIop`), not the Rust v2 verifier, and takes the round-by-round certificate `sc` as a hypothesis. No inhabitant of `sc` is constructed for any deployed size; the repo states this itself in `ClosedWhirSchedule.lean:44-49` and `Top/ClosedProtocolReductions.lean:423-437`.
- **Theorem V2.1** (RBR knowledge soundness, front sumchecks, OOD, CWYZ folds, DKT mask line) is a paper proof from cited preprints. Lean only checks the arithmetic of the transcribed bounds.

How the parameters line up:

- The Lean parameters agree with the Rust constants I could compare: STAGE0_QUERIES 267/266, later-stage queries 136/92/70, fold geometry 16..28, and DeepList (A, Q) pinned by a Rust test. The fold geometry is a **hand mirror** with no automated cross-check.
- The **rate-half tags 18-19 are accepted by the decoders and have no Lean whole-schedule budget.** Their 128-bit QROM table is Rust-calculator output resting on an unrefereed preprint (Chai-Fan) and an uncertified "+5 exceptional challenges" term.

Conjecture labeling is honest:

- No claim uses the proximity-gaps conjecture or list decoding beyond Johnson. The beyond-Johnson DKT26 schedule is labeled exploratory.
- The DeepList regime needs `n d < A^2` (Johnson), and Lean proves that list bound.

Rust falsifiers exist (byte flips, forged witness, profile swap) but are honest-prover mutations. Axioms are **grep-only**: there is no `.lake` build in the checkout.

### Links

| # | theorem | file:line | status | last commits |
|---|---|---|---|---|
| 1 | `Qsag.Beep.beep_theorem_3_4` (BEEP Thm 3.4) | lean/Qsag/Coding/Beep.lean:766 | proved | 6712782e |
| 2 | `Qsag.Beep.beep_fold_round` | lean/Qsag/Coding/Beep.lean:784 | proved | 6712782e |
| 3 | `Qsag.Beep.beep_johnson_list_le` | lean/Qsag/Coding/Beep.lean:835 | proved | 6712782e |
| 4 | `Qsag.Beep.rs_evader_error` (Lemma 2.5) | lean/Qsag/Coding/BeepReedSolomon.lean:269 | proved | 0562072e |
| 5 | `Qsag.Beep.beep_rs_deepList_level` | lean/Qsag/Coding/BeepReedSolomon.lean:358 | proved | 0562072e |
| 6 | `Qsag.Beep.checkWhirDeepListWitness_sound` | lean/Qsag/Coding/BeepReedSolomon.lean:432 | proved (not instantiated at Fp5) | 0562072e |
| 7 | `deepList_rate_half_certified` + 3 falsifiers | lean/Qsag/Coding/BeepReedSolomon.lean:489,497,503,509 | proved (kernel decide) | 0562072e |
| 7r | Rust pin `deep_list_rate_half_matches_lean_certificate` | crates/qsag-agg/src/zk_hem/v2/bounds.rs:1228 | tested (hand-copied table) | 48499fda |
| 8 | `aboveJohnson_rvw` (RVW13 / Chai-Fan Thm 5) | lean/Qsag/Coding/AboveJohnsonWhir.lean:25 | proved | d5995e54 |
| 9 | `aboveJohnson_query_of_lifts` | lean/Qsag/Coding/AboveJohnsonWhir.lean:202 | proved, `step` lift is a hypothesis | d5995e54 |
| 10 | `aboveJohnson_rate_half_queries` | lean/Qsag/Coding/AboveJohnsonWhir.lean:226 | proved (arithmetic) | d5995e54 |
| 11 | `zkHemV2ProdStages_dkt26_exact` | lean/Qsag/Protocol/Aggregation/ZkHemV2ScheduleCert.lean:799 | proved (arithmetic) | — |
| 12 | `zkHemV2_packed_all13_budget_lt_128` | lean/Qsag/Protocol/Aggregation/ZkHemV2PackedFiberCerts.lean:966 | proved (arithmetic only) | — |
| 13 | `whir_exec_closed_qrom_soundness` | lean/Qsag/Protocol/Aggregation/ClosedWhirSchedule.lean:603 | proved, conditional on `sc` | — |
| 14 | `zkHemV2_deployed_succinct_qrom_soundness_128` | lean/Qsag/Protocol/Aggregation/ZkHemV2PackedFiberCerts.lean:1251 | proved, `sc`/`hRoots`/`hMerkle` never discharged for a deployed size | — |
| 15 | Theorem V2.1 (RBR KS table, SECURITY §2.3) | SECURITY.md:243-264 | **missing** in Lean (paper proof from [DKT26]/[CWYZ26]/[ACFY25]) | — |
| 16 | `publicHemQuintic_budget_lt_128` | lean/Qsag/Protocol/Aggregation/PublicHemQuintic128.lean:274 | proved (arithmetic) | — |
| 17 | `treeBudget_lt_128`, `spineBudget_lt_130`, `multidepth_recursive_budget_lt_128` | RecursiveIvcPublicRowQrom.lean:416,742; MultiDepthRecursiveQromExtractor.lean:594 | proved (arithmetic) | — |
| 18 | Rust falsifiers (byte flip, forged witness, tag swap) | crates/qsag-agg/src/zk_hem/v2/protocol.rs:2946-3024, 3259 | tested | — |

No work on qsag soundness is in flight.

---

### Link 1: BEEP Theorem 3.4

```lean
theorem beep_theorem_3_4 [DecidableEq F] [DecidableEq (I → F)] (D : List I)
 (C : (I → F) → Prop) (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J)
 (φ : Z → (I → F) → J → F) (hφ : EvaderLinear C Js φ) (Zs : List Z) (E : Nat)
 (hEv : EvaderError C Js φ Zs E) (P : List (F × (I → F))) (hPC : ∀ p ∈ P, C p.2)
 (hPcov : ∀ (α : F) (c : I → F), Pretender D C e u₁ u₂ α c → (α, c) ∈ P)
 (b : Z → (J → F) × (J → F)) (t : Nat) :
 (∀ z (As : List F), As.Nodup → t ≤ As.length →
 (∀ α ∈ As, DeepBad D C e u₁ u₂ Js φ z (b z).1 (b z).2 α) →
 heavy Js φ P e t b z = true) ∧
 (Zs.filter (heavy Js φ P e t b)).length * (t * (t - 1) * (t - (e + 1))) ≤
 P.length * P.length * P.length * E :=
```
The key definitions, verbatim:
```lean
def Pretender (D : List I) (C : (I → F) → Prop) (e : Nat) (u₁ u₂ : I → F) (α : F)
 (c : I → F) : Prop :=
 C c ∧ ∃ S : I → Bool, D.length ≤ (D.filter S).length + e ∧
 (∀ x ∈ D, S x = true → c x = lineW u₁ u₂ α x) ∧ ¬ CorrAgree D C u₁ u₂ S
def DeepBad ... (α : F) : Prop :=
 ∃ c : I → F, Pretender D C e u₁ u₂ α c ∧ consB Js φ z b₁ b₂ α c = true
```
- **Vacuity.** The hypotheses are satisfiable: link 5 instantiates them at `RsCode d` with `rsCode_linear`, `rs_evader_error` and the cover `beep_pretender_pairs_cover`.
- **Claim vs. conclusion.** The conclusion matches the docstring and SECURITY.md:356 ("Theorem 3.4 for any linear code and the fold u1+αu2, against every reply strategy"). The reply strategy `b` depends only on the sample `z`, which is correct because replies precede α.
- **Composition.** Consumed by `beep_fold_round` and by link 5 with the same constants.
- **Axioms.** Grep only: no `axiom`/`sorry`/`native_decide`/`implemented_by` in Beep.lean. The file carries `#verify_constructive` gates (lines 855-863), and `AuditAxioms.lean:908-911` has `#print axioms` for it. I did not run them because there is no `.lake` build.
- **Falsifier.** None at this level; it is a general theorem.

### Link 2: fold round

```lean
theorem beep_fold_round [DecidableEq F] [DecidableEq (I → F)] (D : List I) (C : (I → F) → Prop)
 (hC : LinearCode C) (e : Nat) (u₁ u₂ : I → F) (Js : List J) (φ : Z → (I → F) → J → F)
 (P : List (F × (I → F)))
 (hPcov : ∀ (α : F) (c : I → F), Pretender D C e u₁ u₂ α c → (α, c) ∈ P)
 (b : Z → (J → F) × (J → F)) (z : Z) (hz : heavy Js φ P e (e + 2) b z = false)
 (As : List F) (hAs : As.Nodup) (hBad : ∀ α ∈ As, DeepBad D C e u₁ u₂ Js φ z (b z).1 (b z).2 α) :
 As.length ≤ e + 1 := by
```
- This gives the fold error `(e+1) |F|` that SECURITY.md:334 claims. Not vacuous.

### Link 3: Johnson list bound

```lean
theorem beep_johnson_list_le [DecidableEq F] [DecidableEq I] (D : List I) (hD : D.Nodup) (t B : Nat)
 (w : I → F) (cs : List (I → F)) (hcs : cs.Nodup)
 (hdist : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' →
 (D.filter (fun x => decide (c x = c' x))).length ≤ t)
 (hagr : ∀ c ∈ cs, B ≤ (D.filter (fun x => decide (c x = w x))).length)
 (hDen : D.length * t < B * B) :
 cs.length ≤ JohnsonBound.johnsonBound D.length B t := by
```
- This is the classical Johnson bound, unconditional. The DeepList regime uses `L = ⌊n(A-d)/(A²-nd)⌋` only under `n d < A²`, so the regime stays inside the Johnson radius and **no list-decoding conjecture is used**. SECURITY.md:334 labels this correctly.

### Link 4: RS evader error (Lemma 2.5)

```lean
theorem rs_evader_error [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs) (hFsNd : Fs.Nodup)
 (d m : Nat) : EvaderError (RsCode (F := F) d) (List.range m) (rsEval (F := F)) (tuples Fs m) (d ^ m) := by
```
- Here `RsCode d` means polynomials of length ≤ d+1, i.e. degree ≤ d, viewed as functions on all of F. This matches `d^m |F|^m`.

### Link 5: one DEEP-list fold level

```lean
theorem beep_rs_deepList_level [DecidableEq F] (Fs : List F) (hFs : ∀ x : F, x ∈ Fs)
 (hFsNd : Fs.Nodup) (D : List F) (hD : D.Nodup) (d A m T : Nat)
 (hok : deepListLevelOk D.length d A m Fs.length T = true) (u₁ u₂ : F → F)
 (b : List F → (Nat → F) × (Nat → F)) :
 ∃ H : List F → Bool,
 ((tuples Fs m).filter H).length * 2 ^ T ≤ (tuples Fs m).length ∧
 (∀ z, H z = false → ∀ As : List F, As.Nodup →
 (∀ α ∈ As, DeepBad D (RsCode d) (D.length - A) u₁ u₂ (List.range m) rsEval z
 (b z).1 (b z).2 α) → As.length ≤ D.length - A + 1) ∧
 (D.length - A + 1) * 2 ^ T ≤ Fs.length := by
```
with
```lean
@[expose] def deepListLevelOk (n d A m q T : Nat) : Bool :=
 decide (d + 1 ≤ A ∧ A ≤ n ∧ n * d < A * A ∧
 (q * (n * (A - d) / (A * A - n * d))) ^ 3 * d ^ m * 2 ^ T ≤
 (n - A + 2) * (n - A + 1) * q ^ m ∧
 (n - A + 1) * 2 ^ T ≤ q)
```
- **Claim vs. conclusion.** This matches SECURITY.md:334: DEEP error `(|F|L)^3 d^m/((e+2)(e+1)|F|^m)` and fold error `(e+1) |F|`.
- **"L up to about 2^79" (SECURITY.md:334) is imprecise.** Recomputing `L_max^3 = (e+2)(e+1)q^2/(d^5 2^267)` over the certified levels gives L_max between 2^96.8 (2^28 cells, top level) and 2^111.8 (2^16, j=0). The understatement is harmless.
- **Composition.** Consumed verbatim by link 6.

### Link 6: stage certificate

```lean
theorem checkWhirDeepListWitness_sound [DecidableEq F] (w : WhirDeepListWitness) (Fs : List F)
 (hFs : ∀ x : F, x ∈ Fs) (hFsNd : Fs.Nodup)
 (hok : checkWhirDeepListWitness w Fs.length = true) :
 (∀ j, j < w.sFolds → ∀ (D : List F), D.Nodup → D.length = w.fibers * 2 ^ j →
 ∀ (u₁ u₂ : F → F) (b : List F → (Nat → F) × (Nat → F)),
 ∃ H : List F → Bool,
 ((tuples Fs w.m).filter H).length * 2 ^ w.queryTargetBits ≤ (tuples Fs w.m).length ∧
 (∀ z, H z = false → ∀ As : List F, As.Nodup →
 (∀ α ∈ As, DeepBad D (RsCode (w.fibers * 2 ^ j / w.blowup + 2))
 (D.length - w.A * 2 ^ j) u₁ u₂ (List.range w.m) rsEval z (b z).1 (b z).2 α) →
 As.length ≤ D.length - w.A * 2 ^ j + 1) ∧
 (D.length - w.A * 2 ^ j + 1) * 2 ^ w.queryTargetBits ≤ Fs.length) ∧
 (∀ {I : Type} [DecidableEq I] (U : List I) (good : I → Bool), U.Nodup →
 U.length = w.fibers → (U.filter good).length ≤ w.A →
 ((affineDistinctTuples w.queries U).filter (fun t => t.all good)).length *
 2 ^ w.queryTargetBits < (affineDistinctTuples w.queries U).length) := by
```
- **Vacuity.** The hypotheses can be met at Fp5, but the repo never does it.
 - An enumeration exists: `RecursiveIvcPublicRowQrom.lean:150` defines `fieldPool`, and `fieldPool_spec` gives Nodup, length `quinticGoldilocksCard`, and completeness.
 - There is no corollary combining `checkWhirDeepListWitness_sound` with `deepList_rate_half_certified`. Link 7 checks against a *separate* Nat constant, `quinticGoldilocksOrder := (2^64-2^32+1)^5` (BeepReedSolomon.lean:464), not `quinticGoldilocksCard`. That step is easy to close but missing (P2-3).
- **Claim vs. conclusion.**
 - It delivers exactly what SECURITY.md:356 says: the per-level statement at every j < sFolds, plus the query bound. Each level is independent.
 - Nothing says that "not bad at level j" makes the folded word far at level j-1.
 - Nothing connects the last level to the query round on the committed oracle. That is BEEP Theorems 4.3/4.6, listed as open at SECURITY.md:358.
- **Degree bound.** The witness uses degree `fibers*2^j/blowup + 2`, i.e. dimension n/2+3. The code actually has degree ≤ n/2+1 (dimension n/2+2, §2.3.1). This is conservative but inconsistent with §2.3.1, and the "Johnson radius" in the falsifier is relative to this larger d (P2-4).
- **Level indexing.** `j` indexes virtual domains of `fibers*2^j` points, so the *binding* level j=0 (A only one above √(nd)) is the **last** fold in protocol order. SECURITY.md:334 and the falsifier docstring call it "the first fold level" (P2-5).
- **Composition with the deployed protocol: none.**
 - The fold is linear `u1+αu2`. The Rust v2 fold is the CWYZ affine bridge fold (BEEP Thm 5.3 is not formalized).
 - The DEEP rounds (2m extension elements per fold) are not in the v2 transcript (bounds.rs:1003-1005, SECURITY.md:358).

### Link 7: rate-1/2 table and falsifiers

```lean
theorem deepList_rate_half_certified :
 (List.range 13).all (fun i =>
 checkWhirDeepListWitness (rateHalfDeepListWitness (16 + i)) quinticGoldilocksOrder) =
 true := by
 decide +kernel
example :
 ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with A := 46342 }
 quinticGoldilocksOrder = true) := by
example :
 ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with m := 4 }
 quinticGoldilocksOrder = true) := by
example :
 ¬ (checkWhirDeepListWitness { rateHalfDeepListWitness 20 with queries := 531 }
 quinticGoldilocksOrder = true) := by
```
- **Parameters vs. Rust.**
 - `stage0Folds` (BeepReedSolomon.lean:467) is a hand mirror of `pcs.rs::stage_geometry` (pcs.rs:21-63). I checked all 13 sizes by hand and they match: 4 at 16, 5 at 17-20, 6 at 21-28.
 - The Rust test `deep_list_rate_half_matches_lean_certificate` (bounds.rs:1228) recomputes (A, Q) with the real `stage_geometry` and compares them to `LEAN_RATE_HALF_DEEP_LIST`, which is a **hand-copied** array (bounds.rs:1211). Nothing extracts or hash-pins it from Lean.
 - The Rust `deep_list_level_ok` (bounds.rs:934) is a big-integer mirror of `deepListLevelOk`. Its query precondition differs slightly: `queries <= min(a,n)` vs. Lean's `queries ≤ fibers`.
- **Target bits.** The target is 267 bits, the field `p^5`, m=5. These match DEEP_LIST_TARGET_BITS / DEEP_LIST_EVADER_POINTS (bounds.rs:849-852).
- **Falsifiers.** All three are real single-parameter mutations, verified by kernel `decide`. The Rust test mirrors them at bounds.rs:1236-1243.

### Link 8: RVW13 two-witness halving

```lean
theorem aboveJohnson_rvw {I F : Type} [LawfulField F] [DecidableEq F]
 (D : List I) (C : (I → F) → Prop)
 (hsub : ∀ u v, C u → C v → C (fun x => sub (u x) (v x)))
 (hscale : ∀ a u, C u → C (fun x => mul a (u x)))
 (f g u v : I → F) (a b : F) (hab : a ≠ b) (hu : C u) (hv : C v) (e : Nat)
 (ha : D.length ≤ (D.filter (fun x => decide (u x = add (f x) (mul a (g x))))).length + e)
 (hb : D.length ≤ (D.filter (fun x => decide (v x = add (f x) (mul b (g x))))).length + e) :
 ∃ U V, C U ∧ C V ∧ D.length ≤
 (D.filter (fun x => decide (U x = f x) && decide (V x = g x))).length + 2 * e := by
```
- This matches SECURITY.md:290-292 ("one exceptional scalar for any linear code"). Proved for any code closed under subtraction and scaling.

### Link 9: query bound from lifts

```lean
theorem aboveJohnson_query_of_lifts {I : Type} [DecidableEq I] (w : WhirAboveJohnsonWitness)
 (hw : checkWhirAboveJohnsonWitness w = true)
 (D : List I) (hD : D.Nodup) (hn : D.length = w.n) (good : I → Bool)
 (agreements : Nat → Nat) (hout : (D.filter good).length = agreements 0)
 (step : ∀ j, j < w.folds → 2 * (agreements j - 1) ≤ agreements (j + 1))
 (entry : agreements w.folds < 2^w.folds * (w.n - w.halfErrors) + 2) :
 ((affineDistinctTuples w.queries D).filter (fun t => t.all good)).length * 2^w.queryTargetBits <
 (affineDistinctTuples w.queries D).length := by
```
- **The protocol content is a hypothesis.** `step` (the per-fold CWYZ affine-decomposition lift on good challenges) and `entry` are supplied by the caller. No theorem in the tree discharges them for the v2 fold.
- SECURITY.md:290 ("knowledge extraction ... via CWYZ Theorem 5.1 and `aboveJohnson_lift_chain`") is therefore Lean for the Nat recurrence only. CWYZ 5.1 is cited.
- SECURITY.md:326 describes the module accurately.

### Link 10: rate-half query arithmetic

```lean
theorem aboveJohnson_rate_half_queries :
 (List.range 13).all (fun i => checkWhirAboveJohnsonWitness (rateHalfWitness (16 + i))) = true := by
 decide +kernel
```
- `rateHalfWitness` uses `⟨n, n / 2 + 2, 2 * e, e, s, 644, 266⟩` with `e = n/4-2`, so the query agreement is `n-e+1 = 3n/4+3`. This matches Rust `rate_half_stage_bound` (bounds.rs:191-214: `a = 3n/4+2`, `query_bits(n, a+1, 644)`) and `RATE_HALF_STAGE0_QUERIES = 644` (params.rs:115).
- **Target.** Lean certifies 266 bits; the §2.3.2 calculator uses 267.
- **Not covered in Lean.** The Rust `stage.list += 5` (initial RVW line + four bridge exceptional challenges, bounds.rs:208-211) has no Lean counterpart.
- `aboveJohnson_rate_half_affine_parameters` and `aboveJohnson_rate_half_mask_budget` (lines 238-262) check the CWYZ interpolation parameters and the DKT m=16 condition `33² n k ≤ (32a)²`, which matches SECURITY.md:300.
- **No Lean QROM or RBR budget composes these into the tags 18-19 schedule** (P1-2).

### Link 11: Stage-0 pinned to DKT26 count

```lean
theorem zkHemV2ProdStages_dkt26_exact (logCells : Nat) (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
 match (zkHemV2ProdStages logCells)[0]? with
 | some s0 =>
 let rem0 := logCells - s0.foldK
 dkt26Covers 4 rem0 512 s0.agree = true ∧ dkt26Covers 4 rem0 512 (s0.agree - 1) = false ∧
 s0.mcaNum = dkt26MaskLineTotalBad 4 rem0 512 s0.agree ∧
 some s0.queryCount = zkHemV2Stage0Queries logCells
 | none => False := by
```
- **Multiplicity mismatch.** Lean fixes the multiplicity at **m = 512** for every size. The SECURITY.md table (lines 274-284) reports m = 54, 75, 145, ..., 512, which is the Rust optimizer's best m over `3..=512` (bounds.rs:639-645). Both are valid configurations of DKT26 Thm 5.12, but the table's "m" and "weakest round" columns are not the Lean-certified configuration (P2-6).
- **DKT26 Theorem 5.12 itself is cited, not proved.** `dkt26Covers` encodes `(2m+1)² n (2^rem+2) ≤ (2m a)²`, a Johnson-type condition.

### Link 12: packed budgets (tags 16-17)

```lean
theorem zkHemV2_packed_all13_budget_lt_128
 (prof : WhirCommitmentProfile) (logCells Q : Nat)
 (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64) :
 RatBound.lt
 (RatBound.add (packedProdQromError logCells Q) (merkleProfileQromBound prof Q))
 (RatBound.invPow2 128) := by
```
- **What it is.** Pure rational arithmetic over `packedProdStages` (lines 657-670). It is bit-identical to `zkHemV2ProdStages` via `packedProdStages_eq` (line 1237).
- **Parameters vs. Rust (checked by hand).**
 - foldK, logDomain and logInvRate match `stage_geometry` at 16, 17, 22, 23 and 28.
 - Queries 267/266 match `STAGE0_QUERIES` (params.rs:168-170).
 - 136/92/70 match `later_stage_queries` (params.rs:173-175) and the Lean `zkHemV2LaterQueries_values`.
- **No automated Rust↔Lean pin of this stage table.** Grepping for the table's agreement/mcaNum constants (8203, 23519292652270) under crates/, aeneas/ and scripts/ finds nothing. The extracted `verify_quintic_schedule_envelope` (aeneas/qsag-whir-verified/src/lib.rs:640) checks only the stage count and the variable sums.
- **Falsifier.** unadjusted single sched fails d16 (line 1152) and scalar stage rejects logDomain path (line 736).
- SECURITY.md:403-405 correctly describes this theorem as arithmetic of transcribed terms.

### Link 13: closed QROM soundness of the modeled verifier

```lean
theorem whir_exec_closed_qrom_soundness {D : Type} [DecidableEq D] {cardX cardAnc Q w : Nat}
 (env : WhirEnv F) (sched : WhirVerifierSchedule) (M : MerkleSetup D F)
 (sc : WhirScheduleCert env sched w)
 (c : FsCodec (WhirMsg F) sched.numRounds cardX)
 (aux : Fin cardX → List (F × List D))
 (x : WhirStmt F) (hx : ¬ whirInLang env sched x)
 (A : QuantumAdv cardX w cardAnc Q) :
 RatBound.le
 ⟨uniformOracleSum w cardX (fun H =>
 QVec.queryMassOn (execFsAccept (whirOracleIop env sched w) M c aux x H)
 (runQuantumAdv A H)),
 (2 ^ w) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
 Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w))
 (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
 (RatBound.add (scheduleQromError sched Q)
 ⟨uniformOracleSum w cardX (fun H =>
 QVec.queryMassOn (execFsCollisionEvent (whirOracleIop env sched w) M c aux x H)
 (runQuantumAdv A H)),
 (2 ^ w) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
 Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w))
 (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩) := by
```
- **Inhabitants of `sc` exist only for toy schedules.**
 - `sampledQueryCert` (ClosedWhirSchedule.lean:1079)
 - `flatHemSlicedCert` (3547; 64-point domain, q = 2^62)
 - `zkHemV2QuinticCert` (ZkHemV2ScheduleCert.lean:599; nv=6, with `fold2 := fun _ _ a _ => a`)
 - `zkHemV2MultiStageCert` (QuinticMultiStageWhir.lean:2016; nv=8)
- **None for logCells 16..28** (ClosedWhirSchedule.lean:44-49 says so).
- **Mirror.** `whirInLang` (line 563) is proximity-plus-initial-claim on a Lean `WhirEnv`, not the v2 R1CS relation. The Rust v2 verifier (`v2/protocol.rs`, `v2/pcs.rs`) has no refinement to `whirOracleIop`.

### Link 14: "deployed" succinct QROM theorem

```lean
theorem zkHemV2_deployed_succinct_qrom_soundness_128 {D : Type} [DecidableEq D]
 {cardX cardAnc Q : Nat} (logCells : Nat)
 (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64)
 (env : WhirEnv QuinticGoldilocks) (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
 (sc : SeededScheduleCert env logCells)
 (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
 (zkHemV2ProdSched logCells).numRounds cardX)
 (aux : Fin cardX → List (QuinticGoldilocks × List D))
 (claim : QuinticGoldilocks) (initRoots : Nat → D)
 (tblOf : Nat → D → Nat → QuinticGoldilocks)
 (hx : ¬ whirInLang env (zkHemV2ProdSched logCells)
 ((whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot).liftStmt
 claim initRoots tblOf))
 (hRoots : ∀ (H : Fin cardX → BitVec 400) (o : Fin cardX),
 succinctFsAccept (whirOracleIop env (zkHemV2ProdSched logCells) 400)
 (whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot)
 M codec aux claim initRoots H o = true →
 let str := fsTranscript codec H (codec.dec o)
 ∀ q ∈ (whirOracleIop env (zkHemV2ProdSched logCells) 400).queries claim
 (str.map (fun sc' => (sc'.1.pub, sc'.2))),
 M.root q.1 ((whirOracleIop env (zkHemV2ProdSched logCells) 400).depth q.1)
 (tblOf q.1 ((whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot).rootsOf
 initRoots (str.map Prod.fst) q.1)) =
 (whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot).rootsOf
 initRoots (str.map Prod.fst) q.1)
 (A : QuantumAdv cardX 400 cardAnc Q)
 (hMerkle : RatBound.le
 ⟨uniformOracleSum 400 cardX (fun H =>
 QVec.queryMassOn
 (succinctFsCollisionEvent (whirOracleIop env (zkHemV2ProdSched logCells) 400)
 (whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot)
 M codec aux claim initRoots tblOf H)
 (runQuantumAdv A H)),
 (2 ^ 400) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
 Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos 400))
 (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
 (merkle400QromBound Q)) :
 RatBound.lt
 ⟨uniformOracleSum 400 cardX (fun H =>
 QVec.queryMassOn
 (succinctFsAccept (whirOracleIop env (zkHemV2ProdSched logCells) 400)
 (whirSuccinctBridge env (zkHemV2ProdSched logCells) 400 dfltRoot)
 M codec aux claim initRoots H)
 (runQuantumAdv A H)),
 (2 ^ 400) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
 Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos 400))
 (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
 (RatBound.invPow2 128) := by
```
- **Vacuity is unknown.** `sc` is a `WhirScheduleCert` for an *arbitrary* `env`, and no inhabitant is constructed for any logCells in 16..28. `hRoots` and `hMerkle` are also assumed.
- **The name overclaims.** "deployed" refers to the schedule numbers, not to the Rust verifier. The docstring of the sibling `zkHemV2_deployed_succinct_qrom_gameBound_128` (Top/ClosedProtocolReductions.lean:423-437) states all of this honestly. SECURITY.md does not cite this theorem.

### Link 15: Theorem V2.1 (round-by-round knowledge soundness)

- **Missing in Lean.** The rows of SECURITY.md:248-256 are cited, not Lean:
 - front sumcheck Schwartz-Zippel per list word
 - [ACFY25] Lemma 4.25 OOD
 - [CWYZ26] Thm 5.1 fold `L_i |E|`
 - [DKT26] Thm 5.12 mask line
 - hypergeometric query term
- Lean checks only the arithmetic (links 11-12). The label at line 243 says "[proof, from cited]", which is correct.
- **Partly proved.** The CWYZ Johnson-radius stage certificate *is* proved (`hemCwyz26JohnsonStageCert_sliced`, HemMultistageCascadeRbr.lean:1371, no residual hypothesis). Its numerator is not the `mcaNum` charged in the deployed tables: ClosedWhirSchedule.lean:46-49 says the deployed MCA input "the proved sliced MCA counts ... do not reach", and Stage 0 charges the DKT count instead.

### Link 16: public HemQuintic budget

```lean
theorem publicHemQuintic_budget_lt_128 (profile : PublicHemQuintic128)
 (logCells qOracle : Nat) (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28)
 (hQ : qOracle ≤ 2^64) :
 RatBound.lt (publicHemError profile logCells qOracle) ⟨1, 2^128, by decide⟩ := by
```
- This is arithmetic, as SECURITY.md:399-405 says. Its premise `ε_RBR` is not Lean-derived.

### Link 17: IVC budgets

```lean
theorem treeBudget_lt_128 {d Q : Nat}
 (limits : (d ≤ 7 ∧ Q ≤ 2^64) ∨ (d ≤ 20 ∧ Q ≤ 2^57)) :
 RatBound.lt (treeBudget d Q) (RatBound.invPow2 128) := by
theorem spineBudget_lt_130 {d Q : Nat} (hd : d ≤ 64) (hq : Q ≤ 2^64) :
 RatBound.lt (spineBudget d Q) (RatBound.invPow2 130) := by
theorem multidepth_recursive_budget_lt_128
 (prof : WhirCommitmentProfile) {d Q : Nat} (hd : d ≤ 16) (hQ : Q ≤ 2 ^ 64) :
 RatBound.lt
 (RatBound.add (RatBound.scale (treeNodeCount d) (scheduleQromError zkHemV2RecursiveMarginSched Q))
 (merkleProfileQromBound prof Q))
 (RatBound.invPow2 128) :=
```
- **Nonexistent name.** SECURITY.md:445 cites `multidepth_recursive_qrom_lt_2_neg_128`, which does not exist; the real name is `multidepth_recursive_budget_lt_128`.
- **Overclaim.** The cited claim is "straight-line extraction ... charges a whole-tree budget", but the theorem is arithmetic only. `overclaimed_spine_euf_cma_forgery` (RecursiveIvcPublicRowQrom.lean:697) is a real extraction statement. Its link to the Rust openings, `successful_spine_requires_node_query` (line 872), is flagged as a bridge obligation at SECURITY.md:461, which is honest.

### Link 18: Rust falsifiers

All are in `crates/qsag-agg/src/zk_hem/v2/protocol.rs`:

- `honest_roundtrip_all_profiles_and_serialization` (line 2946):
 - profile-tag swap is rejected (`wire_tag ^ 2`)
 - truncated or extended bytes are rejected
 - an unsatisfied witness gives `Err(Unsatisfied)` (line 3003)
 - a forged proof from that witness via `prove_inner(..., false, ...)` (line 3005) is rejected by `verify`
- `every_proof_field_including_tree_nonce_is_bound` (line 3259): flips of `tree_nonce`, `root` and ~97 byte positions are rejected (TurboShakeJohnson400 only).
- Lookup tamper test at line 3191; split-share tamper test in pcs.rs:2294.
- **Gaps.** These are honest-prover mutations. There is no test that forges a far-from-code Stage-0 oracle against the fold or query rounds, and no tamper test runs under the rate-half tags 18-19 specifically.

---

## Claims in SECURITY.md with no Lean or test backing (cited, paper or Rust-only)

1. The QROM envelope constant and the "certified 2^0.023 slack" (lines 43-55): [cited CDHZ25] plus a Rust constant. Lean `publicHemMerkleNumerator` transcribes the terms; the CDHZ25 theorems themselves are not formalized.
2. `Pr[¬Good] ≤ ... < 2^-59` (line 149): [proof] in the document only.
3. Theorem V2.Z, the simulator composition (line 205): paper proof. Lean has only V2.2 (point-interpolation form, not the `x^{2^s} - z_j` CRT form), V2.3c and V2.4.
4. Leaf hiding / O2H and seed-expansion bounds (lines 226-236): cited/model.
5. All rows of the Theorem V2.1 RBR table (link 15).
6. The rate-half `+5` exceptional challenges (Rust bounds.rs:208-211) and the whole §2.3.1 RBR/QROM table (lines 310-324): Rust calculator only. They rest on Chai-Fan ePrint 2026/858, labeled unrefereed.
7. LogUp soundness error terms `((w-1)LTl0, ...)` (line 372): cited [Hab22]. The Lean in `ZkHemV2ComposedZkAndCerts.lean` covers only ZK rank and retry publicness (`logUp_joint_rank15` :175, `lookup_retry_iff_public` :192).
8. Split-share statistical masking (lines 374-379): no Lean.
9. QSAGIVC2 high-arity RBR accounting (lines 493-506): Rust `high_arity_qrom_accounting` and cited DKT26/CDHZ25.
10. The DeepList regime as a protocol: the transcript is not implemented. The timing table (lines 349-352) times proofs that carry the DeepList/Johnson query counts *without* the DEEP rounds or a rate-half list analysis. The table is labeled, but those proofs are sound under no analysis.
11. ASSURANCE.md "A scalar 400-bit seed selects position zero in every packed query": I could not find the Lean statement it refers to.

### Labeling of conjectural bounds

- **No claim depends on the RS proximity-gaps conjecture or on list decoding beyond Johnson.** `dkt26_beyond_johnson_first_order` (line 263) is labeled "exploratory Rust calculation", and tags 16-17 do not use it.
- **Inconsistent labeling of preprints.** Only Chai-Fan is called "unrefereed preprint". [CWYZ26] (2026/2863), [DKT26] (2026/2056) and BEEP (2026/2930) are equally 2026 ePrints, and deployed tags 16-17 rest on CWYZ26 and DKT26, but they carry only the [cited] label.

### Findings

- **P1-1: No end-to-end soundness statement for any deployed zk-Hem v2 profile.** The pieces are islands:
 - BEEP per-level (BeepReedSolomon.lean:432)
 - rate-half arithmetic (AboveJohnsonWhir.lean:226)
 - packed arithmetic (ZkHemV2PackedFiberCerts.lean:966)
 - the conditional QROM theorem (ZkHemV2PackedFiberCerts.lean:1251), whose `sc : SeededScheduleCert env logCells` has no constructed inhabitant for logCells 16..28 and whose `whirOracleIop`/`WhirEnv` is a Lean re-model with no refinement to the Rust v2 verifier

 Theorem V2.1 is a paper proof. If the brief's rule (a theorem about a re-model is P0) is applied strictly, link 14 is a P0 mirror. I grade it P1 because the repo states the condition explicitly (ClosedWhirSchedule.lean:44-49, ClosedProtocolReductions.lean:423-437). Needed: construct `WhirScheduleCert (quinticEnv ...) (zkHemV2ProdSched n) 400` for n in 16..28 and a refinement from the Rust `verify` to `execFsAccept (whirOracleIop ...)`.
- **P1-2: Rate-half tags 18-19 are accepted by both decoders (params.rs:98-101) but have no Lean schedule or QROM budget.**
 - `packedProdStages` has `logInvRate = 2` only.
 - The 128.5-129-bit claims at SECURITY.md:310-324 come from the Rust calculator alone. They depend on the unrefereed Chai-Fan Thm 5/52 and on an uncertified `stage.list += 5` (bounds.rs:208).
 - Lean covers the Stage-0 query count (266 bits), the CWYZ interpolation parameters and the DKT m=16 mask condition only.
 - Needed: a `packedRateHalfStages` table plus `zkHemV2_rate_half_budget_lt_128`, and either a proof of the five exceptional challenges or a cited label at SECURITY.md:290.
- **P1-3: `zkHemV2_deployed_succinct_qrom_soundness_128` (ZkHemV2PackedFiberCerts.lean:1251) is named "deployed" and docstringed "Composed ... soundness < 2^-128".** It quantifies over an arbitrary `env` and assumes the RBR certificate, root consistency and the Merkle bound. Proposed: rename it to `..._of_scheduleCert` or carry the "Conditional on" docstring of the ClosedProtocolReductions sibling.
- P2-1: SECURITY.md:445 cites the nonexistent `multidepth_recursive_qrom_lt_2_neg_128`. The real `multidepth_recursive_budget_lt_128` (MultiDepthRecursiveQromExtractor.lean:594) is arithmetic only, not "straight-line extraction".
- P2-2: The Lean stage tables (`packedProdStages`/`zkHemV2ProdStages` ZkHemV2ScheduleCert.lean:780, `stage0Folds` BeepReedSolomon.lean:467, the `rateHalfWitness` `s` formula AboveJohnsonWhir.lean:219) are hand mirrors of `pcs.rs::stage_geometry`. They match today by inspection, but nothing pins them: the Rust DeepList pin is a hand-copied array (bounds.rs:1211), and the extracted `verify_quintic_schedule_envelope` checks only the stage count and sums. Add a Rust test that emits (foldK, logDomain, logInvRate, queries) per size and compares it to a Lean-exported fixture.
- P2-3: `deepList_rate_half_certified` is checked against `quinticGoldilocksOrder` and never combined with `checkWhirDeepListWitness_sound` at `F = QuinticGoldilocks`. Add the corollary, using `fieldPool_spec` (RecursiveIvcPublicRowQrom.lean:153) and `quinticGoldilocksOrder = quinticGoldilocksCard`.
- P2-4: The DeepList degree bound `fibers*2^j/blowup + 2` (WhirProfiles.lean:157) is one larger than the actual degree bound n/2+1 (dimension n/2+2) used in §2.3.1. This is conservative and harmless, but the "Johnson radius" of the falsifier (BeepReedSolomon.lean:497) is relative to the larger d.
- P2-5: SECURITY.md:334 and the falsifier docstring say "first fold level". The binding level is j=0, the last fold in protocol order (smallest domain). The "L up to about 2^79" figure should be about 2^96.8-2^111.8 by my recomputation.
- P2-6: The m column of the SECURITY.md table (lines 274-284: 54..512) is the Rust optimizer's best m. Lean certifies m = 512 at every size (`zkHemV2ProdStages_dkt26_exact`). The "weakest round" bits are Rust numbers; Lean proves ≥ 265 bits per round uniformly.
- P2-7: The V2.2 Lean form (`v2_blinding_count`, ZkHemV2.lean:1485) is point interpolation only (residues mod `x - y`, no `x^{N-b}` shift, no `x^{2^s} - z_j`). It is labeled correctly but covers only the s = 0 shape.
- P2-8: The Rust falsifiers are honest-prover mutations only. There is no adversarial far-oracle test, and no tamper test under tags 18-19.
- P2-9: Preprint labeling is inconsistent: CWYZ26, DKT26 and BEEP are not marked unrefereed, though deployed tags 16-17 rest on CWYZ26 and DKT26.
- P2-10: Axioms were not machine-checked in this audit: there is no `lean/.lake` in the checkout, and I did not build. A grep of Beep.lean, BeepReedSolomon.lean, WhirProfiles.lean, AboveJohnsonWhir.lean, ZkHemV2PackedFiberCerts.lean, ZkHemV2ScheduleCert.lean, ZkHemV2.lean, ClosedWhirSchedule.lean and PublicHemQuintic128.lean finds no `axiom`/`sorry`/`admit`/`native_decide`/`implemented_by`/`@[extern]`. Every file carries `#verify_constructive` gates (axioms ⊆ {propext, Quot.sound}) and `decide +kernel`, not `native_decide`. `AuditAxioms.lean:908-911` prints the BEEP axioms. Run `#print axioms` once a build exists.

## Claim 5b (qsag): the zero-knowledge half of `crates/qsag-agg/SECURITY.md`

Repo `qsag`, HEAD `83bc76f0`. ZK sources read:
- `lean/Qsag/Protocol/Aggregation/ZkHemV2.lean` (2,870 lines)
- `lean/Qsag/Protocol/Aggregation/ZkHemV2ComposedZkAndCerts.lean`, ZK part, lines 1-1390
- `lean/Qsag/Protocol/Migration/ZkHemV2Migration.lean` §2
- `lean/Qsag/Tests/ZkHemV2Teeth.lean`
- Rust `crates/qsag-agg/src/zk_hem/v2/{protocol,pcs,params}.rs`

### Verdict

The Lean has one genuinely composed simulator: `all_fold_projected_four_view_sim` (ZkHemV2ComposedZkAndCerts.lean:1345). It simulates the Stage-0 algebraic view plus the mask-line round jointly, on one coin tape. The simulated view is:
- the opened Stage-0 base symbols;
- the five OOD values;
- every five-scalar fold block of all s folds, with witness- and history-dependent offsets;
- the LogUp (n,v,h) triple and its pole refusal;
- `g = P_s + β R`, `μ = ⟨R,v_s⟩` and the opened `R̂` symbols.

The simulator is witness-free. Its hypotheses fall into two groups:
- **Public determination.** The mask-line claim and the opened values of `P_s` are public functions of the disclosed prefix. This is a premise, not a conclusion, and no Lean application discharges it for the Rust execution.
- **Good-coin conditions.** Root validity, distinct nonzero query points, the lookup rank and nonzero conditions, `GoodFoldRound`, nonzero β, and lookup membership.

Every hypothesis is satisfiable, and the Rust verifier checks the coin conditions (`pcs.rs:1042-1047,1291-1326`, `protocol.rs:1826-1828`).

The result is only a coin bijection, i.e. perfect equality of distributions on finite uniform coin spaces. It holds for **fixed verifier coins** chosen independently of the prover: honest-verifier. "Conditioned on `Good`" is an interpretation: the good-round conditions are premises on fixed coins, not a conditioning theorem, and the explicit `none` branch covers lookup poles only, not every protocol abort.

This is more than SECURITY.md credits. §2.2 says only Lemmas V2.2–V2.4 are mechanized and the composition is a paper proof. The doc understates the Lean, and its "point-interpolation form" label is stale: the quotient-ring form `v2_blinding_residue_ring_perfectly_simulated` is also in Lean.

What separates this from Theorem V2.Z's full view:
- Nothing simulates the **front end**: G1, row sumcheck, `(Az,Bz,Cz)(r_x)`, G2, column sumcheck, and the "surrogate W'" argument.
- Nothing simulates the LogUp sumcheck polynomials.
- Lemma V2.1 (top hypercube cells → top monomial coefficients) is missing, and it is the link between how Rust samples coins and the Lean coin type.
- The `MaskRankDeficient` retry semantics are not modeled.
- The Stage-0 Merkle layer is not covered: unopened-leaf hiding, salts, `tree_nonce`.
- **No Fiat–Shamir ZK step exists in Lean for zk-Hem v2**, not even classical.

Other gaps:
- The Lean messages (`foldScalars`, `fiberTrace`) are a re-model of `pcs.rs` with no refinement. The only real-code evidence is one Rust rank test at 2^8 cells.
- Split-share hiding (QSAGZKS2) has no Lean and no test.
- The migration module's "wire view is simulated" theorem is three separately taped statements. Separate tapes are themselves sound (`four_view_product_tapes`, `:333`), but they say nothing about the joint view; the obstruction theorem rules out the coupled (residues, τ₀₁) view of one shared polynomial. Its docstring claimed a joint, sk-independent view; fixed in qsag `51a0652b`, `97e967bd`.

### Links

| # | theorem | file:line | status | owner |
|---|---|---|---|---|
| 1 | `CoinBijectionSimulated` (def) | ZkHemV2.lean:44 | definition | 5bfc9d4b / 0bb9588c ember |
| 2 | `v2_mask_line_view_perfectly_simulated` (V2.4) | ZkHemV2.lean:201 | proved | " |
| 3 | `v2_fold_scalars_perfectly_simulated` (V2.3c) | ZkHemV2.lean:848 | proved | " |
| 4 | `v2_blinding_residue_ring_perfectly_simulated` (V2.2, quotient form) | ZkHemV2.lean:2718 | proved | " |
| 5 | `logUp_joint_rank15`, `lookup_disclosure_with_retries` | ZkHemV2ComposedZkAndCerts.lean:175, :273 | proved | 5bfc9d4b |
| 6 | `four_view_product_tapes` | ZkHemV2ComposedZkAndCerts.lean:333 | proved (separate tapes, not the protocol) | 5bfc9d4b |
| 7 | `shared_polynomial_views_obstruct_full_sim` | ZkHemV2ComposedZkAndCerts.lean:447 | proved (obstruction falsifier) | 5bfc9d4b |
| 8 | `shared_tape_four_view_simulation` | ZkHemV2ComposedZkAndCerts.lean:494 | proved; hypothesis `foldOffset = publicOffset(prefix)` fails for real witnesses (see 7) | 5bfc9d4b |
| 9 | `all_fold_fiber_coordinates` (V2.3b, all folds) | ZkHemV2ComposedZkAndCerts.lean:809 | proved | 5bfc9d4b |
| 10 | `projectedFibers_masked_polynomial` | ZkHemV2ComposedZkAndCerts.lean:1179 | proved | 5bfc9d4b |
| 11 | `all_fold_projected_prefix_sim` | ZkHemV2ComposedZkAndCerts.lean:1312 | proved | 5bfc9d4b |
| 12 | `all_fold_projected_four_view_sim` | ZkHemV2ComposedZkAndCerts.lean:1345 | proved; **top ZK theorem** | 5bfc9d4b |
| 13 | `zkHemV2Migration_wire_perfectly_simulated` | ZkHemV2Migration.lean:229 | proved; the docstring overclaimed until qsag `51a0652b` | — |
| 14 | Theorem V2.Z full view (front + Stage≥1 + Merkle + aborts) | SECURITY.md:205-224 | **missing** in Lean (paper) | — |
| 15 | Lemma V2.1 (top cells ↔ top coefficients) | SECURITY.md:156 | **missing** (paper), no test | — |
| 16 | Leaf hiding / O2H | SECURITY.md:227-233 | missing; Lean has only encoding disjointness, `zkHemV2_treeNonce_disjoint_and_multiproof_128` ZkHemV2ScheduleCert.lean:1006 | — |
| 17 | Fiat–Shamir ZK (classical programmable ROM) | SECURITY.md:237-239 | missing, and unlabeled in SECURITY.md | — |
| 18 | Split-share hiding (QSAGZKS2) | SECURITY.md:374-379 | missing, unlabeled; Rust has only a tamper test | — |
| 19 | Rust ZK falsifier `blinders_cover_the_stage0_view_with_five_points_and_not_with_four` | pcs.rs:2557 | tested (real `stage0_reduce`, 2^8 cells, mask = 0) | — |

No work on this area is in flight.

---

### 1. The definition

```lean
@[expose] def CoinBijectionSimulated {W R C V : Type} (real : W → R → V) (sim : C → V) : Prop :=
 ∀ w : W, ∃ Φ : SimpleEquiv R C, ∀ r : R, real w r = sim (Φ.toFun r)
```
- **Meaning.** For each witness there is a bijection of coin spaces that carries the real view to the simulator's view. On finite R, C with uniform coins, this is exactly "the real view on uniform R equals sim on uniform C", i.e. perfect simulation.
- **No probabilistic layer.** There is no distribution or probability statement anywhere, and uniformity is implicit in the reading. That is acceptable for perfect ZK, but nothing states it.
- **Witness-freedom is structural.** `sim : C → V` does not take `w`. Anything public must be baked into `sim` as theorem parameters, and that is where the hypotheses below enter.
- **Honest-verifier only.** Every instance below takes the verifier coins as fixed parameters (β, φ, ω's, weights, query points qs, fold coins cs, lookup α). So these statements are HVZK, for every fixed choice of good verifier coins. Malicious-verifier ZK is correctly marked [open] at SECURITY.md:239.

### 2. Lemma V2.4: mask line

```lean
theorem v2_mask_line_view_perfectly_simulated {κ : Type} (β : F) (hβ : β ≠ zero)
 (ℓ : LinForm ι F) (opened : κ → LinForm ι F) (σ : F) (o : κ → F) :
 CoinBijectionSimulated
 (fun (P : {P : ι → F // ℓ.app P = σ ∧ ∀ k, (opened k).app P = o k}) (R : ι → F) =>
 maskLineReal β ℓ opened P.1 R)
 (maskLineSim β ℓ opened σ o) := by
```
with
```lean
def maskLineReal {κ : Type} (β : F) (ℓ : LinForm ι F) (opened : κ → LinForm ι F)
 (P R : ι → F) : (ι → F) × F × (κ → F) :=
 (maskLine β P R, ℓ.app R, fun k => (opened k).app R)
def maskLineSim {κ : Type} (β : F) (ℓ : LinForm ι F) (opened : κ → LinForm ι F) (σ : F)
 (o : κ → F) (g : ι → F) : (ι → F) × F × (κ → F) :=
 (g, mul (sub (ℓ.app g) σ) (LawfulField.inv β),
 fun k => mul (sub ((opened k).app g) (o k)) (LawfulField.inv β))
```
- **View.** (g, μ, opened R̂ symbols). This matches SECURITY.md:199-203.
- **Hypotheses.** Witnesses are restricted to words P with *public* claim σ and opened values o. Satisfiable: the subtype is inhabited by any P, with σ := ℓ P.
- **Rust match.** The Rust prover samples R uniformly in E with degree ≤ N/2^s+1 and checks β_R ∈ E^× (SECURITY.md:129).
- **Falsifier.** zero mask challenge reveals word (ZkHemV2.lean:216): β = 0 gives distinct views for distinct P.

### 3. Lemma V2.3(c): fold scalars, one fold

```lean
theorem v2_fold_scalars_perfectly_simulated (φ : F) (xs ws : List F) (hnd : xs.Nodup)
 (hx : ∀ x ∈ xs, x ≠ zero) (hw : ∀ w ∈ ws, w ≠ zero) (hφ : φ ≠ zero) (hxl : xs.length = 5)
 (hwl : ws.length = 5) :
 CoinBijectionSimulated
 (fun (d : {d : List F // d.length = 5}) (f : {fs : List F // fs.length = 5}) =>
 vadd d.1 (foldScalars φ xs ws f.1))
 (fun (s : {ss : List F // ss.length = 5}) => s.1) :=
```
- **Coins are uniform `F_j` here, not blinder coefficients.** On its own this statement does not say the F_j are uniform in the protocol. That is supplied by links 9-11.
- **Hypotheses match the Rust (G2)/(G3) checks:**
 - `mask_points_good` (pcs.rs:852) and the zero-weight check (pcs.rs:1300) are the `MaskRootsValid` / `hw` premises.
 - `fold_challenge_good` (pcs.rs:862, enforced at pcs.rs:1043) is the `φ ≠ 0` and `1+φx ≠ 0` premise.
 - Distinctness and nonzeroness of `ω^(2^i)` follow from (G2).
- **Falsifiers:**
 - zero fold challenge not surjective (:858)
 - repeated mask point not injective (:880)
 - four mask points not surjective (:932)

### 4. Lemma V2.2: quotient-ring form

```lean
theorem v2_blinding_residue_ring_perfectly_simulated (s shiftDeg : Nat) (qs : List Goldilocks)
 (ωs : List QuinticGoldilocks) (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ zero)
 (hV : MaskRootsValid s ωs) :
 CoinBijectionSimulated
 (fun (d : {us : List Goldilocks // us.length = qs.length} ×
 {rems : List (List QuinticGoldilocks) //
 rems.length = ωs.length ∧ ∀ r ∈ rems, r.length = 2 ^ s})
 (cs : {cs : List Goldilocks // cs.length = qs.length + 5 * (ωs.length * 2 ^ s)}) =>
 let bw := blindingResidueView s shiftDeg qs ωs cs.1
 (vadd d.1.1 bw.1, vaddResidues d.2.1 bw.2))
 (fun (o : {us : List Goldilocks // us.length = qs.length} ×
 {rems : List (List QuinticGoldilocks) //
 rems.length = ωs.length ∧ ∀ r ∈ rems, r.length = 2 ^ s}) =>
 (o.1.1, o.2.1)) := by
```
```lean
def MaskRootsValid (s : Nat) (ωs : List QuinticGoldilocks) : Prop :=
 s ≤ 32 ∧
 (∀ ω ∈ ωs, frob (fpow ω (2 ^ s)) ≠ fpow ω (2 ^ s)) ∧
 ωs.Pairwise (fun ω₁ ω₂ => ∀ k < 5, fpow ω₁ (2 ^ s) ≠ frobIter k (fpow ω₂ (2 ^ s)))
```
- **This is the paper's form** (`X^{N-b}·B mod (X^{2^s} - z_j)`), so SECURITY.md:161 ("point-interpolation form [lean: v2_blinding_count]") is stale. My soundness report a scratch file P2-7 has been corrected.
- **Blinder count matches Rust.** The coin count `|qs| + 25·2^s`, with `|qs| = q0·2^s` and 5 points, matches `blind_cells_for` (params.rs:328-330: `(opened_fibers + LIMBS*MASK_POINTS) << step_vars`) and Lean `blindCells_eq_blinding_count` (ZkHemV2.lean:2856). Rust test `blinders_match_the_opened_view_and_are_fresh_per_seed` (protocol.rs:3333) checks the count for every size.
 - That test's name claims freshness per seed, but it checks only the count. Freshness is covered by `coins_do_not_repeat_across_profiles` (protocol.rs:3302).
- **Lemma V2.1 gap.** The coins are the **monomial coefficients** of B. Rust samples **hypercube cells** (`coins.fill_base(&mut table[cells - layout.blind_cells..])`, protocol.rs:758) and transforms them with `hypercube_to_monomial_coeffs`. The bridge is Lemma V2.1, which is [proof] only. No Lean exists (grep for "triangular" or "top cell" finds nothing), and no test covers it: the Rust rank falsifier perturbs coefficients directly (pcs.rs:2625).
- **Falsifiers:**
 - blinding base field point not surjective (:1561)
 - blinding conjugate points not surjective (:1571)
 - Tests/ZkHemV2Teeth.lean:92 residue ring base field not surjective
 - Tests/ZkHemV2Teeth.lean:130 blinding six coefficients not injective
 - Tests/ZkHemV2Teeth.lean:137, :145 four-mask-point shortfall

### 5. LogUp joint disclosure

```lean
theorem logUp_joint_rank15 (u : Nat → E) (k : E) (hu : lookupPadDet u ≠ zero)
 (hdiag : mul (mul k k) (mul k (u 0)) ≠ zero) :
 CoinBijectionSimulated (logUpFullRankJointMaskView u k) id := by
```
```lean
theorem lookup_disclosure_with_retries {W : Type}
 (r₀ r₁ r₂ : E) (upper : List E) (table : List E) (padding : Bool) (α : E)
 (query : W → List E) (sat : ∀ w v, v ∈ query w → v ∈ table) (offset : W → LookupTriple) :
 let u := lookupCornerWeight r₀ r₁ r₂
 let k := upper.foldl mul one
 CoinBijectionSimulated
 (fun (w : W) (r : LookupTriple) =>
 if denominatorProduct α (query w ++ lookupPoles table padding) = zero then LookupDisclosure.poleRetry
 else if lookupRankGood u k then .values (logUpFullRankJointMaskView u k (offset w) r) else .rankRetry)
 (fun (v : LookupTriple) => if α ∈ lookupPoles table padding then LookupDisclosure.poleRetry
 else if lookupRankGood u k then .values v else .rankRetry) := by
```
- **Hypotheses are inhabited.** `lookup_rank_witness` (:297) gives det = 16. `sat` says every lookup lies in the table, which is the satisfying-witness premise.
- **Retry behaviour matches Rust.** `lookup_masks_full_rank` → `MaskRankDeficient` (protocol.rs:1826-1829); the pole check comes before inversion (SECURITY.md:366-368).
- **This is the only retry/abort branch modeled anywhere in Lean.**
- **Not covered.** The view is the LogUp terminal triple only. The LogUp sumcheck polynomials and the helper-cube Stage-0 view are not covered by this theorem.

### 6. Product of separately supplied tapes

```lean
theorem four_view_product_tapes {ι κ W : Type} (β φ : E) (hβ : β ≠ zero) (hφ : φ ≠ zero)
 (ℓ : ZkHem.LinForm ι E) (opened : κ → ZkHem.LinForm ι E) (σ : E) (o : κ → E)
 (word : W → {P : ι → E // ℓ.app P = σ ∧ ∀ i, (opened i).app P = o i})
 (xs ws : List E) (hnd : xs.Nodup) (hx : ∀ x ∈ xs, x ≠ zero) (hw : ∀ w ∈ ws, w ≠ zero)
 (hlx : xs.length = 5) (hlw : ws.length = 5) (fd : W → FiveFoldCells)
 (s shiftDeg : Nat) (qs : List Goldilocks) (ωs : List E)
 (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ zero) (hv : MaskRootsValid s ωs)
 (rd : W → ResidueCoordinates s qs ωs) (k : E) (u : Nat → E)
 (hu : lookupPadDet u ≠ zero) (hk : mul (mul k k) (mul k (u 0)) ≠ zero)
 (ld : W → LookupTriple) (table : List E) (padding : Bool) (α : E) (query : W → List E)
 (sat : ∀ w v, v ∈ query w → v ∈ table) :
 CoinBijectionSimulated
 (fun (w : W) (c : (ι → E) × FiveFoldCells × BlinderCoefficients s qs ωs × LookupTriple) =>
 if denominatorProduct α (query w ++ lookupPoles table padding) = zero then none else
 some (maskLineReal β ℓ opened (word w).val c.1,
 ZkHem.vadd (fd w).val (foldScalars φ xs ws c.2.1.val),
 maskedResidues s shiftDeg qs ωs (rd w) c.2.2.1,
 logUpFullRankJointMaskView u k (ld w) c.2.2.2))
 (fun (t : (ι → E) × FiveFoldCells × ResidueCoordinates s qs ωs × LookupTriple) =>
 if α ∈ lookupPoles table padding then none else
 some (maskLineSim β ℓ opened σ o t.1, t.2.1.val,
 (t.2.2.1.1.val, t.2.2.1.2.val), t.2.2.2)) := by
```
- **Not the protocol.** The fold scalars use their own coin `c.2.1`, independent of the blinder tape `c.2.2.1`. In the protocol both are driven by the same blinders. The docstring says "separately supplied tapes", which is honest. Nothing should cite this theorem as protocol ZK.

### 7. Obstruction (a valuable falsifier)

```lean
theorem shared_polynomial_views_obstruct_full_sim {C : Type} (s gap blindCount : Nat) (xs ws : List E)
 (sim : C → List (List E) × E) :
 ¬ CoinBijectionSimulated
 (fun (secret : Goldilocks) (blind : Fin blindCount → Goldilocks) =>
 let p := QuinticGoldilocks.ofBase secret :: zero ::
 (List.replicate gap zero ++ List.ofFn (fun i => QuinticGoldilocks.ofBase (blind i)))
 (maskPointResidues s xs p, tau01AtLinearCoefficientClaim xs ws p)) sim := by
```
- **What it shows.** Disclosing the complete quotient residues together with τ₀₁ recovers the constant coefficient, so no simulator exists. This backs SECURITY.md:211 ("Disclosing complete remainders can expose coefficients").
- **What it implies.** It refutes any composition that publishes full residues next to fold scalars. That includes link 8 when its hypothesis is meant to hold for real witnesses, and the migration conjunction (link 13) read as a joint view.

### 8. Shared tape with full residues (conditional)

```lean
theorem shared_tape_four_view_simulation {ι κ W : Type}
 (s shiftDeg : Nat) (qs : List Goldilocks) (xs ws : List E) (φ β : E) (hβ : β ≠ zero)
 (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ zero) (hv : MaskRootsValid s xs)
 (rd : W → ResidueCoordinates s qs xs) (u : Nat → E) (k : E) (ld : W → LookupTriple)
 (hu : lookupLimbDet u ≠ zero) (hk : mul (mul k k) (mul k (u 0)) ≠ zero)
 (ℓ : ZkHem.LinForm ι E) (openings : κ → ZkHem.LinForm ι E)
 (word : W → BlinderCoefficients s qs xs × LookupTriple → ι → E)
 (foldOffset : W → BlinderCoefficients s qs xs × LookupTriple → FiveFoldCells)
 (σ : ResidueLookupView → E) (o : ResidueLookupView → κ → E)
 (publicOffset : ResidueLookupView → FiveFoldCells)
 (table : List E) (padding : Bool) (α : E) (query : W → List E)
 (satisfying : ∀ w v, v ∈ query w → v ∈ table) :
 let pre := residueLookupPrefix s shiftDeg qs xs rd u k ld
 (∀ w a, ℓ.app (word w a) = σ (pre w a) ∧
 (∀ j, (openings j).app (word w a) = o (pre w a) j) ∧ foldOffset w a = publicOffset (pre w a)) →
 CoinBijectionSimulated
 (fun (w : W) (c : (BlinderCoefficients s qs xs × LookupTriple) × (ι → E)) =>
 let v := pre w c.1
 if denominatorProduct α (query w ++ lookupPoles table padding) = zero then none else
 some (maskLineReal β ℓ openings (word w c.1) c.2,
 sharedFoldView φ xs ws (foldOffset w c.1) v, v.1, v.2))
 (fun (t : (ResidueCoordinates s qs xs × LookupTriple) × (ι → E)) =>
 let v := simulatedPrefix t.1
 if α ∈ lookupPoles table padding then none else
 some (maskLineSim β ℓ openings (σ v) (o v) t.2,
 sharedFoldView φ xs ws (publicOffset v) v, v.1, v.2)) := by
```
- **View.** Full masked residues, the LogUp triple, one fold's scalars, and the mask line.
- **The `foldOffset = publicOffset (pre w a)` hypothesis carries the hard content.** It requires the fold scalars' witness-dependent non-point part (tensor-kernel terms) to be a w-independent function of the disclosed prefix.
 - The prefix distribution is independent of w (by link 4). So the hypothesis forces `foldOffset` to have a w-independent distribution, which is the conclusion for that component.
 - Link 7 exhibits a witness family where the offset (`p.headD`) varies with the secret. For it the hypothesis cannot hold.
 - So this theorem is satisfiable only for families where the offset leaks nothing anyway (for example W = Unit, where it is vacuous as ZK). Its docstring says as much ("Publishing the complete residues requires the residual fold offset ... to be public").
- It is superseded by link 12, which does not disclose full residues and needs no offset hypothesis.
- Also note: one fold only.

### 9-11. All folds on the shared tape

```lean
theorem all_fold_fiber_coordinates (s : Nat) (x : E) (hx : x ≠ zero) (cs : Nat → FiberFoldCoins)
 (p : FiberPoly s) : ((fiberCoordinates s x hx cs).toFun p).1 = fiberTrace s x cs p := by
```
```lean
theorem projectedFibers_masked_polynomial (s shiftDeg : Nat) (hs : s ≤ 32) (xs : List E)
 (hl : xs.length = 5) (hx : ∀ x ∈ xs, x ≠ zero) (low : List E)
 (qs cs : List Goldilocks) (chals : Nat → FiberFoldCoins) :
 let masked := pAdd low (shiftMonomial shiftDeg (cs.map QuinticGoldilocks.ofBase))
 let out := fun (i : Fin 5) => polynomialFoldTrace s (xs.getD i.val zero) chals masked
 projectedFibers s xs chals (vaddResidues (xs.map fun x => fiberRemainder s x low)
 (blindingResidueView s shiftDeg qs xs cs).2) =
 (⟨List.ofFn (fun i => (out i).1), List.length_ofFn⟩, (gatherByRound s).toFun (fun i => (out i).2)) := by
```
```lean
theorem all_fold_projected_prefix_sim {W : Type} (s shiftDeg : Nat) (qs : List Goldilocks)
 (xs : List E) (hl : xs.length = 5) (cs : Nat → FiberFoldCoins) (rd : W → ResidueCoordinates s qs xs)
 (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ zero) (hv : MaskRootsValid s xs)
 (u : Nat → E) (k : E) (ld : W → LookupTriple) (hu : lookupLimbDet u ≠ zero)
 (hk : mul (mul k k) (mul k (u 0)) ≠ zero) (r : (i : Fin s) → GoodFoldRound xs i.val)
 (offset : W → ProjectedBase → Fin s → FoldHistory → FiveFoldCells) :
 CoinBijectionSimulated (allFoldRealPrefix s shiftDeg qs xs hl cs rd u k ld r offset)
 (@allFoldSimPrefix s qs xs hl) := by
```
- **The fold model matches the SECURITY.md affine fold.** `fiberFold` is the PCS fold `G + (α+βY)(F+θG)` reduced on the child fiber (:663), which is the affine fold SECURITY.md:184 describes. `projectedFibers_masked_polynomial` ties the projected coordinates to ordinary polynomial folds of the masked source `low + X^shift·B`.
- **Offsets are general.** The offset may depend on the witness, the base disclosure and the whole fold history (triangular `changeRounds`, :1270). This is the "triangular step in V2.Z".
- **The prefix is uniform.** The real prefix (openings, OOD values, LogUp triple, all fold blocks) is a bijective image of the coins.
- **`GoodFoldRound` premises are exactly (G2)/(G3) per round** and are enforced in Rust (pcs.rs:1293, :1300, :1043).
- **Free weights.** The `weights` field is not tied to the recurrence `w_{j,i+1} = w_{j,i}(1+φ_i x_{j,i})`. It is generic nonzero, which is stronger than needed.

### 12. Top ZK theorem

```lean
theorem all_fold_projected_four_view_sim {ι κ W : Type} (s shiftDeg : Nat) (qs : List Goldilocks)
 (xs : List E) (hl : xs.length = 5) (cs : Nat → FiberFoldCoins) (rd : W → ResidueCoordinates s qs xs)
 (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ zero) (hv : MaskRootsValid s xs)
 (u : Nat → E) (k : E) (ld : W → LookupTriple) (hu : lookupLimbDet u ≠ zero)
 (hk : mul (mul k k) (mul k (u 0)) ≠ zero) (r : (i : Fin s) → GoodFoldRound xs i.val)
 (offset : W → ProjectedBase → Fin s → FoldHistory → FiveFoldCells)
 (β : E) (hβ : β ≠ zero) (ℓ : ZkHem.LinForm ι E) (opened : κ → ZkHem.LinForm ι E)
 (word : W → BlinderCoefficients s qs xs × LookupTriple → ι → E)
 (σ : ProjectedPrefix s → E) (o : ProjectedPrefix s → κ → E)
 (table : List E) (padding : Bool) (α : E) (query : W → List E)
 (sat : ∀ w v, v ∈ query w → v ∈ table) :
 let pre := allFoldRealPrefix s shiftDeg qs xs hl cs rd u k ld r offset
 (∀ w a, ℓ.app (word w a) = σ (pre w a) ∧ ∀ j, (opened j).app (word w a) = o (pre w a) j) →
 CoinBijectionSimulated
 (fun w (c : (BlinderCoefficients s qs xs × LookupTriple) × (ι → E)) =>
 let v := pre w c.1
 if denominatorProduct α (query w ++ lookupPoles table padding) = zero then none else
 some (maskLineReal β ℓ opened (word w c.1) c.2, v.2, (v.1.1,v.1.2.1), v.1.2.2))
 (fun (t : ProjectedSimTape s qs xs hl × (ι → E)) =>
 let v := allFoldSimPrefix t.1
 if α ∈ lookupPoles table padding then none else
 some (maskLineSim β ℓ opened (σ v) (o v) t.2, v.2, (v.1.1,v.1.2.1), v.1.2.2)) := by
```
- **Which view.** Stage 0 plus the mask-line round:
 - opened base symbols (`v.1.1`)
 - five OOD values `a_j` (`v.1.2.1`)
 - LogUp triple
 - all s fold blocks (`v.2`)
 - `(g, μ, R̂|_opened)`

 Excluded:
 - rounds 1–5 (front masks and sumchecks)
 - LogUp sumcheck polynomials
 - Merkle roots, salts, `tree_nonce` and paths
 - Stage ≥ 1 of WHIR on g, the OOD answers there, and terminal coefficients
 - query indices
 - G1/G2/G3 aborts
- **Hypotheses.** σ and o must be functions of the projected prefix with no w. They are satisfiable, and the Rust honest prover makes them true:
 - σ is the verifier's running claim after the s folds. Rust computes it from the absorbed fold messages and the public (θ,α,β) (pcs.rs:1272-1310 `stage0_reduce_with`, after `FOLD_A` / `FOLD_PHI`).
 - o is `P_s(y)` at the queried fibers. The verifier recomputes it by folding the opened 2^s base symbols of the masked Ẑ with public challenges (SECURITY.md:135-137). Both are therefore public functions of the prefix, given honest consistency, and that consistency holds for every coin sequence.
- **Inhabitant.** The hypotheses are not vacuous, but the repo has no `#verify_inhabited` or instance for them:
 - `lookup_rank_witness` provides `hu`/`hk`.
 - `Tests/ZkHemV2Teeth.lean:77` provides `MaskRootsValid` (`witness_residue_ring_hypotheses`).
 - `GoodFoldRound` needs nonzero φ, weights and points, and these exist.
- **Witness-free?** Yes. The simulator uses only `t` together with σ, o, β, ℓ, opened, table, padding and α.
- **Coin-type gap (V2.1).** The real coin type is (blinder *monomial coefficients*, lookup pads, R). Rust draws hypercube cells, so the real coin type differs from Rust's until V2.1 is proved (link 15).
- **Mirror gap.** `allFoldRealPrefix` is a Lean computation of what the prover sends. Nothing proves that `pcs.rs::stage0_reduce_with` emits these values, and there is no extraction of the v2 prover. The only real-code evidence is the Rust rank falsifier (link 19): at 2^8 cells, s = 2, q0 = 2, with the mask set to zero, the blinder perturbations span the full Stage-0 view (opened symbols, OOD values and both folds' scalars; rank 83 = dims), and rank drops with 4 points.
- **Axioms.** Grep only; there is no `.lake`. The file uses `#print axioms`, not `#verify_constructive`, and several `noncomputable def`s (`fiveCoordinates` :1098, `projectedFibers` :1129, `maskPointResidues` :421, `baseElements` :110). A grep finds no `Classical` or `choose` in the file, but `noncomputable` here is unchecked against SECURITY.md:17's "0 Classical.choice" promise. The module is listed in `AuditAxioms.lean:110,523`.

### 13. Migration "wire ZK"

```lean
theorem zkHemV2Migration_wire_perfectly_simulated {ι κ : Type}
 (β : QuinticGoldilocks) (hβ : β ≠ CommRingOps.zero)
 (ℓ : ZkHem.LinForm ι QuinticGoldilocks)
 (opened : κ → ZkHem.LinForm ι QuinticGoldilocks)
 (σ : QuinticGoldilocks) (o : κ → QuinticGoldilocks)
 (φ : QuinticGoldilocks) (xs ws : List QuinticGoldilocks)
 (hNdX : xs.Nodup) (hxNz : ∀ x ∈ xs, x ≠ CommRingOps.zero)
 (hwNz : ∀ w ∈ ws, w ≠ CommRingOps.zero) (hφ : φ ≠ CommRingOps.zero)
 (hLenX : xs.length = 5) (hLenW : ws.length = 5)
 (s shiftDeg : Nat) (qs : List Goldilocks) (ωs : List QuinticGoldilocks)
 (hqs : qs.Nodup) (hqz : ∀ q ∈ qs, q ≠ CommRingOps.zero)
 (hωs : ZkHemV2.MaskRootsValid s ωs) :
 ZkHemV2.CoinBijectionSimulated (...mask line...) (...) ∧
 ZkHemV2.CoinBijectionSimulated (...fold scalars on their own coins...) (...) ∧
 ZkHemV2.CoinBijectionSimulated (...residues on blinder coins...) (...) :=
```
(The three conjuncts are verbatim copies of links 2, 3 and 4; see ZkHemV2Migration.lean:229-265.)
- **The docstring overclaims.** It says (:222-228) "for any witness-derived Stage-0 word, fold row, and residue ring image, the wire view is `CoinBijectionSimulated` independent of the secret witness `sk`!" But:
 - the statement mentions neither `sk` nor the migration relation;
 - the three conjuncts use independent tapes;
 - read as a joint wire view (full residues + fold scalars), it is exactly what link 7 refutes.

 The module header (:22-24, "are each `CoinBijectionSimulated`") is accurate.

### 14-18. What is missing between the Lean and Theorem V2.Z

Theorems that would close the gap, stated against existing constants:

1. **V2.1 (coins).** `v2_top_cells_monomial_bijective : ∀ N b, b ∣ ... → SimpleEquiv {cells on [N-b,N)} {coeffs on [N-b,N)}`, with `hypercube_to_monomial_coeffs` restricted to the top block. Then restate link 12 with coins = top hypercube cells.
2. **Front end.** `v2_front_view_simulated`: rounds 1–5 (G1, the n degree-9 row polynomials, `(Az,Bz,Cz)(r_x)`, G2, the k column polynomials) are a `CoinBijectionSimulated` image of the row/column mask coins. The simulator gets only the public statement, plus the surrogate-W' fact that some `W'` with `⟨c(W',0),K⟩ = V` exists (SECURITY.md:212-219). It must be stated on the *same* tape as link 12, because the statement kernel K and λ couple to the Stage-0 claim. The LogUp sumcheck polynomials need the same treatment.
3. **Joint view.** `v2_full_iop_view_simulated : CoinBijectionSimulated (realView w) simView` over the complete interactive transcript, with these pieces:
 - front + Stage 0 + mask line from (2) and link 12;
 - Stage ≥ 1, as a post-processing of `g` and the verifier coins (a simple `CoinBijectionSimulated.comp` lemma);
 - abort prefixes as public functions of the verifier coins (`Good` as a `Bool` over the coins, with `none` in both worlds);
 - the verifier-coin distribution itself, quantified as "for every coin vector, or uniformly", to make HVZK explicit.
4. **Hash layer.** A leaf-hiding hybrid (`unopened_leaf_hiding_O2H`), stated as a game bound `t·P/2^256 + C(P,2)/2^256` in the repo's QROM framework (`Oracle/Qrom.lean`). Today only `zkHemV2_treeNonce_disjoint_and_multiproof_128` exists: encoding disjointness plus arithmetic.
5. **Fiat–Shamir ZK.** Nothing exists for zk-Hem v2. A classical programmable-ROM theorem, `v2_fs_zk_classical : advantage ≤ M(t+M)/2^399 + seedHybrid`, would back SECURITY.md:237. The quantum version is correctly [open].
6. **Seed derivation.** Rust derives the coins as `cSHAKE256("QSAG.ZKHEM2.COINS.SEED/v1", seed ‖ tag ‖ shape ‖ layout ‖ H(stmt) ‖ H(witness))` (protocol.rs:602-631). This is a [model] PRF step. It needs to state that `seed` is fresh uniform; a caller reusing `seed` with the same witness and statement replays identical coins (by design). No Lean exists.
7. **Split share.** `split_share_view_simulated` (honest custodian's blinders, R^(p) and nonce mask the joint opening) is missing entirely. The Rust test `split_opening_across_three_additive_shares_verifies_and_rejects_tamper` (pcs.rs:2294) is soundness and tamper only.
8. **Refinement.** A link from `pcs.rs::stage0_reduce_with`'s emitted `(mask_evals, folds)` to `allFoldRealPrefix`, either by extraction or by a Rust test comparing against a Lean-exported fixture for a seeded instance.

### Falsifiers: ZK vs soundness

ZK falsifiers (a leak when a hypothesis or mask is removed):
- **Lean:**
 - zero mask challenge reveals word (ZkHemV2.lean:216)
 - zero fold challenge not surjective (:858)
 - repeated mask point not injective (:880)
 - four mask points not surjective (:932)
 - blinding base field point not surjective (:1561)
 - blinding conjugate points not surjective (:1571)
 - Tests/ZkHemV2Teeth.lean:92, :130, :137, :145
 - the obstruction `shared_polynomial_views_obstruct_full_sim` (Composed:447)
- **Rust:**
 - `blinders_cover_the_stage0_view_with_five_points_and_not_with_four` (pcs.rs:2557). This one runs on the real prover code.
 - `coins_do_not_repeat_across_profiles` (protocol.rs:3302), which asserts that row-mask, column-mask and tree-nonce values differ across profiles, statements, witnesses and seeds.
- **Missing ZK falsifiers:**
 - no Rust test that zeroing R or β_R leaks `P_s`;
 - no test that dropping the salt or `tree_nonce` links leaves;
 - no front-end mask falsifier;
 - no falsifier at a deployed size (the rank test uses 2^8 cells and mask = 0).

Soundness falsifiers (byte flips, forged witness, tag swap; protocol.rs:2946-3024, :3259) are covered in a scratch file and say nothing about ZK.

### SECURITY.md sentences vs. Lean

**Claims more than the Lean:**
- **:205-211 (Thm V2.Z).** "the IOP of §2.1 is perfect honest-verifier zero-knowledge (matching exact abort prefixes outside `Good`)". The full-view composition is not in Lean. The label "[paper proof]" is correct, but the sentence is unqualified.
- **:212-219 (front and surrogate W').** No Lean and no test.
- **:226-233 (leaf hiding).** Labeled "[proof, from cited AHU19]". No Lean.
- **:237-238 ("Classical programmable-ROM simulation incurs programming loss ≤ M(t+M)/2^399").** **Unlabeled.** There is no Lean and no proof in the document. Label it [cited]/[model] or prove it.
- **:374-379 (split-share: "statistically mask the reconstructed joint opening view").** **Unlabeled.** No Lean, no proof, no test.
- **:156-159 (Lemma V2.1).** [proof] only. This is the coin-type bridge for every Lean ZK theorem.

**Claims less than the Lean (stale):**
- **:161.** V2.2 is listed as "point-interpolation form [lean: v2_blinding_count]". The quotient-ring form is proved (`v2_blinding_residue_ring_perfectly_simulated`, ZkHemV2.lean:2718).
- **:187-191 (V2.3 part 2, "[proof]").** `all_fold_fiber_coordinates` proves the all-fold coordinate statement.
- **:206-208.** It says "The composition ... into a simulator for the complete interactive view is a paper proof". `all_fold_projected_four_view_sim` composes Stage 0 + LogUp triple + mask line on one tape. Cite it, and state precisely what remains.

### Findings

**P1-1: There is no Lean simulator for the full zk-Hem v2 view (Thm V2.Z), and no Fiat–Shamir ZK step.**
- The top theorem `all_fold_projected_four_view_sim` (ZkHemV2ComposedZkAndCerts.lean:1345) covers Stage 0 + LogUp triple + mask line under fixed verifier coins.
- Missing: front rounds 1–5, LogUp sumchecks, Merkle/leaf hiding, Stage ≥ 1, abort and retry semantics, and the classical programmable-ROM step.
- Proposed closing statements: items 2–5 of §14-18.

**P1-2: The Lean ZK theorems are over a re-model of the prover with a different coin type.**
- Coins are monomial coefficients. Rust samples hypercube cells (protocol.rs:758).
- Messages are `allFoldRealPrefix` / `foldScalars`, with no refinement to `pcs.rs::stage0_reduce_with`.
- Lemma V2.1 is unproved and untested. Under the brief's strict mirror rule this would be P0. I grade it P1 because structure matches on inspection, and the Rust rank falsifier (pcs.rs:2557) confirms on real code, at toy size, that the blinders span the Stage-0 view.
- Proposed: prove `v2_top_cells_monomial_bijective`, restate link 12 over cells, and add a Lean-fixture comparison test for `stage0_reduce`.

**P1-3: `zkHemV2Migration_wire_perfectly_simulated` (ZkHemV2Migration.lean:222-265) has a docstring claiming "the wire view is CoinBijectionSimulated independent of the secret witness sk".**
- It is a conjunction of three separately taped statements and never mentions `sk`.
- As a joint view (full residues + fold scalars) it is refuted by `shared_polynomial_views_obstruct_full_sim` (:447).
- Proposed: restate it as an instance of `all_fold_projected_four_view_sim` at the migration relation, or rewrite the docstring as "each component, on its own coins".

**P1-4: Split-share hiding (QSAGZKS2, SECURITY.md:374-379) is asserted without a label and without any Lean, proof or test.**
- Proposed: `split_share_view_simulated` (honest custodian's top blinders, R^(p), salts and nonce give `CoinBijectionSimulated` of the joint opening view, for any corrupt shares), or relabel [open].

**P1-5: The classical FS-ZK bound (SECURITY.md:237-238) is unlabeled and has no Lean or in-document proof.**

Lower-severity findings:
- **P2-1.** `shared_tape_four_view_simulation` (:494) needs `foldOffset w a = publicOffset (pre w a)`. That hypothesis forces the offset to be witness-independent in distribution, and it is false for the witness family of :447. Do not cite it for protocol ZK; it is superseded by :1345.
- **P2-2.** SECURITY.md:161, :187-191 and :206-208 understate the Lean (see the stale sentences above).
- **P2-3.** HVZK is implicit. Every theorem fixes the verifier coins as parameters, and no statement says "uniform verifier coins, outside Good the transcript aborts identically". Add a wrapper.
- **P2-4.** Only coin bijections are stated; there is no probability or distribution statement. That is adequate for perfect ZK on finite types, but a bridge lemma to the repo's `RatBound`/game framework is missing, so these cannot compose with the statistical terms (leaf hiding, PRG).
- **P2-5.** `ZkHemV2.stage0Queries` (ZkHemV2.lean:2821) is a stale mirror. It reads `[281,281,287,295,300,300,320,342,342]` for 2^16..2^24 and is `none` above 2^24, while Rust `STAGE0_QUERIES` is `267×8, 266×5` for 2^16..2^28 (params.rs:168). `ZkHemV2Profile` (:2764) lacks tags 18-19. No ZK theorem depends on these (the blinder count is generic in q), but they should be deleted or fixed.
- **P2-6.** The Rust test name `blinders_match_the_opened_view_and_are_fresh_per_seed` (protocol.rs:3333) claims freshness but checks only the count.
- **P2-7.** The only real-code ZK falsifier (pcs.rs:2557) runs at 2^8 cells with mask = 0. There is no falsifier at a deployed size, no mask-line falsifier, and no salt/nonce falsifier.
- **P2-8.** Axioms are not machine-checked. The composed file uses `noncomputable def` and `#print axioms` rather than `#verify_constructive`, so SECURITY.md:17's "0 Classical.choice" is unverified for links 5-12 until a build runs `AuditAxioms.lean`. A grep finds no `Classical`, `sorry` or `axiom`.

### Correction to my earlier report

a scratch file P2-7 claimed that V2.2 exists in Lean only in point-interpolation form. That was wrong, and I have corrected it in the file.

