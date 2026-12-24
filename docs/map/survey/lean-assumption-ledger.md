# Survey: `lean-assumption-ledger` (what the Lean proves and what it rests on)

- **Commit read:** `95298427` (branch `main`), working tree as on disk on **2026-12-11** (uncommitted: `dsig-v2/lean/Dsig/Spine/Batch.lean` modified, `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsAffine.lean` untracked, `panzk/lean/PanZk/Bushel/VatProofs/CommonsMindSimulation.lean` modified).
- **Read-only.** Nothing was built, no `lake`, no `lean`. Every "would not elaborate" below is inferred from the source text, tagged [I].
- **Tags:** **[R]** read at the cited `path:line`; **[I]** inferred. Paths are relative to `/Users/ember/dev/dregg-winter-workshop/`.

## How this was read

There is about 1.03 M lines of Lean across the trees in scope:

| tree | files | lines |
|---|---|---|
| `dsig-v2/lean` | 383 | 231,647 |
| `panzk/lean` | 275 | 167,550 |
| `qsag` (`lean/` + `aeneas/lean` + `aeneas/lean-whir`) | 481 | 536,917 |
| `hfhss/lean` | 197 | 62,204 |
| `lean/` (Spec) | 11 | 10,230 |
| `dreggference/lean` | 9 | 6,307 |
| `veil` | 7 | 4,517 |
| `dsig-v2/lean-real` | 5 | 849 |
| `dsig-v2/lean-arklib` | 5 | 702 |

I read the core myself: the dsig-v2 opening, claim reduction, PIOP, ZK and concrete-security layers, and the gates. Four helper readers read the other trees under the same rules: statements only, no builds, and every fact tagged. Their files are reproduced whole as Appendices A to D, and they are the ground truth for those trees. I spot-checked three of their load-bearing findings against the source:

- the `Collision H` vacuity (`dsig-v2/lean/Dsig/Policy/StatefulGuardrail.lean:697-700`) [R];
- the panzk breakage against the edited `Batch.lean`, which I had found independently [R];
- the lean-arklib discharge of DKT26 (`dsig-v2/lean/Dsig/ConcreteSecurity/Whir.lean:506-520` cites it) [R].

**Read whole by me** (module docs and every headline statement):

- `dsig-v2/lean/Dsig/Spine/Batch.lean`, both the on-disk version and the `HEAD` version (`git show HEAD:`);
- the headers and main statements of `Spine/{ClaimBatch,Tiling,Circuit,Wiring,BinPcsBridge,SheetpanIvcBridge,SheetpanReceiptSlabEmit,SheetpanObligationDemo}.lean`;
- `ConcreteSecurity/{BinPcsAffine,BinPcsPlan,BinPcsShipped}.lean`;
- `ConcreteSecurity/Whir.lean`, its named hypotheses (`:460-600`, `:1046-1080`);
- `ConcreteSecurity/WhirShipped.lean:220-260`;
- the headers of `ConcreteSecurity/{HashSig,Audit,SecurityTier,TargetSum}`;
- `Piop/PiopSoundSat.lean` (header and `piop_sound`, `:1290-1340`);
- `Piop/PiopZkSoundMain.lean` (header and `piop_zk_extract`, `:3554`);
- `Piop/SlabExtractorBridge.lean:1-80`;
- the headers of `Piop/{KeccakRmfe,PointerLinkSound,PointerLinkRust,PointerLinkMirror,PiopFs,TwistEndToEndBinExt,PiopSoundBus}`;
- `Crypto/{ZkBaseFold,ZkBitPcs,ZkSpine,RingSwitchSubfield,PadsInterpolation}`: headers and simulator statements;
- the headers of `Crypto/{LaBinius71Reduction,Ring71Fold,OuterLabSound,PikkuFoldSound,BitzZkBridge,GaloisRingRlweFba,HalfDimRingSwitch,TailExtraction,OuterWrap}`;
- `Compiler/SlabPiopSound.lean`: header and `:627-660`;
- the headers of `BinField/{GF2_64,BinExt,Kat,GF64Words,Irred,TwistBinExt}`;
- `Tactics/{StdAxioms,AxiomAudit}.lean` (headers);
- `scripts/check_lean_spec_lock.py:1-120`, `scripts/lean_spec_locks.json` (whole), `scripts/lean_axiom_gate/AxiomGate.lean` (whole);
- `dsig-v2/GROUNDING.md` (whole) and `dsig-v2/notes/theorem-chain.md:1-121`.

**By grep and signature only:** the rest of `Dsig/Piop` (the Twist family, `PiopSound*`) and `Dsig/Crypto` (Ring71 CRT chunks, Bitz*, Phi71*, Circle/Joint P256).

**Not reached:** listed per tree at the top of each appendix. The largest gaps are qsag Custody/Machine/Oracle, hfhss's older islands (not re-read; theorem-chain claim 4 stands for them), and panzk Bushel internals.

## Section numbering against the brief

The brief's section 1 ("Constructions") is, for this area, the headline theorems and their hypotheses: §1 here. The assumption ledger is §2. The brief's "Composition" is §3. The gates are §4, and §5 holds the observations.

---

## 1. Headline theorems, by layer

One entry per layer. Hypotheses are named as they appear in the binder list. The full per-tree tables are in the appendices: A = dsig-v2 descriptors and compiler, B = panzk, C = hfhss and qsag, D = Spec, dreggference, veil, lean-arklib and lean-real.

### 1.1 Opening (commitment + opening): `BinPcs` over `GF(2^64)` with `GF(2^320)` challenges

- **What.** `binPcs_opening_sound` is at `dsig-v2/lean/Dsig/Spine/Batch.lean:1521` on disk. It is mid-edit: on 2026-12-11 it is being moved from `[BCIKS20]` unique decoding to the `[CWYZ26]` affine fold inside the Johnson radius.
  - **Plain reading.** Fix a committed word whose list of close polynomials is `members`. Suppose every member fails some claim and no Merkle collision occurs. Then the fraction of verifier coins `((η, α), (rs, qIdx))` on which the model verifier `binPcsVerifyAt` accepts is at most `binPcsSoundnessError p l K = l (K - 1 + 319 + 2w)/2^320 + mcaNum/2^640 + (agreement/2^20)^queries` [R `Batch.lean:1317-1330`, `:1513-1545`].
- **Hypotheses.** [R `:1521-1545`]
  - `hhonest : ∀ m ∈ members, m.Honest p claims finalEval wEval` (`BinPcsMember.Honest`, `:1495`). These are the honest sum-check data of each member: true partial sums `Tsum`, round polynomials `Q, E` of degree ≤ 2 / ≤ 1, and endpoint ties. They are definitional hypotheses: such data always exist for an honest table [I].
  - `hbf : ∀ η α, CWYZ26_AffineBaseFoldSound p (baseFoldAccepts η α) (members.map trueFinal) merkleCollision`. This is the proximity named hypothesis; see ledger row L1.
  - `hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)`.
  - `hnocoll : ¬ merkleCollision`. Here `merkleCollision` is a free `Prop`.
  - `baseFoldAccepts` (the query phase together with Merkle checking) is a **free Boolean function**. It is constrained only by `hbf`.
- **At `HEAD`** the same theorem had one table `wTable` instead of a list, the sum-check data as separate hypotheses `hT0, hTfin, hGring, hGdeg, hGsum, hfinal`, and `hbf : BCIKS20_UniqueDecodingBaseFoldSound` [R `Batch.HEAD.lean:1065`, `:1167-1200`].
- **`spine_binPcs_sound`** (`Batch.lean:1793`). This is `binPcs_opening_sound` composed with the coprocessor contracts. The contract `contract : ∀ m ∈ members, ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.Holds …) → c.relation` is a **hypothesis**, and `Coprocessor.relation` is a free `Prop` [R `:130-134`, `:1793-1810`].
- **Concrete numbers.**
  - `Row.OpeningSound` and `rows_opening_sound` are in `ConcreteSecurity/BinPcsPlan.lean:169`, `:237`.
  - `shippedRows_opening_sound` is in `BinPcsShipped.lean:133`. Every plan row gets ≤ `2^-184` (classical) or ≤ `2^-256` (QROM) over grinding words and coins.
  - The `Classical128`/`Qrom128` claims use `classicalRomEnvelope`/`qromEnvelope` (`Batch.lean:1919-1930`). These are **definitions** applied as arithmetic. No named hypothesis like Whir's `CDHZ25_QromEnvelope` stands for the Fiat-Shamir step on this path; see §5 O6 [R].
- **Hiding variant: `zkBitPcs_opening_sound`** (`Batch.lean:1839`). It covers only the 64-lane column check and the ring switch: a false claim passes the column check, and then at most 319 of `2^320` values `α` give a passing query. The rest is handed to `zk_pcs::verify`, which has no soundness statement here [R].
- **Rust.** `crates/dsig-binfield/src/pcs.rs` and `zk_bitpcs.rs` are modelled by hand in `binPcsVerifyAt`. The only Rust-to-Lean check is on the plan rows: `crates/dsig-binfield/tests/lean_binpcs_plan.rs` recomputes the `#guard_msgs` lines of `BinPcsShipped.lean` [R `BinPcsShipped.lean:6-10`].

### 1.2 Opening: WHIR over `Fp61^5` (`dsig-whir`, the PIOP's PCS)

- `shippedUD_qrom`, `shippedJL_qrom`, `shippedJL_rom`, `shippedPairsUD_qrom` and `shippedPairsJL_qrom` are in `ConcreteSecurity/WhirShipped.lean:220-320`. For every shipped schedule, `U.qrom ≤ 2^-targetBits` and `U.rbr ≤ 2^-264` [R].
- **Hypotheses.** All are about `U : Unmodelled` (`Whir.lean:463-469`), whose fields `list`, `mca`, `rbr`, `qrom` and `rom` are **uninterpreted**: "not tied to any model of the protocol" [R `Whir.lean:460-462`].
  - Proximity: `BCIKS20_Thm1_4_UniqueDecoding` (`:483`), `BCIKS20_Thm1_5_Johnson` (`:500`) and `DKT26_Thm5_12_JohnsonLinear_Preprint` (`:521`).
  - Protocol: `ACFY24_Thm5_2_RbrTerms` (`:545`) and `ProofOfWork_RbrTerms_AsAnalysed` (`:560`).
  - Fiat-Shamir: `CDHZ25_QromEnvelope` (`:569`) and `RomEnvelope_AsStated` (`:576`).
  - Pairs: `PairRbrTerms_AsAnalysed`, `PairProofOfWork_…` and `PairQromEnvelope` (`:1055-1072`).
- **Discharges** of the proximity halves exist only in side packages that the main tree cannot import (Appendix D §C1):
  - `DsigArk.JL.arkModel_DKT26` (`dsig-v2/lean-arklib/DsigArk/JL.lean:265`) proves the JL proximity facts for ArkLib's Reed-Solomon codes;
  - `DsigReal.WhirUD.ud_of_BCIKS20_Thm4_1` (`dsig-v2/lean-real/DsigReal/WhirUD.lean:150`) reduces UD to BCIKS20 Thm 4.1, which is still a hypothesis.
- **Not discharged anywhere:** the `rbr`/`qrom`/`rom` links to the verifier [R `Whir.lean:68-72`; Appendix D row `ACFY24`].

### 1.3 Claim reduction

- `claim_batch_sound` (`Spine/ClaimBatch.lean:308`). Linear claims `Σ c_k ⟨m, w_k⟩ = v` are batched by `η` and reduced by a degree-2 sum-check to one claim `m~(ρ) = e`. A false claim survives on at most `(K - 1 + 2n)/|S|` of the coins. The true partial sums `Tsum` and round polynomials `G` are hypotheses (`hinit`, `hG`, `hdeg`, `hsum`, `hfinal`), tied to the table at both ends [R `:290-330`].
- `mle_tiledView` and `tiled_claim_iff` (`Spine/Tiling.lean:343`, `:357`). A claim on a tiled layout's logical table is exactly the linear claim of its committed pieces. This is an identity, with hypotheses `hwf` and `hz` only [R].
- Circuit and wiring coprocessors:
  - `circuit_contract_on_table` (`Spine/Circuit.lean:263`): row defects zero ∧ copy constraints ∧ pinned inputs ⇒ `RowSat`;
  - `circuit_sumcheck_deg4_sound` and `wiring_sumcheck_sound` (headers `Circuit.lean`, `Wiring.lean`).
- PIOP (Fp61 / `Ext5` challenges, ideal oracles):
  - `piop_sound` (`Piop/PiopSoundSat.lean:1306`): `¬ Sat d pub C` ⇒ accepting runs "with every output claim holding on `C`" ≤ `piopErr d` of the coins. Its hypotheses are `hι : FpHom ι` and `hval : validateDescriptor d = .ok ()` [R].
  - `piop_zk_sound` and `piop_zk_extract` (`PiopZkSoundMain.lean:3486`, `:3554`) do the same for the hiding verifier against `SatEval`. They add `hvalEv`, `hp2 : d.secondPhase = none` and `hK` [R].
  - The PCS is **ideal**: the runs that count are those whose output claims hold on the committed table (`RunGood`, `RunGoodZk`).
- Pointer link: `lookup_link_rejects`, `mirror_rejects` and `lambda_separation`, with an explicit attack `rust_order_attack` on the coin order (`Piop/PointerLinkSound.lean` header). `PointerLinkRust` transcribes the Rust formulas, and their equality to the model form is proved [R].
- Keccak GKR packing: `KeccakRmfe` (changed 2026-12-11) proves only the RMFE identity `project (clmul (embed a) (embed b)) = a &&& b` (`Piop/KeccakRmfe.lean` header). It states no soundness for the GKR [R].

### 1.4 Coprocessor / constraint format: descriptor `Sat` ⇒ relation (dsig-v2 descriptor half; details in Appendix A)

- **`Sat`** (`dsig-v2/lean/Dsig/Ir/UnifiedSatAndDcbor.lean:671`) ignores `keccakCalls`, `evalChecks` and `secondPhase`. Those have their own relations, `SatEval` and `SatAt` [R, Appendix A §A].
- **Theorems that name their witness:**
  - `sha256Compress_sound_block`;
  - `mlDsa65K_sound_witness` (the `KeccakPermutationRelation` is now derived from `Sat` of the pinned descriptor: `keccakPermutationRelation_of_sat`, `Emit/MlDsa/KeccakFSound.lean:565`);
  - `p256Ecdsa_sound` (names `sigR`/`sigS`);
  - `aes128GcmDescriptor_sound_key`;
  - `compileNfaAbsenceDescriptor_sound` (binds a public Poseidon2 commitment);
  - `compileRegionW_sound`, functional (`outs = r.eval ins`).
- **Vacuous conclusions.** The `Collision poseidonHash ∨ …` theorems are true of nothing in particular, because `Collision H` holds for every `H` by pigeonhole: `guardrailChain_sound`, `guardrailTurnExt5_merkle_inductive_step`, `commitment_binding`, `membraneCommitment_binding`, … (Appendix A §E1). The same defect is in the Spec/dreggference court theorems (Appendix D §E1).
- **Slab.** `slabClaimsHold_implies_slabCircuitSat` and `slab_unsat_opening_bound` (`Compiler/SlabPiopSound.lean:583`, `:647`) give: four coprocessor relations ⇒ `SlabCircuit.Sat`. They take the hypotheses `hP : P.Lowers c` (a hand model of the Rust lowering, "by inspection") and `contract` [R `:15-30`].

### 1.5 Compiler refines source

- **Pancake → descriptor**: `pan_sound` (`panzk/lean/PanZk/Compile/PanCorrect.lean:89`), `emitted_sound` / `emitted_pan_sound` (`Compile/Artifact.lean:755`, `:792`) and `compileRegion_sound` (dsig). They conclude a panLang result from `Sat` (Appendix B §A5).
- **sem_vm region compiler**: `SemReg.compile_*_sound` (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean:2244-2470`) and `compile_refines` (`Zkvm/SemVmRefine.lean:1510`). For an enabled lane satisfying the word circuit and `FieldSat`, the Lean evaluator `evalSrc` returns the lane's `ret0`/`fuel_out`/`status`, and its query log is the enabled ports (Appendix B §A1).
- **GF(2) gate circuits**: `binary_compile_sound` (panzk) and `circuit_contract` (dsig `Spine/Circuit.lean`). `Circuit.lean` now hoists `GateRow`/`RowSat` into dsig-v2 (theorem-chain #11 is closed in Lean) [R `Circuit.lean` header].

### 1.6 Program means what it says

- **sem_vm**: `book_sound` / `books_sound` (`SemVmRefine.lean:1881`, `:1949`) and `book_sound_ports` (`:2046`). Every enabled lane's record is in `BookSem b heap sponge`. The hypotheses are `hSat`, **`hExec`**, **`hArena`**, **`hHash`** (or `hLook`, `hAdj : AdjFact`, `hAl : AlignedFact`). `heap` and `sponge` are universally quantified (Appendix B §A1, E-4).
- **Pancake ↔ HOL4**: `pan_evaluate_port` (`panzk/lean/PanZk/HolMeta/PanSemPort.lean:1497`) is an iff between `Pan.evaluate` and HOL4 `panSem$evaluate` from the vendored article, through `panEvaluateEquations_of_article_export` (`PanSemArticleBridge.lean:2310`). Open hypotheses B-19 to B-22 in Appendix B. **This closes theorem-chain claim 1 rows 1–2 in substance.** But `emitted_*` composes with `pan_sound_strong`, not with the HOL4 bridge (Appendix B §C).

### 1.7 Chain / recursion extracts

- **Sheetpan receipt IVC**: `SheetpanStepSound: sheetpan_pow_binPcs_opening_sound`, `ScopedSheetpan: receipt_contract` → `ScopedSheetpan: local_step` → `straightline_ivc_knowledge_sound` → `ScopedSheetpan: knowledge_sound` (`panzk/lean/PanZk/Zkvm/{SheetpanStepSound,ScopedSheetpan}.lean`, `StraightlineIvcReduction`). It is conditional on the lowering plan, the claim split, the four coprocessor contracts and the recursive-verifier linkage, the fields of `ScopedSheetpan: ReceiptLowering` (Appendix B §C, B-11..B-14). (Updated 2026-12-17: the earlier all-logs `SheetpanStepSystem` chain, `sheetpan_stepSound` → `receipt_ivc_knowledge_sound`, was deleted because its step contract admitted no bundle whose claims all hold.)
- **dsig side**: `Dsig/Spine/SheetpanIvcBridge.lean`, with `sheetpan_binPcs_pow_opening_sound` and `framed_xof_binding_or_collision` [R header].
- **`flatSpineStep_implies_chained_steps`** (`panzk/lean/PanZk/Zkvm/BinExtRecursion.lean`) holds by definition (Appendix B E-5).
- **qsag**: the deployed QROM theorems `zkHemV2_deployed_johnson400_succinct_qrom_soundness_128` (`qsag/lean/Qsag/Protocol/Aggregation/ZkHemV2JohnsonCert.lean:205-275`) and the rate-half sibling. `SeededScheduleCert` is now constructed for all sizes. The remaining hypotheses are `hRoots` (Merkle binding on every accepting run) and `hMerkle` (Appendix C §A, E1).

### 1.8 Zero knowledge

- **`spine_simulator`, `spine_simulator_checked` and `spine_simulator_of_checked_novel`** (`dsig-v2/lean/Dsig/Crypto/ZkSpine.lean:548`, `:1021`, `:1066`). This is the composed simulator of a whole ZK spine proof at fixed verifier coins, in the interactive ideal-commitment model.
  - Lemma 4.4 (`RightInverse`) is **now discharged** for the Lin–Chung–Han novel basis by `novelBaseFold_right_inverse` (`Crypto/PadsInterpolation.lean` header).
  - The ring-switch identity `hring` is **now discharged** by `ring_switch_identity` / `zk_bitpcs_simulator_packed` (`ZkSpine.lean:287`) [R].
  - Still not modelled: Merkle/salt hiding, ZK after Fiat-Shamir, and a distributional statement. The results are bijections of the randomness [R `ZkBaseFold.lean:30-37`].
- **qsag**: `all_fold_projected_four_view_sim` and `rateHalfJohnson_view_simulated` (Appendix C).

### 1.9 System contract

- **None exists across dsig/panzk.** `lean/` (Spec) is a dreggference onion/court/quorum spec. It imports only `Dsig.Tactics.StdAxioms` from dsig and nothing from panzk (Appendix D, "On the system contract").
- **hfhss**: there is no run-level malicious-security theorem (Appendix C E3).
- **panzk Bushel**: `IntegrityCarriers` has only a tautological instance, and `HidingCarriers` has none (Appendix B E-6).
- **qsag**: the closest is the comparator roster of 132 theorems (Appendix C §D).

---

## 2. Assumption ledger (dsig-v2 core; the per-tree ledgers are in Appendices A–D §B)

"Discharged" means a theorem anywhere in the repository proves the statement for the objects the headline uses. "Satisfiable" means there is an instance or lemma showing it can hold; the note says whether that witness is meaningful.

| # | name | stated | says | consumed by | discharged? | satisfiable? |
|---|---|---|---|---|---|---|
| L1 | `CWYZ26_AffineBaseFoldSound p baseFoldAccepts trueFinals merkleCollision` (on disk; uncommitted) | `dsig-v2/lean/Dsig/Spine/Batch.lean:1277` | (a) The list of close polynomials has ≤ `p.listBound` members (`[CWYZ26]` Lemma 3.2). (b) If no Merkle collision occurs, then for any prover final-polynomial strategy that matches no member: whenever the query phase accepts, either the fold coins are "bad" (≤ `mcaNum/q^2`, Thm 4.10 per fold) or every query lands in a good-fiber set of density ≤ `agreement/2^20`. | `binPcs_opening_sound`, `spine_binPcs_sound`, `binPcs_opening_sound_single` [R] | **No.** The arithmetic side, `listBound`/`mcaNum` via `BinPcsAffine.proximity`, is computed and checked in exact arithmetic (`ConcreteSecurity/BinPcsAffine.lean`). The proximity theorem itself (CWYZ26 Lemma 3.2, Thm 4.10, on `GF(2^64)`-subspace RS codes) is not proved in Lean. It is not in lean-arklib either, which covers prime-field WHIR codes [I from Appendix D]. | Only trivially: `CWYZ26_AffineBaseFoldSound_of_rejects` (`:1295`) instantiates it with a query phase that **accepts nothing**. It is never shown for a `baseFoldAccepts` that models the real query phase [R]. |
| L1′ | `BCIKS20_UniqueDecodingBaseFoldSound` (`HEAD`; deleted on disk) | `Batch.HEAD.lean:1065` | The same shape at the unique-decoding radius, exceptional set `≤ totalFolds·2^d0/2^320`. | At HEAD: `binPcs_opening_sound`, `Row.OpeningSound`. On disk it is still used by `BinPcsPlan.lean:169-200`, `Spine/BinPcsBridge.lean`, `Spine/SheetpanIvcBridge.lean` and `panzk/lean/PanZk/Zkvm/SheetpanStepSound.lean` (since ported to `CWYZ26`) [R] | No | Trivially, by the rejecting query phase (`_of_rejects`, `HEAD:1083`) |
| L2 | `merkleCollision : Prop`, `hnocoll : ¬ merkleCollision` | `Batch.lean:1521-1545` | Whatever the caller calls a Merkle collision did not happen. | every BinPcs opening theorem | Not bounded. No collision-probability term for BinPcs is tied to it. The `4t^2/2^400` term appears only inside `classicalRomEnvelope` as arithmetic [R `:1919`]. | Free `Prop`: `False` satisfies `¬`, so the hypothesis carries no content beyond what `hbf` puts on it [I]. |
| L3 | `baseFoldAccepts`, `finalOf`, `finalEval`, `wEval`, `ringP`, `laneEvals` (free functions) | `Batch.lean:1454-1470` | The query phase, the Merkle checking and the prover strategy. | `binPcsVerifyAt` | `baseFoldAccepts` is constrained only by L1. Nothing ties it to `pcs.rs`'s query verification. | n/a |
| L4 | `BinPcsMember.Honest` | `Batch.lean:1495` | The honest sum-check data of a list member. | `binPcs_opening_sound` | Definitional: it is satisfiable for any table by computing the sums [I]. No lemma constructs it. | [I] yes |
| L5 | `contract` (per-coprocessor: claims true ⇒ relation) | `Batch.lean:1793-1797`; `Compiler/SlabPiopSound.lean:630`, `:647` | Each coprocessor's sum-check soundness ("verifier accepted ∧ claims hold ⇒ relation"). | `spine_binPcs_sound`, `slabSpine_sound`, `slab_unsat_opening_bound`, panzk `SheetpanStepSound: receipt_hslab` (as `ReceiptCoprocessorsSound`) | **Replaced for the circuit and wiring coprocessors (2026-12-22).** `Spine/DeployedSpineSound.lean` states a coprocessor's soundness over its own coins (`CoinCop.Sound`) instead of the implication `contract`, proves it for `wiringCop` (from `wiring_zero_test`, `wiring_sumcheck_sound`), `gateCop` (from `batched_zero_count`, `circuit_sumcheck_deg4_sound` with the honest round polynomials) and their pair `circuitCop`, and proves that `circuitCop`'s relation gives `RowSat` (`circuitCop_rowSat`, from `circuit_contract_on_table`). **Replaced for the slab's four coprocessors (2026-12-22).** `Compiler/DeployedSlabSound.deployed_slab_binPcs_sound` takes no `contract`: `WordAndZkCo`, `IntMulZkCo` (the counted `IntMulSound.Plan.chain` of `slotPlan`), one `SelfShoutZkCo` per column and `WiringZk` are `CoinCop`s with proved soundness (`wordAndCop_sound`, `intMulCop_sound`, `shoutColCop_sound`, `wiringCop_sound`; reductions run as receivers by `Spine/CoinRed.redCop`), and their relations on tables of committed bits at the plan's positions give `Sat` (`slabCop_relation_sat`). Remaining hypotheses: the layout (each logical segment's table is the committed bits at the plan's positions), `SlabPlan.Lowers` and `planWiring` (by reading the Rust), and that the Rust receivers are these models. `slabSpine_sound` / `slab_unsat_opening_bound` keep `contract` for their panzk consumer (`SheetpanStepSound`); `slab_unsat_binPcs_bound` was deleted [R]. | `relation` of `circuitCop` holds on an honest three-gate table and fails on a forged one over `GF(2)` (`inst_honest_relation`, `inst_forged_fails`) [R] |
| L6 | `SlabPiopCompilation c plan d pub Chat pubIo wTable` (Prop structure, one field `decode_sound : SatEval d pub Chat → SlabClaimsHold …`) | `dsig-v2/lean/Dsig/Piop/SlabExtractorBridge.lean:37` | A satisfying Fp61 PIOP assignment decodes to a binary slab table satisfying the four coprocessor relations. | `slab_circuit_knowledge_soundness_bridge` (`:58`), `_exists` (`:76`), panzk `zk_prefix_spine_extracts_framed_transition` (`PanZk/Bushel/RefinementContract.lean:618`) | **Never constructed** (grep for `decode_sound :=` or a value of the type: none) [R] | Not shown. It bridges two proof-system families (Fp61 PIOP to the `GF(2^64)` slab table) with no model of the decode [I]. |
| L7 | `Unmodelled` + `BCIKS20_Thm1_4_UniqueDecoding`, `BCIKS20_Thm1_5_Johnson`, `DKT26_Thm5_12_JohnsonLinear_Preprint`, `ACFY24_Thm5_2_RbrTerms`, `ProofOfWork_RbrTerms_AsAnalysed`, `CDHZ25_QromEnvelope`, `RomEnvelope_AsStated`, `Pair*` | `ConcreteSecurity/Whir.lean:463-576`, `:1046-1080` | Proximity and list size of RS codes over `GF(p^5)`; the WHIR round-by-round error; the QROM/ROM compilation | every `shipped*` WHIR theorem; `SecurityTier.lean` | Proximity: DKT26 for ArkLib's codes in `lean-arklib` (`arkModel_DKT26`); UD from `BCIKS20_Thm4_1` in `lean-real`. Neither is importable by dsig, neither is gated, and lean-arklib is likely unbuildable on the current toolchain (Appendix D E6). `ACFY24`/PoW/`CDHZ25`/ROM: **never**. | `Unmodelled.consistencyWitness` (`Whir.lean:613`), a toy witness showing joint consistency only. The rbr-type premises are upper bounds on free variables, so they are trivially satisfiable [R]. |
| L8 | `CircleJohnsonHypothesis`, `CircleRbrHypothesis`, `CircleQromHypothesis`, `CircleRomHypothesis` | `Crypto/CircleP256.lean:690-716` | The Circle-FFT code is isometric to RS (HLP24), Johnson MCA, RBR, QROM | Circle P256 schedule theorems | No | consistency witness at `:718` |
| L10 | HashSig: quantum Avg-Search (`HashSig.lean:93`) and the reduction loss `forge q` (`:235`) | `ConcreteSecurity/HashSig.lean` | HRS16 Theorem 1; the SPHINCS+/WOTS+C reduction constants | leanXMSS / SPHINCS parameter theorems | No ("no instance constructed") [R] | not shown |
| L11 | `RightInverse S Ainv` ([Dia25] Lemma 4.4) | `Crypto/ZkBaseFold.lean:161` | The pads map has a right inverse at the queried points | `basefold_simulator_bijection`, `zk_bitpcs_simulator`, `spine_simulator` | **Yes**, for the novel basis on the affine domain: `novelBaseFold_right_inverse` (`Crypto/PadsInterpolation.lean`), consumed by `spine_simulator_of_checked_novel` (`ZkSpine.lean:1066`) [R]. theorem-chain #14/#15 are stale on this. | yes |
| L12 | `hring` (ring-switch identity of honest packing) | `Crypto/ZkBitPcs.lean:28` | `σ` of the lanes is the packed table's linear query | `zk_bitpcs_simulator` | **Yes**: `ring_switch_identity` → `zk_bitpcs_simulator_packed` (`ZkSpine.lean:287`) [R] | yes |
| L13 | `Spans` / `JointSpans` / `CheckedBlinding` | `ZkBitPcs.lean`, `ZkSpine.lean:552`, `:1026` | The blinding weights span the field over GF(2) | the spine simulators | Decided at run time by `blinding_spans`, which the Rust verifier enforces [R `ZkBitPcs.lean:27-28`]. `spine_simulator_checked` takes the checked form. | yes |
| L14 | `hι : FpHom ι`, `hval : validateDescriptor d = .ok ()`, `hvalEv`, `hp2` | `PiopSoundSat.lean:1306`, `PiopZkSoundMain.lean:3554` | Decidable admissibility of the descriptor; a field embedding | `piop_sound`, `piop_zk_*` | Decidable; `dsig-emit` runs `validateDescriptor` on every emitted artifact (Appendix A §C1) | yes |
| L15 | Ideal PCS inside `RunGood` / `RunGoodZk` ("every output claim holds on `C`") | `PiopSoundSat.lean:1298-1305`, `SlabExtractorBridge.lean:52-57` | The polynomial commitment opens truthfully | every PIOP soundness theorem | Not composed with any WHIR opening theorem. No statement takes WHIR's `U.rbr` bound plus `piop_sound` to a bound for the deployed `verify_zk` [I; grep]. | n/a |
| L16 | Rust ↔ Lean "the Rust does what this model says" | throughout: `binPcsVerifyAt` (pcs.rs), `ZkVerifier` (zk.rs, with an `n + 2` vs `max(n+2, 5)` blinding mismatch on small tables, `PiopZkSoundMain.lean` header), `SlabPlan.Lowers`, `PointerLinkRust`, the `BinField` arithmetic (KATs only: `BinField/BinExt.lean` header) | hand models | all of the above | **Never by a theorem.** Partial evidence: plan-row pins, the field KATs, the 242 `sat` KAT lines (Appendix A §C2), `PointerLinkRust` (proved equal to the model, but the transcription is by hand) | n/a |

The other trees' ledger rows, with their discharge status and satisfiability, are in Appendix A §B (descriptor hypotheses: `Collision H`, `hInj`, `hEntries`, `PermInfoHolds`, the Poseidon2 binding), Appendix B §B (sem_vm `hExec`/`hArena`/`hHash`/`AdjFact`/`AlignedFact`/`hcov`, HOL4 B-19..B-22, Sheetpan B-10..B-14, Bushel carriers), Appendix C §B (qsag `hRoots`, `hMerkle`, `hCodeSound`, `SigningPrimitiveBounds`, `G.Independent`/`G.Hard`; hfhss per-check error models, RAA `CodeDistance`) and Appendix D §B (`BCIKS20_Thm4_1`, `hUnforgeable`, `PrimeModSpec`, `hNodeCF`, `UniformShift`, `RandomOracle.uniformEntry`, the veil `assumption`s).

**Axioms and `sorry`** [R grep; comments stripped by eye]:

- **dsig-v2/lean, panzk/lean, hfhss/lean, lean/, dreggference/lean, veil, lean-arklib, lean-real:** 0 `axiom` declarations and 0 `sorry`. Every grep hit is prose.
- **qsag:**
  - `qsag/lean/QsagChallenge.lean` holds 132 `sorry`. This is by design: it restates the public challenge propositions and is a baselined anticheat exception (`scripts/lean_spec_locks.json`).
  - `qsag/aeneas` has 212 `sorry` words and sits outside every anticheat root.
  - `qsag/lean/AuditAxioms.lean` holds to ⊆ {propext, Quot.sound} (Appendix C §D).

---

## 3. Composition: what feeds what, and where the chain breaks

### 3.1 The binary path (spine + BinPcs), dsig-v2 + panzk

```
 coprocessor PIOPs                     claim reduction                 opening                  numbers
 circuit_sumcheck_deg4_sound ─┐        claim_batch_sound  ──X──┐        binPcs_opening_sound ── Row.openingSound_of_meets
 wiring_sumcheck_sound ───────┼─X─►contract (hyp)              │        (hbf: CWYZ26, hyp)      ── shippedRows_opening_sound
 circuit_contract_on_table ───┘     │                tiled_claim_iff ─X─┘          │
 PointerLink*, PortChecks ──────X───┤                                              ▼
                                    └──────────────► spine_binPcs_sound ◄──────────┘
                                                     slab_unsat_opening_bound (spine_sound, η only)
                                                     panzk ScopedSheetpan.local_step → straightline_ivc_knowledge_sound
 X = no connecting statement
```

1. **Coprocessor sum-checks to `contract`: break.** `contract` is a hypothesis wherever it appears (L5). Its would-be producers (`circuit_contract_on_table`, `wiring_sumcheck_sound`, the PointerLink/PortChecks rejection bounds) have no consumer [R grep]. The same break appears in panzk as B-11..B-14 and `hExec`/`hArena`/`hHash` (Appendix B §C, break 1).
   - **2026-12-22:** connected for the circuit and wiring coprocessors (`DeployedSpineSound`: `wiringCop_sound`, `gateCop_sound`, `circuitCop_sound`, `circuitCop_rowSat`, `deployed_circuit_binPcs_sound`). Then (same day) for the slab's four (`Compiler/DeployedSlabSound`: `deployed_slab_binPcs_sound`; the receivers in `Compiler/Slab{WordAnd,IntMul,Shout}Cop`, the seam `Spine/CoinRed`; a circuit with one AND row, one multiplication and one lookup in `Compiler/DeployedSlabInstance`, its joint relation holding on the honest table and failing on a forged one). Open: the PointerLink/PortChecks producers, and panzk's receipt chain (`SheetpanStepSound`, still on `slabSpine_sound`).
2. **Claim batch and tiling to the opening: break.**
   - `claim_batch_sound` ends at one claim `m~(ρ) = e` on the committed table, in count form over `(η, ρ)`.
   - `binPcs_opening_sound` takes a list of plain `Claim`s at points of length `6 + wordVars` and its own coin space.
   - No theorem composes the two error terms or the two coin spaces. `tiled_claim_iff` is likewise unconsumed.
   - The Rust always routes through `claim_batch` when there are ≥ 2 claims or a tiled layout [R `ClaimBatch.lean:3-6`].
   - So the deployed path (claims → batch → opening) has no end-to-end Lean statement, only its two halves.
   - **Since closed.** `LinearOpening.linear_binPcs_sound` (2026-12-18) composes the linear batch with the opening for a fixed claim list. `DeployedSpineSound.deployed_tiled_claimBatch_binPcs_sound` (2026-12-22) adds the coprocessor's coin stage and the tiling: coins `(u, ((η, ρ), y))`, claims on tiled segments made linear claims by `tiled_claim_iff`, reduced by the η-power claim batch (`batchAccepts`), opened by `binPcs_opening_sound`; error `l·num/den + l((K-1)+2n)/|S| + ε`.
3. **`spine_sound` vs `spine_binPcs_sound`.**
   - `slab_unsat_opening_bound` (SlabPiopSound) composes with `spine_sound`, which bounds only the `η` batching of an *ideal* opening (`OpeningHolds`).
   - It does not compose with `binPcs_opening_sound`.
   - So the slab circuit's soundness is not stated against the real opening model [R `SlabPiopSound.lean:643-656`].
   - **Since closed (2026-12-22):** `slab_unsat_binPcs_bound` states it against `binPcs_opening_sound`, over the committed word's list (contracts and unsatisfiability per listed table). Superseded the same day by `DeployedSlabSound.deployed_slab_binPcs_sound` (coprocessors on their coins, tiled claim batch, opening; no contracts), and deleted.
4. **Opening to Fiat-Shamir: arithmetic only.** For BinPcs, the QROM/ROM step is the definition `qromEnvelope` applied to the round-by-round error, with no named hypothesis (contrast Whir's `CDHZ25_QromEnvelope`). The "128-bit" label rests on CDHZ25 without saying so in a binder [R].
5. **Model to Rust: hand mirror.** `binPcsVerifyAt` stands for `pcs.rs::verify`. Only the plan table is checked against Rust (`tests/lean_binpcs_plan.rs`). The sum-check coin pairs `(alpha, beta)` and the transcript order are not tested against the Lean [I].
6. **Mid-edit break (on disk now).**
   - The edited `Batch.lean` removes `BinPcsSpec`, `binPcsRbrError` and `BCIKS20_UniqueDecodingBaseFoldSound`, and gives `BinPcsShape` three new fields (`agreement`, `mcaM`, `mcaD`).
   - These still use the old names, signature or shape: `Spine/BinPcsBridge.lean` (`binPcs_opening_sound p wTable …` at `:182`, `:233`, `:515`; `binPcsRbrError`; `BinPcsSpec`), `ConcreteSecurity/BinPcsPlan.lean` (`Row.shape` builds a 5-field shape at `:67`; `Row.OpeningSound` uses BCIKS20 at `:169-200`), `Spine/SheetpanIvcBridge.lean` and `panzk/lean/PanZk/Zkvm/SheetpanStepSound.lean` [R] (the last two since ported to `CWYZ26`).
   - As the trees stand they would not elaborate [I].
   - Because panzk requires dsig by `path = ../../dsig-v2/lean` (the live working tree), panzk is broken by the same edit (Appendix B E-1).

### 3.2 The Fp61 PIOP path (dsig-piop + WHIR), dsig-v2

`Sat`/`SatEval`/`SatAt` ⇒ relation (descriptor theorems) ◄─X─ `piop_sound` / `piop_zk_extract` (ideal PCS) ◄─X─ WHIR `shipped*_qrom` (free `U`) ◄─X─ `crates/dsig-whir/src/verifier.rs`.

- **The descriptor theorems never cite `piop_sound`** (Appendix A §C3). Both halves exist, so "the verifier accepts ⇒ the relation holds, w.h.p." is two theorems with no connecting statement.
- **Docstrings disagree.** `GROUNDING.md` L2 says the PIOP soundness is kernel-checked. `crates/dsig-realcrypto/src/sha256_circuit.rs:13-16` says it is "not mechanised in Lean" (Appendix A §E5).
- **`piop_sound` assumes an ideal PCS (L15). WHIR's bounds are about a free `U.rbr`** (L7). Nothing links either to the other or to `verify_zk_closed`.
- **The ZK verifier model differs from Rust** on small tables: Lean uses `n + 2` blinding variables, Rust `max(n + 2, 5)` [R `PiopZkSoundMain.lean` header; `GROUNDING.md` "hiding verifier has a concrete difference"].
- **Cross-family bridge with no instance:** `SlabPiopCompilation` (L6) asserts that an Fp61 `SatEval` assignment decodes to a `GF(2^64)` slab table. It is consumed by a panzk Bushel theorem and constructed nowhere.

### 3.3 Other chains (details in the appendices)

- **panzk sem_vm:** `compile_refines` → `book_sound` → `books_sound` is closed in Lean under `hExec`/`hArena`/`hHash`/`FieldSat`. The verifier-to-link-facts step, the word-coprocessor-to-`hsat` step and the field-coprocessor-to-PCS step are missing. Lean emits `SVB5`/`SVE1`/`WPRG` bytes, but Rust has no byte check against them (V2-12) (Appendix B §C).
- **panzk Pancake/HOL4:** article → `pan_evaluate_port` closes in substance. `emitted_*` does not compose with the HOL4 bridge, and verifier ⇒ `Sat` is missing (Appendix B §C).
- **qsag:** Lean-model QROM soundness is closed up to `hRoots`/`hMerkle`. The Fiat-Shamir transform modelled (10,544-bit oracle, Lehmer sampler) is not the one shipped (400-bit sponge, redraw). The Aeneas-verified Rust is arithmetic, decoders and one-line checks; the one extracted whole verifier is off the production path (Appendix C §C, E1–E2).
- **hfhss:** per-check counts with errors fixed independently of keys. Nothing composes them over a run (Appendix C E3).
- **Spec/dreggference:** models with deployed constants passed as arguments. There are twin court theorems with different hypotheses, and no link from `zkPoolSpend` to any proof-system soundness (Appendix D §C).
- **WHIR proximity:** discharged downstream in lean-arklib/lean-real, cited upstream in docstrings, never imported (Appendix D §C1).

### 3.4 Protocols that run in Rust with no Lean soundness model [I unless tagged]

- The Keccak GKR (`crates/dsig-keccak-gkr`). `KeccakRmfe` proves the packing identity only [R]. The wots-wiring Keccak relation has no Lean statement (Appendix A §B).
- The `zk_pcs::verify` hiding BaseFold soundness (Lean has only its simulator) [R `Batch.lean:1832-1838`].
- The BinPcs Merkle/query phase (abstract `baseFoldAccepts`) [R].
- The `Conventional128` target: "No Lean statement covers it" [R `crates/dsig-binfield/src/pcs.rs:89`].

---

## 4. The gates

### 4.1 `scripts/check_lean_spec_lock.py --check` (source gates; `scripts/lean_spec_locks.json`)

1. **Spec locks.** SHA-256 of 22 files [R JSON]:
   - 13 in dsig-v2: `ConcreteSecurity/BinPcsPlan`, `BinPcsShipped`, `Piop/KeccakRmfe`, `Piop/PointerLink{Batch,BinExt,Mirror,Parts,Rust,Sound,Zk}`, `Spine/{ClaimBatch,Tiling,WiringBlocks}`;
   - 8 in panzk: `Bushel/{CommonsMindModel,IdealVatWorld,PrefixUmem,RefinementContract,UmemPcm}`, `Zkvm/{ExecLookup,SemVmFuelDescent,SemVmRefine}`;
   - 1 in veil: `veil/CommonsMind.lean`.
   - **Present state:** I recomputed the hashes by reading the files. **`dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` does not match its lock.** It was changed in `144f3c50` (HEAD) without a re-lock, so `--check` fails at HEAD [R]. The other 21 match.
   - **Not locked:**
     - the opening model `Spine/Batch.lean` (where the named hypothesis lives, and which is being rewritten now);
     - `ConcreteSecurity/BinPcsAffine.lean` (new) and `Whir.lean` (all WHIR named hypotheses);
     - `Spine/Circuit.lean`, `Ir/UnifiedSatAndDcbor.lean` (`Sat`);
     - every Emit soundness file;
     - every hfhss, qsag, Spec or dreggference file.
2. **Anticheat token scan.**
   - Roots: `panzk/lean`, `dsig-v2/lean`, `hfhss/lean`, `dreggference/lean`, `qsag/lean`, `lean/Spec`, `veil`.
   - Tokens: `sorry admit axiom native_decide unsafe implemented_by @[extern]`, with comments and strings stripped.
   - 4 baselined exceptions: the qsag challenge file's 132 `sorry`; a hypothesis named `admit`; one `unsafe` and one `implemented_by` in `Dsig/ConcreteSecurity/Audit.lean`.
   - **Not scanned:** `dsig-v2/lean-arklib`, `dsig-v2/lean-real`, `qsag/aeneas/*`, and `lean/*.lean` outside `lean/Spec` [R].
   - It does not detect `opaque` [R token list].
3. **Protected constructions.** 23 research files must stay on disk and stay declared (not Lean-specific).

### 4.2 `--axioms` (`scripts/lean_axiom_gate/AxiomGate.lean`)

- **How it works.** It imports the root module and checks every theorem owned by the package prefix against ⊆ {propext, Classical.choice, Quot.sound}, reading the olean `exportedAxiomsExt` table. It needs built oleans, so it is not part of `--check` [R]. The roots are `PanZk`, `Dsig`, `Hfhss`, `Dreggference`, `Qsag`, `Spec`, and `CommonsMind` (veil).
- **Blind spot: modules outside the root's import closure.** The lakefile globs (`Dsig.+`, `PanZk.+`) build them, but the gate never sees them. Computed from the import graph by script:
  - **dsig-v2:** 29 of 374 modules: all 22 `Dsig.Horn.*` (incl. `hornDescriptor_sound`, `linearDescriptor_sound`), `Dsig.Compiler.Coeffects`, **`Dsig.Piop.KeccakRmfe`** (changed 2026-12-11, spec-locked, and carrying no `#assert_std_axioms` of its own), and the `PiopKat*`/`PiopZkKat*`/`PiopZkFs` KAT modules.
  - **panzk:** 10 of 264: `Compile.AngelicCert`, `Compile.EmitTooth`, `OpenTheory.Link`, `OpenTheory.LinkTooth`, `Pancake.CompileProof.Tooth`, four `Passkey.*` vector/descriptor modules and `Bushel.SurfaceSyntax`.
  - **hfhss, qsag, Spec:** 0.
  - (My script follows `import` lines transitively. Appendix B counts 82 modules "reached only by the glob" by direct import; that is direct, not transitive.)
- **Toolchain split.** lean-arklib (v4.33.1) and lean-real are not roots and are built by nothing (Appendix D §D, E6). veil has 0 theorems, so its axiom root is empty, and its SMT- and model-check results are outside any kernel check (Appendix D E5).

### 4.3 `#assert_std_axioms` (`dsig-v2/lean/Dsig/Tactics/StdAxioms.lean`)

- **What it does.** It is a per-name subset check against {propext, Classical.choice, Quot.sound}, with self-tests that a custom axiom and the `native_decide` auxiliary axiom are rejected [R `:60-80`].
- **Usage counts** [R grep]:

  | tree | `#assert_std_axioms` | other axiom checks |
  |---|---|---|
  | dsig-v2/lean | 83 | |
  | panzk/lean | 267 | |
  | hfhss/lean | 640 | |
  | lean/Spec | 66 | |
  | dreggference/lean | 30 | |
  | qsag | 0 | its own `AuditAxioms` (stricter, no `Classical.choice`) and 227 `#print axioms` |
  | lean-arklib | 0 | 10 exact `#guard_msgs` `#print axioms` pins |

- **What it covers.** Only the names listed. It is complementary to the root-closure gate, and in modules outside the closure (Horn, KeccakRmfe) it is the only axiom check, where present at all.
- **What it does not cover:**
  - hypotheses, which are the subject of this ledger;
  - vacuity. `Dsig.Tactics.AxiomAudit`'s `#audit_iacr_theorem` adds a syntactic `P → P` / `True` / `False` check, and it would pass every `Collision H ∨ P` theorem (Appendix A §D).
  - evaluated KATs. `dsig-kats` runs only under `--kats` and is not a default lake target (Appendix A §D).

### 4.4 Other gates in the trees

- `#concrete_security_audit` (`Dsig/ConcreteSecurity/Audit.lean`) lists each theorem's named hypotheses by the docstring convention `**Named hypothesis`. Only 9 files in the whole repo used that convention (Whir 10, CircleP256 4, JointP256 3 (deleted with the linked `F_p` P-256 descriptor, b606afdc2), HashSig 3, lean-real 3, Batch 1, qsag EllipticCurves 1). **Most of the hypotheses in §2 and the appendices are not marked** (`contract`, `SlabPiopCompilation`, `hExec`, `hRoots`, `hUnforgeable`, `merkleCollision`), so the audit does not list them [R grep].
- `dsig-emit --check` compares emitted descriptor bytes (Appendix A §C1).
- The qsag comparator manifests replay the challenge statements (Appendix C §D).

---

## 5. Observations (ranked)

**O1. The BinPcs opening is mid-rewrite, and both the commit and the working tree are inconsistent** [R/I].

- **HEAD `144f3c50`.** `BinPcsShipped.lean` has 10-field rows and an "under `[CWYZ26]`" docstring. But the committed `BinPcsPlan.Row` has 7 fields and `Row.OpeningSound` still states BCIKS20. So HEAD would not elaborate [I], and its spec-lock hash is stale (verified).
- **On disk.** `Batch.lean` (uncommitted) states the CWYZ26 model, and `BinPcsBridge`, `BinPcsPlan`, `SheetpanIvcBridge` and panzk `SheetpanStepSound` still use the deleted names (`SheetpanIvcBridge` and `SheetpanStepSound` since ported).
- **Missing proof.** Under either version, the proximity statement the opening rests on (L1/L1′) is a hypothesis whose only witness is a query phase that rejects everything. The new one is CWYZ26 Lemma 3.2 + Thm 4.10 on `GF(2^64)`-subspace codes, a preprint (arXiv 2611.15128). No Lean development proves it, and lean-arklib's discharges are for prime-field RS codes.

**O2. The deployed binary pipeline is three theorems that do not compose** [R grep].

- The three are the coprocessor sum-checks, `claim_batch_sound` (with tiling) and `binPcs_opening_sound`.
- `contract` is a hypothesis everywhere it appears, and the claim-batch/tiling results have no consumer.
- `slab_unsat_opening_bound` composes with the idealised `spine_sound`, not with the BinPcs model.
- **Highest-leverage statement to add:** "the batch verifier and `binPcsVerifyAt` accept a false linear claim on ≤ ε of the joint coins".

**O3. Several "binding or collision" conclusions are true of nothing in particular.**

- `Collision H := ∃ a b, a ≠ b ∧ H a = H b` over an infinite domain holds for every `H` (`Policy/StatefulGuardrail.lean:697-700`, verified). So `guardrailChain_sound`, `guardrailTurnExt5_merkle_inductive_step`, `commitment_binding`, `membraneCommitment_binding` (Appendix A E1), and in Spec/dreggference `merkle_opening_binding_or_collision`, `honest_worker_framing_immunity` and `honest_miner_never_slashed` (Appendix D E1) are provable without their hypotheses.
- The AxiomAudit "vacuity: clean" check passes them.
- The extractor forms elsewhere in the repo are the model to follow: `extractTranscriptCollision`, `extractDeltaTick`, `bFrame`, `ConcreteCollision`.

**O4. The Fp61 PIOP chain also has a missing middle link.**

- The descriptor `Sat` theorems never cite `piop_sound`. `piop_sound` assumes an ideal PCS, and WHIR's numbers are arithmetic over free `U.rbr`.
- GROUNDING L2 says PIOP soundness is kernel-checked, while `sha256_circuit.rs:13-16` says it is not mechanised. Both are true of different links, and neither says which.

**O5. Hypotheses that are never instantiated or only trivially satisfiable:**

- `SlabPiopCompilation` (no instance; cross-family);
- `CWYZ26_AffineBaseFoldSound` and `BCIKS20_UniqueDecodingBaseFoldSound` (only the reject-all witness);
- `contract` (only `True` would do);
- `PrimeModSpec` (never built, Appendix D E8);
- `HidingCarriers` (no instance, Appendix B E-6);
- `hNodeCF` / `hInj` (satisfiable only by non-compressing hashes, Appendix A/D).

**O6. Fiat-Shamir is treated unevenly.**

- WHIR names `CDHZ25_QromEnvelope` as a hypothesis.
- BinPcs applies the same envelope as a definition, so its "128-bit" rows carry no binder for the QROM step.
- qsag models a different FS transform from the one Rust ships (Appendix C E1).

**O7. The gates leave gaps around the newest work.**

- `Batch.lean`, `BinPcsAffine.lean`, `Whir.lean`, `Circuit.lean`, `Sat` and the Emit soundness files are not spec-locked.
- `KeccakRmfe` (changed today) is outside the axiom gate's closure and asserts no axioms itself.
- lean-arklib and lean-real, the only places WHIR proximity is discharged, are in no gate and are likely unbuildable on the toolchain dsig moved to on 2026-12-10.
- The named-hypothesis docstring convention covers about 25 of the 100+ hypothesis binders this ledger lists.

**O8. theorem-chain.md (2026-11-29) is stale in both directions.**

- **Closed since then:**
  - #4/#5: binary opening soundness now exists as a model.
  - #9: ML-DSA Keccak derived from `Sat`.
  - #11: `RowSat` hoisted into dsig-v2.
  - #12: 242 `sat` KAT lines, not 11.
  - #14/#15: Lemma 4.4 and `hring` discharged, and `spine_simulator` composes the whole spine view.
  - #20/#21: qsag `SeededScheduleCert` constructed for tags 16–19.
  - Claim 1 rows 1–2: HOL4 article vendored and `pan_evaluate_port` proved.
- **New since then:** the cross-family `SlabPiopCompilation` hypothesis, the CWYZ26 named hypothesis, the vacuous `Collision ∨` family (some predate the audit but are unflagged there), and the HEAD spec-lock failure.
- **Line numbers have moved** throughout; the names are stable. Per tree: Appendix A E3–E5, Appendix B E-2, Appendix C E5, Appendix D (cross-check).

---


# Appendix A: dsig-v2/lean descriptor and compiler half (Emit, Compiler, Ir, Hypergraph, Horn, DarkCoord, Policy, ...)

Helper reader output, reproduced whole (`dsig-emit.md`); headings demoted two levels. Section letters A-E inside are that reader's own (headline, ledger, composition, gates, observations).

### Ledger: dsig-v2 descriptor/compiler half (Emit, Compiler, Ir, Hypergraph, Horn, DarkCoord, ...)

Read-only survey, 2026-12-11, HEAD 95298427. Root: `/Users/ember/dev/dregg-winter-workshop/dsig-v2/lean`.
All paths are relative to that root unless they start with `crates/` (= `dsig-v2/crates/`) or `notes/`.

**Coverage.** 233 `.lean` files, ~152.8K lines: Emit 91 files/44.4K lines, Compiler 35/35.0K, Hypergraph 25/12.6K,
DarkCoord 17/12.7K, Automata 6/8.5K, Horn 22/6.6K, Certs 2/5.9K, Ir 7/4.3K, Kripke 3/4.1K, Category 4/3.7K,
Logic 2/3.6K, Coalgebra 3/2.9K, Policy 5/2.6K, CallTree 1/2.0K, Datalog 4/1.5K, Rewrite 2/1.1K,
CertCheckers 3/0.8K, Incremental 1/0.3K. There are also 6 root exes (Main, KatMain, SatCheck, WiringKat, HgEmit,
Dsigc; ~2.0K lines).
- **Read in full or in large parts:** the `Sat`/`SatEval`/`SatAt` definitions (Ir/*), Main.lean, KatMain.lean,
  SatCheck.lean (header), GROUNDING.md, and notes/theorem-chain.md lines 446-713.
- **Read as statement and docstring:** every realcrypto, guardrail and NFA headline theorem, Compiler/SlabPiopSound,
  Compiler/RegionDescriptor/{Compile,WordCompile}, Hypergraph/WeldSound, the DarkCoord collision-hypothesis files,
  Incremental/DeltaLogUp and Compiler/FutamuraWordMembrane (collision parts).
- **Grep and signature only:** everything else.
- **Rust touched:** only to check the links the Lean docstrings name.

#### A. Headline theorems

`Sat d pub w` (Ir/UnifiedSatAndDcbor.lean:671) is the conjunction of four clause families: poly gates, LogUp pulls,
LinMem buses and before-bounds, all over Fp61 (p61 = 2287828610704211969, not 2^61-1). **[R]**

`Sat` ignores three of the descriptor's eight fields **[R]** (UnifiedSatAndDcbor.lean:211-225):
- `keccakCalls`.
- `evalChecks`. The relation for these is `SatEval := Sat ∧ ∀ c ∈ evalChecks, evalCheckSat` (Ir/EvalCheck.lean:73).
  `evalCheckSat` is the identity coefficient by coefficient, not its value at a point.
- `secondPhase`. The relation is `SatAt d pub pub2 w1 w2 c := Sat d (phaseMerge …) (phaseMerge …)`
  (Ir/SecondPhase.lean:77).

Other facts about `Sat` **[R]**:
- `checkSatBool_iff_sat` (:677) makes `Sat` decidable.
- `checkSatBool_eq_fast` (Ir/SatFast.lean:302) is an `@[csimp]` *equality* `checkSatBool = checkSatBoolFast`, proved
  through per-clause lemmas (`polyGateSatFast_eq`, `logupPullSatFast_eq`, …). Compiled code therefore runs the
  hash-map checker with no trust gap. It does not add a `native_decide`-style axiom; it changes what the compiler
  emits.

| Theorem | file:line | Plain reading | Non-trivial hypotheses |
|---|---|---|---|
| `sha256Compress_sound_block` | Emit/Sha256CompressSound.lean:291 | Sat + public `hin`/`hout` on row 64 ⇒ `sha256Compress hin (block pub wit) = hout` (FIPS 180-4 compression; the block is read off the witness rows 0-15). | `hpubIn`, `hpubOut`: the public cells hold the words. |
| `sha256Compress_sound` | :317 | `∃ m, sha256Compress hin m = hout`. | Same. **Existential, nearly content-free alone** (most (hin,hout) pairs have a preimage); its docstring says so and points to `_block`. |
| `mlDsa65K_sound_witness` (pinned `mldsa65_verify` = `mlDsa65DescriptorK`, Emit/MlDsa/KeccakF.lean:191-192) | Emit/MlDsa65KSound.lean:25 | `Sat mlDsa65DescriptorK` + public A_hat/t1/mu ⇒ `verifyDecoded 2 aHat t1 mu (ctildeOf) (zOf) (hintOf) = true` (FIPS 204 Alg. 8 steps after decode/ExpandA/μ; SampleInBall reads 2 SHAKE256 blocks). | `PublicAHat`, `PublicT1`, `PublicMu` (MlDsa65Sound.lean:20-30): the public columns hold the values, coefficient-bounded. **No Keccak hypothesis** (see B). |
| `mlDsa65_sound_witness` | Emit/MlDsa65Sound.lean:254 | Same conclusion for the base descriptor `mlDsa65Descriptor`. | The above, plus `hkeccak : KeccakPermutationRelation` (MlDsa/SoundSponge.lean:31). |
| `mlDsa65Residue_sound_witness` | Emit/MlDsa65ResidueSound.lean:316 | **`SatEval`** of `mldsa65_residue` + public A, aHat, t1, mu ⇒ same `verifyDecoded 2 … = true`. | `PublicAResidue`, `PublicT1Residue`, `PublicMu`. |
| `p256Ecdsa_sound` | Emit/P256EcdsaSound.lean:340 | Sat + public limbs of (qx,qy,e) ⇒ `ecdsaP256Verify (qx,qy) e (sigR pub w) (sigS pub w) = true`. The named signature is the witness's (r = xc mod n, s = committed s mod n). | `hqx`, `hqy`, `he` `< 2^256`; `hpec`, `hpkey`, `hpfin`: limb cells (`PubNum`, P256/ModMul.lean:279). `ECfg.WF`/`Pre` discharged by `decide +kernel` (:300-335). |
| `p256EcdsaA_sound`, `p256EcdsaAShared_sound` | Emit/P256EcdsaASound.lean:68, :129 | Same conclusion; byte limbs, key only on `key` row 0. | `hpkey`, `hpfin`. |
| `aes128GcmDescriptor_sound_key` | Emit/Aes128GcmSound.lean:368 | Sat + public iv, GHASH input of (aad,ct), tag ⇒ `aes128GcmTag (keyOf m pub w) iv aad ct = tag` (FIPS 197 + SP 800-38D, 96-bit IV, tag only). `_open_key` (:379) gives decryption to `gctr key iv ct`. | `IvEncoded`, `XbEncoded`, `TagEncoded`; length/byte bounds; 1 ≤ m ≤ 2^20. Plain `_sound` (:388) is the `∃ key` corollary. |
| `aes128GcmPtDescriptor_sound_key` | Emit/Aes128GcmPtGctr.lean:204 | Adds: committed plaintext `ptOf … = gctr key iv ct`, and disclosed bytes match. | Adds `CtrIvEncoded`, `CtEncoded`, `DiscEncoded`. |
| `compileNfaAbsenceDescriptor_sound` | Emit/CertDescriptorsSound.lean:2538 | Sat ⇒ `nfaWordCommit logRows (nfaWord w) (nfaSalt w) = nfaPubCommit pub` ∧ `¬ A.Lang (nfaWord w)`. Instances `nfaKthFromEnd_sound` :2585, `nfaAkia_sound` :2590. | `hRows`, `hσ`, `hSize` (field-size side conditions). Binding of the Poseidon2 commitment is **not** a hypothesis: it is an unstated computational assumption (B). |
| `guardrailTurn_sound` / `guardrailTurn_step` | Emit/GuardrailTurnSound.lean:411 / :555 | Sat of v1 `guardrail_turn` ⇒ `TurnRel` / one integer `step` that preserves `Inv`. | `hαF`, `hαS`, `ToolOneHot`; `_step` adds `hP`, `hscore`, `hcost`, `hS : (decodeState w).Inv`. |
| `genesisDescriptor_sound` | :2310 | Sat of `guardrail_genesis` ⇒ genesis state `Inv`, c0 = commitment, pk = depositKey. | `hcap`. |
| `guardrailChain_sound` | :2620 | `Collision poseidonHash ∨ (genesis facts ∧ ∃ trajectory, ChainSteps …)` over a list of v1 turns. | `hgen`, `hchain : ChainCommits`. **Vacuous as a Prop** (E1). |
| `guardrailTurnExt5Descriptor_sound` (the shipped turn: crates/dsig-agg/src/guardrail_envelope.rs:51 includes `guardrail_turn_ext5.dsig.cbor`) | :4018 | Sat ⇒ `step` succeeds, S'.Inv, tier, cold/nul/cnew/slope/tag equal their Poseidon2 values, and `GuardrailMerklePath`. | `hP`, `hscore`, `hcost`, `htool`, **`hS : (decodeState w).Inv`**, which the verifier cannot check. |
| `guardrailTurnExt5_merkle_inductive_step` | :4046 | Removes `hS`: `Collision poseidonHash ∨ (leaf = entries[idx], Inv, step …)`. | `hEntries : ∀ p ∈ entries, p.1.Inv` (all 2^20 accumulator leaves satisfy `Inv`), `hroot`. **Vacuous as a Prop** (E1). |
| `compileRegion_sound` / `compileRegionW_sound` | Compiler/RegionDescriptor/Compile.lean:71 / WordCompile.lean:752 | For a word region, Sat of `compileRegion r` with statement (ins, outs) ⇒ `outs = r.eval ins`. Functional, no existential. Paired `_complete` (:79) and `_valid`. | `hr : r.IsWord`/`WordBackendOk`; `regionCost r ≤ 2^24`; `ins`/`outs < 2^64`. |
| `lowerTop_sound` | Hypergraph/WeldSound.lean:1572 | The lowered weld netlist's holding assignment carries `Region.eval r xs` on its outputs. | `PubOk`; the carry to `c.hg` goes "behind the mirror of `Region::check`" (:20-23). |
| `slabSpine_sound`, `slabClaimsHold_implies_slabCircuitSat` | Compiler/SlabPiopSound.lean:627, :583 | Coprocessor relations ⇒ `SlabCircuit.Sat` of the trace read from the bit table. | `hP : P.Lowers c` (a hand model of the Rust lowering), **`contract`** (each coprocessor's sumcheck soundness). |
| `compileDatalogDescriptor_sound`, `hornDescriptor_sound`, `compileStratDescriptor_sound`, `compilePolicy_sound` | Emit/DatalogSound.lean:632, Horn/Basic.lean:111, Emit/StratSound.lean:893, Policy/AgentPolicySound.lean:147 | Sat ⇒ `Derives prog (edbFacts pub) (goalFact pub)` / perfect model holds / policy permits. EDB and goal are public, so the statements have content. | `hwf`, `hstrat`, `hok` (decidable well-formedness flags). |
| `compileWotsMerkleWiringDescriptor_sound`, `wiringStmt_sound`, `deriveWiring_sound` | Emit/WotsMerkleWiring.lean:245, WotsMerkleWiringStmt.lean:688, WotsMerkleWiringDerive.lean:346 | Sat ⇒ exact digest/sponge copies and boundary bits. New since 11-29: the aggregate's statement-to-equations derivation is modelled (`deriveWiring`) and composed (`wiringStmt_sound` builds a witness satisfying the descriptor). | `DigestDestinationUnique`/`SpongeDestinationUnique` (discharged inside `wiringStmt_sound`); `PermInfoHolds` (the boundary table satisfies the derived equations, i.e. Rust's sumcheck relation). |
| `compileClearingR1cs_sound` | DarkCoord/ClearingR1csEmit.lean:465 | `evalR1csTape (compileClearingR1cs …) w = true` ⇒ `ClearingSpec`. This uses a **second IR** (R1CS tape), not `CanonicalDescriptor`. | `numOrders * 65536 < p61`, `numTicks ≤ 65536`. |
| `batchR_sound` | DarkCoord/FbaBatchSound.lean:1349 | Batch auction tape ⇒ `BatchSpec` (ranking, volume = min(supply, demand) and max over ticks, lowest clearing tick). | `FbaStmt.Canon`. |

Other `_sound` theorems seen by signature only:
- In Emit/Relations.lean: dfa routing :476, kripke box :862, mu-rank :1343, detVPA :1592, umem :2412, hedge tree
  :2774/:3096, keccakCalls :3261 (booleanity only), cbor tree aut :3320, policy :3370.
- Farkas, LP bound, tropical dual, Buchi progress (CertDescriptorsSound.lean:2809), CallTree
  (`callTreeJson_sound` CallTree.lean:1605), Horn CTL/νCTL/CFG/egraph/parity/linear, Kripke `verifyKripkeCert_sound`
  ModalFixpoint.lean:1862, `emitWfsDualRankCircuit_sound` Logic/WfsDualRank.lean:2160, and RankedReasons GL/WFS
  (Certs/RankedReasonsZk.lean:855, :1282).

#### B. Assumption ledger

No `axiom`, `sorry`, `admit`, `opaque`, `implemented_by` or `@[extern]` appears anywhere in the 233 files or the 6
root exes (grep across all of them returned only prose hits). **[R]** There are no `native_decide` either. There
are 272 `decide +kernel`. **[R]**

| Name | Where | Says | Consumed by | Discharged? | Satisfiable? |
|---|---|---|---|---|---|
| `KeccakPermutationRelation` | Emit/MlDsa/SoundSponge.lean:31 | Each of 9 `kout` instances is Keccak-f[1600] of its `kin` instance. | `mlDsa65_sound_witness` and its lemmas. | **Yes.** `KF.keccakPermutationRelation_of_sat` (MlDsa/KeccakFSound.lean:565) derives it from `Sat` of the pinned `mlDsa65DescriptorK`, which has Keccak-f tables in-circuit; it is used in `mlDsa65K_sound_witness` and `mlDsa65Residue_sound_witness`. **[R]** | Yes, by evaluation. `crates/dsig-satkat/kat/realcrypto.txt` has `sat mldsa65_verify honest 1` (Lean `checkSatBool` on Rust-built columns). **[R]** |
| `PublicAHat` / `PublicT1` / `PublicMu` | MlDsa65Sound.lean:20-30 | The public columns hold A_hat, t1 and the bits of μ. | All ML-DSA theorems. | Rust side. The docstring says `MlDsaCircuit::verify_message` computes ExpandA(ρ) and μ = H(H(pk)‖M′), and `Statement::with_a_hat` refuses a non-ExpandA A_hat (MlDsa65Sound.lean:243-252). I did not re-read that Rust. **[R doc]** | Yes (the honest KAT). |
| SampleInBall prefix ("when 2 blocks suffice the result is FIPS") | MlDsa/Spec.lean:11-13; MlDsa65Sound.lean:237 | The bounded-prefix spec equals unbounded FIPS 204 when it does not exhaust; it fails with probability < 2^-345. | Reading `verifyDecoded 2` as FIPS. | **Docstring only, no theorem.** The direction is sound (exhaustion rejects). **[R]** | — |
| `PubNum` limb hypotheses (`hpec`, `hpkey`, `hpfin`) | P256EcdsaSound.lean:340 | Public limbs encode qx, qy, e. | P-256 theorems. | Rust `public_inputs` (theorem-chain Link 5). Not re-checked. | Yes. |
| P-256 group law / order-n key validation | P256/Spec.lean:8-20 | The spec is one Shamir-ladder evaluation order on affine `pointAdd`. | Reading `ecdsaP256Verify` as FIPS 186-5. | **Proved** in `dsig-v2/lean-real` (Mathlib): `DsigReal.Weierstrass` makes the affine `pointAdd` Mathlib's group law and `shamir` equal `u1•G + u2•Q`; every point of P-256 is killed by `n` (`nsmul_eq_zero`, kernel certificates `Dsig/Curves/P256Order.lean`); `DsigReal.P256Group.groupLaw` is the circuit's group-law step, secp256k1 likewise. Inside Mathlib-free projects it stays the named hypothesis `GroupLaw`. | — |
| `IvEncoded`/`XbEncoded`/`TagEncoded` (+ `CtrIvEncoded`, `CtEncoded`, `DiscEncoded`) | Aes128GcmSound.lean, Aes128GcmPtGctr.lean | Public cells encode iv, GHASH input, tag, ct, disclosures. | AES theorems. | Rust `public_inputs` computes `ghash_input` itself (theorem-chain Link 6). Not re-checked. | Yes (honest KAT lines in realcrypto.txt). |
| Poseidon2-over-p61 binding/hiding of `nfaWordCommit` | Emit/CertDescriptors.lean:144-157 ("Hiding + binding … 244 bits") | The commitment determines the word. | The meaning of `compileNfaAbsenceDescriptor_sound` ("this document has no match"). | **Not stated as a hypothesis anywhere.** The theorem's conclusion is an equation `commit(word, salt) = pubCommit`; that only one word opens a commitment is an implicit computational assumption on a custom-prime Poseidon2 (parameter security not analysed in Lean). **[R]/[I]** | — |
| `Collision H` / `Collision poseidonHash` | Policy/StatefulGuardrail.lean:700 (`Hash := List Fp61 → Limbs4`, :697) | "Some two distinct lists hash equal." It appears as the left disjunct of `commitment_binding` :781, `nullifier_binding` :789, `rollback_reveals_committed_secret` :865, `judge_slash_is_committed_secret` :912, the ledger theorem :1044, and of the GuardrailTurnSound theorems at :2122, :2213, :2467, :2486, :2525, :2595, :2624, :3995, :4055, :4098. | Guardrail chain, Merkle and rollback soundness. | **The disjunct is provably TRUE for every `H`.** `List Fp61` is infinite and `Limbs4` (4 × Fp61, Policy/StatefulGuardrail.lean:57) is finite. Concretely for `poseidonHash` (GuardrailTurnSound.lean:647), which reads inputs by `getD i zero`: `[]` and `[Fp61.zero]` hash equal. **[R] def; [I] consequence, not built.** | Every `Collision H ∨ P` statement is a theorem with no content (E1). |
| `HasHashCollision H := Nonempty (Digest50.Collision H)` | Compiler/FutamuraWordMembrane.lean:1662 (`H : List UInt8 → BitVec 400`) | The same pattern. | `membraneCommitment_binding` :1798, `membraneFill_verified_sound` :1915, FutamuraSlabEmit.lean:23. | **True for every `H`** (infinite domain, finite `Digest50` = `BitVec 400`, Digest50.lean:31). The docstring says "constructively exhibit an explicit Collision", but `Nonempty … ∨` is a `Prop` and erases it. **[R]/[I]** | Vacuous (E1). |
| `hEntries : ∀ p ∈ entries, p.1.Inv` with `hroot` | GuardrailTurnSound.lean:4046 | Every one of the 2^20 committed accumulator leaves satisfies `State.Inv`. | `guardrailTurnExt5_merkle_inductive_step`. | Not by anything a verifier checks. No ext5 chain-from-genesis theorem exists: `guardrailChain_sound` is over the **v1** `TurnBundle.sat : Sat guardrailTurnDescriptor` (:2561), not `guardrail_turn_ext5`. **[R]** | — |
| `hS : (decodeState w).Inv` | GuardrailTurnSound.lean:555, :4018 | The predecessor state is in range. | `guardrailTurn_step`, `guardrailTurnExt5Descriptor_sound`. | Only via the Merkle/chain theorems above, which are vacuous as Props. | — |
| `hInj : ∀ u v : Node, hash u = hash v → u = v` | Incremental/DeltaLogUp.lean:292 | The tree hash is injective. | `deltaTick_ideal_sound`. | Not discharged. `WideAnchor` is `List UInt64` (Piop/Ir.lean:426), so the hypothesis is satisfiable, but **only by a non-compressing hash**: no fixed-width TurboSHAKE satisfies it. The real content is the Type-valued `extractDeltaTick` (:253), which returns a `ConcreteCollision`. **[R]** | Satisfiable, not by any real hash. |
| `¬ HasHashCollision H trace` (trace-local) | DarkCoord/DarkMechanismAndOpt.lean:117, :129; DarkCoord/CollabProverPrivacy.lean:204, :221 | No collision among the specific observed inputs. | `port_join_ideal`, `view_comparison_catches_single_deviator`, … | No; it is an explicit per-run assumption. The authors note the pigeonhole problem (CollabProverPrivacy.lean:200-203). **[R]** | Yes (a satisfiable, meaningful form). |
| `contract` (per-coprocessor sumcheck soundness) | Compiler/SlabPiopSound.lean:630, :647 | A coprocessor's claims holding on the table give its relation. | `slabSpine_sound`, `slab_unsat_opening_bound`. | Not in this file ("not proved here", :20-24). Same shape as `Dsig.Spine.spine_sound` (surveyor's tree). **[R]** | — |
| `SlabPlan.Lowers` / `planWiring` | SlabPiopSound.lean:206; doc :15-19 | A model of the Rust `LoadedSlabCircuit::from_slbc_bytes`/`plan`. | Slab theorems. | "Written by reading the Rust; no theorem relates them to the Rust code", "by inspection". **[R]** | — |
| "mirror of `Region::check`" | Hypergraph/WeldSound.lean:20-23 (WeldCheck.lean) | The Lean check equals the Rust check. | `lowerChecked_sound`. | Hand mirror; M11 open (hint table, pinned emission, Rust switch). **[R]** | — |
| `TreeEmbeddedIn`/`SubtreeValidOn` | Emit/Relations.lean:3096 | The public node tables embed a tree. | `compileHedgeTreeAutDescriptor_tree_sound`. | theorem-chain: no Rust verifier checks it; the consumer is test-only. Not re-checked. | Yes (Relations.lean `treeaut embedded true tree accepts`). |
| `PermInfoHolds tin tout (infos p)` | WotsMerkleWiringStmt.lean:688 | The boundary table satisfies the equations Rust proves by its own GF(2) sumcheck. | `wiringStmt_sound`. | The sumcheck soundness for those equations is not in this tree. The derivation is tied to Rust by a differential KAT (`crates/dsig-agg/tests/kat/wiring_derive.txt`, WotsMerkleWiringDerive.lean:13-16). **[R]** | — |
| Keccak relation for `wots_merkle_wiring` | WotsMerkleWiring.lean:10-11 ("discharged by the emitted keccak24 GKR obligation") | kout = Keccak-f(kin). | Wiring meaning. | **No Lean statement**: the only Lean files mentioning `keccakCalls` outside Emit are Ir/* and Piop/*, and Piop/PiopSoundSat.lean:15 calls them "the caller's obligations". Rust: `verify_zk_closed` errors on any leftover obligation (crates/dsig-piop/src/zk.rs:216-222). **[R]** | — |

#### C. Composition

1. **Descriptor to emitted bytes: closed.** Each emitted name maps to the same Lean constant the theorem names:
   - Main.lean:208-219 emits `mldsa65_verify` = `mlDsa65DescriptorK` (MlDsa/KeccakF.lean:192) and `p256_*`
     (P256EcdsaDescriptor.lean:23-29). **[R]**
   - Main.lean `descriptorArtifact` (Main.lean:94-112) re-runs `validateDescriptor`, `validateEvalChecks` and
     `validateSecondPhase`, then checks the canonical CBOR, the decode round trip and the pin. **[R]**
   - `dsig-emit --check` now runs in 40 s (commit 56c65414; it was killed at 600 s on 11-29). **[R git log]**
2. **Lean `Sat` to Rust interpreter: tested, much wider than on 11-29.** `dsig-satcheck` (SatCheck.lean) evaluates
   `checkSatBool` on Rust-written columns and reports the failing clauses plus a weakened-descriptor pin. The KAT
   files in `crates/dsig-satkat/kat/` hold 242 `sat` lines **[R]**:

   | file | lines | covers |
   |---|---|---|
   | realcrypto.txt | 57 | sha256, all AES variants, p256 ×4, mldsa65_verify |
   | certs.txt | 90 | NFA, Horn, datalog, strat, LP, Farkas, … |
   | agg.txt | 52 | guardrail ×3, wots + mutants |
   | piop.txt | 33 | the piop fixtures |
   | calltree.txt | 10 | calltree |

   theorem-chain's "11 sat lines, piop only" is stale. The eval-check and phase-2 descriptors (`mldsa65_residue`,
   `eval_product`, `phase2_parity`) are covered only by Rust protocol tests (`protocol-tests.tsv`, 3 rows since
   the linked `F_p` P-256 rows were retired in b606afdc2), with no Lean `SatEval` verdicts. **[R]** This is still testing, not a
   refinement theorem (GROUNDING.md "A general refinement theorem remains open").
3. **Verifier accepts ⇒ `Sat`: no descriptor theorem composes with it.** `Dsig.Piop.Verifier.piop_sound`
   (Piop/PiopSoundSat.lean:1306, surveyor's tree) bounds accepting runs when `¬ Sat d pub C` over ideal oracles, and
   `piop_sound_phase2` covers `SatAt`.
   - No file in Emit cites `piop_sound`. The only users in my tree are Compiler/SlabPiopSound and the Ir docstrings.
     So "sha256 verifier accepts ⇒ FIPS relation w.h.p." exists only as two separate theorems with no connecting
     statement. **[R grep]**
   - The Rust docstring still says the PIOP soundness "is not mechanised in Lean" (crates/dsig-realcrypto/src/sha256_circuit.rs:13-16).
     That conflicts with GROUNDING L2, which claims `PiopSound`. The surveyor should settle which Rust
     `verify_zk_closed` path `piop_sound` models.
   - No statement links `SatEval` (eval checks at a random point) or the WHIR/PCS layer to the descriptor theorems
     either.
4. **ML-DSA chain: closed in Lean.** Sat(K) gives `sat_base` and the Keccak relation, which feed
   `mlDsa65_sound_witness`. The public-input side rests on Rust `Statement` construction (B).
5. **Guardrail chain: does not close for the shipped descriptor.**
   - The v1 chain theorem `guardrailChain_sound` is over `guardrailTurnDescriptor`, but Rust verifies
     `guardrail_turn_ext5` (crates/dsig-agg/src/guardrail_envelope.rs:51).
   - For ext5 there are only a one-turn theorem that assumes `hS`, and a Merkle step that assumes every accumulator
     leaf is `Inv`.
   - Both inductive forms are vacuous as Props (E1).
6. **Hand models of Rust, linked by inspection or KAT:**
   - `SlabPlan.Lowers` (Rust `dsig_slab::slab_circuit`), by inspection.
   - The Weld `Region::check` mirror (Rust `dsig-hypergraph`), by inspection.
   - `deriveWiring` (Rust `dsig-agg/src/wiring/relation.rs`), by differential KAT via `dsig-wiringkat`
     (WiringKat.lean).
7. **Second IRs with their own `Sat`:**
   - The DarkCoord R1CS tape (`evalR1csTape`, loaded by `dsig-dark-coord/src/tape_loader.rs`).
   - `SlabCircuit.Sat` (SLBC wire format, `dsig-slab`/`dsig-sheetpan`/`dsig-certs` descriptors from Main.lean:163-176).

   Neither is `CanonicalDescriptor`, and `piop_sound` does not apply to them.

#### D. Gates in this tree

- **What gets built.** `lakefile.toml` has `globs = ["Dsig", "Dsig.+"]`, so every file under `Dsig/` is built by
  `lake build`, imported or not. **[R]**
- **Axiom audit root.** The audit (`scripts/check_lean_spec_lock.py --axioms`, root module `Dsig`, in
  `scripts/lean_spec_locks.json` `axiom_roots`) checks only the import closure of `Dsig.lean`.
  - Of my 233 modules, 23 are outside that closure: **all 22 `Dsig.Horn.*` and `Dsig.Compiler.Coeffects`**
    (computed from the import graph). **[R]**
  - 22 of them are reached from the exes (Main/Dsigc); `Dsig.Horn.Omega` is reached by nothing.
  - So the Horn-layer theorems (`hornDescriptor_sound`, `ctlDescriptor_sound`, `linearDescriptor_sound`, …) are built
    but never axiom-audited. The textual anticheat scan (sorry/axiom/native_decide/… over `dsig-v2/lean`) does
    cover them.
- **Spec-lock hashes.** None of my files is among the 13 `dsig-v2` spec-lock entries; those are all in
  ConcreteSecurity/Piop/Spine. **[R]**
- **In-file axiom checks.** `#audit_iacr_theorems` appears 9 times and `assert_std_axioms` 25 times. In
  Tactics/AxiomAudit.lean, "vacuity: clean" means only that the statement is not syntactically `P → P`
  (Tactics/AxiomAudit.lean:16, :390); it would pass the `Collision ∨ …` theorems. **[R]**
- **Evaluated checks.** There are 234 `#guard`s. Commit 30c0cf9b (12-10) moved the PiopKat, PiopZkKat and seven
  Aes128Gcm*Falsifiers* checks from `#guard` to compiled `kat_*` functions run by `lake exe dsig-kats` (KatMain.lean).
  - `dsig-kats` is **not a default target** (`defaultTargets = ["Dsig","dsig-emit","dsigc"]`). It runs only through
    `check_lean_spec_lock.py --kats`.
  - So `lake build` no longer exercises the AES falsifiers, including the `honestOk` that theorem-chain cites at
    Aes128GcmFalsifiers.lean:185. **[R]**
- **Emitter check.** `dsig-emit --check` compares every artifact byte for byte (Main.lean:384-395). **[R]**

#### E. Observations (most important first)

1. **E1 (P0-class statement defect): the `Collision ∨ …` soundness theorems are true of nothing in particular.**
   - **The defect.** `Collision H := ∃ a b : List Fp61, a ≠ b ∧ H a = H b` (Policy/StatefulGuardrail.lean:700), with
     `Hash := List Fp61 → Limbs4`, a map from an infinite set to a finite one. So `Collision H` holds for every `H`.
     For `poseidonHash` (GuardrailTurnSound.lean:647: `xs.getD i zero` over 12 slots) the witnesses `[]` and
     `[Fp61.zero]` collide outright. **[I, from the definitions; not built]**
   - **Affected theorems.** Every theorem whose conclusion is `Collision H ∨ P` is provable without its hypotheses:
     - `guardrailChain_sound`;
     - `guardrailTurnExt5_merkle_inductive_step`;
     - `guardrailTurnExt5_rollback_extract`;
     - `commitment_binding`, `nullifier_binding`, `rollback_reveals_committed_secret` and
       `judge_slash_is_committed_secret`;
     - Compiler/FutamuraWordMembrane `membraneCommitment_binding` and `membraneFill_verified_sound`
       (`HasHashCollision := Nonempty (Collision H)` into `BitVec 400`).
   - **Where the content is.** Only in the proofs, as an implicit reduction, and that is not what `#audit_iacr_theorems`
     or a reader sees.
   - **How sibling files already avoid it.** DarkCoord (trace-local `¬ HasHashCollision H trace`) and
     Category/BlindedPortZk, Incremental (`Sum … ConcreteCollision`, Type-valued) do this correctly.
   - **Fix.** Restate as a Type-valued extractor (`P ⊕ ConcreteCollision H` from the given openings), or with a
     trace-local collision on named inputs.
   - **Docstring conflict.** FutamuraWordMembrane.lean:1796 says "constructively exhibit an explicit Collision", but
     the statement erases it.
2. **Shipped guardrail descriptor lacks a non-vacuous inductive theorem.** Rust ships `guardrail_turn_ext5`.
   - Its one-step theorem assumes `hS : (decodeState w).Inv`.
   - Its Merkle step assumes all 2^20 leaves are `Inv` and is vacuous (E1).
   - The genesis-to-chain theorem is for the v1 `guardrail_turn`.
   - theorem-chain's P1 (predecessor state unbound) is therefore only formally addressed.
3. **Closed since theorem-chain (11-29):**
   - **ML-DSA Keccak.** `KeccakPermutationRelation` is now derived from `Sat` of the pinned `mlDsa65DescriptorK`
     (`KF.keccakPermutationRelation_of_sat`), and full-descriptor satisfiability is shown by the `honest 1` sat KAT.
     theorem-chain Link 4 also has the wrong lines (now :254/:292) and the wrong SampleInBall block count (now
     `verifyDecoded 2`, not 1). A Rust verifier now exists (`crates/dsig-realcrypto/src/mldsa65_circuit.rs`, using
     `Pinned::MlDsa65Verify`/`MlDsa65Residue`).
   - **P-256 P1.** The theorem now names the witness signature (`sigR`/`sigS`); the `∃` form moved to `_exists`.
   - **AES P2.** `_key` forms name `keyOf`.
   - **NFA P0.** The word is now bound to a public Poseidon2 commitment, so the conclusion is no longer met by the
     empty word. It still rests on unstated Poseidon2/p61 binding (B).
   - **Dropped Keccak obligations.** The `.map(|_| )` pattern on `verify_zk` results is replaced by `verify_zk_closed`,
     which errors on any obligation (crates/dsig-piop/src/zk.rs:204-222; `KeccakPending` panics on drop).
   - **Wiring.** Rust derivation is now modelled in Lean plus a differential KAT.
   - **Cross-language sat KATs.** Now 242 lines across all families (C2).
4. **Still open (unchanged):**
   - No composition from `piop_sound` to any descriptor theorem (C3).
   - The SampleInBall-prefix agreement is a docstring.
   - `TreeEmbeddedIn` has no Rust checker (not re-checked).
   - The Keccak relation for wots wiring has no Lean statement.
   - `SlabPlan.Lowers` and the Weld mirror are by inspection.
5. **Stale documents:**
   - GROUNDING.md L3 cites `sha256Compress_sound` as lacking a mutation test, but Sha256CompressFalsifiers.lean:130-187
     has `withoutGate`/`withoutBus` accept/reject pairs (as `#guard`s, still run at build).
   - GROUNDING L2 says PIOP soundness is kernel-checked, while sha256_circuit.rs:13-16 says it is "not mechanised in
     Lean".
   - theorem-chain line numbers for Links 1, 4, 5, 6 and 7 have moved, and Link 7's "relation trivially true" is fixed.
6. **Existential conclusions:** `sha256Compress_sound`, `aes128GcmDescriptor_sound`, `mlDsa65_sound` and
   `p256Ecdsa_sound_exists` are near-trivial alone. Each has a named-extractor sibling, and readers should cite the
   sibling. In all AES forms the key is private and bound to nothing public, so "knowledge of a key giving this tag"
   is the full content.
7. **Mid-edit:** the git status shows no modified files in my trees (the modified Lean is Spine/Batch.lean and the
   new ConcreteSecurity/BinPcsAffine.lean, which are the surveyor's).

**Not reached:**
- Hypergraph beyond WeldSound (Optic*, Splice, TrainingStep, Bonsai).
- Kripke, Coalgebra and Category internals (only theorem names).
- Automata and Logic statement shapes.
- Certs/RankedReasons*, CallTree/CallTree.
- DarkCoord DarkFbaSound (SPDZ/Beaver theorems), DispatchLocalSound and CceSound.
- Rewrite, Datalog internals, Dsigc.lean.
- The Rust sides of the `Public*` hypotheses (not re-read since theorem-chain).
- I did not build anything, so the E1 vacuity is argued from the definitions, not by a Lean proof.


# Appendix B: panzk/lean

Helper reader output, reproduced whole (`panzk.md`); headings demoted two levels. Section letters A-E inside are that reader's own (headline, ledger, composition, gates, observations).

### panzk Lean assumption ledger (tree: `panzk/lean`, HEAD 95298427, read 2026-12-11)

Paths below are relative to `/Users/ember/dev/dregg-winter-workshop/panzk/lean/` unless they start
with `dsig-v2/` or `panzk/` (workshop root).

**Coverage.** 275 `.lean` files, 167,550 lines (263 under `PanZk/`, 12 at the root: `ArtCheck`, `Emit`,
`PancakeCheck`, `PancakeTooth`, `*Emit.lean`). Per directory: Bushel 34 files/31.5K lines, HolMeta 63/32.4K,
Zkvm 30/28.2K, Compile 28/21.2K, Passkey 32/13.8K, Pancake 30/9.2K, Layerless 8/8.2K, ZkLean 12/7.3K,
ZkHol 11/5.9K, ZkTls 4/3.6K, OpenTheory 5/2.2K, Authmesh 3/2.0K, Tactics 3/0.6K.
- **Read closely (headers plus every headline statement):** `Zkvm/SemVmRegionsEmit`, `SemVmRefine`,
  `SemVmFuelDescent` (whole file), `ExecLookup`, `BinExtRecursion`, `PortChecks`, `SheetpanStepSound`,
  `StraightlineIvcReduction`; `Compile/PanCorrect`, `PanSafe`, `Artifact`; `Pancake/CompileProof`;
  `HolMeta/EndToEnd`, `PanSemPort`, `PanSemArticleBridge`, `CompilerBridge`, `BaseDischarge`.
- **Read by header and one or two statements:** `Passkey/ZkPasskeySound`, `ZkHol/{Soundness,SlabEmit}`,
  `ZkLean/{Flat,SlabEmit}`, `Bushel/{RefinementContract,VatProofs/CarrierInstances,ZkTlsProvenance,
  Compiler,SparseCompile}`, `Zkvm/{AppGlue,ActivationChannel}`.
- **Grep only (names of `*_sound` theorems):** Layerless, Authmesh, ZkTls, the other Zkvm files
  (WordCompile, TotalFuel, CodecGlue, ProgramBundle, GuardedEvents, SortedGapNft, BinaryCompile,
  VoleQs/VoleQsRbr/BinExtVole), the rest of Bushel and Passkey.
- **Not reached:** the bodies of Bushel's `IdealVatWorld`, `UmemPcm`, `CoreCalculus`, `TabRefinement`,
  `CommonsMind*`; Passkey's HVZK and RBR statements beyond the header; the HolMeta link theory
  (`LinkFast*`, `TypeDef*`, `Complete`) beyond what claim 1 needs; Layerless statements.

**Build and dependency.** [R] `lakefile.toml`: one `lean_lib PanZk` with `globs = ["PanZk", "PanZk.+"]`,
so **every** `PanZk/**` file is built whether or not `PanZk.lean` imports it (`PanZk.lean` imports 181
modules; 82, e.g. all of `Compile/Artifact`, `Pancake/CompileProof/*`, `Passkey/*`, are reached only by
the glob). The 8 `lean_exe` roots (`ArtCheck`, `Emit`, `PancakeCheck`, `PancakeTooth`, `ZkvmEmit`,
`XorAndEmit`, `PasskeyEmit`, `PasskeyDfaEmit`) are built by their exe targets. Root files
`ZkHolSlabEmit`, `ZkLeanSlabEmit`, `ZkLeanUpgradeEmit` are **not** exe roots in the lakefile [R], so
`lake build` does not build them [I].
**dsig dependency** [R `lakefile.toml`, `lake-manifest.json`]: `require dsig` with
`path = "../../dsig-v2/lean"`, i.e. the **live working tree** of dsig-v2, not a pinned revision. Any
uncommitted edit in `dsig-v2/lean` is what panzk builds against (see E-1).

**Axioms and sorry.** [R grep over `PanZk/`, root files and `tests/`] **0** `axiom` declarations, **0**
`sorry`, **0** `admit`, **0** `opaque` declarations, **0** `@[implemented_by]`/`@[extern]`,
**0** `native_decide`. (Hits for the words are in docstrings only: `HolMeta/TypeDefSat.lean:223`,
`HolMeta/LinkChain.lean:7`, `Zkvm/ProgramSexp.lean:552`, `Bushel/PrefixUmem.lean:800`.)

---

#### A. Headline theorems

##### A1. Semantic zkVM (`sem_vm`): region circuit → source program → book semantics

| Name | file:line | Plain reading | Non-trivial hypotheses |
|---|---|---|---|
| `SemReg.compile_epilogue_sound` | `PanZk/Zkvm/SemVmRegionsEmit.lean:2371` [R] | A satisfying assignment of a compiled region has its status, fuel-out and `ret0` words equal to the compiler's symbolic values. | `h1 : 1 ≤ src.cost`, `h64 : src.cost < 2^64`, `hsat`. |
| `SemReg.compile_calls_fuel_strict` | `SemVmRegionsEmit.lean:2419` [R] | Every enabled call port names a callee fuel strictly below the lane's own `fuel_in`. | same. `cost ≥ 1` is load-bearing (`tooth_cost_zero_no_descent`, `SemVmFuelDescent.lean:83`). |
| `SemReg.compile_disabled`, `compile_ports_sound`, `preamble_rows_sound` | `:2444`, `:2470`, `:2244` [R] | Disabled effects hold pinned values; every port's enable is a proper mask; allocated cells sit at the pointer. | same. |
| `keccakSponge64_sound` (+ `keccak256Sponge64_sound`, `turboShake12Sponge64_sound`) | `:665`, `:711`, `:715` [R] | The one-block sponge circuit's output words are `keccakPRounds` of the padded input state. | `hsat` only. |
| `entryCircuit_sound`, `entry_ports_sound` | `:826`, `:968` [R] | The entry circuit's status < 3, settled root = post-root iff status 0 else pre-root, fuel accounting in oblivious mode, and the arena ports read `ret0 ^ i`. | `hsat`. |
| `compile_refines` | `PanZk/Zkvm/SemVmRefine.lean:1510` [R] | For an enabled lane (`en = !0`) satisfying the word circuit **and the field system**, the Lean evaluator `evalSrc` run on the lane's inputs and its enabled ports' replies returns exactly the lane's `ret0`/`fuel_out`/`status`, and its query log is exactly the enabled ports in order. | `h1`, `h64`, `hsat`, `hfield : (compile src).FieldSat w`, `hen`. |
| `field_rows_rejected` | `SemVmRefine.lean:1672` [R] | If a lane fails its GF(2^320) field system, for any fixed prover strategy `(P_outer, P_finals, P_inner)` the number of accepting challenge tuples of `binExtMulProtocolAccepts` is at most `(4m + 3s + 29)/2^320` of all. | `hm` (row count ≤ 2^m), `hn` (some slot), `hbad`. Uses `BinExtRecursion.binExtMul_end_to_end_sound_binExt320`; see B-4 on the idealised PCS claim. |
| `book_sound` / `books_sound` | `SemVmRefine.lean:1881` / `:1949` [R] | Every enabled lane's 8-word record is in `BookSem b heap sponge` (a finite big-step derivation: the region's source program runs with calls that themselves derive). `books_sound` discharges `hcost` for the 13 shipped books (`allSemBooks_costs`, `SemVmRegionsEmit.lean:3081`, `decide +kernel`). | `hSat` (every lane satisfies circuit + field system), **`hExec`** (every enabled exec port's words equal some lane's record), **`hArena`** (every enabled arena port reads `heap`), **`hHash`** (every enabled hash port's words satisfy `sponge`). `heap` and `sponge` are universally quantified parameters. |
| `entry_sound` | `SemVmRefine.lean:1930` [R] | Same, for the entry circuit's root record. | As `book_sound` plus `hRoot` (the entry record is some lane's record). |
| `book_sound_ports` | `SemVmRefine.lean:2046` [R] | Same as `book_sound` with lanes grouped in tables, exec links split into lookup ports, adjacent ports and aligned hash ports. | `hLook`, **`hAdj : AdjFact tabs`** (`:1990`), `hArena`, `hLookHash`, **`hAl : AlignedFact sponge tabs comp`** (`:1997`). |
| `exec_lookup_derives`, `exec_lookup_sound` | `PanZk/Zkvm/ExecLookup.lean:148`, `:177` [R] | Generic: if every enabled lane runs, its calls have smaller fuel, and each call is an enabled lane's record, every enabled lane's record derives (`exec_lookup_sound`: equals `evalProc` for a deterministic program). | `hValid`, `hDesc`, `hLook`, `hRoot`. |
| `exec_port_reads_lane` | `ExecLookup.lean:292` [R] | Over the Rust part placement, a port with nonzero `en` reads lane `u` of some part `k` with `u < 2^lv k` (a constrained lane). | **`hcov : ∀ k, ws[k] ≤ lv k`** (each part has no more lanes than the region constrains); prose says the Rust now meets it (`ExecLookup.lean:56-60`); no Lean link. |
| `books_fuel_strict`, `books_call_en`, `books_disabled` | `PanZk/Zkvm/SemVmFuelDescent.lean:44`, `:52`, `:62` [R] | Instantiations of the compile theorems for every region of `allSemBooks`. | none beyond `hsat`. |

##### A2. Port/link checks (PIOP level, `PortChecks.lean`)

| Name | file:line | Reading | Hypotheses |
|---|---|---|---|
| `shift_link_rejects` (+`_next`, `_last`) | `PanZk/Zkvm/PortChecks.lean:162` [R] | A wrong adjacent port makes the lookup defect vanish on ≤ `(6+C+m+P)/|S|` of coins. Corollary of dsig `lookup_link_rejects`. | `hS : S.Nodup`. |
| `shift_check_sound` | `:305` [R] | Shift sum-check composed with the rejection: ≤ `((6+C+m+P)+3m)/|S|`. | The true partial sums `Tsum` and round polys `G` are **hypotheses** tied by `hinit`/`hfinal` (header `:28-31`), as in `claim_batch_sound`. |
| `aligned_link_rejects`, `aligned_link_sound` | `:605`, `:643` [R] | A lane whose aligned port differs from companion entry `u` survives on ≤ `(6+m)/|S|`. | `hS`. |

##### A3. BinExt320 field coprocessor and flat IVC (`BinExtRecursion.lean`)

| Name | file:line | Reading | Hypotheses |
|---|---|---|---|
| `binExtMul_end_to_end_sound_binExt320` | `PanZk/Zkvm/BinExtRecursion.lean:2655` [R] | If some row `a·b + c ≠ 0` or some slot has a nonzero tail, the fraction of challenge tuples on which `binExtMulProtocolAccepts` holds is ≤ `(4m+3s+29)/2^320`, for each fixed prover strategy. | `hvalid : BinExtSystemValid rows m s`, `hbad`. The acceptance predicate (`:1977`) compares the last sum-check value with **`mle (slotBits slots) rho`, the true MLE of the honest slots** (B-4). |
| `flatSpineStep_implies_chained_steps` | `:2833` [R] | Any `StepStmt` inhabiting the inductive `ValidSpineStep` with the honest VK has `totalTxs = (h+1)B` and a `(h+1)B`-step `StepRel` chain from genesis. | `hValid : ValidSpineStep …` (`:2797`), an inductive **defined** to be a chain of valid batches; the theorem is induction over that definition, not over any proof system (E-5). |

##### A4. Sheetpan receipt IVC (`SheetpanStepSound.lean`, `ScopedSheetpan.lean`; restructured 2026-12-17)

| Name | file: theorem | Reading | Hypotheses |
|---|---|---|---|
| `sheetpan_pow_binPcs_opening_sound` | `PanZk/Zkvm/SheetpanStepSound.lean: sheetpan_pow_binPcs_opening_sound` | With a false claim and no Merkle collision, the PoW-gated `binPcsVerifyAt` accepts at most `2^-184` of coins. | **`hwf : b.WellFormed merkleCollision`**: the honest-prover sum-check tables and **`CWYZ26_AffineBaseFoldSound`** (the affine-combiner proximity assumption, dsig `Spine/Batch.lean`); `hnocoll : ¬ merkleCollision` with `merkleCollision : Prop` free. |
| `sheetpan_classical128_pow_sound` | `dsig-v2/lean/Dsig/Spine/SheetpanIvcBridge.lean: sheetpan_classical128_pow_sound` | The classical ROM envelope of the step's round-by-round error is ≤ `2^-128`. | none (arithmetic). |
| `knowledge_sound` | `PanZk/Zkvm/ScopedSheetpan.lean: knowledge_sound` | Accepting tip ⇒ extractor returns a valid chain in the fixed log, OR a constructive framed-XOF collision, OR a `Bad` step at some height ≤ h. | **`link : Contract pcs log coin vk g step`** (fixed-log step contract); `consistent : LogConsistentWithXof Xof log`. |
| `receipt_contract` | `PanZk/Zkvm/ScopedSheetpan.lean: receipt_contract` | `Contract` with `receiptStepOk B` as the transition (strict nullifier ascent, conservation, era bound). | **`lower : ReceiptLowering`**, whose fields are **`plan : P.Lowers …`**, **`split : ReceiptClaimsSplit`**, **`coprocessors : ReceiptCoprocessorsSound`**, **`link`** (all B-rows). |
| `unreachable_accept_bound` | `PanZk/Zkvm/ScopedSheetpan.lean: unreachable_accept_bound` | An unreachable tip is accepted on ≤ `(H+1)·Q·2^-184 + Q(Q-1)/(2·|digests|)` of the joint coins. | `Contract` at every coin; well-formed candidate bundles with a false claim; **`hbadLink`** (every `Bad` step is accepted by one of `Q` candidates per height; nothing derives it). |
| `straightline_ivc_knowledge_sound` | `PanZk/Zkvm/StraightlineIvcReduction.lean: straightline_ivc_knowledge_sound` | Generic straight-line RO-log extraction: chain or collision or RBR bad event. | `hstep : StepSound …`. |

##### A5. Pancake → descriptor (the verified compiler)

| Name | file:line | Reading | Hypotheses |
|---|---|---|---|
| `compile_prog_correct` | `PanZk/Pancake/CompileProof.lean:108` [R] | Port of CakeML `pan_to_crep`: a panLang run that returns without `Error` is matched by a crepLang run of `compileToCrep` with related states/results. At one clock; no `semantics`/divergence. | `hs : state_rel`, `hloc` (localised bodies), `hsize`, `hdom`, **`hev : Pan.evaluate … = .ok (res, s1)`** (a run exists), **`hres : res ≠ some .Error`**. |
| `pan_sound` | `PanZk/Compile/PanCorrect.lean:89` [R] | If the descriptor is satisfiable for `sIn ↦ sOut` with `ok`, every non-failing panLang run of `start` from a state holding `sIn` returns `sOut.rv` and ends with `sOut`'s memory and clock. | `hentry`, `hwf`, `hcost ≤ 2^24`, shapes, `hsat : Sat (panDescriptor …) … wit`, `hready : PanReady` (`:69`), `hholds`, **`hev`**, **`hres`** (same as above). |
| `pan_sound_strong` | `PanZk/Compile/PanSafe.lean:56` [R] | As `pan_sound`, without `hev`/`hres`: the run exists and returns. | `hsafe : PanSafe code start` (`:38`, decided by `panSafeB`). |
| `pan_complete` | `PanCorrect.lean:134` [R] | Converse: a run within the loop bound gives an `sOut` whose statement the honest witness satisfies. | `hclock ≤ bound`, `hev`. |
| `emitted_sound` / `emitted_pan_sound` | `PanZk/Compile/Artifact.lean:755` / `:792` [R] | Bytes `panzk-emit` wrote decode to the descriptor of the program read from the vector; a satisfying witness for them, with the vector's input state, forces the crepLang / panLang run (panLang: from every ready state holding the input; the run returns). | `h : buildArtifact … = .ok a` (inhabited only by running the emitter; no Lean `example`). The existentials `∃ p base sIn …` are pinned by equalities to the front end's output, so they hide nothing. |
| `hol_linked_article_panSem_entry_sound` (+ `_params_`, `_callInline_`, `_twistRam_binary_`, `_subword_twist_`) | `PanZk/HolMeta/CompilerBridge.lean:296` [R] | `pan_sound` with the panLang run replaced by **HOL4's `panSem$evaluate` read in the model `linkModel (eLD Dx) V` built from the checked, linked articles**. | `hchk` (every article text checks), `hlink` (`linkFastSem` succeeds), `hnb`, **`hRes`** (the residual open axioms hold in the link model), `hExact` (`checkPanSemEvaluateExact th = true`), **`A : PanSemArticleModel (linkModel …)`**, **`hInj`** (result encoding injective), `hCodeSh`, `hWF`, `hhol` (the HOL run), `hres`. |

##### A6. HOL/OpenTheory kernel, zkHOL, zkLean

| Name | file:line | Reading | Hypotheses |
|---|---|---|---|
| `checkText_sound` | `PanZk/HolMeta/EndToEnd.lean:133` [R] | Every theorem an accepted OpenTheory article exports holds in every model of a closed class satisfying its recorded axioms and definitions. | **`hax`**: the article's axioms hold in the class. `checkText_sound_pure` (`:151`) drops it when `axioms = defs = []`. |
| `pan_evaluate_port` | `PanZk/HolMeta/PanSemPort.lean:1497` [R] | In any HOL model with a representation satisfying the 18 shared-memory-free defining equations of `panSem$evaluate`, Lean `Pan.evaluate p s = .ok (r,s1)` ↔ the HOL `evaluate` maps `(p,s)` to `(r,s1)`. | `PanEvaluateEquations M R` (`:795`), injectivity, `noShMem`, `StateWF`. Satisfiable: `pan_evaluate_port_nonvacuous` (`:2329`) builds a concrete `StdBase` model. |
| `linked_article_pan_evaluate_port` | `PanZk/HolMeta/PanSemArticleBridge.lean:2644` [R] | Same equivalence in the link model of the checked articles. | As the CompilerBridge row (`hRes`, `A`, `hInj`, `hExact`). |
| `zkHolSlabCircuit_sat_implies_deriv` / `_true` | `PanZk/ZkHol/SlabEmit.lean:295` / `:335` [R] | A satisfying assignment of the zkHOL slab circuit gives `Deriv (pubAxs) hyps concl`; `_true` adds model truth. | `_true`: `hax` (axioms hold in the class). |
| `zkLeanSlabCircuit_sat_implies_hasType` | `PanZk/ZkLean/SlabEmit.lean:545` [R] | A satisfying assignment with `statementOk` gives `∃ pf, HasType ⟨env, []⟩ [] pf goal`. | `hok : statementOk sh env pubIo = true` (the public δ/typing facts and iota schemas in `env` are accepted as given). `HasType` is panzk's own model of the Lean kernel (`ZkLean/Flat.lean`), not Lean's kernel. |

##### A7. Applications (read by header and statement only)

| Name | file:line | Reading | Hypotheses |
|---|---|---|---|
| `zk_passkey_sound` | `PanZk/Passkey/ZkPasskeySound.lean:401` [R] | If the binary half and the prime half hold and their 768-bit interfaces' MAC blocks agree, the WebAuthn `Relation st` holds. Deterministic. | `hpack` (128-bit packing injective on the first 128 bits), `hbin : BinaryHalfHolds`, `hfp : PrimeHalfHolds` (`:300`, includes `ecdsaP256Verify … = true`, a Lean function), `hlink`. RBR version `zk_passkey_rbr_sound` `:471` not read. |
| `discharge_sound`, `discharge_provenance` | `PanZk/Bushel/ZkTlsProvenance.lean:207`, `:228` (and `:535`) [R header] | Host acceptance of a zkTLS oracle caveat ⇒ the pinned proxy signed this record and a key opens it to a framed response with the slice, unless a named game event occurred (signature forgery, digest collision, proof forgery, AEAD forgery). | Disjunctive "or a forgery event" form; no primitive assumed. The bidirectional `Exchange` model's `no_proof_forgery_of_extraction` (`:1212`) takes **`hext : CircuitExtraction`** (`:1202`). |
| `real_trace_extracts_ideal_or_slashes`, `real_view_noninterference` | `PanZk/Bushel/RefinementContract.lean:806`, `:1144` [R] | An accepted real trace is an ideal-world trace, or someone forfeited, or an optimistic message was unwatched; the adversary's view is noninterfering up to `Hd`. | **`IntegrityCarriers`** (`:762`), **`HidingCarriers`** (`:974`), watcher/data-availability predicates. |
| `compileBushelProg_wprg_sound` | `PanZk/Bushel/Compiler.lean:2044` [R] | A satisfying WPRG assignment whose inputs encode `(args, cells, tmp, clock)` has outputs encoding `progOut`. | `h : p.ok sg`, lengths, `hcl` (clock suffices), `hsat`, `hin`. |
| `angelic_witness_sound` | `PanZk/Zkvm/AppGlue.lean:733` [R] | The externalised glue run succeeding implies the lowered program's run succeeds with result 0 and all coprocessor requests hold under `H`. | `H : Nat → List Word → List Word` is the coprocessor oracle (abstract). The leading `∃ w_angelic, (∀ v, w_angelic v = sIn.vars.getD v 0) ∧ …` is trivially witnessed and no later conjunct mentions it: **decorative existential** [R]. |

---

#### B. Assumption ledger

"Discharged" was checked by grepping the name across `panzk/lean`, `dsig-v2/lean` and `dreggference`.

| # | Name | Stated at | What it says | Consumed by | Discharged? | Satisfiable? |
|---|---|---|---|---|---|---|
| B-1 | `hExec` (exec link) | binder of `book_sound` `SemVmRefine.lean:1885` | Every enabled exec port's 8 words equal some lane's record. | `book_sound`, `entry_sound`, `books_sound` | **No Lean theorem** goes from "pointer-link lookup verifier accepts" to `hExec`. The rejection bound lives in dsig `Dsig/Piop/PointerLinkSound.lean` (`lookup_link_rejects`) and `PointerLinkParts` (`parts_lookup_rejects`); `ExecLookup` imports `PointerLinkParts` only for the placement (`exec_port_reads_lane`). Composition is prose. | Yes, `tooth_book_sound_satisfiable` `:2149` instantiates all hypotheses with a 2-lane trace. |
| B-2 | `hArena` + free `heap` | `SemVmRefine.lean:1887` | Every enabled arena port reads `heap` at its address. `heap` is universally quantified. | same | No accept⇒fact theorem (same gap). **`heap` is not tied to the entry's `pre_root`**; conclusion is "for the heap the ports happen to read". ZKVM_INVENTORY drift V2-8 (`panzk/docs/ZKVM_INVENTORY.md:478-485`) still applies [I]. | Yes (tooth uses `fun _ => (0,0)`); `tooth_heap_load_bearing` `:2231` shows it carries weight. |
| B-3 | `hHash` + free `sponge` | `SemVmRefine.lean:1889` | Every enabled hash port's words satisfy the relation `sponge`. | same | `sponge` is **never instantiated with the Keccak/TurboSHAKE relation**: no file outside `SemVmRegionsEmit.lean` mentions `keccakSponge64*` (grep), and no theorem composes `keccakSponge64_sound` with `book_sound`. The only instance is the tooth's `fun _ => True` (`:2149`), which exercises no hash port. | Trivially (with `True`); content depends entirely on the caller's choice of `sponge`. |
| B-4 | Idealised final PCS claim | `binExtMulProtocolAccepts`, `BinExtRecursion.lean:1977-1996` | The verifier's last check compares with `mle (slotBits slots) rho`, i.e. the true MLE of the honest slots, as if the PCS opening were perfect. | `binExtMul_end_to_end_sound_binExt320`, `field_rows_rejected` | Not composed with any BinPcs opening theorem in panzk (grep: no `binPcs_opening_sound` in BinExtRecursion/SemVmRefine). | n/a (it is a modelling choice, not a hypothesis). |
| B-5 | `hAdj : AdjFact`, `hAl : AlignedFact` | `SemVmRefine.lean:1990`, `:1997` | Adjacent ports hold lane `i+1`'s record; aligned ports equal companion entries that are sponge instances. | `book_sound_ports` | `adjacent_gives_hExec` `:2003`, `aligned_gives_hHash` `:2012` turn them into B-1/B-3. Accept⇒`AdjFact` is only bounded per-coin in `PortChecks.shift_check_sound` (`:305`), whose true sums are themselves hypotheses; no composed theorem. | Yes, `tooth_book_sound_ports_satisfiable` `:2179` (with no adjacent/aligned ports, so the facts hold vacuously). |
| B-6 | `hcov` | `ExecLookup.lean:293` | Each lookup part has ≤ `2^lv` entries (only constrained lanes). | `exec_port_reads_lane` | "The Rust now gives every part exactly `2^lv` lanes" (prose, `ExecLookup.lean:56-58`); no Lean link to `sem_vm.rs`. | Yes (any honest placement). `tooth_unconstrained_lane_forges` `:361` shows it carries weight. |
| B-7 | `hfield : FieldSat` | `compile_refines` `SemVmRefine.lean:1511` | Every field row holds and every slot's tail words are zero. | `compile_refines`, `book_sound` (via `hSat`) | Probabilistically via `field_rows_rejected` (with B-4). | Yes, `tooth_field_satisfiable` `:2320`; load-bearing teeth `:2333`, `:2344`. |
| B-8 | `cost ≥ 1`, `cost < 2^64` | many | Region fuel cost is positive. | all `SemReg.*` theorems | Discharged for shipped books: `allSemBooks_costs` `SemVmRegionsEmit.lean:3081` (`decide +kernel`). Rust checks the field (`SemVmFuelDescent.lean:23-25`, prose). | Yes. |
| B-9 | `hstep : StepSound` | `StraightlineIvcReduction.lean: StepSound` | One accepted step either commits (via a logged query) to a step table satisfying the step relation, or hits that step's RBR bad event. | `straightline_ivc_knowledge_sound` | Derived from the fixed-log `Contract` by `ScopedSheetpan: local_step`. | Via B-10. |
| B-10 | `ScopedSheetpan.Contract` | `ScopedSheetpan.lean: Contract` | For one log, key, genesis and coin: every accepted, logged statement whose BinPcs claims hold has a matching logged query whose decoded witness links to its parent and makes the transition. (Replaces the deleted all-logs `SheetpanStepSystem.stepContract`, which no bundle with all claims true could meet.) | `ScopedSheetpan: local_step`, `knowledge_sound`, `unreachable_accept_bound` | For receipts, built by `ScopedSheetpan: receipt_contract` from B-11..B-14. | Conditional on B-11..14. |
| B-11 | `plan : SlabPlan.Lowers` | `ScopedSheetpan.lean: ReceiptLowering` | The Rust loader's lowering plan `P` lowers the receipt circuit. | B-10 | **Not discharged**; `SlabPlan` is a hand model of the Rust loader's output (`Dsig/Compiler/SlabPiopSound.lean` header). | Not shown in panzk [I]. |
| B-12 | `split : ReceiptClaimsSplit` | `SheetpanStepSound.lean: ReceiptClaimsSplit` | Public statement is 26 words and the four coprocessors' claims are among the step's BinPcs claims. | B-10 | **Not discharged**: the claim assembly is Rust; no Lean definition of it exists (docstring). | Not shown. |
| B-13 | `coprocessors : ReceiptCoprocessorsSound` | `SheetpanStepSound.lean: ReceiptCoprocessorsSound` | For each of WordAnd, IntMul, SelfShout, Wiring: its claims holding on the committed table give its relation (claim-to-relation soundness of four sum-checks). | B-10 | **Not discharged**: proved, it would be a bound over the verifier's coins, not an implication at every coin (docstring). | Not shown. |
| B-14 | `link` (field of `ReceiptLowering`) | `ScopedSheetpan.lean: ReceiptLowering` | In the fixed log, the matching query's states are the first and last chain states of the lowered trace, under the pinned VK and current state, and at height k+1 its parent is accepted: what the (non-Lean-emitted) recursive verifier enforces. | B-10 | **Not discharged** (`ReceiptLowering` docstring). | Not shown. |
| B-15 | `SheetpanPcsBundle.WellFormed` incl. `CWYZ26_AffineBaseFoldSound` and free `merkleCollision : Prop` | `SheetpanStepSound.lean: SheetpanPcsBundle.WellFormed` | Honest sum-check tables; the affine-combiner BaseFold proximity statement as a predicate. | `sheetpan_pow_binPcs_opening_sound` | Assumed (L1). `merkleCollision` is a free `Prop`; `hnocoll : ¬ merkleCollision` is consistent with choosing `False` [I], so its force depends on how the CWYZ26 predicate uses it. | Trivially (L1). |
| B-16 | `hcons : LogConsistentWithXof` | `SheetpanStepSound.lean: LogConsistentWithXof` | Every logged digest is `Xof` of the framed query, and logged queries with equal label/data have equal witness. | `ScopedSheetpan: knowledge_sound` | Hypothesis on the prover's log (RO model). | Yes for any honest log [I]. |
| B-17 | `hev` + `hres` (run exists and does not fail) | `CompileProof.lean:116`, `PanCorrect.lean:95-96` | A panLang run returns `.ok` and is not `Error`. | `compile_prog_correct`, `pan_sound`, `pan_params_sound` | Discharged for statically checked programs by `pan_sound_strong` (`PanSafe`), and in `emitted_pan_sound` via `buildPanArtifact_safe`. Not for `pan_params_sound` [I: no `_strong` params version seen]. | Yes. |
| B-18 | `PanReady`, `Holds` | `PanCorrect.lean:69`, `:64` | Code/locals/event-shape preconditions of `compile_prog_correct`; the panLang state holds `sIn`'s memory and clock. | `pan_sound*`, `emitted_*` | Checked by the front end in `buildPanArtifact` (Artifact header `:20-25`). | Yes (emitter output). |
| B-19 | `PanSemArticleModel (linkModel (eLD Dx) V)` | `PanSemArticleBridge.lean:892` | Representation of HOL4 Pancake types/constants in the link model: 23 type equations plus pair/option/combinator/COND/LET laws on `M.const`, plus encoders. | `linked_article_pan_evaluate_port`, all `hol_linked_article_panSem_*` | **Not constructed** for the link model anywhere (grep: only `withBaseExports` `BaseDischarge.lean:205`, which fills 7 of the base-helper fields from `StdBase` + HOL4 exports; the type fields and `rep` remain). | Not shown **for the link model**; `pan_evaluate_port_nonvacuous` shows the weaker `PanEvaluateEquations` is satisfiable in a hand-built model, which is a different model. |
| B-20 | `hRes : Sat (residualOpenF Dx u) (linkModel …)` | CompilerBridge/ArticleBridge binders | The open axioms left after linking hold in the link model. | same | `ArtCheck.lean:323-326` reports at run time whether every open axiom is a `bool_defs` axiom (then `linkFastSem_bool` applies); no Lean theorem instantiates it for the vendored Pancake articles. | Run-time check only. |
| B-21 | `hchk`, `hlink`, `hExact` on the actual article texts | same | `checkText` accepts each vendored article; `linkFastSem` succeeds; export `[139]` of `panSem.ot.art.xz` passes `checkPanSemEvaluateExact`. | same | **Run-time only**: `panzk/articles/pancake/check.sh:48,55` runs `panzk-art --link --check-port`; the article bytes are not in Lean. `ArtCheck.lean:326`: "checkFile's reading is not verified". | n/a. |
| B-22 | `hInj` | same | Result/state encoding in the model is injective. | same | Not discharged for the link model. | Shown in the nonvacuous model only. |
| B-23 | `hax` (axioms true) | `checkText_sound` `EndToEnd.lean:136`, `zkHolSlabCircuit_sat_implies_true` `SlabEmit.lean:337` | Recorded axioms hold in the model class. | those | Discharged only when there are none (`checkText_sound_pure`) or via `linkFastSem_bool` for `bool_defs` axioms. | Yes (`checkText_tdModel*`, per theorem-chain.md). |
| B-24 | `statementOk` + public facts in `env` | `ZkLean/SlabEmit.lean:546` | Public δ/typing/iota facts are accepted as the environment. | `zkLeanSlabCircuit_sat_implies_hasType` | Not checked against the real Lean kernel; `HasType` is panzk's own kernel model. | n/a. |
| B-25 | `PrimeHalfHolds`, `BinaryHalfHolds`, `hpack` | `ZkPasskeySound.lean:300`, `:401-409` | The two circuit halves' relations hold; packing is injective. | `zk_passkey_sound` | Probabilistic discharge claimed by `zk_passkey_rbr_sound` `:471` (not read). | Not checked here. |
| B-26 | `IntegrityCarriers B R abs` | `RefinementContract.lean:762` | Per accepted message: ZK-certified steps are ideal steps; optimistic ones are ideal or forfeited (given watcher + DA); certificates admit the value at risk. | `real_trace_extracts_ideal_or_slashes` | The only instance, `checkedIntegrityCarriers` (`VatProofs/CarrierInstances.lean:218`), is for `checkedSystem` (`:204`) whose **state is the ideal world and whose `accepts` is the ideal step** with `abs = (=)`. It shows satisfiability, not that any cryptographic real system meets it. | Yes, but only tautologically. |
| B-27 | `HidingCarriers A H C Hd` | `RefinementContract.lean:974` | ZK hiding, RLWE IND-CPA, Shamir independence, opaque hiding, each as "`Hd` relates the sealed digests of equal-length payloads". `Hd` is a free relation. | `real_view_noninterference` `:1144` (and `:989`) | **No instance anywhere** (grep: name only in this file). With `Hd := fun _ _ => True` it is trivially inhabited and the conclusion says nothing [I]; its meaning is wholly in the caller's `Hd`. | Trivially, with a trivial `Hd`. |
| B-28 | `SaltHiding HL` | `Bushel/SparseCompile.lean:680` | For any two values there is a salt bijection making the leaf hashes equal (perfect hiding of a salted leaf hash). | `saltedLeaf_hides_value` `:687` | Not discharged (name only in this file). For a real hash this is an idealisation (a random function is not literally a bijection-conjugate) [I]. | Not shown. |
| B-29 | `CircuitExtraction aeadOpen proofVerify` | `ZkTlsProvenance.lean:1202` | Every verifying proof has an extracted TLS key-schedule run and plaintext. | `no_proof_forgery_of_extraction` `:1212` | Not discharged (only this file). | Not shown. |
| B-30 | `H` coprocessor oracle | `AppGlue.lean:733`, `GuardedEvents.lean:134,178` | The FFI coprocessors compute the function `H`. | glue theorems | Abstract; the coprocessor circuits' own soundness theorems (e.g. `sha256Compress_sound`, `ZkTls/HkdfSha256Emit.lean:82`) are not composed in [I]. | Yes (any function). |

---

#### C. Composition

**sem_vm chain (as of 2026-12-11).** `SemReg.good_step` → `Inv` → `compile_*_sound` (RegionsEmit) →
`compile_refines` (+ `FieldSat`) → `lane_runs` → `book_sound` (+ `ExecLookup.exec_lookup_derives`,
instantiated relationally) → `books_sound` (+ `allSemBooks_costs`). Separate: `books_fuel_strict`
supplies the descent half of `exec_lookup_derives` [R `SemVmFuelDescent.lean:5-8`].
Breaks:
1. **Verifier → link facts.** No statement takes "the pointer-link / adjacent / aligned / hash-table
   checks accept" to `hExec`/`hArena`/`hHash`/`AdjFact`/`AlignedFact` (B-1, B-3, B-5). Per-check
   rejection bounds exist (`PortChecks`, dsig `PointerLinkSound`), each with its own true-sum hypotheses.
2. **Word-circuit coprocessor → `hsat`.** `book_sound` assumes `(compile src).circuit.Sat` per lane; no
   theorem in panzk derives that from the WordAnd/IntMul/Wiring PIOPs.
3. **Field coprocessor → PCS.** `field_rows_rejected` ends at the true MLE (B-4).
4. **Sponge.** `keccakSponge64_sound` is never composed with `hHash` (B-3).
5. **Heap ↔ pre_root.** `heap` is free (B-2).
6. **Rust.** Lean emits `SVB5`/`SVE1`/`WPRG` bytes (`SemVmRegionsEmit.lean:3330-3345`); ZKVM_INVENTORY
   V2-12 says no byte check exists for `sem_vm` artifacts and the SHA-256 pins in `sem_vm.rs` are by hand
   [R `panzk/docs/ZKVM_INVENTORY.md:497-499`]; Rust "solves the emitted rows" and has no compiler copy
   (V2-3/V2-5 now closed, `:445-466`). `hcov` (B-6) is a Rust property argued in prose.

**Sheetpan receipt IVC.** `binPcs_opening_sound` (dsig) → `SheetpanStepSound: sheetpan_pow_binPcs_opening_sound`;
`ScopedSheetpan: receipt_contract` → `ScopedSheetpan: local_step` → `straightline_ivc_knowledge_sound` →
`ScopedSheetpan: knowledge_sound`. Breaks: B-11..B-14 (lowering plan ↔ Rust loader, claim split,
four coprocessor claim-to-relation soundnesses, recursive-verifier linkage) are all open. The module doc
also says "Not covered: that the object step proof named by a receipt's `stepProofTag` verifies"
(`SheetpanStepSound.lean` header).
`BinExtRecursion.flatSpineStep_implies_chained_steps` is a separate, definitional IVC statement that
`StraightlineIvcReduction` supersedes (its header `:4-7` says so).

**Pancake / HOL4 chain (claim 1 of theorem-chain.md).**
`checkText_sound`/`linkFastSem_residual_sound` → `panEvaluateEquations_of_article_export` →
`pan_evaluate_port` → `linked_article_pan_evaluate_port` → (`pan_sound` | `pan_params_sound` |
`CallInline.pan_inline_sound` | `TwistRam.*` | `Subword` | `AppGlue.angelic_witness_sound`) →
`hol_linked_article_panSem_*` → descriptor `Sat`. Breaks: B-19..B-22 (the link-model representation,
residual axioms, injectivity, and the article-text checks are hypotheses or run-time checks).
The `emitted_*` theorems compose with `pan_sound_strong`, **not** with the HOL4 bridge: there is no
`emitted_pan_sound` variant concluding about `panSem$evaluate` [I from grep of CompilerBridge].
Verifier → `Sat d pub wit` (theorem-chain row 7A): panzk has no theorem using dsig's
`PiopZkSoundMain`/`SlabExtractorBridge` on `panDescriptor` (grep: only `Passkey/JointWhirP256.lean`
and `RefinementContract` touch those bridges; JointWhirP256's linked P-256 schedule pins were deleted in b606afdc2).

**Mirrors / hand models.** `PanZk.Pancake.Pan.evaluate` is a hand port; it is now related to HOL4
`panSem$evaluate` by `pan_evaluate_port` under B-19..22 (previously only 79 vector replays). ZkLean's
`HasType` is a hand model of the Lean kernel. `ValidSpineStep` (A3) is a hand model of recursion.

---

#### D. Gates in this tree

- `#assert_std_axioms` (dsig `Dsig/Tactics/StdAxioms.lean`, subset of {propext, Classical.choice,
  Quot.sound}): **267 uses in 39 files** [R grep]. Covered: all sem_vm headliners (`compile_refines`,
  `book_sound`, `entry_sound`, `books_sound`, `book_sound_ports`, `field_rows_rejected`, all
  `SemReg.*`, all `ExecLookup` names, `books_*`), all `hol_panSem_*` and `hol_linked_article_*`,
  `linked_article_pan_evaluate_port`, `pan_evaluate_port_nonvacuous`, the Sheetpan chain, BinExtRecursion
  headliners, PortChecks `shift_link_rejects`/`aligned_link_rejects`.
  **Not asserted in-tree:** `pan_sound`, `pan_sound_strong`, `pan_complete`, `emitted_sound`,
  `emitted_pan_sound`, `compile_prog_correct`, `checkText_sound` (their files carry no
  `#assert_std_axioms`; theorem-chain.md checked them by hand on 2026-11-29), and
  `PortChecks.shift_check_sound`, `aligned_link_sound`. With 0 axioms/sorry in the tree the risk is low.
- `#guard`: 264 occurrences [R grep count]. Per commit 30c0cf9b (2026-12-10) dsig KAT/falsifier checks
  moved to a compiled `dsig-kats` exe; panzk `#guard`s remain.
- Run-time gates: `panzk-art --check-port` / `--link` / `--residual` (`ArtCheck.lean:226-357`), driven by
  `panzk/articles/pancake/check.sh`; `tests/refused_link_exits_nonzero.sh`; `panzk-emit --check`
  (byte equality of descriptors, per theorem-chain.md). No byte check for `sem_vm` books (V2-12).
- No lock/hash files in this tree.
- Import coverage: irrelevant to building (the `PanZk.+` glob builds every module), but three root
  emitters (`ZkHolSlabEmit`, `ZkLeanSlabEmit`, `ZkLeanUpgradeEmit`) are not exe targets.

---

#### E. Observations

- **E-1 (mid-edit, cross-tree, high).** panzk builds against the dsig **working tree**. `git diff` shows
  `dsig-v2/lean/Dsig/Spine/Batch.lean` uncommitted (≈1,372 lines changed): `structure BinPcsSpec` and
  `BCIKS20_UniqueDecodingBaseFoldSound` are gone from the working copy (present at HEAD `:910`, `:1065`),
  replaced by `BinPcsShape`/`CWYZ26_AffineBaseFoldSound`. `PanZk/Zkvm/SheetpanStepSound.lean` then still
  used `BinPcsSpec` and `BCIKS20_UniqueDecodingBaseFoldSound` (since ported to `CWYZ26`; also
  `dsig-v2/lean/Dsig/Spine/SheetpanIvcBridge.lean`, `Dsig/ConcreteSecurity/BinPcsPlan.lean`). As the
  trees stand on disk, SheetpanStepSound will not elaborate until it is ported [I]. In panzk itself only
  `PanZk/Bushel/VatProofs/CommonsMindSimulation.lean` is modified (77 lines, proof-script repair only, no
  statement changes) [R].
- **E-2 (claim 1 has moved).** theorem-chain.md (2026-11-29) claim 1 P0 "no HOL4 panSem import, port
  equation stated nowhere" (`dsig-v2/notes/theorem-chain.md:129-150`, rows 0 and 2) is **out of date**:
  `panzk/articles/pancake/panSem.ot.art.xz` is vendored, the port equation is `pan_evaluate_port`
  (`HolMeta/PanSemPort.lean:1497`, iff, nonvacuous at `:2329`), and the article-to-equations step is
  `panEvaluateEquations_of_article_export` (`PanSemArticleBridge.lean:2310`). What remains open is
  narrower: B-19 (`PanSemArticleModel` over the link model is never constructed; `BaseDischarge` covers 7
  fields), B-20 (residual axioms), B-22 (injectivity), B-21 (article checks are run-time, file reading
  unverified). Row 7A (verifier ⇒ `Sat`) is still missing in panzk. Row 6B ("spine not imported by
  panzk") is out of date: `SheetpanStepSound` imports `Dsig.Spine.Batch`. Line numbers moved:
  `pan_sound` is `PanCorrect.lean:89` (was :88), `emitted_sound`/`emitted_pan_sound` are
  `Artifact.lean:755`/`:792` (were :480/:503).
- **E-3 (docstring drift).** `SemVmFuelDescent.lean:19` says "the **seven** books `sem_vm` loads"; there
  are **13** (`SemVmRegionsEmit.lean:33`, `allSemBooks` `:3074-3077`). ZKVM_INVENTORY V2-1 (header named a
  nonexistent `compileSemRegion`) is fixed: the header now names `SemReg.*` [R `SemVmRegionsEmit.lean:22-28`].
- **E-4 (free relations make the sem_vm headline weaker than it reads).** `book_sound`'s conclusion
  `BookSem b heap sponge r` is relative to a heap and a sponge relation the caller picks; nothing in Lean
  picks the Keccak sponge, and the heap is not bound to the pre-state root. The SemVmRefine header
  (`:22-27`) says "those three are the only hypotheses", which is accurate, but the hash meaning and the
  heap's origin are outside the theorem.
- **E-5 (definitional IVC).** `flatSpineStep_implies_chained_steps` proves a property of an inductive
  that is defined as a valid chain; its header advertises "IVC soundness". The real extraction statement
  is `straightline_ivc_knowledge_sound`, which is conditional on B-10..B-14.
- **E-6 (tautological instance).** `checkedIntegrityCarriers` instantiates `IntegrityCarriers` with a
  "real" system that is the ideal world; it demonstrates satisfiability only. `HidingCarriers` has no
  instance and a free `Hd`, so `real_view_noninterference` is as strong as whatever `Hd` a caller supplies.
- **E-7 (decorative existential).** `angelic_witness_sound` (`AppGlue.lean:733`) opens with
  `∃ w_angelic, (∀ v ∈ P.witnessVars, w_angelic v = sIn.vars.getD v 0) ∧ …`; `w_angelic` is determined by
  `sIn` and appears in no other conjunct.
- **E-8 (things that are solid).** 0 axioms/sorry/opaque/native_decide; sem_vm hypotheses all shown
  satisfiable by kernel-checked teeth, and load-bearing by negative teeth (`tooth_heap_load_bearing`,
  `tooth_field_rows_load_bearing`, `tooth_field_tail_load_bearing`, `tooth_unconstrained_lane_forges`,
  `tooth_equal_fuel_cycle_forges`, `tooth_cost_zero_no_descent`). ZkTls provenance is stated as
  "accept ⇒ fact ∨ named forgery event" with no assumption on primitives.
- **E-9 (ZKVM_INVENTORY status).** `panzk/docs/ZKVM_INVENTORY.md` was last touched 8119fe11 (2026-12-11)
  and already annotates V2-3, V2-4, V2-5, V2-6 as closed on 2026-12-11; V2-8 (arena not bound to
  `pre_root`), V2-9, V2-10, V2-11, V2-12 have no closing note [R `:470-499`] and are consistent with B-2
  and C.6.


# Appendix C: hfhss/lean and qsag (lean, aeneas)

Helper reader output, reproduced whole (`hfhss-qsag.md`); headings demoted two levels. Section letters A-E inside are that reader's own (headline, ledger, composition, gates, observations).

### Lean assumption ledger: hfhss + qsag

Survey date 2026-12-11, repo HEAD 95298427. Read-only; nothing was built or run. **[R]** = read at the cited path:line. **[I]** = inferred.

#### Coverage

| tree | files / lines | how read |
|---|---|---|
| `hfhss/lean` (Lean v4.37.0-rc2; requires `dsig` from `../../dsig-v2/lean`) | 197 / 62,130 | All files grepped for axiom/sorry/opaque/extern/native_decide, for `structure`/`class` bundles and for headline theorem names. Read: the module docs of TwoPlane3pcSound, IndCpaDAndVerifyBeforeDecrypt, ErasureHonestModel and PcgSacrifice; the statements in LpnPouw §4, RaaMvmdSound §4–4b, ActiveFhe (Z_Q5 fingerprint) and ConcreteSecurity/RealLog; the AuditAxioms header and import list. Older islands (ThreeCustodianNoise, Settlement, MaskBinding, VerifiedGates, AuthenticatedShares) were not re-read; their statements are in theorem-chain.md claim 4 and their line numbers there are now stale. |
| `hfhss/lean-real` (separate Mathlib package) | not counted | Read only for the `RealLog ℝ` instance. |
| `qsag/lean` | 481 files in the tree, about 537K lines; ASSURANCE counts 367 proof modules | Read: ASSURANCE.md whole; the comparator roster (`lean/comparator.json`, 132 theorems); Spec/Assumptions hardness defs (729–960); SigningPrimitiveBounds; the three deployed-WHIR QROM statements; ZkHemV2JohnsonCert whole (header, witness, cert, teeth); WhirEnv/whirInLang/WhirScheduleCert; `rateHalfEnvOf`; the ClosedProtocolReductions header; DistributedAuthRunBound whole; the AuditAxioms header. |
| `qsag/aeneas/lean` (custody MIR), `qsag/aeneas/lean-whir` (WHIR MIR) | – | Read: extract scripts, MIR_VERIFICATION_STATUS.md head, the QsagWhirSpecWeld header, the `verify_qsaghqm2_multiproof_and_rounds_refines_qsag` and `mirStageGatesFp5_sound_for_verifyHemAffineWhir` statements, and the Rust call sites of `qsag_whir_verified::*` in `crates/qsag-agg`. |

**Not reached:**
- **qsag:** Custody (Top/Custody.lean, 5,012 lines), Credentials, Machine/, Oracle/, Threshold internals (UC tsig, MacBlind), `LinkGame.Independent` / `.Hard` bodies, Exec/RefinesBridges.
- **hfhss:** the bodies of StreamReinsPire, Dec5Cryptanalysis, ConsensusTicketSound and C127*.

---

#### A. Headline theorems

##### hfhss (3-custodian dark-PoUW FHE/MPC). There is still no system-level theorem.

| layer | Lean name | file:line | plain reading | non-trivial hypotheses |
|---|---|---|---|---|
| LPN-PoUW correctness (honest run) | `lpn_pouw_e2e_exact` | hfhss/lean/Hfhss/LpnPouw.lean:382 [R] | Three-custodian LPN masking → slab mining → denoise → pair output masking → centered lift mod M31 gives exactly `(X·W)ᵢⱼ`. | `hXp`, `hAp`, `hCp`, `hLtW`, `hC0..2`, `hX`: every intermediate matrix is the honest one mod M31. `hx`, `hw`, `hl1`: \|X\| ≤ 128, ℓ1 column bound, 2·128·l1 < M31. This is an honest-execution statement. |
| LPN-PoUW soundness | `lpn_pouw_e2e_wrong_output_rare` | LpnPouw.lean:413 [R] | If the reconstructed entry is wrong, at most `M31^(4N)/M31^4` probe tuples accept. | Same honest-run equalities for X', C₀..₂ (only Y is adversarial). The conclusion `pairContains (honestPair c) c = false ∧ count ≤ …` is **a conjunction of two independent facts** [R :421-422]: a `decide` fact about indices, and a counting bound over *all* probe tuples for a *fixed* Y. Nothing models that the probes are hidden from custodian c or that Y is chosen without seeing them [I]. |
| 3PC MAC (two-plane Ext2) | `ext2_two_plane_batch_mac_joint_sound` | TwoPlane3pcSound.lean:2776 [R] | For value errors fixed before (Δ, χ), the accepting (key, batch-challenge) tuples are < 2/p61² of the total. This covers the zero-divisor deviations of Z_p61 × Z_m61. | `hne`: some value error is nonzero. The errors `valErr*` and `macErr*` are **universally quantified constants**. There is no adversary view: "Δ unknown to the adversary" is modelled only as "count over all Δ" [R docstring :2763]. |
| MAC (Fp61, older) | `mac_stream_forgery_fp61`, `mac_many_streams` | AuthenticatedShares.lean, ConcreteSecurity/Combinatorial.lean (not re-read) | ≤ 1/p61 per stream; non-adaptive. | Same fixed-error shape (theorem-chain.md claim 4 #8–9). |
| Sacrifice (now composed) | `sacrifice_mac_test_accepts_le` and siblings | PcgSacrifice.lean (module doc) [R] | At most 3N² of N³ (coin, weight, key part) triples accept. `sacrifice_accepts_error_chosen_after_coin` shows the attack when the error is chosen after the coin. | Boundary stated [R doc]: "the coin and weights are uniform and independent of the committed errors". In Rust that is the release order plus the random-oracle model; neither is modelled. |
| Fingerprint over Z_Q5 (gap 12' closed) | `fingerprint_forgery_zq5`, `fingerprint_tau17_forgery_zq5` | ActiveFhe.lean:500, :662 [R] | Acceptance mod Q5 ≤ Q5/229 per key coordinate, via `crt5_nonzero` (:349), which now has a consumer. τ = 17 gives > 2^128. | Key uniform; error fixed beforehand. |
| Settlement (miner) | `two_prime_settlement_sound`, `settle_integer_gemm_sound` | SettlementSoundness.lean:295, :335 [R grep] | Dual-prime Freivalds; unchanged since 11-29. | Range bounds that the Rust checks at runtime. Fiat–Shamir is not mechanized. |
| Verify-before-decrypt | `verify_before_decrypt_blocks_malformed_ct_oracle` | IndCpaDAndVerifyBeforeDecrypt.lean §3 [R doc] | A forged Y* reaches `dec` on ≤ 1/(p61⁵·m61³) of probes. | Range condition `2(H·l1 + H + Q·zmax) < p61·m61`. |
| RAA vMVMD settlement | `raa_mvmd_sound`, `standard128_qstream_recursive_sound` | RaaMvmdSound.lean:910, :1095 [R] | ℓ-round t-sparse acceptance bound. | **`hcode : CodeDistance …`** (see ledger B). It is discharged only for `repCode` (`*_rep32`, :1218-1266). For the RAA encoder it is refuted at identity permutations (`raaEncode_identity_perms_not_codeDistance` :1196). |
| Honest joint rounding | `worstcase_correct`, `pt6_3c_worstcase_delta21/23` | ThreeCustodianNoise.lean (theorem-chain #1–5; not re-read) | Worst-case honest decryption correctness at the qwen35 widths. | Satisfiable; instances by `decide`. |
| Erasure | `corrupt_except_one_full_view_hides_erased_target`, `uniform_zero_sum_refresh_hides_target_share` | ErasureHonestModel.lean (doc) [R] | Statistical hiding of a revoked share against n−1 or n−2 corrupt custodians in an explicit view structure (`CorruptExceptOneViewR` :1557). | Ideal OS-entropy uniform shares. Ed448 unforgeability is not a Lean assumption: the unsigned-receipt forgery is a falsifier only. |
| Consensus / DPWT | `dpwt_public_verify_sound_or_collision`, `merkle_verify_sound_or_collision` | ConsensusTicketSound.lean:508, :85 [R] | Accept ⇒ the committed leaf, or an explicit `HashCollision` witness. | None: a standard extract-or-collision statement. |
| Concrete security | lattice rows, e.g. `phBlocksOK_sound` | ConcreteSecurity/PrimalHybrid.lean:389 [R] | Each attack cost is ≥ the bound in the repo's `CostModel`. | **`R : RealLog K`** (log₂/π/e laws) and the `CostModel` itself (B). |

**Missing in hfhss (same as theorem-chain.md claim 4 P1-1):**
- no theorem whose subject is a protocol run with a corrupt-custodian strategy;
- no "abort or correct output" theorem;
- no view/simulator for the semi-honest privacy claims.

[R: grep found no theorem names with run, adversary or ideal-functionality shape, beyond `lpn_ideal_sim`.]

##### qsag

| layer | Lean name | file:line | plain reading | non-trivial hypotheses |
|---|---|---|---|---|
| Opening / proximity (PCS, deployed Johnson400 tags 16–17) | `zkHemV2_deployed_succinct_qrom_gameBound_128` (Top roster) = `zkHemV2_deployed_johnson400_succinct_qrom_soundness_128` | Top/ClosedProtocolReductions.lean:439; Protocol/Aggregation/ZkHemV2JohnsonCert.lean:205-275 [R] | For every 16 ≤ logCells ≤ 28 and every Q ≤ 2^64-query quantum Fiat–Shamir adversary against the **Lean model verifier** `whirOracleIop (deployedJohnsonEnv n) (zkHemV2ProdSched n) 10544`, if the statement is outside `whirInLang`, then Pr[accept] < 2^-128. | `hx`: statement not in the language. **`hRoots`**: on every accepting oracle/output, every queried leaf opens consistently to the transcript's roots under `M.root`. This is a Merkle-binding premise stated as a universal fact about every accepting run. **`hMerkle`**: the Merkle-collision event has mass ≤ `merkle400QromBound Q`. `M`, `codec` and `aux` are arbitrary. **`SeededScheduleCert` is no longer a hypothesis:** `deployedJohnsonScheduleCert` (ZkHemV2JohnsonCert.lean:171) constructs it for all 13 sizes (`decide +kernel` per size). |
| Same, rate-half (tags 18–19) | `zkHemV2_rateHalf_succinct_qrom_gameBound_128`; `zkHemV2_rateHalf_all13_budget_lt_128` | ClosedProtocolReductions.lean:505; ZkHemV2RateHalfCert.lean:177, :213 [R grep] | Same shape at 20,240-bit challenges via `deployedRateHalfScheduleCert` (:166). | Same `hRoots` and `hMerkle`. This closes theorem-chain P1-2 at the Lean-model level. |
| Claim reduction / front sumchecks (Thm V2.1 front) | – | – | **Missing** [I; no new names found]. `whirInLang` (ClosedWhirSchedule.lean:563) is "∃ P of bounded degree agreeing with the committed table at the threshold with `initClaim P = claim`": a PCS language, not the R1CS relation. | – |
| Program means what it says (migration) | `zkHemV2_r1cs_migration_extract_or_qrom_128_break` | QsagChallenge.lean roster; ASSURANCE.md:80 [R] | One accepted migration step gives either valid legacy ownership (extracted witness, prime curve order, fresh nullifier) or an out-of-language statement that the PCS verifier accepted. | **`hCodeSound`**: "in-language ⇒ `realCurveR1csScheme.ownsKey` of `extract sub`". This is an assumption that the circuit plus extractor encode ownership. ASSURANCE.md:80 lists it, with Merkle root consistency, as open. |
| Signing EUF-CMA | `hulsing_closed_multihop_euf_cma_bound_of_primitive_bounds`, `jortsProd_pq_qrom_exec_euf_cma_lt_2_neg_128_of_primitive_bounds` (and baggy / corduroy / slhDsaW16 siblings) | Protocol/Signing/HulsingClosedMultiHop.lean:3365; QsagChallenge.lean roster [R] | Executable EUF-CMA win probability on the actual keygen ≤ `globalSlotBudget`, and < 2^-128 at production parameters. | **`H : SigningPrimitiveBounds …`** (HulsingClosedMultiHop.lean:3326): PRF (msg, sec), ITSR, SM-DT-(open-seed) TCR, SM-DT-PRE and SM-DT-UD hardness against classes `msgClass…udClass` that are **fields of the same structure**, plus membership of the specific reduction adversaries. So the bound says: Adv(A) ≤ budget + Σ Adv(Bᵢ) for named reductions Bᵢ. `qEval ≤ 2^48` appears only inside `pqQrom256PrimEps qEval`; nothing ties qEval to the Bᵢ's real query counts [I]. |
| Threshold = single signer | `threshold_sig_perfectly_indistinguishable_from_single_signer`, `tsig_real_eq_ideal_or_forgery`, `uc_production_threshold_forgery_transfer` | roster [R names only] | Not read. ASSURANCE.md:46 says byte-identical signatures on matched randomness. | Not reached. |
| Custody | `distributed_authRun_adaptive_unsafe_release_bound` | Top/DistributedAuthRunBound.lean:17 [R] | Pr[unsafe release] ≤ (εPrf + tagGuess + εDigest)·(parties·b) + εWal. | **`indep : G.Independent`**, **`hard : G.Hard … εPrf εDigest`**, and **`wal : GameBound walCollisionGame εWal`**. The bodies were not read. |
| ZK simulator | `all_fold_projected_four_view_sim` | ZkHemV2ComposedZkAndCerts.lean:1345 [R grep] | Unchanged since 11-29 (same line). HVZK coin bijection for the Stage-0 view plus the mask line. | Public-determination premise and good-coin premises (theorem-chain 5b). Not in the comparator roster. |
| Rate-half ZK | `rateHalfJohnson_view_simulated` | ZkHemV2RateHalfJohnson.lean:35 [R grep] | New since 11-29; not read. | – |
| Artifact Rust (MIR) | `verify_qsaghqm2_multiproof_and_rounds_refines_qsag` | aeneas/lean-whir/QsagWhirVerified/PayloadVerifier.lean:155 [R] | The extracted Rust function equals the Lean function `payloadWire …`, which parses the public-HemQuintic wire proof. | No hypotheses. But see C: production does not call it. |
| Artifact Rust (MIR) → spec verifier | `mirStageGatesFp5_sound_for_verifyHemAffineWhir` | aeneas/lean-whir/QsagWhirVerified/ProtocolWeld.lean:361 [R] | If the MIR bridge and OOD pin checks return true **and** the spec-level `hCascadeWit`, `hCandWit`, `hCosetsOk` and `hTailOk` hold, then `Qsag.verifyHemAffineWhir` accepts. | Most of the verifier is in the hypotheses; the MIR part is three scalar checks. |
| Concrete number | `publicHemQuintic_budget_lt_128`, `zkHemV2_packed_all13_budget_lt_128`, `multidepth_recursive_budget_lt_128` | roster [R] | Rational arithmetic < 2^-128 (theorem-chain #12, #16, #17). | Q ≤ 2^64. |

---

#### B. Assumption ledger

| name | where | plain meaning | consumed by | discharged? | satisfiable / vacuity |
|---|---|---|---|---|---|
| `RealLog K` (structure) | hfhss/lean/Hfhss/ConcreteSecurity/RealLog.lean:34 [R] | An ordered field with log₂, 2^x, π and e obeying the listed laws and 15-digit enclosures. | Every lattice cost bound (Rows.lean:239, 273, 353, 364; Primal, PrimalHybrid, Hybrid) [R] | **Yes**, in the separate package: `realLog : RealLog ℝ`, hfhss/lean-real/HfhssReal/RealLog.lean:45 [R]. | Inhabited by ℝ. The docstring at RealLog.lean:12-13, "No instance is constructed in this repository", is **stale** [R]. |
| `CostModel`, `LweParams` | hfhss/lean/Hfhss/ConcreteSecurity/LatticeModel.lean:38, :48 [R] | Which lattice attack costs count (core-SVP-style constants). | All concrete-security rows | Model choice; nothing to discharge. | – [I] |
| `CodeDistance p n nCode dMin num den enc` (Prop structure) | hfhss/lean/Hfhss/RaaMvmdSound.lean:892 [R] | Linear code `enc` mod p has every nonzero message at weight ≥ dMin, with relative distance ≥ num/den. | `raa_mvmd_sound` :910, `_bits` :928, `raa_batch_recursive_sound` :962, `{everyday80,standard128}_{m31,qstream}_recursive_sound` :1041-1099 | For `repCode` only (`repCode_codeDistance_quarter`, :1174-1180) [R]. **Not for `raaEncode`.** At identity permutations it is false (:1196); random-permutation distance is "not proved" (:1112-1118) [R]. | If Rust ships RAA encoding [I; not checked which code the Rust uses], the RAA soundness rows are unconditional only for the Rep₃₂ code. |
| `RingEnd τ` (Prop structure) | hfhss/lean/Hfhss/StreamReinsPire.lean:184 [R] | τ is a ring endomorphism. | StreamReinsPire | Not checked. | – |
| Uniform / independent coins and errors fixed before keys (implicit; no named binder) | TwoPlane3pcSound :2776, AuthenticatedShares, ActiveFhe :500, PcgSacrifice (doc), LpnPouw :413 [R] | The adversary's errors (or Y) do not depend on the key, coin or probe. | All hfhss malicious-security bounds | **No.** No view-independence lemma exists (theorem-chain P1-2 still open) [R grep: no "view" theorem for MAC keys; PcgSacrifice states it as the boundary]. | Not vacuous; non-adaptive. |
| `SigningPrimitiveBounds E latch suite p cover prim` | qsag/lean/Qsag/Protocol/Signing/HulsingClosedMultiHop.lean:3326 [R] | Six hardness props (PrfHard ×2, ItsrHard, SmDtOpenSeedTcrHard, SmDtPreHard, SmDtUdHard) at ε = prim (and cover), against classes the user picks, plus membership of the six reduction adversaries. | `hulsing_closed_multihop_euf_cma_bound_of_primitive_bounds` :3365; all `*_lt_2_neg_128_of_primitive_bounds` (roster) | **Never discharged (by design)**: these are cryptographic assumptions on SHAKE/SHA2/Keccak. `concrete_exec_euf_cma_spec_assumptions_witness` (ClosedProtocolReductions.lean:669) [R name] appears to be a satisfiability witness for the sibling `jorts_baggy_closed_euf_cma_spec_assumptions_bound`; not read. | Classes are free, so one may take each class to be exactly the reduction's adversaries; the hypothesis is then "these six specific adversaries have advantage ≤ prim". That is meaningful [I]. Assumptions.lean:14-20 [R] admits that running time is not modelled and that `SmDtPreHard` is false for the unrestricted class. |
| `SmDtTcrHard`, `SmDtPreHard`, `ItsrHard`, `PrfHard` | Spec/Assumptions.lean:729, 746, 761, 779 [R] | Game win probability ≤ ε for every adversary in class 𝒜 over a uniform challenger. | Above; also custody and PRF hops | Assumption. Refuted for degenerate hashes and for unrestricted classes (doc :17-20) [R]. | Non-vacuous only for restricted classes [R doc]. |
| `DecisionRlweHard`, `ModuleSisHard`, `DualLpnHard`, `RegularDualLpnHard`, `RegularExpandAccumulateDualLpnHard` | Assumptions.lean:825, 840, 859, 897, 950 [R] | Lattice and LPN hardness. | Threshold/PCG custody (not traced) | Assumption | – |
| `PosixFsyncContract`, `AuthenticatedChannelContract`, `KeyErasureContract`, `DitHardwareContract`, `SimtWorkgroupContract`/`WellFormedSimtContract` | Assumptions.lean:4604, 4808, 4964, 5148, 5203/5231 [R] | Platform laws: fsync durability, authenticated channels, key erasure, DIT/DOIT constant-time hardware, GPU SIMT uniformity. | Custody/Machine theorems (not traced) | Instances in Exec/PlatformContractInstances and Machine/PlatformContractInstances (imported by Top/SecurityBounds.lean) [R imports]. Whether these are the real platform or toy models was not read. | ASSURANCE.md:78 lists channel privacy, MAC provisioning and storage as deployment assumptions. |
| `hRoots` (binder) | ZkHemV2JohnsonCert.lean:221; ClosedProtocolReductions.lean:439, :505 [R] | Every accepting run's queried leaves hash to the transcript roots. | Both deployed QROM theorems; migration | **No** (ASSURANCE.md:81 [R]). | It is stated for *all* oracles H and outputs o. Its satisfiability for a real 400-bit Merkle `M` is not shown [I]. It plays the role of Merkle binding. |
| `hMerkle` / `merkle400QromBound Q` | same [R] | The quantum collision-finding mass for the 400-bit Merkle hash is ≤ the stated bound. | Same | **No** (ASSURANCE.md:80-81) [R]. | Assumption about Keccak/Poseidon2 as a random oracle. |
| `hCodeSound` | migration roster theorem [R] | The PCS language at the committed root implies legacy-key ownership of the extracted witness. | `zkHemV2_r1cs_migration_extract_or_qrom_128_break` | **No.** Open per ASSURANCE.md:80 [R]. | This is the whole circuit/front-end correctness obligation, carried as a hypothesis. |
| `LinkGame.Independent`, `LinkGame.Hard`, `wal` GameBound | Top/DistributedAuthRunBound.lean:18-20 [R] | Independence of schedule from…; PRF/digest hardness; WAL-collision bound. | `distributed_authRun_adaptive_unsafe_release_bound` | Not traced. | Not reached. |
| `SeededScheduleCert env n` / `WhirScheduleCert` (RBR certificate) | ZkHemV2PackedFiberCerts.lean:1319; ClosedWhirSchedule.lean:592 [R] | A Boolean round-by-round state function whose per-round flip counts meet the schedule bounds. | All closed QROM theorems | **Discharged now** for the deployed tags 16–19, all 13 sizes: `deployedJohnsonScheduleCert` (ZkHemV2JohnsonCert.lean:171), `deployedRateHalfScheduleCert` (ZkHemV2RateHalfCert.lean:166) [R]. The legacy nv = 24 `deployed_whir_exec_closed_qrom_128` still takes it (ClosedProtocolReductions.lean:39-42) [R]. | Inhabited (`inhabited_deployedJohnsonScheduleCert_all13` :279). Built on proved `sliced_singleStep_bridge_four_challenge_bound` (Cwyz26EqualDegreeAndMultiFold.lean:1967). No DKT26 reference in the three cert files [R grep: 0 hits]. |
| `CoinBijectionSimulated` premises (public determination of mask claim/opened values; good coins) | ZkHemV2ComposedZkAndCerts.lean:1345 [R via theorem-chain] | See 5b. | ZK top theorem | Unchanged | Satisfiable |
| `axiom` declarations | – | – | – | **None** in hfhss/lean or in the qsag Lean trees [R grep]. | – |
| `sorry` | `qsag/lean/QsagChallenge.lean` 132, `aeneas/lean/QsagVerifiedChallenge.lean` 68, `aeneas/lean-whir/QsagWhirVerifiedChallenge.lean` 141 [R] | **Comparator challenge stubs**: statement-only files with `set_option warn.sorry false` (QsagChallenge.lean:172), replayed against the solution modules per `comparator.json`. | – | – | Not proof gaps. None in hfhss, and none in any qsag proof module [R grep]. |
| `native_decide` / `implemented_by` / `extern` / `opaque` | – | – | – | None in either tree. Kernel `decide +kernel` is used [R]. | – |

---

#### C. Composition and where it breaks

**hfhss.** The Z_Q5 fingerprint chain and the sacrifice chain now compose. Everything else remains islands:
- `crt5_nonzero` → `fingerprint_forgery_zq5` → `fingerprint_tau17_forgery_zq5` (ActiveFhe.lean:349 → :500 → :662) [R]. This closes theorem-chain claim 4 P1-3.
- PcgSacrifice composes the coin bound with the weight bound and the MAC key part into one 3N²/N³ count [R doc]. This closes P1-5 (sacrifice).
- TwoPlane3pcSound adds a batched Ext2 MAC bound, but with fixed errors.
- LpnPouw "e2e" composes the honest algebra with a fixed-Y probe count.

Still missing:
1. The view-independence lemma for Δ / ξ / probe keys (P1-2).
2. The two-dealer argument for `range_check_sound` (VerifiedGates.lean:86 still takes `h12`/`hy2`) [R].
3. A Mode-B Freivalds instance. `public_freivalds_k_sound_ratProb` is now used once, in ZeroCustodianRlwe.lean:441 at qRlwe, not at p61 [R].
4. The run-level theorem (P1-1).

Rust links in hfhss are docstring citations plus hand-transcribed constants. There is no extraction [R headers cite `crates/dark-3pc-core/src/mpc/ring.rs`, `dark-pouw/src/threshold_decrypt.rs`, `hfhss-wire/src/erasure.rs`].

**qsag aggregation chain (Lean side):**
- CWYZ26 sliced bridge, Johnson list bound, OOD and Lehmer distinct-fiber counts (proved), then `RateHalfSchedWitness.checkOk` (kernel decide per size), then `buildPackedWhirCertForSched` (RateHalfWhirCertCore.lean:4286), then `SeededScheduleCert`.
- That feeds `zkHemV2_deployed_succinct_qrom_soundness_128` (ZkHemV2PackedFiberCerts.lean:1251), then the Top roster theorem.
- This replaces theorem-chain 11-29 links 11–14 (DKT26-cited Stage-0, conditional `sc`) [R].

**Breaks between the Lean model and the Rust that runs:**
1. **Verifier model ≠ Rust v2 verifier.** `whirOracleIop` / `whirInLang` (ClosedWhirSchedule.lean:563-575) is a Lean re-model. There is no refinement from `crates/qsag-agg/src/zk_hem/v2/{pcs,protocol}.rs` to it [I: no theorem found mentioning both]. The front R1CS sumchecks are outside `whirInLang` entirely.
2. **The Fiat–Shamir encoding differs** [R]:
   - **Lean:** each round gets one uniform 10,544-bit (or 20,240-bit) oracle output. Field challenges come from disjoint 400-bit slices; query positions come from a **Lehmer sampler on bits ≥ 2000** (RateHalfWhirCertCore.lean doc §3; `deployedJohnsonEnv.chalPos = whirDistinctPosition`, :1682).
   - **Rust:** a sponge with a **400-bit chain value** (hash.rs:1-2). Query indices come from `squeeze_distinct_indices`, which does rejection-style redraw-until-distinct over 8-byte words (hash.rs:1351-1397).
   - The repo's own tooth `tooth_400bit_seed_cannot_drive_deployedJohnson_queries` (ZkHemV2JohnsonCert.lean:305) shows the Lean sampler collapses at 400 bits. So the theorem's `codec`/`FsCodec` is not the Rust transcript, and no statement relates them [I].
   - Side finding [R]: `squeeze_distinct_indices` returns `(0..target)`, fixed positions, if `squeeze_into` fails (hash.rs:1367-1369, 1383-1385). I did not check whether that branch is reachable.
3. **MIR extraction (the "about the artifact" kind).**
   - **Custody `qsag-verified`.** This is a separate `no_std` crate that production crates depend on (path dep in `crates/qsag-{core,quorum,cred,hd,policy,addr,accel,fts}/Cargo.toml`) [R]. ASSURANCE.md:17 reports 174/197 functions production-called by a *lexical* inventory [R].
   - Its modules: authenticated_belt, belt_latch_kernel, cred_and_hd_guards, fips205, goldilocks, keccak, opening_guard, pants_and_quorum_guards, policy_and_addr, rss_cut_session, threshold, tower (aeneas/qsag-verified/src/lib.rs) [R].
   - Verified refinements named in MIR_VERIFICATION_STATUS.md [R]:
     - Goldilocks add/sub/mul/inv → `Qsag.Goldilocks`;
     - GF(2^8) / GF(2^128) tower mul;
     - Keccak round, 24-round permutation, sponge squeeze, WOTS chain;
     - `BeltLatchKernel::bind`, `StatefulVelocityGuard::authorize_spend` and `MlDsaReleaseGate::try_release_z_share` → spec machines (`velocity_extracted_step_refines`, `mlDsa_extracted_step_refines`).
   - ASSURANCE.md:81-83 [R]: the production `BatchMacTag` has no MIR refinement.
   - **WHIR `qsag-whir-verified`.** Production `qsag-agg` calls only these from it [R grep of `crates/qsag-agg/src`]:
     - Fp5 arithmetic: `fp5_add/sub/mul/neg/scale/frobenius`;
     - canonical decoders;
     - `verify_ood_pin_eq_fp5` (one equality, pcs.rs:2291, hem_quintic/whir.rs:659, rows.rs:438);
     - `eval_quadratic_sumcheck_wire_fp5` (protocol.rs:2269);
     - Merkle pair ordering `step_merkle_pair_order_{400,gl24}`;
     - `canonical_query_group_idx`;
     - `verify_quintic_schedule_envelope` (params.rs:208, whir.rs:644);
     - `verify_qsaghqm2_header`;
     - `compute_steiner_multiproof_siblings`;
     - `checked_quorum_sum`.
   - **The whole-verifier function `verify_qsaghqm2_multiproof_and_rounds` is NOT called by production.** It is tied to the fast production verifier `verify_hem_quintic_128` only by a differential test (`crates/qsag-agg/tests/whir_fast_verifier_equiv.rs:1-3`) [R]. Its Lean refinement target `payloadWire` is a parser/checker, not `whirOracleIop` [R PayloadVerifier.lean:155].
   - `verify_cwyz_duet_fold_step_fp5` and `verify_cwyz_bridge_claim_step_fp5` appear in qsag-agg only under `#[cfg(test)]` (field5.rs:1052-1081, tests module at :577) [R].
   - The "86/86 weld coverage" gate is **lexical**: each extracted function must appear in a theorem whose statement also mentions a `Qsag.*` declaration (QsagWhirSpecWeld.lean:20-24) [R]. It does not measure link strength.
4. **Migration:** `hCodeSound` carries the circuit ↔ ownership link as a hypothesis (above).
5. **ZK:** unchanged since 11-29. No front-end, LogUp-sumcheck, Merkle-hiding or Fiat–Shamir ZK in Lean.

---

#### D. Gates

- **hfhss AuditAxioms.lean** (978 lines) [R]:
  - Uses `#assert_std_axioms` (dsig-v2/lean/Dsig/Tactics/StdAxioms.lean): a *subset* check of {propext, Classical.choice, Quot.sound}. It has self-tests that reject `sorryAx`, custom axioms and `native_decide` aux axioms [R].
  - 433 `#assert_std_axioms`/`#print axioms` lines in AuditAxioms, plus local ones in 20 files (TwoPlane3pcSound 26, MaskBinding 22, ErasureHonestModel 17, Dec5Cryptanalysis 17, …) [R].
  - AuditAxioms imports AuthenticatedShares, VerifiedGates, MaskBinding and SilentPcg now (lines 28, 44, 37, 40) [R]. This fixes the 11-29 P2 that they were unaudited.
  - The module docstring (:52-59) still names only five modules; that is stale.
- **hfhss import closure:** all 197 files are reachable from `Hfhss.lean` (57 direct imports; the rest transitively) [R: scripted check, no unimported module].
- **qsag `lean/AuditAxioms.lean`** [R header]:
  - Every declaration, including private ones via `import all`, must use ⊆ {propext, Quot.sound}, which is stricter than hfhss (no Classical.choice).
  - It has a negative control and a disk-inventory check that no `Qsag/*.lean` escapes the manifest.
  - ASSURANCE.md:15 says all 367 modules are reachable [R; not independently re-counted].
  - Aeneas packages have `AuditMirAxioms.lean` and `AuditWhirMirAxioms.lean` with the same policy.
- **Comparator manifests** (`lean/comparator.json`: 132 theorems / 6 defs; `aeneas/lean/comparator.json`; `aeneas/lean-whir/comparator.json`) replay the challenge statements against the solutions. ASSURANCE.md:9-13 reports "6/6 paranoid kernels accepting" [R, not re-run].
- `#print axioms` without `#guard_msgs` in Top/DistributedAuthRunBound.lean:55-65 is informational only. The real gate is AuditAxioms [R].
- `#verify_kernel`, `#verify_constructive` and `#tooth` (`Qsag.Tactic.AssuranceKit`), and `#counterexample_as/_vg` (hfhss), act as in-file checks [R].

---

#### E. Observations (what changed since theorem-chain.md 2026-11-29, and what matters)

1. **qsag P1-1 / P1-3 are substantially closed at the Lean-model level.**
   - `SeededScheduleCert` is constructed for every deployed size of tags 16–17 *and* 18–19. It no longer rests on the cited DKT26 Theorem 5.12; it uses Lean-proved sliced-CWYZ26 counts.
   - The deployed QROM theorems now carry only `hRoots`, `hMerkle` and the (ROM/QROM) idealization.
   - What remains is the **model ↔ Rust** gap: verifier refinement, Fiat–Shamir encoding, and Merkle hash binding. The FS encoding gap is concrete: a 10,544-bit-per-round oracle with a Lehmer position sampler in Lean, against a 400-bit chain-value sponge with redraw-until-distinct in Rust.
   - I would now grade link 14's residue as "the theorem is about a different Fiat–Shamir transform than the one shipped" rather than "vacuous" [I].
2. **qsag "verified Rust" is narrow in the WHIR path.**
   - The production v2 / public HemQuintic verifiers call extracted *arithmetic, decoders and one-line checks*.
   - The one extracted whole-verifier is not on the production path (differential test only).
   - The fold-step checkers are test-only in qsag-agg.
   - Cite the Aeneas link only for the functions listed in C.3.
3. **hfhss still has no run-level malicious-security theorem.**
   - The new "e2e" names (`lpn_pouw_e2e_wrong_output_rare`, `ext2_two_plane_batch_mac_joint_sound`, "End-to-End 3PC Soundness" in the docstring at TwoPlane3pcSound.lean:2762) are per-check counts with errors fixed independently of keys.
   - `lpn_pouw_e2e_wrong_output_rare` conjoins an index fact with a probe count. Its docstring ("even if the miner colludes with any single corrupt custodian c") is stronger than the statement, because c does not appear in the counting conjunct [R :408-422].
4. **CodeDistance for RAA is undischarged, and provably false for some permutations.** Whether `raa_mvmd_sound`'s RAA instantiation is what Rust ships decides whether those settlement rows are conditional [I; Rust not checked].
5. **Stale text.**
   - hfhss RealLog.lean:12-13 says "No instance…": stale, since lean-real constructs `realLog`.
   - The hfhss AuditAxioms module docstring lists 5 modules.
   - theorem-chain.md claim 4 line numbers are shifted, e.g. `fingerprint_residual_indep` 126 → 147 and `crt5_nonzero` 305 → 349.
   - The hfhss README pin counts were not re-checked.
6. **Signing reductions are honest reductions, not absolute bounds.**
   - "< 2^-128" holds given `SigningPrimitiveBounds` at ε = `pqQrom256PrimEps qEval`.
   - qEval is a free number, not a measured query count of the reductions [I].
7. **Not re-checked from 11-29:**
   - hfhss 5' (the default Δ = 2^20 path rests on a float Hoeffding bound);
   - planes5 < 128-bit quantum. `D_LWE` is still 2560 (`crates/dark-pouw/src/compact_mlwe.rs:28`) [R], so the in-flight 2048 risk did not land.


# Appendix D: lean/ (Spec), dreggference/lean, veil, dsig-v2/lean-arklib, dsig-v2/lean-real

Helper reader output, reproduced whole (`small-trees.md`); headings demoted two levels. Section letters A-E inside are that reader's own (headline, ledger, composition, gates, observations).

### Small Lean trees: assumption ledger

Repo `/Users/ember/dev/dregg-winter-workshop`, HEAD 95298427, read 2026-12-11. Read-only; nothing built.
Tags: **[R]** = read at the cited `path:line`. **[I]** = inferred.

| tree | files / lines | toolchain | depends on | local build state |
|---|---|---|---|---|
| `lean/` (`dww-spec`, lib `Spec`) | 11 / 10,230 | v4.37.0-rc2 | `dsig` at `../dsig-v2/lean` [R `lean/lakefile.toml:9-11`] | partial `.lake`: only `OnionHybridKemGame.olean`, `StreamReinsPireGame.olean` (Dec 8) [R] |
| `dreggference/lean` | 9 / 6,307 | v4.37.0-rc2 | `dsig` at `../../dsig-v2/lean` [R lakefile] | partial: `Tactics.olean`, `ZkPoolSpend.olean` only [R] |
| `veil/` (`commonsmind-veil`) | 7 / 4,517 (6 `.lean` modules + lakefile) | **v4.35.0** | `verse-lab/veil` v4.35.0 (pulls cvc5, smt, auto, Loom) [R `veil/lakefile.lean:7`, manifest] | no `.lake` [R] |
| `dsig-v2/lean-arklib` (`DsigArk`) | 5 / 702 | **v4.33.1** | `dsig` `../lean` + ArkLib `a5aa267` (+ its Mathlib v4.33.1, VCVio, CompPoly) [R lakefile, manifest] | no `.lake` [R] |
| `dsig-v2/lean-real` (`DsigReal`) | 5 / 849 | v4.37.0-rc2 | `dsig` `../lean` + Mathlib `v4.37.0-rc2` [R lakefile] | no `.lake` [R] |

How I read them. Whole: every module header of all five trees; all of `lean-arklib` (Axioms, Field, Johnson statements, JL), all `lean-real`
statements and `Audit.lean` header; `Spec/Top.lean`, `Spec/Prelude.lean`; the `assumption`/`safety`/adversary actions of `veil`.
By signature: the headline theorems named below, every `structure`/`class`/`Prop`-valued `def` in `lean/Spec` and `dreggference/lean`.
Grep over all five trees: **0 `axiom`, 0 `sorry`, 0 `admit`, 0 `opaque`, 0 `implemented_by`, 0 `@[extern]`, 0 `native_decide`** (only a docstring
mention at `lean/Spec/DropletSrpm3.lean:231`) [R]. Not reached: proof bodies; most of the 90 theorems in `PreDecryptSketch`, the 51 in
`TabEscrow`, and `AvailabilityAndIcGames`/`BondSlash`/`VaultInvariants` past their headers; the `veil` per-subsystem invariant lists.

No file in these trees appears in the git-status modified list, so none of them looked mid-edit [R gitStatus].

**On the "system contract".** No declaration or docstring in `lean/` uses "contract" (`grep -rni contract lean/Spec` returns nothing).
The only file in the repo matching `system.?contract` is `qsag/lean/Qsag/Exec/CeremonyAtomicityAndAbort.lean`, which is outside these trees [R].
`lean/Spec/Top.lean` is the umbrella. It re-exports about 75 names from 8 modules and calls itself the "single authoritative ... specification"
of the "(t, N, e) grief-repellent Shamir + Ed448 + Dispute58 architecture" [R `Top.lean:11-17`]. So `lean/` is a **dreggference/onion/court
spec** and is not a dsig or panzk system contract.
**What it imports from dsig-v2/panzk:** exactly one module, `Dsig.Tactics.StdAxioms`, which supplies the `#assert_std_axioms` command
[R `Top.lean:9`]. Every other `Spec` module imports only `Spec.*` and `Init` [R grep of imports]. Nothing comes from panzk. `dreggference/lean`
is the same: `Dsig.Tactics.StdAxioms` in `ColDispute.lean:3` and `ZkPoolSpend.lean:3`, nothing else [R].

---

#### A. Headline theorems

##### lean/Spec (dreggference onion, quorum and court spec)

| name | file:line | plain reading | non-trivial hypotheses |
|---|---|---|---|
| `court_no_framing_reduction` | `lean/Spec/CourtNoFramingReduction.lean:696` | If an adaptive adversary gets the Ed448 court to convict the honest operator (`fixedMode`), the explicit reduction `bFrame` outputs a valid break: an EUF-CMA forgery (message not in the oracle log), a collision of `E.H`, or a repeat of the operator's shard nonce. Every signed reply is `oracle m` with `m` logged. | `hWin` (the court accepted) only. Hash, verifier and oracle are arbitrary functions. `bFrame` is a computable function, so the extracted break carries real content. |
| `court_no_framing_reduction_of_injective_rng` | `:737` | Same result with the nonce case removed. | `hRng`: the shard-nonce source `E.rng` is injective. The docstring says the uniform 256-bit birthday bound `q²/2^257` "is not formalized here" [R `:37-38`]. |
| `client_chosen_ctx_breaks_no_framing_zero_forgery`, `client_chosen_session_nonce_…` | `:792` and following | Teeth: with unsalted or client-chosen ctx/session ids, an honest operator is convicted with no forgery and no collision. | `hCorrect` (signatures verify); the equivocation half needs `H` injective, which is legitimate inside a falsifier. |
| `threshold_quorum_phase_simulation` | `lean/Spec/ThresholdQuorumPhaseSim.lean:161` | One NTT slot of the (t,N,e) quorum. There is an explicit coin bijection with `realView sk cts ρ = simView cts (phase sk cts) (simCoinMap ρ)` for every ciphertext list and every coin choice, and any distinguisher `A` equals `reductionB` run on `(ct, U)` alone. | injective nonzero eval points, injective `cor` and `slot`, `m ≤ e`. Boundary: the reduction goes to **phase-revealing** single-key RLWE, and "the slot-wise lift is not formalized" [R `:9`, `:35-40`]. |
| `stream_reins_pire_ind_cpa_two_hop` | `lean/Spec/StreamReinsPireGame.lean:391` | Adaptive multi-query IND-CPA advantage ≤ Σ_b (1-sample RLWE adv of `ksk_reduction` + Q-sample RLWE adv of `query_reduction`), as integer counts over one coin space. | `hU : UniformShift P.Cq P.qc`: shifting the uniform part of a sample coin preserves every count. `R` has only `[Add R] [Mul R]` and no ring laws [R `:152`]. |
| `stream_reins_pire_ind_cpa_eps` | `:417` | `indAdv ≤ 2(ε₁ + ε_Q)`. | `h1 : ∀ B, rlwe1Adv P B ≤ ε₁` and `hQ : ∀ B, …`, quantified over **all** reductions B with no efficiency bound. See E3. |
| `protected_game_advantage` → `hybrid_kem_ind_cca_of_mlkem` / `_of_decaf448` | `lean/Spec/OnionHybridKemGame.lean:540`, `:603` | Hybrid-KEM key ≈ random up to `componentAdv(reduction) + C·Cr·Cu·Q` (the ROM-query bad event). | `comp : Component` (an abstract real sampler plus an injective uniform sampler; ML-KEM and Decaf448 are not modelled at all, so `componentAdv` is the residual), and `rom : RandomOracle` whose `uniformEntry` field is the ROM reprogramming law [R `:214-220`]. |
| `drgblnd1_link_decorrelation` | `:866` | Cover and data frames are indistinguishable up to 3 ChaCha20 PRF advantages per world. | `hH`, `hB : UniformPad …` (ideal pads are shift-invariant). |
| `postcommit_freivalds_soundness` | `lean/Spec/DropletSrpm3.lean:1320` | Honest completeness, plus exact Schwartz–Zippel counts: a wrong committed `y` is accepted by exactly `p^(w-1)` of the `p^w` challenges, and `(p^(w-1))^k` for k probes. | `E : FiniteFieldEnum F p`, a list witness (satisfied by `finPrimeFieldEnum`, `:368`). |
| `shamir_t_collusion_perfect_privacy` | `lean/Spec/PreDecryptSketch.lean:1771` | For t nonzero distinct points, an explicit bijection on randomness maps s₀-share views to s₁-share views. | `[FieldOps F]`, a class bundling field laws as fields [R `:50-78`], instantiated for `Fin p` with p prime. |
| `scrape_dual_screen_completeness_and_soundness` | `:2006` | The dual-codeword screen accepts every codeword and lets at most `r-t-2` challenges ρ through for an off-code reply. | `t+2 ≤ r`, injective points. |
| `bisect_court_false_claim_slashed_or_collision` | `lean/Spec/Dispute58.lean:1257` | With a false terminal claim, every worker strategy is slashed, or `extractTranscriptCollision` **computes** a valid Merkle collision from the public transcript. | `hClaim`, `0 < L`. This is a meaningful (constructive) extractor. |
| `honest_worker_framing_immunity` | `:755` | The honest leaf-pair trace has no fault, and every opening either agrees or `ExplicitHashCollisionExtracted H`. | `hTreeCommits`. **Its conclusion is vacuous for real hashes** (E1). |
| `merkle_opening_binding_or_collision` | `:660` | A verified opening is the committed leaf, ∨ `HasHashCollision H`. | none. Vacuous at any compressing digest (E1). |
| `equivocation_or_fault_witness_never_slashes_honest` | `:1662` | The sound slasher never slashes an honest signer (or a payload-hash collision exists), and a real equivocation pair is slashed. | **`hUnforgeable : ∀ s sig, M.verify pk s sig = true → honestSigned s`**: perfect unforgeability, i.e. every verifying signature is on an honest statement. Also `hDetSlot` (one digest per slot) and the fault-witness predicates. See B. |
| `bond_direct_unbond_extension_prevents_escape` | `:1476` | Under `open_window + court_window + safety ≤ unbond_slots` and timely open/verdict, no withdrawal happens before the verdict, and the slash is positive. | parameter inequalities (envelope). |
| `q_stream_is_prime`, `m31_is_prime` | `StreamReinsPire.lean:410`, `DropletSrpm3` | Pocklington primality certificates, checked by the kernel. | none |
| `m_share_lagrange_wrap_le_one_exact_decrypt` | `StreamReinsPire.lean:1157` | For any m-party Lagrange combination, the phase wraps at most once and rounding recovers `m_pt`. | `hcipher` (the ciphertext equation), `he_abs : |e| < Δ/2 - 1` (noise bound, assumed and not derived from a noise distribution). |

##### dreggference/lean (models of the SBF programs; deployed constants passed as theorem arguments)

| name | file:line | reading | hypotheses |
|---|---|---|---|
| `forged_preimage_yields_collision` | `dreggference/lean/Dreggference/TabEscrow.lean:770` | An accepted PayWord preimage that is not the genuine chain value gives `extractCollision … = some c` with `IsChainCollision`. | `H : D → D` arbitrary. Constructive. |
| `never_overpays`, `refund_conservation`, … | `TabEscrow.lean:402` and following | Conservation over every action sequence. | none beyond the model |
| `zkPoolSpend_requires_pinned_verifier_and_vk` | `ZkPoolSpend.lean:330` | An accepted receipt came from `gate.verifierProgram` with `gate.spendVkDigest` and the right statements root. | none. The theorem unfolds the 7-way `&&` of `checkSpendReceipt` [R `:314-322`]; it says nothing about proof soundness (C3). |
| `zkPoolSpend_cross_program_replay_rejected` | `:450` | Replaying a receipt under another program id is rejected, or `extractSpendCollision` returns a Keccak collision. | constructive |
| `zkPoolSpend_nullifier_single_use` | `:747` | A nullifier cannot be spent twice along any trace. | `hInit` and the trace equations |
| `honest_miner_never_slashed` | `ColDispute.lean:565` | The honest miner is not slashed, ∨ `ExplicitHashCollisionExtracted H S`. | honest cache and Merkle paths. **Vacuous at the real `Digest32` instance** (E1). |
| `equivocation_or_fault_witness_never_slashes_honest` (twin) | `ColDispute.lean:2393` | same as Spec's | `hUnforgeable`, `hDetSlot`, **`hNoFault`** (no witness ever succeeds against an honest statement: assumed, not derived) |
| `echelon_pivots_le_factor_rank`, `corner_4x4_bypass_closed_by_kron_projection` | `ColDispute.lean:1235`, `:1632` | Rank soundness of the kron-projection admissibility check. | `hPrime : PrimeModSpec p` (B) |
| Manifest `manifest_binding_extractor_sound` | `Manifest.lean` (header `:12-15`) | Two openings at one index agree, or `extractManifestCollision` returns one. | header only read |

##### lean-arklib (proximity results through ArkLib)

| name | file:line | reading | hypotheses |
|---|---|---|---|
| `DsigArk.fieldP_prime` | `dsig-v2/lean-arklib/DsigArk/Field.lean:65` | `p = 2^61 − 2^54 + 1` is prime (Lucas test, witness 3, `decide +kernel`). | none |
| `DsigArk.Johnson.arkList_johnson` | `DsigArk/Johnson.lean:228` | For ArkLib's `ReedSolomon.code dom k` on `2^d` points of `E = GF(p^5)`, with any `k ≤ ρ2^d` and agreement `sHi(1 + j/1024)` where `ρ ≤ sHi²`, the list size is ≤ `⌈512/(jρ)⌉`. Unconditional Johnson bound. | `0 < ρ`, `ρ ≤ sHi²`, `1 ≤ j` |
| `DsigArk.JL.arkMca_eq_mcaError` | `DsigArk/JL.lean:67` | The `arkMca` defined here equals ArkLib's `⨆ dom, mcaError (AffineLineGenerator E) (ReedSolomon.code dom k) (1−θ)`. | none. This ties the local definition to ArkLib's, so the next result bounds ArkLib's own MCA error. |
| `DsigArk.JL.arkMca_le_jlCodeMca` | `JL.lean:209` | **DKT26 Thm 5.12 (Johnson-linear MCA) for the WHIR codes**, derived from ArkLib's `ReedSolomon.johnson_lineMCA_probability` and `HiddenDerivative.johnsonE0_lt_closed`. | `jlCodeCert d k θ = true` (a decidable parameter check) |
| `DsigArk.JL.arkModel_DKT26` | `JL.lean:265` | Discharges dsig's named hypothesis `DKT26_Thm5_12_JohnsonLinear_Preprint (arkModel rbr qrom rom)`: list half plus agreement half. | none (`rbr`, `qrom`, `rom` are free) |
| `shippedJL_{rbr,qrom,rom}_ark`, `shippedPairsJL_{rbr,qrom}_ark` | `JL.lean:273-312` | Every shipped Johnson-linear schedule (and the 20 JL pair openings) has rbr ≤ 2^-264, QROM ≤ 2^-targetBits, ROM ≤ 2^-200. | `ACFY24_Thm5_2_RbrTerms`, `ProofOfWork_RbrTerms_AsAnalysed`, and `CDHZ25_QromEnvelope` / `RomEnvelope_AsStated` / `PairRbrTerms_AsAnalysed` / `PairProofOfWork_…` / `PairQromEnvelope`, all on `arkModel`. |

##### lean-real (Mathlib Reed–Solomon results)

| name | file:line | reading | hypotheses |
|---|---|---|---|
| `DsigReal.ReedSolomon.eq_of_close` | `dsig-v2/lean-real/DsigReal/ReedSolomon.lean:84` | Unique decoding: if 2e + k ≤ n, at most one codeword is within e. | none |
| `…ReedSolomon.johnson` | `:100` | Johnson bound `L t² ≤ n t + L n (k−1)`. | none |
| `eq_of_close_fails_one_past`, `johnson_attained` | `:179`, `:191` | Falsifiers: the bounds are tight on `ZMod 3`. | none |
| `…ReedSolomon.badChallenges_card_le` | `:237` | WHIR Lemma 4.10: at most n bad challenges in the unique-decoding range. | **`hBC : BCIKS20_Thm4_1`** |
| `DsigReal.WhirUD.rsList_ud`, `rsMca_ud`, `ud_of_BCIKS20_Thm4_1` | `WhirUD.lean:108`, `:122`, `:150` | Discharges dsig's `BCIKS20_Thm1_4_UniqueDecoding (rsModel …)` from `BCIKS20_Thm4_1`. | `hBC` |
| `shippedUD_{rbr,qrom,rom}_rs` | `WhirUD.lean:157-176` | 7 unique-decoding schedules ≤ 2^-264 / 2^-128 / 2^-200. | `hBC`, plus the ACFY24/PoW/CDHZ25/ROM hypotheses on `rsModel` |
| `DsigReal.WhirJohnson.rsList_johnson` | `WhirJohnson.lean:71` | Johnson list size for `rsModel`. | none |
| `johnson_of_BCGM25`, `johnsonLinear_of_DKT26`, `shippedJL_*_rs` | `WhirJohnson.lean:116-144` | The Johnson and JL regimes for `rsModel`. | `BCGM25_L9_3_JohnsonMca`, `DKT26_Thm5_12_JohnsonLinearMca_Preprint` (named hypotheses here) |

##### veil

There are **no theorems** (0 `theorem`/`lemma` in all 6 modules [R grep]). The tree consists of Veil 2.0 `safety` predicates, `assumption`s,
`#model_check` (explicit-state, "Compiled Native Binary" [R `veil/CommonsMind.lean:466`]), `sat trace`/`unsat trace` (bounded-depth SMT) and
`#check_invariants` (SMT induction), pinned with `#guard_msgs`. Headline: the 16 `safety` properties of the unified model
[R `veil/CommonsMind.lean:447-462`], plus the per-subsystem ones under hardened `assumption`s.

---

#### B. Assumption ledger

Discharge search covered every Lean tree in the repo (`grep -rn` of each name, `.lean` and `.md`).

| name | stated | says | consumed by | discharged anywhere? | satisfiable / vacuity |
|---|---|---|---|---|---|
| `BCIKS20_Thm4_1` | `dsig-v2/lean-real/DsigReal/ReedSolomon.lean:215` | BCIKS20 Thm 4.1: correlated agreement on lines in the unique-decoding range, over every finite field (a statement about defined RS codes) | `badChallenges_card_le`, `rsMca_ud`, `ud_of_BCIKS20_Thm4_1`, `shippedUD_*_rs` | **No.** dsig `Whir.lean:68-75` lists it as not proved. explore-pcs: the UD pairs `n=28..30` "rest on `BCIKS20_Thm1_4_UniqueDecoding`, still a hypothesis for ArkLib's codes" [R `dsig-v2/notes/explore-pcs.md:~250`] | A published theorem; no Lean instance. |
| `BCGM25_L9_3_JohnsonMca` | `lean-real/DsigReal/WhirJohnson.lean:102` | Johnson-regime MCA error ≤ `(m+½)^7 n²/(3ρ sLo |E|)` for `rsMca` | `johnson_of_BCGM25` | No | no schedule uses plain Johnson any more ("`shippedJ` and its theorems are gone" [R explore-pcs]), so this is effectively dead [I] |
| `DKT26_Thm5_12_JohnsonLinearMca_Preprint` | `WhirJohnson.lean:113` | DKT26 Thm 5.12 for `rsMca` (this package's `badChallenges` event) | `johnsonLinear_of_DKT26`, `shippedJL_*_rs` | **Proved for ArkLib's event only** (`DsigArk.JL.arkMca_le_jlCodeMca`). The header says the two events "are not identified here" [R `WhirJohnson.lean:14-18`] | true for ArkLib's MCA; for `rsMca` it is open in Lean |
| `DKT26_Thm5_12_JohnsonLinear_Preprint U` | `dsig-v2/lean/Dsig/ConcreteSecurity/Whir.lean:521` | list half + MCA half for an uninterpreted `U` | dsig `shippedJL_rbr` etc. | **Yes, for `U = arkModel …`**: `DsigArk.JL.arkModel_DKT26` (`JL.lean:265`); the main tree cannot import it (C1) | inhabited by `arkModel` |
| `BCIKS20_Thm1_4_UniqueDecoding U` | `Whir.lean:483` | UD list = 1 and MCA ≤ n/|E| | dsig `shippedUD_*` | From `BCIKS20_Thm4_1` for `rsModel` (`ud_of_BCIKS20_Thm4_1`), not outright; nothing for `arkModel` | conditional |
| `ACFY24_Thm5_2_RbrTerms U` | `Whir.lean:545` | WHIR rbr ≤ max of `termsWith` whenever every round's list/MCA facts hold | every `shipped*_rbr/qrom/rom` in all three dsig trees | **Never.** `U.rbr` is a free function and "no model of the WHIR verifier … defines them" [R `Whir.lean:68-72`, `JL.lean:26-28`] | trivially satisfiable (`rbr := 0`). It is an upper-bound premise on a free variable, so the conclusions are the arithmetic of the formula (E2). |
| `ProofOfWork_RbrTerms_AsAnalysed U` | `Whir.lean:560` | the same with `2^-grind` on query terms; the repo's own analysis, not a paper's | same | Never | as above |
| `CDHZ25_QromEnvelope U` | `Whir.lean:569` | QROM ≤ `2^0.023(320(t+k+1)(t+k) ε + 6380 t³/2^400)` | `*_qrom*` | Never | as above |
| `RomEnvelope_AsStated U` | `Whir.lean:576` | ROM ≤ `t ε + 4t²/2^400` ("that file gives no theorem number") | `*_rom*` | Never | as above |
| `PairRbrTerms_AsAnalysed`, `PairProofOfWork_RbrTerms_AsAnalysed`, `PairQromEnvelope` | `Whir.lean:1055`, `:1064`, `:1072` | the pair opening's analysis (the repo's own; "`rbrPair` is not tied to the verifier `verify_pair`") | `shippedPairsJL_*_ark` | Never | as above |
| `hUnforgeable` (Ed448) | `lean/Spec/Dispute58.lean:1670`; twin `dreggference/lean/Dreggference/ColDispute.lean:2401` | **perfect** unforgeability: every `(s, sig)` that verifies under `pk` is honestly signed | `equivocation_or_fault_witness_never_slashes_honest` (both copies) | Superseded in spirit by `court_no_framing_reduction` (a game-based reduction), but no theorem connects the two | as a Prop on concrete functions it is satisfiable only by a `verify` that rejects every non-honest message; false for real Ed448 against an unbounded adversary (E4) |
| `hNoFault` | `ColDispute.lean:2403` | no fault witness ever verifies against an honest statement | ColDispute twin only | No (the Spec twin derives this from payload validity or a hash collision instead) | lemma-shaped hypothesis |
| `hDetSlot` | `Dispute58.lean:1671`, `ColDispute.lean:2402` | an honest signer signs one digest per slot | both twins | No (an operator-behaviour assumption) | satisfiable |
| `Ed448SigScheme` / `ColEd448Scheme` | `Dispute58.lean:1568`; `ColDispute.lean:2345` | abstract scheme with `sign_correct` | the slasher theorems | no Ed448 model; correctness field only | inhabited trivially |
| `RandomOracle.uniformEntry` (structure field) | `lean/Spec/OnionHybridKemGame.lean:214-220` | reprogramming one entry preserves every count (the finite ROM law) | `protected_game_advantage` and its instances | shown inhabited by `singletonBoolRom` (`:226`), a 1-input 1-bit oracle, proved | satisfiable; no instance at the real key or hash size |
| `Component` | `OnionHybridKemGame.lean:260` | the protected KEM/DH component as an abstract sampler; `uniform_injective` | hybrid KEM theorems | ML-KEM-768 and Decaf448 are not modelled; `componentAdv` is the residual | n/a |
| `UniformShift` | `lean/Spec/StreamReinsPireGame.lean:170` | the uniform sample part is shift-invariant | `stream_reins_pire_ind_cpa_*` | instantiated by `uniformShift_fin2` (`Fin 2`) only [R Top export] | satisfiable |
| `UniformPad` | `OnionHybridKemGame.lean:736` | ideal ChaCha pads are shift-invariant | `drgblnd1_*` | none read | satisfiable (uniform over a group) |
| `rlwe1Adv ≤ ε₁` for all B | `StreamReinsPireGame.lean:419` | RLWE advantage bounded for **every** reduction | `stream_reins_pire_ind_cpa_eps` | No | E3 |
| `he_abs`, `hcipher` | `lean/Spec/StreamReinsPire.lean:1162-1166` | noise below Δ/2−1 and the ciphertext relation | wrap/decrypt theorems | noise bound not derived from any sampler | envelope |
| `hRng` | `CourtNoFramingReduction.lean:738` | shard-nonce source injective | `_of_injective_rng` | the birthday bound is unformalized [R `:37-38`] | satisfiable (a counter) |
| `PrimeModSpec p` (Prop structure) | `dreggference/lean/Dreggference/ColDispute.lean:711` | p ≥ 2 and Z/p has no zero divisors | `echelon_rows_linearly_independent` `:1121`, `echelon_pivots_le_factor_rank` `:1235`, `:1335`, `:1380`, `:1469`, `corner_4x4_bypass_closed_by_kron_projection` `:1632` | **never constructed for any p**, including the shipped p = 251 (`grep` finds only the binders) | true for primes, but no instance is shown, so the kron-projection results are not instantiated at shipped parameters [I] |
| `hNodeCF` (injective node hash) | `dreggference/lean/Dreggference/Tactics.lean:154` | `nodeHash` injective on `D×D → D` | only `merkleFold_same_index_unique_leaf` itself (recursive) | unused elsewhere | **uninhabited for any finite D with |D| ≥ 2** (pigeonhole); dead lemma that contradicts ColDispute's "zero injectivity hypotheses" banner |
| `FieldOps` / `DomainOps` class | `lean/Spec/PreDecryptSketch.lean:50-78` | field laws as class fields | most of PreDecryptSketch, DropletSrpm3, ThresholdQuorumPhaseSim | instances: `Int` (domain), `F5`, `primeFieldOps p hp` | satisfied |
| veil `assumption`s (28) | e.g. `veil/CommonsMind/CognitionAntiReroll.lean:664-669`: `¬ single_enclave_mode`, `enclave_vendors_compromised < vendor_threshold`, `corrupt_notaries < notary_threshold`, … ; `SpineRespondOrSlash.lean:950-954`; `MailGasTreasury.lean:260-262`; `HttpFaultBinarySplit.lean:566-569` | deployment toggles and threshold-honesty counts | `#check_invariants` in each subsystem | n/a. The adversary's success **guard** is the negation of these assumptions (E5) | near-tautological |

**Axioms: 0. `sorry`: 0** in all five trees [R grep]. Veil `#check_invariants`, `sat`/`unsat trace` and `#model_check` are not kernel
proofs: they trust the SMT backend (cvc5/z3 via `smt`/`auto`) and compiled evaluation [I from the Veil design; the lake manifest pins
`cvc5`, `smt`, `auto`]. The repo axiom gate lists `veil` as an axiom root [R `scripts/lean_spec_locks.json` `axiom_roots`], but with 0
theorems it has nothing to check [I].

---

#### C. Composition

1. **dsig WHIR ← lean-arklib / lean-real: discharged downstream, cited upstream, never imported.** The direction is
   `lean-arklib → dsig` and `lean-real → dsig` [R lakefiles], so `dsig-v2/lean` *cannot* consume their results. A grep for `DsigReal.`/`DsigArk.`
   in `dsig-v2/lean` finds only **docstring citations**: `Whir.lean:73-75`, `:496`, `:516-520` and `WhirShipped.lean:237` [R]. The
   composed statements (`shippedJL_rbr_ark` …) exist only inside `lean-arklib`. So "dsig's JL schedules hold for ArkLib's RS codes, modulo
   ACFY24/PoW/CDHZ25/ROM" is a theorem, but only in a package that is (a) not in any gate (D) and (b) pinned to a toolchain the dsig tree
   has since left (E6).
2. **Two MCA events that are never identified.** `lean-real` bounds `rsMca` (its own `badChallenges`, WHIR Def. 4.9); `lean-arklib` bounds
   ArkLib's `IsMCA`. Both docstrings say they are not identified [R `WhirJohnson.lean:14-18`]. The UD regime is proved (conditionally)
   only for `rsModel`, and JL only for `arkModel`, so **no single `U` has both regimes**. Pairs `n=28..30` (UD) and the JL schedules rest
   on different models [I from the explore-pcs note + statements].
3. **The WHIR bound never reaches the verifier.** `U.rbr` / `qrom` / `rom` are free; "a bound such as `rbr ≤ 2^-264` is the exact arithmetic
   of the formula those hypotheses assume, not a property of the verifier in `crates/dsig-whir/src/verifier.rs`" [R
   `dsig-v2/lean/Dsig/ConcreteSecurity/Whir.lean:68-72`]. Rust: `crates/dsig-whir/src/{schedule.rs, verifier.rs, pair.rs, zk.rs}`.
4. **ZK pool spend trusts a receipt.** `dreggference/lean/Dreggference/ZkPoolSpend.lean` models `checkSpendReceipt` as byte-field equalities.
   Soundness of the pinned verifier program (`dsig-solana-sbf`, `PQVERF02` [R `dreggference/lean/Dreggference.lean` header]) is not stated
   anywhere these trees can see. Nothing links `receipt.statementsRoot` to a dsig/panzk soundness theorem.
5. **Twin court theorems.** `lean/Spec/Dispute58.lean` and `dreggference/lean/Dreggference/ColDispute.lean` both define and prove
   `honest_worker_framing_immunity`, `single_sig_fraud_statement_slashes_honest_floor` and `equivocation_or_fault_witness_never_slashes_honest`
   over **different** types (`Ed448SigScheme` vs `ColEd448Scheme`, `MerkleHash` vs `TileTreeHasher`/`ShaMatrixHasher`) with **different
   hypotheses** (ColDispute adds `hNoFault`) [R]. Neither imports the other (two packages; `lean/` does not depend on `dreggference/lean`).
   `court_no_framing_reduction` (the game-based replacement) does not feed either twin.
6. **Hand-written models with Rust named only in docstrings.** `TabEscrow` (`crates/dreggference-wire/src/tab_escrow.rs`, `…-program/src/pq_tab.rs`),
   `BondSlash` (`bond_dispute.rs`), `Manifest` (`receipt.rs`), `VaultInvariants` (`protocol.rs`, `processor.rs`), `ZkPoolSpend` (`anon_pool.rs`),
   `ColDispute` (`dreggference-col-dispute/src/lib.rs`, `pouw.rs:555-665`), `PreDecryptSketch` (`dreggference-node/src/enclave_quorum.rs`),
   `CourtNoFraming` (`net_pool.rs`, "matching the patched Rust"), `OnionHybridKemGame` (`dregg-onion/src/blind_stream.rs`), `DropletSrpm3`
   (`dragons-breath-core/src/spray.rs`). I found no `#guard` KAT or emitted artifact tying any of them to the Rust in these trees [R grep
   `#guard` matches nothing outside `#guard_msgs`]. Deployed constants come in as theorem arguments and are "instantiated at the end" [R headers].
7. **ThresholdQuorumPhaseSim to smudged IND-CPA.** The docstring forwards to `Dsig.Crypto.GaloisRingRlweFba` for the full smudged result
   [R `ThresholdQuorumPhaseSim.lean:38-40`], but `Spec` does not import it. The two are linked by prose only.
8. **veil to panzk.** `panzk/lean/PanZk/Bushel/CommonsMindModel.lean:1025-1038` holds the veil spec as a `String` (`veilCommonsMindSpec`) and
   says it "mirrors our dual-substrate transition system verbatim". That is a string copy, with no checked correspondence [R].

---

#### D. Gates

- `lean/Spec/Top.lean:127-259`: `#assert_std_axioms` (from `dsig-v2/lean/Dsig/Tactics/StdAxioms.lean:37`, a **subset** check against
  {propext, Classical.choice, Quot.sound}; it rejects `sorryAx`, custom axioms and `native_decide`/`bv_decide` auxiliaries, with self-tests
  at `:62-80`) on 66 exported names. Exported but **not** asserted: `delta_aligned_wrap_vanishes_mod_ring`,
  `leaf_pair_telescoping_completeness_q_stream`, `q_stream_decimal`, `q_stream_fold_identity`, `sharedA_attack_secret_independent` (plus the
  defs `Q_STREAM`, `M31`, `IsPrime`, `STREAM_*`) [R comm of the export and assert lists].
  `Spec.lean` imports `Spec.Top`, which imports all 8 modules, so the whole tree is built [R].
- `dreggference/lean`: `#assert_std_axioms` on 22 names in `ColDispute.lean:2422+` and 8 in `ZkPoolSpend.lean:817-833`. **None** in
  `TabEscrow` (51 theorems), `VaultInvariants` (22), `AvailabilityAndIcGames` (20), `BondSlash` (13), `Manifest` (11), `Tactics` (14) [R count].
  `Dreggference.lean` imports all 8 modules [R].
- `dsig-v2/lean-arklib/DsigArk/Axioms.lean`: `#guard_msgs in #print axioms` pins on 10 theorems (exact `[propext, Classical.choice, Quot.sound]`,
  the older exact-pin style the main tree dropped on 2026-12-10, commit `3f881abf`). `DsigArk.lean` imports all 4 modules [R].
- `dsig-v2/lean-real/DsigReal/Audit.lean`: `#concrete_security_audit` output pinned by `#guard_msgs`; it lists "named hypotheses" per theorem
  and "axioms: std" [R `:11-80`]. `DsigReal.lean` imports all 4 [R].
- `veil`: 6 modules carry `#guard_msgs` on model-check outputs, with 18 attack counterexamples claimed [R header `CommonsMind.lean:13`].
  `CommonsMind.lean` re-exports all 5 subsystems [R `:3-8`].
- Repo gate `scripts/check_lean_spec_lock.py` + `scripts/lean_spec_locks.json`: anticheat roots and axiom_roots include `lean/Spec` (as
  package `lean`), `dreggference/lean` and `veil`. **They do not include `dsig-v2/lean-arklib` or `dsig-v2/lean-real`** [R JSON]. Spec-hash
  locks touch only `veil/CommonsMind.lean` from these trees [R]. No CI, script or Makefile in the repo builds lean-arklib or lean-real
  [R grep over `*.sh *.py *.yml *.toml Makefile`]. The only run record is `dsig-v2/notes/explore-pcs.md:225-235` (timings of a box build
  under v4.33.1 / v4.36.0).

---

#### E. Observations (most important first)

**E1. "Collision-extracting" conclusions with a Prop `∃` are vacuous at real hashes.** `HasHashCollision H` is an existential Prop over
`hashNode : Digest → Digest → Digest` [R `lean/Spec/Dispute58.lean:616-620`]; `ExplicitHashCollisionExtracted` in `ColDispute.lean:432` is the same.
For any finite `Digest` with more than one element (SHA-256's 32 bytes, `Digest32 := Vector UInt8 32` [R `Tactics.lean:22`]), a node collision
**exists by pigeonhole**, so `X ∨ HasHashCollision H` is provable without X. Affected: `merkle_opening_binding_or_collision` (`Dispute58:660`),
`honest_worker_framing_immunity` (`Dispute58:755` and `ColDispute:2282`) and `honest_miner_never_slashed` (`ColDispute:565`). Their docstrings say
"Non-Vacuous" and "zero vacuous assumptions". The assumptions are indeed not vacuous; the **conclusion** is. The meaningful versions return a
*computed* witness: `bisect_court_false_claim_slashed_or_collision` (`extractTranscriptCollision … = some c ∧ c.Valid`),
`forged_preimage_yields_collision`, `zkPoolSpend_cross_program_replay_rejected` (`extractSpendCollision`), Manifest's
`extractManifestCollision`, and `court_no_framing_reduction` (`bFrame`). The fix is to restate the four in extractor form.

**E2. WHIR numbers are arithmetic over free variables.** In `shippedJL_rbr_ark` the variable `rbr` is universally quantified, and `ACFY24_Thm5_2_RbrTerms`
is the only constraint. The headline "≤ 2^-264" therefore means: *if* the WHIR rbr analysis holds, the formula evaluates below 2^-264. That is
honest and stated in `Whir.lean:68-72`. lean-arklib's real gain is that the proximity inputs (list size, MCA) are **proved** for ArkLib's
RS codes instead of assumed. lean-real's gain is the Johnson/UD list halves plus BCIKS20 Thm 4.1 reduced to a statement about defined codes.

**E3. `stream_reins_pire_ind_cpa_eps` quantifies RLWE hardness over all reductions.** `h1 : ∀ B, rlwe1Adv P B ≤ ε₁`, with B an arbitrary
function. For any parameter set where the sample determines `s`, some B wins outright, so the hypothesis holds only for ε near the maximum
[I]. The two-hop theorem (`:391`) is the correct statement; the ε corollary should quantify over the specific reductions it uses.

**E4. Ed448 "unforgeability" is assumed perfect and absolute** (`hUnforgeable`, both twins). That is a lemma-shaped hypothesis, not a
reduction. `CourtNoFramingReduction` is the proper game-based statement, and nothing ties the old theorems to it.

**E5. Veil safety is closed by construction, and the unified model is bounded only.** Adversary success guards are written as the
negation of the hardening assumptions (e.g. `adv_forge_200` requires `enclave_vendors_compromised ≥ vendor_threshold ∨ …`
[R `veil/CommonsMind.lean:298-303`], and the assumptions state `<` [R `CognitionAntiReroll.lean:665-666`]). "No forged 200" therefore
restates the threshold assumption; the threshold cryptography itself is not modelled. Separately, the unified `CommonsMind.lean` header
promises "unbounded `#check_invariants`" [R `:13`], but the unified module contains **no** `#check_invariants`. Its 16 safety properties are
checked only by `#model_check` at `keeper, mail := Fin 2`, `nonce := Fin 1`, `max_slots = max_eras = max_episodes = 1` [R `:470`, `:610-641`]
and by bounded traces. The per-subsystem files have `#check_invariants` (5 of them), and those rely on the SMT backend.

**E6. lean-arklib is very likely unbuildable as checked in [I].** Its toolchain is v4.33.1, and it builds `dsig` (`../lean`) under that
toolchain [R lakefile comment]. `dsig-v2/lean` moved to v4.37.0-rc2 on 2026-12-10 (`12b5d01f`), and its `StdAxioms` was rewritten for 4.37
behaviour (`3f881abf`). lean-arklib has not been touched since the subtree import `6d09caa7` (12-05) [R git log]. Its docstrings also
still say lean-real is "on Lean v4.36.0" [R `Johnson.lean:19-21`]. lean-real's lakefile comment likewise says v4.36.0 while it pins
v4.37.0-rc2 [R]. Neither package is in any gate, so a break would go unseen.

**E7. A dead, uninhabitable lemma.** `merkleFold_same_index_unique_leaf` (`dreggference/lean/Dreggference/Tactics.lean:153`) assumes an injective
`D × D → D`, which no finite digest type satisfies. It has no callers. The `Tactics.lean:12` header still advertises it.

**E8. `PrimeModSpec` is never instantiated.** The kron-projection rank-soundness theorems take it as a hypothesis, but no `PrimeModSpec 251`
(or any other p) is built [R grep], so the "at shipped p = 251" docstring claim (`ColDispute.lean:1623`) is not a checked instance.

**E9. `zkPoolSpend_requires_pinned_verifier_and_vk` is the definition of `checkSpendReceipt` read back.** Its docstring calls it
"Pinned verifier and verifying-key soundness" [R `:324`]; it carries no proof-system content (C4).

**E10. Doc drift.** `Spec/Top.lean:11-17` says "Lean 4 (`v4.36.0`, standalone `Init` core)" and "`#guard_msgs in #print axioms`"; the toolchain
is v4.37.0-rc2 and the check is `#assert_std_axioms`. `dreggference/lean/Dreggference/Tactics.lean:5` says v4.36.0 and "zero-dependency",
but the package requires `dsig`.

**theorem-chain.md (2026-11-29) cross-check.** It covers none of `lean/Spec`, `dreggference/lean`, `veil`, `lean-arklib` or `lean-real` directly.
Its WHIR lines (`dsig-v2/notes/theorem-chain.md:383`, `:688`) say BCIKS20/ACFY24 "are paper theorems assumed, not proved". Changes since then:
DKT26 Thm 5.12 is now **proved for ArkLib's codes** in lean-arklib (`arkModel_DKT26`), and pairs were added under three new named hypotheses
(`PairRbrTerms_AsAnalysed`, `PairProofOfWork_RbrTerms_AsAnalysed`, `PairQromEnvelope`). BCIKS20 Thm 4.1 and ACFY24/CDHZ25/ROM remain unproved.
