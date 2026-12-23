//! `dsig-certs`: angelic certificates. Each module pairs a witness synthesizer (the expensive
//! search a prover runs once) with a checker that mirrors a kernel-checked Lean checker
//! definition-for-definition, so a certificate the Rust checker accepts is one the Lean
//! soundness theorem covers.
//!
//! | module | Lean checker | soundness theorem |
//! |---|---|---|
//! | [`nfa_absence`] | `Dsig.Automata.checkNfaUpperSubset`, `Dsig.Emit.NfaSlab.nfaAbsenceCircuit` | `nfaUpperSubset_implies_absent`, `nfaAbsence_sound`, `nfaAbsence_opened` |
//! | [`reg_aut`] | `Dsig.Automata.checkRegAutRun` | `checkRegAutRun_sound` |
//! | [`lrat_farkas`] | `Dsig.CertCheckers.checkLratUnsat`, `checkFarkasUnsat` | `lratUnsat_implies_unsatisfiable`, `farkasUnsat_implies_infeasible` |
//! | [`atl_tropical`] | `Dsig.Kripke.checkAtlReachCert`, `checkTropicalDualCert` | `atlReachCert_sound`, `tropicalDualCert_exact_min_cost` |
//! | [`lp_bound_circuit`] | `Dsig.CertCheckers.LpBoundCertificate` through `compileLpBoundDescriptor` | `compileLpBoundDescriptor_sound` |
//! | [`datalog`] | `Dsig.Emit.Datalog.compileDatalogDescriptor` | `compileDatalogDescriptor_sound` |
//! | [`horn`] | `Dsig.Horn.Basic.hornDescriptor_sound` through `datalog` | `cfgDescriptor_sound`, `ctlDescriptor_sound`, `egraphDescriptor_sound` |
//! | [`stratified`] | `Dsig.Emit.Strat.compileStratDescriptor` | `compileStratDescriptor_sound` |
//! | [`delta_spine`] | `Dsig.Incremental.checkTick` | `deltaTick_ideal_sound` |
//! | [`bisim`] | `Dsig.Coalgebra.checkSimCert`, `checkLangInclusionCert`, `checkBisimCert`, `Dsig.Automata.checkBuchiLassoCert`, `checkBuchiRankAbsenceCert`, `checkAfaGameCert` | `simCert_implies_simulation`, `langInclusionCert_sound`, `bisimCert_sound`, `checkBuchiLassoCert_sound`, `checkBuchiRankAbsenceCert_sound`, `checkAfaGameCert_sound` |
//! | [`dpo_inet`] | `Dsig.Rewrite.checkDpoStep`, `RowLegs`, `FlatInetValidReduction` | `dpoStep_sound`, `dpoStep_pushouts`, `canonRelay_exact_int_tracking`, `lafontStep_diamond` |
//! | [`tu_sos`] | `Dsig.Logic.checkNetworkTU`, `checkBipartiteTU`, `checkTuZeroGapCert`, `checkExactSosCert`, `checkPsatzUnsat`, `checkSosAtPoint` | `networkTU_ghouilaHouri`, `checkTuZeroGapCert_sound`, `checkExactSosCert_nonneg`, `checkPsatzUnsat_sound`, `sosUnivariate_roots_le_deg` |
//! | [`rmfe`] | `Dsig.Automata.phiExt5`, `psiExt5`, `checkPacked3NfaPaths`, `checkPacked3NfaPathsBinExt` | `psiExt5_mul_phiExt5`, `psiBinExt_mul_phiBinExt`, `checkPacked3NfaPaths_sound`, `checkPacked3NfaPathsBinExt_sound` |
//! | [`symbolic_bisim_zk`] | `Dsig.Coalgebra.SymbolicBisimUpTo` (`SymbolicSimCert`, `LiveSymbolicSimCert`), `Dsig.Coalgebra.SymbolicBisimSlabEmit` (`upgradeGateCircuit`, the pinned `SLBC` gate) | `symbolicSim_preserves_safety_floor`, `new_refines_old_nonregressive`, `splitVault_live_refines_oldVault`, `escalating_64bit_vault_upgrade_refused`, `upgradeGateCircuit_sound`, `upgradeGate_chained_exec`, `upgradeGate_chained_safety_floor` |
//! | [`ranked_reasons_zk`] | `Dsig.Certs.RankedReasonsZk` (`GlZkValid`, `WfsZkValid`), `Dsig.Certs.RankedReasonsSlabEmit` (`emitGlSlabCircuit`, `emitWfsSlabCircuit`, pinned `SLBC` circuits) | `rankedReasonsZk_gl_sound`, `rankedReasonsZk_gl_complete`, `rankedReasonsZk_wfs_sound`, `rankedReasonsZk_wfs_complete`, `emitGlSlabCircuit_wf`, `glSlabCircuit_sat_iff_isGlEquilibrium`, `emitWfsSlabCircuit_wf`, `wfsSlabCircuit_sat_iff_wfStatus` |

#![deny(warnings)]

pub mod atl_tropical;
pub mod bisim;
pub mod buchi_progress;
pub mod datalog;
pub mod delta_spine;
pub mod dpo_inet;
pub mod farkas_circuit;
pub mod horn;
pub mod linear;
pub mod lp_bound_circuit;
pub mod lrat_farkas;
pub mod nfa_absence;
pub mod pinned;
pub mod ranked_reasons_zk;
pub mod reg_aut;
pub mod regex;
pub mod rmfe;
pub mod stratified;
pub mod symbolic_bisim_zk;
pub mod tropical_circuit;
pub mod tu_sos;
