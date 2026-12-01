//! `dsig-certs`: angelic certificates. Each module pairs a witness synthesizer (the expensive
//! search a prover runs once) with a checker that mirrors a kernel-checked Lean checker
//! definition-for-definition, so a certificate the Rust checker accepts is one the Lean
//! soundness theorem covers.
//!
//! | module | Lean checker | soundness theorem |
//! |---|---|---|
//! | [`nfa_absence`] | `Dsig.Automata.checkNfaUpperSubset` | `nfaUpperSubset_implies_absent` |
//! | [`reg_aut`] | `Dsig.Automata.checkRegAutRun` | `checkRegAutRun_sound` |
//! | [`lrat_farkas`] | `Dsig.CertCheckers.checkLratUnsat`, `checkFarkasUnsat` | `lratUnsat_implies_unsatisfiable`, `farkasUnsat_implies_infeasible` |
//! | [`atl_tropical`] | `Dsig.Kripke.checkAtlReachCert`, `checkTropicalDualCert` | `atlReachCert_sound`, `tropicalDualCert_exact_min_cost` |
//! | [`lp_bound_circuit`] | `Dsig.CertCheckers.LpBoundCertificate` through `compileLpBoundDescriptor` | `compileLpBoundDescriptor_sound` |
//! | [`datalog`] | `Dsig.Emit.Datalog.compileDatalogDescriptor` | `compileDatalogDescriptor_sound` |
//! | [`horn`] | `Dsig.Horn.Basic.hornDescriptor_sound` through `datalog` | `cfgDescriptor_sound`, `ctlDescriptor_sound`, `egraphDescriptor_sound` |
//! | [`stratified`] | `Dsig.Emit.Strat.compileStratDescriptor` | `compileStratDescriptor_sound` |
//! | [`delta_spine`] | `Dsig.Incremental.checkTick` | `deltaTick_ideal_sound` |

#![deny(warnings)]

pub mod atl_tropical;
pub mod buchi_progress;
pub mod datalog;
pub mod delta_spine;
pub mod farkas_circuit;
pub mod horn;
pub mod linear;
pub mod lp_bound_circuit;
pub mod lrat_farkas;
pub mod nfa_absence;
pub mod pinned;
pub mod reg_aut;
pub mod regex;
pub mod stratified;
pub mod tropical_circuit;
