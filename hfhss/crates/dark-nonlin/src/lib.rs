//! `dark-nonlin`: Zero-dependency `TurboSHAKE128` BGI16/BCG+21 `DPF` & `DCF` with Early Termination,
//! 3-Custodian Verifiable `DPF`-Shifted Taylor Splines (`SiLU`, `RMSNorm`) with `B61Ext5` SPDZ MACs,
//! and `DarkCoord` Exact Integer Pro-Rata Fills (`0` `1.6B`-entry Beaver tables!).
//! [`vdpf_2pc`] is the two-evaluator alternative: cubic splines from a verifiable DPF with MACs in the payload,
//! secure with abort when either evaluator is malicious, given a non-colluding dealer.

pub mod aes_ggm;
pub mod convert;
pub mod dcf;
pub mod dpf;
pub mod dpf_dkg3;
pub mod field61;
pub mod mask_bind;
pub mod matpcg;
pub mod prg;
pub mod rbits3;
pub mod rns_trunc;
pub mod pro_rata;
pub mod rmsnorm;
pub mod rss_direct_fss;
pub mod spdz;
pub mod spline3pc;
pub mod spline64;
pub mod tables;
pub mod turboshake;
pub mod vdpf2;
pub mod vdpf_2pc;
pub mod vec_spline3pc;

/// Baseline Beaver LUT comparison constant: `1.6B` entries * 16 bytes (`(a_0, a_1)` 64-bit shares) = `25.6 GB`.
pub const BEAVER_TABLE_1_6B_ENTRIES: u64 = 1_600_000_000;
pub const BEAVER_TABLE_1_6B_BYTES: u64 = BEAVER_TABLE_1_6B_ENTRIES * 16;
