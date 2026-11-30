//! Optimization backends that all emit one exact certificate ([`lp::LpCertificate`]).
//!
//! Every backend solves an [`lp::Lp`] (or a structured special case of one) and returns a
//! certificate that [`lp::LpCertificate::check`] verifies in exact rational arithmetic, whatever
//! arithmetic the backend used internally.

pub mod lp;
pub mod exact;
pub mod simplex;
pub mod assignment;
pub mod sinkhorn;
pub mod dcopf;
pub mod pdhg;
pub mod solver;
pub mod cce;
