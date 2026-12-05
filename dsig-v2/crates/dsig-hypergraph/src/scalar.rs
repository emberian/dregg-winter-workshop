//! The two fields a hypergraph is evaluated over: `F_p` for witnesses, `E` for random points.

use core::fmt::Debug;
use core::ops::{Add, Mul, Neg, Sub};

use dsig_field::{Ext5, Fp};

pub trait Scalar:
    Copy + PartialEq + Debug + Send + Sync + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self> + 'static
{
    const ZERO: Self;
    const ONE: Self;
    fn from_fp(x: Fp) -> Self;
    /// The value as a table index, if it is a base-field element.
    fn as_index(&self) -> Option<u64>;
}

impl Scalar for Fp {
    const ZERO: Self = Fp::ZERO;
    const ONE: Self = Fp::ONE;
    fn from_fp(x: Fp) -> Self {
        x
    }
    fn as_index(&self) -> Option<u64> {
        Some(self.value())
    }
}

impl Scalar for Ext5 {
    const ZERO: Self = Ext5::ZERO;
    const ONE: Self = Ext5::ONE;
    fn from_fp(x: Fp) -> Self {
        Ext5::from_base(x)
    }
    fn as_index(&self) -> Option<u64> {
        self.as_base().map(Fp::value)
    }
}
