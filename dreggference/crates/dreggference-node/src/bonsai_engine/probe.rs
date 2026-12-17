//! Candidate reference numerics, for measuring how far each is from the float model.
//!
//! The served computation is the float trunk (`TokenMathMode::Platform`, or `Portable` for
//! replay). A proof needs a computation a circuit reproduces bit for bit, so the candidates are
//! the float trunk with its tensors held, between projections, in a stated format and its
//! nonlinearities read from tables over that format:
//!
//! * [`Policy::Half`]: every nonlinearity (SiLU, sigmoid, softplus, `exp`) is a table over a
//!   16-bit float input (`bf16` or `fp16`, 65,536 entries) whose entries are the function
//!   rounded to the same format (round to nearest even); every norm output and the residual
//!   stream are rounded to the format.
//! * [`Policy::Int8`]: the design of `Dsig.Infer.Model`: norm outputs saturated to 8 bits in
//!   units of `1 / 32`, the residual stream saturated to 16 bits in units of `1 / 32`, and each
//!   nonlinearity a 512-entry table over its input saturated to 9 bits in units of `1 / 64`
//!   (`exp` of a non-positive input: 512 entries in units of `1 / 32`), its output rounded to the
//!   table's unit.
//!
//! What stays float under both: the projections (the backend decides their activation
//! quantization), the delta-net recurrence and the attention dot products, RoPE, and the norms'
//! own arithmetic before their output is rounded. The probe moves only what the circuits of
//! `Dsig.Infer` read through tables or carry between projections.
//! `forward_tokens_probe` runs a candidate; nothing served reads this module.

/// A 16-bit float format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Half16 {
    Bf16,
    Fp16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    Half(Half16),
    Int8,
}

/// Round to `bf16`, nearest even.
fn bf16(x: f64) -> f64 {
    let f = x as f32;
    if !f.is_finite() {
        return f64::from(f);
    }
    let b = f.to_bits();
    let r = b.wrapping_add(0x7fff + ((b >> 16) & 1)) & 0xffff_0000;
    f64::from(f32::from_bits(r))
}

/// Round to IEEE `binary16`, nearest even, saturating to its largest finite value.
fn fp16(x: f64) -> f64 {
    const MAX: f64 = 65504.0;
    if x.is_nan() {
        return x;
    }
    let a = x.abs();
    if a >= MAX {
        return MAX.copysign(x);
    }
    // Spacing: 2^(e - 10) for normals with exponent e >= -14, 2^-24 below.
    let e = if a == 0.0 { -24 } else { (a.log2().floor() as i32).max(-14) };
    let ulp = (2f64).powi(e - 10);
    let q = a / ulp;
    let r = q.round();
    let r = if (q - q.floor() - 0.5).abs() < 1e-12 && r % 2.0 != 0.0 { r - 1.0 } else { r };
    (r * ulp).copysign(x)
}

/// `round(x / unit)` saturated to `[lo, hi]`, times `unit`.
fn grid(x: f64, unit: f64, lo: f64, hi: f64) -> f64 {
    ((x / unit).round().clamp(lo, hi)) * unit
}

impl Policy {
    fn half(self, x: f64) -> f64 {
        match self {
            Self::Half(Half16::Bf16) => bf16(x),
            Self::Half(Half16::Fp16) => fp16(x),
            Self::Int8 => x,
        }
    }

    /// A table nonlinearity: `f` read at the table's input, rounded to its output unit.
    fn table(self, x: f64, out_unit: f64, f: impl Fn(f64) -> f64) -> f64 {
        match self {
            Self::Half(_) => self.half(f(self.half(x))),
            Self::Int8 => grid(f(grid(x, 1.0 / 64.0, -256.0, 255.0)), out_unit, f64::MIN, f64::MAX),
        }
    }

    pub(super) fn silu(self, x: f64) -> f64 {
        self.table(x, 1.0 / 64.0, bonsai_model::model::silu)
    }

    pub(super) fn sigmoid(self, x: f64) -> f64 {
        self.table(x, 1.0 / 256.0, bonsai_model::model::sigmoid)
    }

    pub(super) fn softplus(self, x: f64) -> f64 {
        self.table(x, 1.0 / 64.0, bonsai_model::model::softplus)
    }

    pub(super) fn exp(self, x: f64) -> f64 {
        match self {
            Self::Half(_) => self.half(self.half(x).exp()),
            Self::Int8 => {
                if x > 0.0 {
                    return grid(x.min(4.0).exp(), 1.0 / 64.0, 0.0, f64::MAX);
                }
                let i = (-x * 32.0).round().clamp(0.0, 511.0);
                (255.0 * (-i / 32.0).exp()).round() / 255.0
            }
        }
    }

    /// A norm output, the input of a projection.
    pub(super) fn act(self, xs: &mut [f32]) {
        for x in xs {
            *x = match self {
                Self::Half(_) => self.half(f64::from(*x)) as f32,
                Self::Int8 => grid(f64::from(*x), 1.0 / 32.0, -128.0, 127.0) as f32,
            };
        }
    }

    /// The residual stream.
    pub(super) fn resid(self, xs: &mut [f32]) {
        for x in xs {
            *x = match self {
                Self::Half(_) => self.half(f64::from(*x)) as f32,
                Self::Int8 => grid(f64::from(*x), 1.0 / 32.0, -32768.0, 32767.0) as f32,
            };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn half_formats_round_to_nearest_even() {
        assert_eq!(bf16(1.0 + 1.0 / 256.0), 1.0);
        assert_eq!(bf16(1.0 + 3.0 / 256.0), 1.0 + 1.0 / 64.0);
        assert_eq!(fp16(1.0 + 1.0 / 2048.0), 1.0);
        assert_eq!(fp16(1.0 + 3.0 / 2048.0), 1.0 + 1.0 / 512.0);
        assert_eq!(fp16(1e6), 65504.0);
        assert_eq!(f64::from(f32::from_bits(0x3f80_0000)), bf16(1.0));
    }
}
