//! Compact compiled images of Lean-emitted, validated descriptors (`PIOPIR\x01`).
//!
//! Each `.ir` image is emitted and `--check`-verified by `lake exe dsig-emit` (`Dsig.Emit.IrCache`)
//! and pinned under its own dedicated TurboSHAKE256 domain byte [`IR_CACHE_PIN_DOMAIN`] (`0x25`,
//! distinct from [`DCBOR_PIN_DOMAIN`] = `0x21`). The original dCBOR pin remains the protocol
//! identifier and is verified inside the image header. The codec is private so constructing an IR
//! always requires caller-supplied authenticated bytes and pins.

use super::*;
use dsig_field::keccak::turboshake256;

/// TurboSHAKE256 domain byte of a compiled `.ir` descriptor image pin:
/// `cache_pin = TurboSHAKE256(bytes, 0x25, 32)` (`Dsig.Emit.irCachePinDomain`).
pub const IR_CACHE_PIN_DOMAIN: u8 = dsig_field::keccak::DOMAIN_DESCRIPTOR_IR_CACHE;

const MAGIC: &[u8] = b"PIOPIR\x01";

impl PiopDescriptor {
    /// Compile a previously validated descriptor to its portable cache representation.
    pub fn cache_bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.extend_from_slice(&self.pin);
        self.tables.write(&mut out);
        self.gates.write(&mut out);
        self.buses.write(&mut out);
        self.before.write(&mut out);
        self.keccak.write(&mut out);
        self.evals.write(&mut out);
        self.second.write(&mut out);
        out
    }

    /// Load a Lean-emitted, byte-pinned compiled image of a dCBOR descriptor, checking the
    /// dedicated `0x25` cache pin before decoding and binding the embedded `0x21` dCBOR pin.
    pub fn from_pinned_cache(
        bytes: &[u8],
        canonical_dcbor: &[u8],
        dcbor_pin: &[u8; 32],
        cache_pin: &[u8; 32],
    ) -> Result<Self, DescriptorError> {
        if bytes.len() > super::loader::MAX_BYTES {
            return Err(DescriptorError::TooLarge);
        }
        let mut digest = [0; 32];
        turboshake256(bytes, IR_CACHE_PIN_DOMAIN, &mut digest);
        if digest.iter().zip(cache_pin).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
            return Err(DescriptorError::PinMismatch);
        }
        if !bytes.starts_with(MAGIC) || bytes.get(MAGIC.len()..MAGIC.len() + 32) != Some(dcbor_pin) {
            return Err(DescriptorError::PinMismatch);
        }
        // Only the canonical source is interpreted. Cached counts and indices never drive allocations.
        let desc = Self::from_canonical_dcbor(canonical_dcbor, dcbor_pin)?;
        if desc.cache_bytes() != bytes {
            return Err(DescriptorError::NonCanonical);
        }
        Ok(desc)
    }
}

trait Image: Sized {
    fn write(&self, out: &mut Vec<u8>);
}

impl Image for u8 {
    fn write(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }
}
impl Image for u64 {
    fn write(&self, out: &mut Vec<u8>) {
        let mut n = *self;
        while n >= 128 {
            out.push((n as u8) | 128);
            n >>= 7;
        }
        out.push(n as u8);
    }
}
macro_rules! via {
    ($ty:ty, $wire:ty, $pack:expr) => {
        impl Image for $ty {
            fn write(&self, out: &mut Vec<u8>) {
                let v: $wire = ($pack)(*self);
                v.write(out);
            }
        }
    };
}
via!(usize, u64, |n| n as u64);
via!(u32, u64, u64::from);
via!(Fp, u64, Fp::value);
via!(bool, u8, u8::from);

impl Image for String {
    fn write(&self, out: &mut Vec<u8>) {
        self.len().write(out);
        out.extend_from_slice(self.as_bytes());
    }
}
impl<T: Image> Image for Vec<T> {
    fn write(&self, out: &mut Vec<u8>) {
        self.len().write(out);
        for x in self {
            x.write(out);
        }
    }
}
impl<T: Image> Image for Option<T> {
    fn write(&self, out: &mut Vec<u8>) {
        self.is_some().write(out);
        if let Some(x) = self {
            x.write(out);
        }
    }
}
impl<T: Image> Image for Box<T> {
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
}
impl<A: Image, B: Image> Image for (A, B) {
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
        self.1.write(out);
    }
}
impl Image for Expr {
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}

macro_rules! fields {
    ($t:ident { $($f:ident),+ }) => {
        impl Image for $t {
            fn write(&self, out: &mut Vec<u8>) { $(self.$f.write(out);)+ }
        }
    };
}
macro_rules! variants {
    ($t:ident { $($tag:literal => $v:ident $(($($f:ident),+))?),+ }) => {
        impl Image for $t {
            fn write(&self, out: &mut Vec<u8>) {
                match self { $(Self::$v $(($($f),+))? => { out.push($tag); $($($f.write(out);)+)? }),+ }
            }
        }
    };
}
variants!(Node { 0 => Col(i), 1 => Const(c), 2 => Add(xs), 3 => Mul(xs), 4 => Sub(a,b), 5 => Neg(a), 6 => Pow(a,k) });
variants!(Fill { 0 => Witness, 1 => Index, 2 => Values(xs) });
variants!(ColumnKind { 0 => Committed, 1 => Public, 2 => Preprocessed });
variants!(BusKind { 0 => Logup, 1 => LinMem, 2 => Before });
variants!(KeccakVariant { 0 => TurboShake12, 1 => Keccak24 });
fields!(Table {
    name,
    log_rows,
    columns
});
fields!(Column {
    name,
    kind,
    fill,
    second
});
fields!(PolyGate { name, table, expr });
fields!(Bus { name, kind, terms });
fields!(BusTerm {
    table,
    numerator,
    tuple
});
fields!(BeforeBound {
    name,
    table,
    range_table,
    range_bits,
    bus
});
fields!(KeccakGkrCall {
    name,
    variant,
    input,
    midpoint,
    output,
    log_rows
});
fields!(EvalCheck {
    name,
    terms,
    degree
});
fields!(EvalTerm {
    coeff,
    shift,
    factor,
    poly
});
fields!(EvalPoly {
    table,
    weight,
    exponent,
    value
});
fields!(SecondPhase { challenge, columns });
