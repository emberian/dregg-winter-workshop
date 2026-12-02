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
        // All sizes, tags and indices below are covered by the authenticated `0x25` image digest.
        let mut data = bytes
            .strip_prefix(MAGIC)
            .and_then(|s| s.strip_prefix(dcbor_pin.as_slice()))
            .ok_or(DescriptorError::PinMismatch)?;
        let desc = Self {
            pin: *dcbor_pin,
            tables: read(&mut data),
            gates: read(&mut data),
            buses: read(&mut data),
            before: read(&mut data),
            keccak: read(&mut data),
            evals: read(&mut data),
            second: read(&mut data),
        };
        if !data.is_empty() {
            return Err(DescriptorError::NonCanonical);
        }
        Ok(desc)
    }
}

trait Image: Sized {
    fn write(&self, out: &mut Vec<u8>);
    fn read(data: &mut &[u8]) -> Self;
}
fn read<T: Image>(data: &mut &[u8]) -> T {
    T::read(data)
}

impl Image for u8 {
    fn write(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }
    fn read(data: &mut &[u8]) -> Self {
        let (&v, rest) = data.split_first().unwrap();
        *data = rest;
        v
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
    fn read(data: &mut &[u8]) -> Self {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let byte = u8::read(data);
            n |= u64::from(byte & 127) << shift;
            if byte < 128 {
                return n;
            }
        }
        unreachable!("authenticated integer")
    }
}
macro_rules! via {
    ($ty:ty, $wire:ty, $pack:expr, $unpack:expr) => {
        impl Image for $ty {
            fn write(&self, out: &mut Vec<u8>) {
                let v: $wire = ($pack)(*self);
                v.write(out);
            }
            fn read(data: &mut &[u8]) -> Self {
                ($unpack)(<$wire>::read(data))
            }
        }
    };
}
via!(usize, u64, |n| n as u64, |n| usize::try_from(n).unwrap());
via!(u32, u64, u64::from, |n| u32::try_from(n).unwrap());
via!(Fp, u64, Fp::value, |n| Fp::from_canonical(n).unwrap());
via!(bool, u8, u8::from, |x| x != 0);

impl Image for String {
    fn write(&self, out: &mut Vec<u8>) {
        self.len().write(out);
        out.extend_from_slice(self.as_bytes());
    }
    fn read(data: &mut &[u8]) -> Self {
        let n = usize::read(data);
        let (name, tail) = data.split_at(n);
        *data = tail;
        std::str::from_utf8(name).unwrap().to_owned()
    }
}
impl<T: Image> Image for Vec<T> {
    fn write(&self, out: &mut Vec<u8>) {
        self.len().write(out);
        for x in self {
            x.write(out);
        }
    }
    fn read(data: &mut &[u8]) -> Self {
        (0..usize::read(data)).map(|_| read(data)).collect()
    }
}
impl<T: Image> Image for Option<T> {
    fn write(&self, out: &mut Vec<u8>) {
        self.is_some().write(out);
        if let Some(x) = self {
            x.write(out);
        }
    }
    fn read(data: &mut &[u8]) -> Self {
        bool::read(data).then(|| read(data))
    }
}
impl<T: Image> Image for Box<T> {
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
    fn read(data: &mut &[u8]) -> Self {
        Box::new(read(data))
    }
}
impl<A: Image, B: Image> Image for (A, B) {
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
        self.1.write(out);
    }
    fn read(data: &mut &[u8]) -> Self {
        (read(data), read(data))
    }
}
impl Image for Expr {
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
    fn read(data: &mut &[u8]) -> Self {
        Self(read(data))
    }
}

macro_rules! fields {
    ($t:ident { $($f:ident),+ }) => {
        impl Image for $t {
            fn write(&self, out: &mut Vec<u8>) { $(self.$f.write(out);)+ }
            fn read(data: &mut &[u8]) -> Self { Self { $($f: read(data)),+ } }
        }
    };
}
macro_rules! variants {
    ($t:ident { $($tag:literal => $v:ident $(($($f:ident),+))?),+ }) => {
        impl Image for $t {
            fn write(&self, out: &mut Vec<u8>) {
                match self { $(Self::$v $(($($f),+))? => { out.push($tag); $($($f.write(out);)+)? }),+ }
            }
            fn read(data: &mut &[u8]) -> Self {
                match u8::read(data) {
                    $($tag => Self::$v $(($(variants!(@read $f data)),+))?),+,
                    _ => unreachable!("authenticated enum tag"),
                }
            }
        }
    };
    (@read $field:ident $data:ident) => { read($data) };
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
