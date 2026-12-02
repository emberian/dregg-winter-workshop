//! Compact images of validated descriptors. Only registered (source pin, image pin) pairs
//! may bypass schema validation. The original dCBOR pin remains the protocol identifier.
//! The codec is private so constructing an IR still requires authenticated bytes.

use super::*;
use dsig_field::keccak::turboshake256;

const MAGIC: &[u8] = b"PIOPIR\x01";
const LINKED: [u8; 32] = [
    0x91, 0xbc, 0x87, 0xe8, 0xb1, 0xa5, 0x36, 0xed, 0x75, 0x39, 0xf1, 0x50, 0x17, 0x91, 0xc0, 0x13,
    0x6d, 0xb2, 0xeb, 0x30, 0x35, 0x5e, 0xf8, 0x21, 0xb9, 0x16, 0xa6, 0xf0, 0x68, 0x4a, 0x37, 0xa8,
];
const SHARED: [u8; 32] = [
    0xe2, 0xfa, 0xc2, 0x91, 0x4e, 0x48, 0xa6, 0x19, 0xe2, 0x22, 0x83, 0x66, 0xae, 0xb4, 0x24, 0x9e,
    0x1b, 0xb9, 0x97, 0xd8, 0x9b, 0xc9, 0x3d, 0xc9, 0xe9, 0x9f, 0x92, 0x54, 0xee, 0x1b, 0x52, 0xb0,
];
const LINKED_IMAGE: [u8; 32] = [
    0x95, 0xc4, 0x09, 0x97, 0x99, 0xf1, 0x6c, 0x8e, 0x7b, 0x97, 0xf9, 0x7d, 0x1e, 0x3d, 0x73, 0x83,
    0x5b, 0xcf, 0xa6, 0x06, 0x6a, 0xad, 0xa2, 0x6f, 0x57, 0x7e, 0xb6, 0x40, 0xdb, 0x34, 0x69, 0xb2,
];
const SHARED_IMAGE: [u8; 32] = [
    0x5f, 0x0a, 0x2b, 0x80, 0x40, 0x1c, 0x86, 0x13, 0xd4, 0xf1, 0xc5, 0x0a, 0x58, 0x12, 0x12, 0x92,
    0x92, 0x39, 0x87, 0xd9, 0x27, 0x55, 0xf4, 0x55, 0x2b, 0x50, 0x40, 0xc4, 0x46, 0xcd, 0xa6, 0x47,
];

impl PiopDescriptor {
    pub(crate) fn is_p256_linked(&self) -> bool {
        self.pin == LINKED
    }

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

    /// Load a registered, byte-pinned compiled image of the given dCBOR descriptor.
    pub fn from_pinned_cache(bytes: &[u8], pin: &[u8; 32]) -> Result<Self, DescriptorError> {
        let expected = if *pin == LINKED {
            LINKED_IMAGE
        } else if *pin == SHARED {
            SHARED_IMAGE
        } else {
            return Err(DescriptorError::PinMismatch);
        };
        if bytes.len() > super::loader::MAX_BYTES {
            return Err(DescriptorError::TooLarge);
        }
        let mut digest = [0; 32];
        turboshake256(bytes, DCBOR_PIN_DOMAIN, &mut digest);
        if digest != expected {
            return Err(DescriptorError::PinMismatch);
        }
        // All sizes, tags and indices below are covered by the registered image digest.
        let mut data = bytes
            .strip_prefix(MAGIC)
            .and_then(|s| s.strip_prefix(pin.as_slice()))
            .ok_or(DescriptorError::PinMismatch)?;
        let desc = Self {
            pin: *pin,
            tables: read(&mut data),
            gates: read(&mut data),
            buses: read(&mut data),
            before: read(&mut data),
            keccak: read(&mut data),
            evals: read(&mut data),
            second: read(&mut data),
        };
        assert!(data.is_empty(), "compiled IR schema mismatch");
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
