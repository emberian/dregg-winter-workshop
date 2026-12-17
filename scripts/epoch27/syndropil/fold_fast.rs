---
[package]
edition = "2024"
[dependencies]
curve25519-dalek = "=4.1.3"
sha2 = "=0.10.9"
---
// Public fixed-generator sums only. No proof parser, witness or challenges.
// Parent and child share one request/response pipe per verifier instance.
use curve25519_dalek::{
    ristretto::RistrettoPoint, scalar::Scalar, traits::VartimeMultiscalarMul,
};
use sha2::{Digest, Sha512};
use std::io::{self, Read, Write};

// Reproduce hidden_linear.generator, including the length of its sole argument.
fn extend(points: &mut Vec<RistrettoPoint>, n: usize, tag: &[u8], width: usize) {
    let mut seed = Sha512::new();
    seed.update(b"epoch27/hidden-linear/v1/generator");
    seed.update(((tag.len() + width) as u64).to_le_bytes());
    seed.update(tag);
    for i in points.len()..n {
        let mut hash = seed.clone();
        hash.update((i as u64).to_le_bytes());
        hash.update(&[0u8; 24][..width - 8]);
        let point = RistrettoPoint::from_uniform_bytes(&hash.finalize().into());
        assert_ne!(point, RistrettoPoint::default());
        points.push(point);
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let (mut columns, mut g, mut j) = (Vec::new(), Vec::new(), Vec::new());
    let mut buf = Vec::<u8>::new();
    let mut op = [0u8; 1];
    while input.read(&mut op)? != 0 {
        let mut count = [0u8; 4];
        input.read_exact(&mut count)?;
        let n = u32::from_le_bytes(count) as usize;
        let (left, right) = match op[0] {
            b'C' => {
                extend(&mut columns, n, b"column", 8);
                (&columns[..n], &[][..])
            }
            b'B' => {
                extend(&mut g, n, b"epoch27/readout-fold/first-i32-floor256/v1G", 32);
                extend(&mut j, n, b"epoch27/readout-fold/first-i32-floor256/v1J", 32);
                (&g[..n], &j[..n])
            }
            _ => return Err(io::ErrorKind::InvalidData.into()),
        };
        buf.resize((left.len() + right.len()) * 32, 0);
        input.read_exact(&mut buf)?;
        let coefficients = buf.chunks_exact(32).map(|word| {
            Scalar::from_canonical_bytes(word.try_into().unwrap()).unwrap()
        });
        let result = RistrettoPoint::vartime_multiscalar_mul(
            coefficients, left.iter().chain(right),
        );
        output.write_all(result.compress().as_bytes())?;
        output.flush()?;
    }
    Ok(())
}
