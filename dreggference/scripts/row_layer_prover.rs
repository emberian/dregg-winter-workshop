// Public layer coordinates only. No private notes or proof masks.
use dsig_binfield::{BinExt as E, GF2_64 as K};
use std::io::{self, Read, Write};
use std::time::Instant;

fn main() -> io::Result<()> {
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes)?;
    let mut d = bytes.as_slice();
    let mut u32le = || {
        let (word, rest) = d.split_at(4);
        d = rest;
        u32::from_le_bytes(word.try_into().unwrap()) as usize
    };
    let (n, arity, degree, count) = (u32le(), u32le(), u32le(), u32le());
    let code: Vec<_> = (0..count).map(|_| (u32le(), u32le(), u32le())).collect();
    let out = [u32le(), u32le()];
    let mut elements = d
        .chunks_exact(40)
        .map(|b| E::from_bytes(b.try_into().unwrap()));
    let points: Vec<E> = elements.by_ref().take(n * arity).collect();
    assert_eq!(points.len(), n * arity);
    let beta = elements.next();
    let claims: Vec<E> = elements.collect();
    assert_eq!(claims.len(), if beta.is_some() { 2 * n } else { 0 });
    let start = Instant::now();
    let len = (degree + 1).next_power_of_two();
    let inverses: Vec<K> = (0..len)
        .map(|i| if i == 0 { K(0) } else { K(i as u64).inverse() })
        .collect();
    let mut row = Vec::with_capacity(arity + count + 2);
    let mut values = Vec::new();
    let abscissas = if beta.is_some() { n..degree + 1 } else { 0..n };
    for i in abscissas {
        row.clear();
        row.push(E::ZERO);
        row.push(E::ONE);
        row.resize(arity + 2, E::ZERO);
        let mut l = E::ZERO;
        for j in 0..n {
            let mut factor = K(1);
            for k in 0..n {
                if k != j {
                    factor = factor * K((k ^ i) as u64) * inverses[k ^ j];
                }
            }
            for x in 0..arity {
                row[2 + x] ^= points[j * arity + x].mul_gf64(factor);
            }
            if let Some(b) = beta {
                l ^= (claims[2 * j] ^ b * claims[2 * j + 1]).mul_gf64(factor);
            }
        }
        for &(op, x, y) in &code {
            row.push(match op {
                0 => row[x] ^ row[y],
                1 => row[x] * row[y],
                _ => panic!("unknown gate"),
            });
        }
        if let Some(b) = beta {
            let mut q = row[out[0]] ^ b * row[out[1]] ^ l;
            for k in 0..n {
                q = q.mul_gf64(inverses[i ^ k]);
            }
            values.push(q);
        } else {
            values.extend([row[out[0]], row[out[1]]]);
        }
    }
    // Interpolate the quotient from degree+1-n off-domain samples.
    if beta.is_some() {
        for j in 1..values.len() {
            for i in (j..values.len()).rev() {
                values[i] = (values[i] ^ values[i - 1]).mul_gf64(inverses[(n + i) ^ (n + i - j)]);
            }
        }
        for i in (0..values.len() - 1).rev() {
            for j in i..values.len() - 1 {
                values[j] = values[j] ^ values[j + 1].mul_gf64(K((n + i) as u64));
            }
        }
    }
    let elapsed = start.elapsed();
    let mut writer = io::BufWriter::new(io::stdout().lock());
    writer.write_all(&(elapsed.as_nanos() as u64).to_le_bytes())?;
    for x in values {
        writer.write_all(&x.to_bytes())?;
    }
    writer.flush()
}
