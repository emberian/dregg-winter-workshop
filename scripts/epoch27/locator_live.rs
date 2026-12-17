//! Local instrumentation for trajectory_seam::audit, installed in a
//! disposable build tree by locator_live.py. No raw state leaves the child.
use std::io::{BufReader, Read, Write};
use std::time::{Duration, Instant};
type ResultBox<T> = Result<T, Box<dyn std::error::Error>>;
const P: u64 = (1 << 31) - 1;
const D: usize = 5120;
const ROWS: usize = 16;
const SIZE: usize = ROWS * 64;
fn draw(rng: &mut impl Read) -> std::io::Result<u64> {
    loop {
        let mut buf = [0; 4];
        rng.read_exact(&mut buf)?;
        let a = u32::from_le_bytes(buf) as u64 & P;
        if a < P {
            return Ok(a);
        }
    }
}
pub(super) struct Projection {
    weights: Vec<[i64; 2]>,
    coefficients: [u64; SIZE],
    words: usize,
    rows: usize,
    time: Duration,
}
impl Projection {
    pub(super) fn new(
        pins: &[[u8; 32]],
        name: &str,
        input: &[u32],
        tokens: &[u32],
    ) -> ResultBox<Self> {
        assert_eq!(pins.len(), 65);
        let mut h = blake3::Hasher::new_derive_key("epoch27/locator-live/ordered-seam/v1");
        for record in [input, tokens] {
            h.update(&(record.len() as u32).to_le_bytes());
            for &id in record {
                h.update(&id.to_le_bytes());
            }
        }
        for d in pins {
            h.update(d);
        }
        println!("live-pin {name} {}", h.finalize().to_hex());
        std::io::stdout().flush()?;
        let mut rng = BufReader::new(std::fs::File::open("/dev/urandom")?);
        let mut weights = Vec::with_capacity(D);
        for _ in 0..D {
            weights.push([draw(&mut rng)? as i64, draw(&mut rng)? as i64]);
        }
        Ok(Self {
            weights,
            coefficients: [0; SIZE],
            words: 0,
            rows: 0,
            time: Duration::ZERO,
        })
    }
    pub(super) fn record(&mut self, i: usize, predicted: &[f32], claimed: &[u32]) {
        let t = Instant::now();
        assert_eq!((predicted.len(), claimed.len()), (6 * D, 6 * D));
        for (j, (a, b)) in predicted
            .chunks_exact(D)
            .zip(claimed.chunks_exact(D))
            .enumerate()
        {
            let mut sum = 0i64;
            let mut words = 0;
            for ((&x, &y), &[low, high]) in a.iter().zip(b).zip(&self.weights) {
                let x = x.to_bits();
                words += (x != y) as usize;
                // Signed digit differences, not a subtraction modulo 2^32.
                // |sum| <= 10240*65535*(P-1) < 2^61.
                sum += ((x & 65535) as i64 - (y & 65535) as i64) * low
                    + ((x >> 16) as i64 - (y >> 16) as i64) * high;
            }
            self.words += words;
            self.rows += (words != 0) as usize;
            self.coefficients[ROWS * i + 10 + j] = sum.rem_euclid(P as i64) as u64;
        }
        self.time += t.elapsed();
    }
    pub(super) fn finish(self, name: &str, check_s: f64) -> ResultBox<()> {
        let t = Instant::now();
        let mut moments = [0u64; 12];
        let mut node = 1;
        for &v in &self.coefficients {
            let mut term = v;
            for dst in &mut moments {
                *dst = (*dst + term) % P;
                term = term * node % P;
            }
            node = node * 7 % P;
        }
        let elapsed = t.elapsed().as_secs_f64();
        let nnz = self.coefficients.iter().filter(|&&x| x != 0).count();
        println!(
            "live-data {name} {} {} {} {check_s} {} {elapsed} {moments:?}",
            self.words,
            self.rows,
            nnz,
            self.time.as_secs_f64()
        );
        std::io::stdout().flush()?;
        // Receive both sparse candidates before drawing any validation point.
        // The third vector is a nonzero kernel control for a clean trace.
        let mut line = String::new();
        std::io::stdin().read_line(&mut line)?;
        let raw = line
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<Result<Vec<_>, _>>()?;
        assert_eq!(raw.len(), 3 * SIZE);
        assert!(raw.iter().all(|&a| a < P));
        let z = draw(&mut std::fs::File::open("/dev/urandom")?)?;
        let now = Instant::now();
        let eval = |c: &[u64]| c.iter().rev().fold(0u64, |s, &v| (s * z + v) % P);
        let full = eval(&self.coefficients);
        let mut flags = Vec::new();
        for v in raw.chunks_exact(SIZE) {
            flags.push((eval(v) == full) as u8);
            flags.push((v == self.coefficients) as u8);
        }
        println!(
            "live-check {name} {z} {} {flags:?}",
            now.elapsed().as_secs_f64()
        );
        std::io::stdout().flush()?;
        Ok(())
    }
}
