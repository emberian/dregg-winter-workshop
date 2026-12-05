//! Boolean quadratic systems (Praxis, Definition 4.1).
//!
//! A system in `N` unknowns is a list of constraints
//! `sum_f a_f(w) * b_f(w) = w_0 * c(w)` over `F_q` (`q` the BN254 group order), where each
//! `a_f, b_f, c` is a sparse linear form over `w = (w_0, w_1, ..., w_N)` and `w_0 = 1`.
//! A witness is an assignment in `{0,1}^{N+1}` with `w_0 = 1` satisfying every constraint.
//! Booleanity is not a constraint here: the scheme's QAP enforces it on every unknown.

use anyhow::{bail, ensure, Result};
use ark_bn254::Fr;
use ark_ff::{BigInteger, PrimeField, Zero};
use sha2::{Digest, Sha256};

/// A sparse linear form: `(wire, coefficient)` pairs with strictly increasing wires.
pub type Form = Vec<(u32, Fr)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint {
    pub products: Vec<(Form, Form)>,
    pub c: Form,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub unknowns: usize,
    pub constraints: usize,
    pub fmax: usize,
}

impl Shape {
    /// The coset size: the least power of two above `F_max` (Section 4.4).
    pub fn nu(&self) -> usize {
        (self.fmax + 1).next_power_of_two()
    }
    /// `D = N + 2 + nu n_c`, the number of evaluation points.
    pub fn points(&self) -> usize {
        self.unknowns + 2 + self.nu() * self.constraints
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bqs {
    pub unknowns: usize,
    pub constraints: Vec<Constraint>,
}

pub fn dot(f: &[(u32, Fr)], w: &[u8]) -> Fr {
    let mut s = Fr::zero();
    for (i, c) in f {
        if w[*i as usize] == 1 {
            s += c;
        }
    }
    s
}

fn form_ok(f: &[(u32, Fr)], unknowns: usize) -> bool {
    f.windows(2).all(|p| p[0].0 < p[1].0)
        && f.iter().all(|(i, c)| (*i as usize) <= unknowns && !c.is_zero())
}

impl Bqs {
    pub fn fmax(&self) -> usize {
        self.constraints.iter().map(|c| c.products.len()).max().unwrap_or(1).max(1)
    }

    pub fn shape(&self) -> Shape {
        Shape { unknowns: self.unknowns, constraints: self.constraints.len(), fmax: self.fmax() }
    }

    pub fn nonzeros(&self) -> usize {
        self.constraints
            .iter()
            .map(|c| c.c.len() + c.products.iter().map(|(a, b)| a.len() + b.len()).sum::<usize>())
            .sum()
    }

    /// Structural validity: sorted forms with in-range wires and nonzero coefficients, and at
    /// least one product per constraint.
    pub fn validate(&self) -> Result<()> {
        ensure!(self.unknowns > 0 && self.unknowns < u32::MAX as usize, "unknown count");
        for (t, c) in self.constraints.iter().enumerate() {
            ensure!(!c.products.is_empty(), "constraint {t} has no product");
            for (a, b) in &c.products {
                ensure!(form_ok(a, self.unknowns) && form_ok(b, self.unknowns), "constraint {t}: malformed form");
            }
            ensure!(form_ok(&c.c, self.unknowns), "constraint {t}: malformed form");
        }
        Ok(())
    }

    /// `Ok` exactly when `w` is a witness: Boolean, `w_0 = 1`, every constraint holds over `F_q`.
    pub fn check(&self, w: &[u8]) -> Result<()> {
        self.validate()?;
        ensure!(w.len() == self.unknowns + 1, "witness length {} != {}", w.len(), self.unknowns + 1);
        ensure!(w[0] == 1, "w_0 must be 1");
        if let Some(i) = w.iter().position(|b| *b > 1) {
            bail!("unknown {i} is not Boolean");
        }
        for (t, c) in self.constraints.iter().enumerate() {
            let lhs: Fr = c.products.iter().map(|(a, b)| dot(a, w) * dot(b, w)).sum();
            ensure!(lhs == dot(&c.c, w), "constraint {t} fails");
        }
        Ok(())
    }

    /// SHA-256 of a canonical encoding; the ciphertext binds to it.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"witness-enc/bqs/v1\0");
        h.update((self.unknowns as u64).to_le_bytes());
        h.update((self.constraints.len() as u64).to_le_bytes());
        let form = |h: &mut Sha256, f: &Form| {
            h.update((f.len() as u64).to_le_bytes());
            for (i, c) in f {
                h.update(i.to_le_bytes());
                h.update(c.into_bigint().to_bytes_le());
            }
        };
        for c in &self.constraints {
            h.update((c.products.len() as u64).to_le_bytes());
            for (a, b) in &c.products {
                form(&mut h, a);
                form(&mut h, b);
            }
            form(&mut h, &c.c);
        }
        h.finalize().into()
    }

    /// The unknowns whose single flip, from the satisfying assignment `w`, leaves every
    /// constraint that mentions them satisfied. For a system whose fresh unknowns are all
    /// determined by their inputs this is empty: no unknown is free to change alone.
    pub fn free_single_flips(&self, w: &[u8]) -> Result<Vec<usize>> {
        self.check(w)?;
        let mut touches: Vec<Vec<u32>> = vec![vec![]; self.unknowns + 1];
        for (t, c) in self.constraints.iter().enumerate() {
            let mut wires: Vec<u32> = c.c.iter().map(|x| x.0).collect();
            for (a, b) in &c.products {
                wires.extend(a.iter().chain(b).map(|x| x.0));
            }
            wires.sort_unstable();
            wires.dedup();
            for i in wires {
                touches[i as usize].push(t as u32);
            }
        }
        let holds = |c: &Constraint, w: &[u8]| c.products.iter().map(|(a, b)| dot(a, w) * dot(b, w)).sum::<Fr>() == dot(&c.c, w);
        let mut w = w.to_vec();
        let mut free = vec![];
        for i in 1..=self.unknowns {
            w[i] ^= 1;
            if touches[i].iter().all(|t| holds(&self.constraints[*t as usize], &w)) {
                free.push(i);
            }
            w[i] ^= 1;
        }
        Ok(free)
    }
}
