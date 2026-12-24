//! An ML-DSA-65 signature on a message representative `mu` that stays hidden, tied by a MAC to another
//! proof holding the same 512 bits (`mldsa65_linked`, Lean `Dsig.Emit.MlDsa.mlDsa65LinkedDescriptor`,
//! `mlDsa65Linked_sound`).
//!
//! The descriptor is the residue descriptor ([`crate::mldsa65_residue_circuit`]) with `kin.mub` committed, and the
//! MAC link's tables. The public key stays public: `A_hat` and `t1` are the verifier's columns. A message's
//! `mu` is the same every time its signature is shown, so this is what lets a holder show it twice unlinkably.
//!
//! The link is the passkey's (`dsig_sidecar::mac_link`): 768 bits in six 128-bit blocks, of which `mu` is the first
//! four and the rest are zero, three repetitions, and challenges drawn from the 40-byte second-phase
//! challenge, which the transcript draws after this proof's commitment and the other proof's (`external`).
//! 1. [`Linked::commit`] commits the signature, `mu` and the masks;
//! 2. [`Committed::draw_phase2`] absorbs the other proof's commitment and fixes the challenge and the MACs;
//! 3. [`Phase2::finish`] proves. [`Linked::verify`] returns the challenge, under which the other proof
//!    must show the same MACs.

use std::sync::OnceLock;

use dsig_binfield::clmul::clmul_u64;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{Phase2Public, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, commit_zk, verify_zk2_closed};

use crate::mldsa65::{self, PublicKey};
use crate::mldsa65_circuit::{Choices, MlDsaCircuit, Statement};
use crate::pinned::Pinned;

pub const LINKED_PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-linked";
pub const BLOCKS: usize = 6;
pub const REPS: usize = 3;
const SHARED_BITS: usize = 128 * BLOCKS;
const MU_BITS: usize = 512;
/// `q` stores `Q + QOFF` (Lean `macCheck`).
const QOFF: i64 = 3;
/// The exponents of `Z^128 + Z^7 + Z^2 + Z + 1`.
const G_EXPS: [usize; 5] = [0, 1, 2, 7, 128];

fn gf_mul(a: u128, b: u128) -> u128 {
    let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    let (p0, p2) = (clmul_u64(a0, b0), clmul_u64(a1, b1));
    let pm = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p0 ^ p2;
    let (lo, hi) = (p0 ^ (pm << 64), p2 ^ (pm >> 64));
    let r = hi ^ (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    lo ^ r ^ (r << 1) ^ (r << 2) ^ (r << 7)
}

/// The MAC challenges of a link challenge, bit-exact with `dsig_sidecar::mac_link::mac_challenges`.
pub fn mac_challenges(link: &[u8; 40]) -> [[u128; BLOCKS]; REPS] {
    let mut pre = b"panzk-passkey/mac/v2".to_vec();
    pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
    pre.extend_from_slice(link);
    let mut buf = [0u8; 52];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut buf[..50]);
    core::array::from_fn(|r| {
        core::array::from_fn(|j| {
            (buf[50], buf[51]) = (r as u8, j as u8);
            let mut out = [0u8; 16];
            turboshake256(&buf, DOMAIN_IDEAL_ORACLE, &mut out);
            u128::from_le_bytes(out)
        })
    })
}

/// The linked bits: `mu`, bit `n` the bit `n % 8` of byte `n / 8`, then zeros.
pub fn shared_blocks(mu: &[u8; 64]) -> [u128; BLOCKS] {
    core::array::from_fn(|j| mu.get(16 * j..16 * j + 16).map_or(0, |b| u128::from_le_bytes(b.try_into().unwrap())))
}

fn bit(v: u128, i: usize) -> u64 {
    ((v >> i) & 1) as u64
}

/// `T`, the `GF(2)` quotient of `sum_j A_j X_j + B` by `g`, and the stored halves of the even integer
/// polynomial `sum_j A_j X_j + B - M - g T`.
fn quotient_and_half(a: &[u128; BLOCKS], x: &[u128; BLOCKS], b: u128, m: u128) -> (u128, [i64; 256]) {
    let mut p = [0i64; 256];
    for (&aj, &xj) in a.iter().zip(x) {
        for e in (0..128).filter(|&e| bit(aj, e) == 1) {
            for k in 0..128 {
                p[e + k] += bit(xj, k) as i64;
            }
        }
    }
    let mut s: [bool; 256] = core::array::from_fn(|n| (p[n] & 1 == 1) ^ (n < 128 && bit(b, n) == 1));
    let mut t = 0u128;
    for deg in (128..256).rev() {
        if s[deg] {
            t |= 1 << (deg - 128);
            for g in G_EXPS {
                s[deg - 128 + g] ^= true;
            }
        }
    }
    let q = core::array::from_fn(|n| {
        let gt: i64 = G_EXPS.iter().filter(|&&g| n >= g && n - g < 128).map(|&g| bit(t, n - g) as i64).sum();
        let bm = if n < 128 { bit(b, n) as i64 - bit(m, n) as i64 } else { 0 };
        (p[n] + bm - gt).div_euclid(2) + QOFF
    });
    (t, q)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkedError {
    /// The key does not decode.
    Key,
    /// The signature does not verify on the message, or its SampleInBall needs more than two blocks.
    Signature,
    Proof(ZkVerifyError),
}

/// The pinned `mldsa65_linked` descriptor.
pub struct Linked {
    desc: PiopDescriptor,
}

/// The public columns of a key: `A = NTT^-1(ExpandA(rho))` and `t1`.
fn key_statement(pk: &[u8]) -> Result<Statement, LinkedError> {
    PublicKey::from_bytes(pk).ok_or(LinkedError::Key)?;
    Statement::new(pk, &[0; 64]).map_err(|_| LinkedError::Key)
}

impl Linked {
    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<Linked> = OnceLock::new();
        CIRCUIT.get_or_init(|| Self { desc: Pinned::MlDsa65Linked.load() })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    fn link_rows(&self) -> usize {
        self.desc.table("link").expect("link").1.rows()
    }

    fn columns(&self, set: impl Fn(&mut [Fp])) -> Vec<Fp> {
        let mut v = vec![Fp::ZERO; self.link_rows()];
        set(&mut v);
        v
    }

    /// The second-phase public columns: the challenges' bits and the MACs'.
    fn phase2_public(&self, a: &[[u128; BLOCKS]; REPS], macs: &[u128; REPS]) -> Vec<(String, Vec<Fp>)> {
        let words = |ws: &[u128]| {
            self.columns(|v| {
                for (i, &w) in ws.iter().enumerate() {
                    (0..128).for_each(|b| v[128 * i + b] = Fp::new(bit(w, b)));
                }
            })
        };
        a.iter().enumerate().map(|(r, ar)| (format!("a{r}"), words(ar))).chain([("m".to_string(), words(macs))]).collect()
    }

    /// Phase 1, from a signature `sig` by `pk` on the formatted message `m_prime` (FIPS 204 `M'`).
    pub fn commit(&'static self, pk: &[u8], m_prime: &[u8], sig: &[u8], masks: &[u128; REPS], rng: &mut XofRng) -> Result<Committed, LinkedError> {
        let trace = mldsa65::verify_trace(pk, m_prime, sig).ok_or(LinkedError::Signature)?;
        if !mldsa65::verify_internal(pk, m_prime, sig) {
            return Err(LinkedError::Signature);
        }
        let st = Statement::for_message(pk, m_prime).map_err(|_| LinkedError::Key)?;
        let residue = MlDsaCircuit::residue();
        let assignment = residue.assign(&st, &Choices::honest(&trace));
        if !assignment.closes {
            return Err(LinkedError::Signature);
        }
        let x = shared_blocks(&st.mu);
        let mut w = Witness::new(&self.desc);
        // The signature's tables, by name: the residue descriptor's, with `kin.mub` committed.
        for t in residue.descriptor().tables() {
            let fill = assignment.fill(t.name());
            for c in t.columns().iter().filter(|c| matches!(c.kind(), ColumnKind::Committed | ColumnKind::Public)) {
                let v = (0..t.rows()).map(|r| fill.get(c.name(), r)).collect();
                w.set(t.name(), c.name(), v).expect("a column of both descriptors");
            }
        }
        let bits = self.columns(|v| (0..SHARED_BITS).for_each(|k| v[k] = Fp::new(bit(x[k / 128], k % 128))));
        let mask = self.columns(|v| (0..128 * REPS).for_each(|k| v[k] = Fp::new(bit(masks[k / 128], k % 128))));
        let limbs = self.columns(|v| (0..MU_BITS / 8).for_each(|l| v[l] = Fp::new(st.mu[l] as u64)));
        for (name, v) in [("x", bits), ("b", mask), ("limb", limbs)] {
            w.set("link", name, v).expect("a first-phase column");
        }
        let mut transcript = Transcript::new(LINKED_PROTOCOL);
        let committed = commit_zk(&w, rng, &mut transcript).expect("a complete first phase");
        Ok(Committed { circuit: self, x, masks: *masks, w, committed, transcript })
    }

    /// Verify that somebody holds a signature by `pk` on a message whose `mu` has the MACs `macs` under the
    /// returned link challenge, drawn after this proof's commitment and `external`.
    pub fn verify(&self, pk: &[u8], external: &[u8], macs: &[u128; REPS], proof: &ZkPiopProof) -> Result<[u8; 40], LinkedError> {
        let columns = MlDsaCircuit::residue().public_inputs(&key_statement(pk)?);
        let mut public = PublicInputs::new(&self.desc);
        for (table, column) in [("pa", "a"), ("pt", "t")] {
            public.set(table, column, columns.get(table, column).expect("a column of the key").to_vec()).expect("a public column");
        }
        let mut drawn = None;
        let values = |c: Ext5, p: &mut Phase2Public<'_>| -> Result<(), WitnessError> {
            let link: [u8; 40] = c.to_bytes();
            drawn = Some(link);
            for (name, v) in self.phase2_public(&mac_challenges(&link), macs) {
                p.set("link", &name, v)?;
            }
            Ok(())
        };
        verify_zk2_closed(&public, proof, external, values, &mut Transcript::new(LINKED_PROTOCOL)).map_err(LinkedError::Proof)?;
        Ok(drawn.expect("an accepted proof drew its challenge"))
    }
}

/// Phase 1 made.
pub struct Committed {
    circuit: &'static Linked,
    x: [u128; BLOCKS],
    masks: [u128; REPS],
    w: Witness<'static>,
    committed: dsig_piop::ZkCommitted<'static>,
    transcript: Transcript,
}

/// The challenge drawn and the MACs fixed.
pub struct Phase2 {
    circuit: &'static Linked,
    x: [u128; BLOCKS],
    masks: [u128; REPS],
    w: Witness<'static>,
    p2: dsig_piop::ZkPhase2<'static>,
    transcript: Transcript,
    a: [[u128; BLOCKS]; REPS],
    pub link_challenge: [u8; 40],
    pub macs: [u128; REPS],
}

impl Committed {
    pub fn draw_phase2(mut self, external: &[u8]) -> Phase2 {
        let p2 = self.committed.draw_phase2(external, &mut self.transcript);
        let link_challenge: [u8; 40] = p2.challenge().to_bytes();
        let a = mac_challenges(&link_challenge);
        let macs = core::array::from_fn(|r| a[r].iter().zip(&self.x).fold(self.masks[r], |m, (&aj, &xj)| m ^ gf_mul(aj, xj)));
        Phase2 { circuit: self.circuit, x: self.x, masks: self.masks, w: self.w, p2, transcript: self.transcript, a, link_challenge, macs }
    }
}

impl Phase2 {
    pub fn finish(mut self, rng: &mut XofRng) -> ZkPiopProof {
        for (name, v) in self.circuit.phase2_public(&self.a, &self.macs) {
            self.w.set("link", &name, v).expect("a second-phase public column");
        }
        let halves: Vec<_> = (0..REPS).map(|r| quotient_and_half(&self.a[r], &self.x, self.masks[r], self.macs[r])).collect();
        let t = self.circuit.columns(|v| (0..128 * REPS).for_each(|k| v[k] = Fp::new(bit(halves[k / 128].0, k % 128))));
        let mut q = vec![QOFF as u64; self.circuit.link_rows()];
        for (r, (_, h)) in halves.iter().enumerate() {
            for (n, &v) in h.iter().enumerate() {
                q[256 * r + n] = u64::try_from(v).expect("an honest half is in range");
            }
        }
        let mut mult = vec![0u64; self.circuit.desc.table("rng").expect("rng").1.rows()];
        q.iter().for_each(|&v| mult[v as usize] += 1);
        let fps = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
        self.w.set("link", "t", t).expect("t");
        self.w.set("link", "q", fps(q)).expect("q");
        self.w.set("rng", "mult", fps(mult)).expect("mult");
        let (proof, keccak) = self.p2.finish(&self.w, rng, &mut self.transcript).expect("a complete witness");
        assert!(keccak.is_empty(), "no coprocessor obligation");
        proof
    }
}
