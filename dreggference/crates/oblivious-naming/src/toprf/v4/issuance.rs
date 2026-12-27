// SPDX-License-Identifier: AGPL-3.0-or-later
//! The browser proves one relation to the seats that evaluated its request.
//! Each receipt is an ML-DSA signature, under a different key in the pinned
//! parameters, on the same proof digest, quorum, index and authorization key.
//! At least one honest signer in any threshold is necessary. The on-ledger
//! verifier checks the quorum certificate, not the off-chain Slab proof.
use super::super::{GlobalToken, ToprfBlindState};
use super::*;
use crate::wire::Reader;
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof};
use std::sync::OnceLock;

pub(super) const PK: usize = MLDSA44_PK_LEN;
const SIG: usize = MLDSA44_SIG_LEN;
const SIGN: &[u8] = b"DRGTOPRF/ISSUED/v4";
const BAD: ToprfError = ToprfError::InvalidBlindRequest("invalid threshold issuance proof");
const MAGIC: &[u8; 8] = b"DRGISS04";
const CERT: &[u8; 8] = b"DRGCER04";
const N: usize = DIM + DEGREE;
const CIRCUIT: &[u8] = include_bytes!("../../../artifacts/toprf_issue_v4.slbc");
#[cfg(test)]
const EMITTED_RUN: &[u8] = include_bytes!("../../../artifacts/toprf_issue_v4.slrn");
const CIRCUIT_SHA: [u8; 32] = [
    0xbd, 0x48, 0x5a, 0xe7, 0x3d, 0x3a, 0x83, 0xb6, 0xfb, 0x15, 0xd0, 0x93, 0x50, 0x70, 0x53, 0x90, 0xba, 0x8c, 0x0a,
    0x04, 0x5e, 0xdb, 0x0e, 0x88, 0x04, 0x20, 0x4d, 0x9a, 0x40, 0xbb, 0x4e, 0x30,
];
const RUN_SHA: [u8; 32] = [
    0x92, 0xbe, 0xab, 0xe1, 0x7b, 0xfa, 0xdc, 0x1e, 0x11, 0x94, 0x8e, 0x72, 0x2e, 0x51, 0xd3, 0x14, 0x59, 0x00, 0x71,
    0xe2, 0x95, 0xf2, 0x2e, 0x3a, 0xe3, 0xc8, 0x4c, 0x39, 0x9f, 0xce, 0x1a, 0xfb,
];

fn run_bytes() -> Result<&'static [u8], ToprfError> {
    static BUILT: OnceLock<Option<Vec<u8>>> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let bytes = request::build_slrn(N, true);
            #[cfg(test)]
            assert_eq!(bytes.as_slice(), EMITTED_RUN, "generated issuance SLRN must match Lean artifact");
            (sha256(&bytes) == RUN_SHA).then_some(bytes)
        })
        .as_deref()
        .ok_or(BAD)
}

fn circuit() -> Result<&'static LoadedSlabCircuit, ToprfError> {
    static C: OnceLock<Option<LoadedSlabCircuit>> = OnceLock::new();
    C.get_or_init(|| {
        if sha256(CIRCUIT) != CIRCUIT_SHA {
            return None;
        }
        LoadedSlabCircuit::from_slbc_bytes(CIRCUIT).ok()
    })
    .as_ref()
    .ok_or(BAD)
}

fn signing(seed: &[u8; 32]) -> ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44> {
    ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from(*seed))
}
pub(super) fn public(seed: &[u8; 32]) -> Vec<u8> {
    signing(seed).verifying_key().encode().to_vec()
}

pub(crate) fn tag(value: &[u8; 32]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/TAG/v4\0", value])
}

fn words(x: &[u8; 32]) -> impl Iterator<Item = u64> + '_ {
    x.chunks_exact(8).map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

// One random linear combination over Z/(2^192), as for the v4 request.
// The final 256 rows use the negacyclic inner product with the public key.
// All RHS words and the commitment to the hidden shifted words and carries
// are fixed before the 128-bit weights are drawn.
fn coefficients(p: &PublicParams, i: usize, j: usize) -> i128 {
    if i < DIM {
        return request::coefficient(&p.crs, i, j);
    }
    let k = i - DIM;
    let v = i128::from(p.master_pk[j / DEGREE][(k + DEGREE - j % DEGREE) % DEGREE] as i64);
    if j % DEGREE <= k {
        v
    } else {
        -v
    }
}

fn public_inputs(p: &PublicParams, b: &Vector, y: &Poly, c: [u8; 32], tag: &[u8; 32], context: &[u8; 32]) -> Vec<u64> {
    let mut raw = vec![0; 16 * N];
    tshake_into(&[b"DRGTOPRF/ISSUE-FS/v4", context], &mut raw);
    let mut q = RequestPublic {
        c,
        lam: vec![],
        mu: vec![U192::default(); N],
        rho: U192::default(),
    };
    for (i, chunk) in raw.chunks_exact(16).enumerate() {
        let l = u128::from_le_bytes(chunk.try_into().unwrap());
        q.lam.push(l);
        let rhs = if i < DIM {
            b[i / DEGREE][i % DEGREE]
        } else {
            y[i - DIM].wrapping_add(1 << 62)
        };
        q.rho = q.rho.add(U192::product(l, rhs)).add(U192::product(l, 128).shl64());
        for j in 0..DIM {
            let a = coefficients(p, i, j);
            let term = U192::product(l, a.unsigned_abs() as u64);
            q.mu[j] = q.mu[j].add(if a < 0 { term.neg() } else { term });
        }
    }
    let mut out = q.words();
    out.extend(words(tag));
    out.extend(words(&scope_tag(b"GLOBAL")));
    out
}

fn statement(p: &PublicParams, frame: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/ISSUE-PROOF/v4", p.key_commit(), frame])
}

fn receipt(p: &PublicParams, q: u16, name: &[u8; 50], pk: &[u8], digest: &[u8; 32]) -> [u8; 32] {
    tshake32(&[SIGN, p.key_commit(), &q.to_le_bytes(), name, pk, digest])
}

fn quorum(p: &PublicParams, q: u16) -> bool {
    p.certifies() && q >> p.total_seats == 0 && q.count_ones() >= u32::from(p.threshold)
}

fn combined(p: &PublicParams, b: &Vector, q: u16, shares: &[Share]) -> Result<Poly, ToprfError> {
    let mut sum = [0; DEGREE];
    let mut pending = q;
    for s in shares {
        if u32::from(s.seat_id) != pending.trailing_zeros() || pending == 0 {
            return Err(BAD);
        }
        verify_response(p, b, q, s)?;
        pending &= pending - 1;
        add_assign(&mut sum, &s.y);
    }
    if pending != 0 {
        return Err(BAD);
    }
    Ok(sum)
}

/// A fresh issuance binds the authorization key before proving. Only a
/// signature on the actual ledger statement is needed after this round.
impl GlobalToken {
    pub fn prove_issuance(
        &mut self,
        p: &PublicParams,
        state: &ToprfBlindState,
        handle: &[u8],
        shares: &[Share],
        entropy: &[u8; 32],
    ) -> Result<Vec<u8>, ToprfError> {
        crate::validate_canonical_name(handle).map_err(ToprfError::Locator)?;
        let b = &state.inner.b;
        let q = p.quorum(&shares.iter().map(|s| s.seat_id).collect::<Vec<_>>())?;
        if !quorum(p, q)
            || self.committee != p.key_commit
            || state.inner.pin != p.key_commit
            || *state.inner.seed != input_seed(b"GLOBAL", handle)?
        {
            return Err(BAD);
        }
        let y = combined(p, b, q, shares)?;
        let mut w = RequestWitness::of(p, &state.inner)?;
        let mut shifted = Zeroizing::new([0u64; DEGREE]);
        for i in 0..DEGREE {
            let mut z = i128::from(y[i].wrapping_add(1 << 62));
            for j in 0..DIM {
                z -= coefficients(p, DIM + i, j) * i128::from(state.inner.r[j / DEGREE][j % DEGREE]);
            }
            shifted[i] = z as u64;
            let carry = (z >> 64) + 128;
            if !(0..256).contains(&carry) {
                return Err(ToprfError::RejectionSamplingExhausted);
            }
            w.xi.push(0);
            w.tb.push(carry as u64);
        }
        let mut bytes = Zeroizing::new(Vec::new());
        put_vector(&mut bytes, std::slice::from_ref(&*shifted));
        let c = tshake32(&[b"DRGTOPRF/OUT/v4\0", &w.commitment(), &bytes]);
        let mut frame = MAGIC.to_vec();
        frame.extend(q.to_le_bytes());
        frame.extend(self.tag);
        frame.extend(public(&self.secret));
        frame.extend(c);
        put_vector(&mut frame, &b[..]);
        for s in shares {
            frame.extend(s.to_bytes());
        }
        let ctx = statement(p, &frame);
        let public = public_inputs(p, b, &y, c, &self.tag, &ctx);
        let split = public.len() - 8;
        let mut input = Zeroizing::new(public[..split].to_vec());
        input.extend_from_slice(&w.words());
        input.extend_from_slice(&public[split..]);
        input.push(handle.len() as u64);
        input.extend((0..63).map(|i| u64::from(*handle.get(i).unwrap_or(&0))));
        input.extend_from_slice(&*shifted);
        let circuit = circuit()?;
        let witness = Zeroizing::new(circuit.run(run_bytes()?, &input).map_err(|_| BAD)?);
        #[cfg(test)]
        circuit.check_witness(&public, &witness).expect("issuance witness");
        let mut rng = XofRng::from_seed(tshake32(&[b"DRGTOPRF/ISSUE-RNG/v4", entropy, &ctx]));
        let proof = prove_slab_circuit(
            circuit,
            &public,
            &witness,
            &ctx,
            BinZkProfile::Standard128,
            Destination::Offchain,
            &mut rng,
        )
        .map_err(|_| BAD)?
        .to_wire_bytes();
        frame.extend(proof);
        if frame.len() > super::super::MAX_ISSUE_BYTES {
            return Err(BAD);
        }
        self.pending = Some((q, statement(p, &frame)));
        self.certificate.clear();
        Ok(frame)
    }

    pub fn bad_receipt(&self, p: &PublicParams, replies: &[u8]) -> Option<usize> {
        let (q, digest) = self.pending?;
        if self.committee != p.key_commit || !quorum(p, q) || replies.len() != q.count_ones() as usize * SIG {
            return None;
        }
        rejected(p, q, &self.name_key(), &public(&self.secret), &digest, replies)
    }

    pub fn accept_issuance(&mut self, p: &PublicParams, replies: &[u8]) -> Result<(), ToprfError> {
        let (q, digest) = self.pending.take().ok_or(BAD)?;
        let pk = public(&self.secret);
        if self.committee != p.key_commit || !check(p, q, &self.name_key(), &pk, &digest, replies) {
            return Err(BAD);
        }
        self.certificate = [&CERT[..], &q.to_le_bytes(), &digest, replies].concat();
        Ok(())
    }
}

fn check(p: &PublicParams, q: u16, name: &[u8; 50], pk: &[u8], digest: &[u8; 32], replies: &[u8]) -> bool {
    if !quorum(p, q) || replies.len() != q.count_ones() as usize * SIG {
        return false;
    }
    rejected(p, q, name, pk, digest, replies).is_none()
}

fn rejected(p: &PublicParams, q: u16, name: &[u8; 50], pk: &[u8], digest: &[u8; 32], replies: &[u8]) -> Option<usize> {
    let msg = receipt(p, q, name, pk, digest);
    p.receipt_keys
        .iter()
        .enumerate()
        .filter(|(i, _)| q & (1 << i) != 0)
        .zip(replies.chunks_exact(SIG))
        .find_map(|((id, key), sig)| (!mldsa44_verify(key, &msg, SIGN, sig)).then_some(id))
}

pub(crate) fn certified(p: &PublicParams, name: &[u8; 50], pk: &[u8], bytes: &[u8]) -> bool {
    let Some((h, replies)) = bytes.split_at_checked(42) else {
        return false;
    };
    h.starts_with(CERT)
        && check(
            p,
            u16::from_le_bytes([h[8], h[9]]),
            name,
            pk,
            h[10..].try_into().unwrap(),
            replies,
        )
}

impl Seat {
    /// A responder can cheaply require a recently metered share of its
    /// own before admitting the more expensive issuance verifier.
    pub fn issued_share<'a>(&self, frame: &'a [u8]) -> Option<&'a [u8]> {
        let mut r = Reader(frame.strip_prefix(MAGIC)?);
        let q = u16::from_le_bytes(r.fixed()?);
        if q & (1 << self.id) == 0 {
            return None;
        }
        r.take(32 + PK + 32 + VECTOR_BYTES)?;
        // The quorum's shares are in the order of its seats; this seat's follows those of the seats below it.
        for _ in 0..(q & ((1 << self.id) - 1)).count_ones() {
            r.take(Share::wire_len(r.0)?)?;
        }
        r.take(Share::wire_len(r.0)?)
    }

    pub fn certify(&self, p: &PublicParams, frame: &[u8]) -> Result<Vec<u8>, ToprfError> {
        if frame.len() > super::super::MAX_ISSUE_BYTES {
            return Err(BAD);
        }
        let mut r = Reader(frame.strip_prefix(MAGIC).ok_or(BAD)?);
        let q = u16::from_le_bytes(r.fixed().ok_or(BAD)?);
        if !quorum(p, q) || !self.serves(p, q) {
            return Err(BAD);
        }
        let tag = r.fixed().ok_or(BAD)?;
        let pk = r.take(PK).ok_or(BAD)?;
        let c = r.fixed().ok_or(BAD)?;
        let b = read_vector(r.take(VECTOR_BYTES).ok_or(BAD)?);
        let mut shares = Vec::with_capacity(q.count_ones() as usize);
        for _ in 0..q.count_ones() {
            let (share, rest) = Share::read_one(r.0).ok_or(BAD)?;
            shares.push(share);
            r.0 = rest;
        }
        let y = combined(p, &b, q, &shares)?;
        let ctx = statement(p, &frame[..frame.len() - r.0.len()]);
        let proof = SlabCircuitProof::from_wire_bytes(r.0).map_err(|_| BAD)?;
        verify_slab_circuit(
            circuit()?,
            &public_inputs(p, &b, &y, c, &tag, &ctx),
            &ctx,
            BinZkProfile::Standard128,
            Destination::Offchain,
            &proof,
        )
        .map_err(|_| BAD)?;
        let name = GlobalToken::index(p.key_commit(), &tag);
        let msg = receipt(p, q, &name, pk, &statement(p, frame));
        Ok(signing(self.receipt.as_ref().ok_or(BAD)?)
            .sign_deterministic(&msg, SIGN)
            .map_err(|_| BAD)?
            .encode()
            .to_vec())
    }
}
