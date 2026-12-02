//! Zero-knowledge WebAuthn passkey proof system composing:
//!
//! 1. **Binary half ([`VoleSystem`]):** VOLE-in-the-head (`panzk-voleith`) over the lowered
//!    Pancake glue, three SHA-256 compressions, and the `clientDataJSON` automaton for any valid
//!    WebAuthn origin and `cdj_len` (`1 <= prefix_len < cdj_len <= 256`).
//! 2. **Prime-field half ([`EcdsaLinkedCircuit`]):** Hiding WHIR PIOP (`p256_ecdsa_a_linked`)
//!    proving FIPS 186-5 P-256 ECDSA verification over committed `(qx, qy, e)` together with the
//!    3-repetition `GF(2^128)` Frigo–shelat MAC link in ONE hiding WHIR opening.
//! 3. **Interface-only MAC link (`768` bits):** Only the interface bits `X = (qx, qy, e)` cross
//!    between the binary and prime-field proofs (never P-256's `1.88M` internal `F_p` witness
//!    cells). Both halves commit `X` and the same fresh random 384-bit mask `b = [u128; 3]`, the
//!    P-256 proof absorbs the VOLE commitment before squeezing its Phase-2 challenge `c`, both
//!    halves derive the exact same 3×6 `GF(2^128)` challenges `a` via 400-bit `TurboSHAKE256`
//!    (`panzk-passkey/mac/v2`), and both halves check the exact same revealed one-time-padded
//!    MACs `m_r = sum_j a_{r,j} X_j + b_r`.
//!
//! The interface masks have joint HVZK in `MacLink.lean`. The twin-signature regression
//! exercises commitment replay against both valid witnesses.

use dsig_field::rng::XofRng;
use dsig_piop::ZkPiopProof;
use dsig_realcrypto::p256_link::{EcdsaLinkedCircuit, link_bytes};
use dsig_realcrypto::sha256::sha256;
use zeroize::Zeroizing;

use crate::mac;
use crate::statement::{AUTH_DATA_LEN, Assertion, COSE_KEY_LEN, Statement};
use crate::statement::{COSE_CONSTANTS, COSE_X, COSE_Y};
use crate::PasskeyError;
use crate::vole::VoleSystem;

// Compile-time check that both sides of the MAC link run the exact same repetition count.
const _: () = assert!(EcdsaLinkedCircuit::REPS == mac::REPS);

/// Effective link-round RBR security in bits: minimum of the 3-repetition `GF(2^128)` MAC algebraic
/// bound (`128 * REPS = 384`) and the P-256 Phase-2 `Ext5` challenge domain
/// (`floor(log2((2^61 - 2^54 + 1)^5)) = 304`). Both exceed the `265`-bit QROM per-round floor.
pub const LINK_RBR_BITS: usize = if 128 * mac::REPS < 304 { 128 * mac::REPS } else { 304 };

/// A composed zero-knowledge WebAuthn passkey proof.
#[derive(Clone, Debug)]
pub struct ZkPasskeyProof {
    /// Zero-knowledge VOLE-in-the-head proof of the binary half (glue + SHA-256 + `clientDataJSON`
    /// DFA) plus its 384 late linear MAC claims.
    pub vole: panzk_voleith::Proof,
    /// Zero-knowledge hiding WHIR proof of P-256 ECDSA verification over committed `(qx, qy, e)`
    /// composed with the 3-repetition `GF(2^128)` MAC link (`p256_ecdsa_a_linked`).
    pub p256: ZkPiopProof,
    /// The three revealed one-time-padded `GF(2^128)` MACs tying the 768 interface bits
    /// `(qx, qy, e)` across both proofs.
    pub macs: [u128; mac::REPS],
}

/// Byte-size breakdown of a [`ZkPasskeyProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkPasskeySize {
    pub vole_bytes: usize,
    pub p256_bytes: usize,
    pub mac_bytes: usize,
    pub total_bytes: usize,
}

impl ZkPasskeyProof {
    /// Exact encoded byte breakdown for `stmt` and `params`.
    pub fn size_breakdown(
        &self,
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<ZkPasskeySize, PasskeyError> {
        let shape = sys.vole.shape(stmt, params)?;
        let vole_bytes = self.vole.byte_len(&shape, params);
        let p256_bytes = self.p256.to_bytes().len();
        let mac_bytes = 16 * mac::REPS;
        Ok(ZkPasskeySize { vole_bytes, p256_bytes, mac_bytes, total_bytes: vole_bytes + p256_bytes + mac_bytes })
    }

    /// Canonical wire encoding (`vole || macs || p256`) matching [`ZkPasskeyProof::size_breakdown`].
    pub fn to_bytes(
        &self,
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<Vec<u8>, PasskeyError> {
        sys.vole.check_statement(stmt)?;
        params.check_linked(LINK_RBR_BITS).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let shape = sys.vole.shape(stmt, params)?;
        let vole_bytes = self.vole.to_bytes(&shape, params).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let p256_bytes = self.p256.to_bytes();
        let mut out = Vec::with_capacity(vole_bytes.len() + 16 * mac::REPS + p256_bytes.len());
        out.extend_from_slice(&vole_bytes);
        for &m in &self.macs {
            out.extend_from_slice(&m.to_le_bytes());
        }
        out.extend_from_slice(&p256_bytes);
        Ok(out)
    }

    /// Strict canonical deserialization inverse to [`ZkPasskeyProof::to_bytes`], rejecting
    /// truncation, trailing bytes, non-canonical field limbs, and non-zero padding bits.
    pub fn from_bytes(
        bytes: &[u8],
        sys: &ZkPasskeySystem,
        stmt: &Statement,
        params: &panzk_voleith::Params,
    ) -> Result<Self, PasskeyError> {
        sys.vole.check_statement(stmt)?;
        params
            .check_linked(LINK_RBR_BITS)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let shape = sys
            .vole
            .shape(stmt, params)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let open_bytes: usize = params
            .k
            .iter()
            .map(|&k| params.seed.bytes() * k + panzk_voleith::ro::DIGEST_BYTES)
            .sum();
        let vole_len = 16
            + panzk_voleith::ro::DIGEST_BYTES
            + (params.tau() - 1) * shape.lhat.div_ceil(8)
            + 40 * params.hash_rows
            + panzk_voleith::ro::DIGEST_BYTES
            + shape.ell.div_ceil(8)
            + 80
            + 4
            + open_bytes;
        let mac_len = 16 * mac::REPS;
        if bytes.len() <= vole_len + mac_len {
            return Err(PasskeyError::Rejected { coprocessor: "codec", reason: "truncated ZkPasskeyProof".into() });
        }
        let vole = panzk_voleith::Proof::from_bytes(&bytes[..vole_len], &shape, params)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;
        let mac_slice = &bytes[vole_len..vole_len + mac_len];
        let macs: [u128; mac::REPS] = core::array::from_fn(|r| {
            u128::from_le_bytes(mac_slice[16 * r..16 * (r + 1)].try_into().unwrap())
        });
        let p256 = ZkPiopProof::from_bytes(&bytes[vole_len + mac_len..])
            .map_err(|e| PasskeyError::Rejected { coprocessor: "p256-link", reason: format!("{e:?}") })?;
        Ok(Self { vole, p256, macs })
    }
}

/// Zero-knowledge passkey proof system for one WebAuthn statement shape (`cdj_len`, `prefix_len`).
pub struct ZkPasskeySystem {
    vole: VoleSystem,
}

impl ZkPasskeySystem {
    /// Build the zero-knowledge proof system for any valid `(cdj_len, prefix_len)` statement shape.
    pub fn new(stmt: &Statement) -> Result<Self, PasskeyError> {
        let vole = VoleSystem::new(stmt)?;
        Ok(Self { vole })
    }

    /// Underlying binary VOLE system.
    pub fn vole(&self) -> &VoleSystem {
        &self.vole
    }

    /// Extract the 768 interface bits `(qx, qy, e)` directly from an assertion.
    fn interface_inputs(a: &Assertion) -> Result<([u8; 32], [u8; 32], [u8; 32]), PasskeyError> {
        if a.auth_data.len() != AUTH_DATA_LEN || a.cose_key.len() != COSE_KEY_LEN {
            return Err(PasskeyError::Witness("assertion auth_data or cose_key has wrong length".into()));
        }
        if !COSE_CONSTANTS.iter().all(|&(off, byte)| a.cose_key[off] == byte) {
            return Err(PasskeyError::Witness("cose_key does not match the ES256 template".into()));
        }
        let qx: [u8; 32] = a.cose_key[COSE_X..COSE_X + 32].try_into().unwrap();
        let qy: [u8; 32] = a.cose_key[COSE_Y..COSE_Y + 32].try_into().unwrap();
        let cdj_hash = sha256(&a.client_data_json);
        let mut msg = Vec::with_capacity(AUTH_DATA_LEN + 32);
        msg.extend_from_slice(&a.auth_data);
        msg.extend_from_slice(&cdj_hash);
        let e = sha256(&msg);
        Ok((qx, qy, e))
    }

    /// Prove that `assertion` satisfies `stmt` in zero knowledge under `params` (e.g.,
    /// [`panzk_voleith::Params::qrom_s`]), deriving fresh VOLE, WHIR, and 384-bit MAC mask
    /// randomness from `seed`.
    pub fn prove(
        &self,
        stmt: &Statement,
        assertion: &Assertion,
        params: &panzk_voleith::Params,
        seed: [u8; 32],
    ) -> Result<ZkPasskeyProof, PasskeyError> {
        self.vole.check_statement(stmt)?;
        params.check_linked(LINK_RBR_BITS).map_err(|e| PasskeyError::Prove(format!("{e:?}")))?;
        let (qx, qy, e) = Self::interface_inputs(assertion)?;

        let mut master = XofRng::from_seed(seed);
        let mut vole_seed = Zeroizing::new([0u8; 32]);
        let mut whir_seed = Zeroizing::new([0u8; 32]);
        master.fill(&mut *vole_seed);
        master.fill(&mut *whir_seed);
        let masks: Zeroizing<[u128; mac::REPS]> = Zeroizing::new(core::array::from_fn(|_| {
            let mut b = Zeroizing::new([0u8; 16]);
            master.fill(&mut *b);
            u128::from_le_bytes(*b)
        }));
        let mut whir_rng = XofRng::from_seed(*whir_seed);

        // 1. Concurrently commit the binary VOLE half and the P-256 hiding WHIR first phase.
        let p256_circuit = EcdsaLinkedCircuit::get();
        let (vole_res, p256_opt) = if dsig_field::par::threads() <= 1 {
            let v = self.vole.commit_linked(stmt, assertion, params, *vole_seed, *masks);
            let p = p256_circuit.commit_linked(
                &qx,
                &qy,
                &e,
                &assertion.sig_r,
                &assertion.sig_s,
                &*masks,
                &mut whir_rng,
            );
            (v, p)
        } else {
            std::thread::scope(|s| {
                let vh = s.spawn(|| self.vole.commit_linked(stmt, assertion, params, *vole_seed, *masks));
                let p = p256_circuit.commit_linked(
                    &qx,
                    &qy,
                    &e,
                    &assertion.sig_r,
                    &assertion.sig_s,
                    &*masks,
                    &mut whir_rng,
                );
                (vh.join().expect("vole commit thread"), p)
            })
        };
        let vole_linked = vole_res?;
        let p256_committed = p256_opt
            .ok_or_else(|| PasskeyError::Witness("P-256 signature failed FIPS 186-5 verification".into()))?;

        // 2. Bind `vole_com` into the P-256 transcript and squeeze the joint Phase-2 challenge `ch_p256`.
        let vole_com = vole_linked.commitment();
        let p256_p2 = p256_committed.draw_phase2(&vole_com);
        let p256_macs = *p256_p2.macs();
        let ch_bytes = link_bytes(p256_p2.challenge());

        // 3. Concurrently finish the binary VOLE proof and the P-256 hiding WHIR opening.
        let (vole_fin, p256_proof) = if dsig_field::par::threads() <= 1 {
            let v = vole_linked.finish_with_mac_link(&ch_bytes);
            let p = p256_p2.finish_linked(&mut whir_rng);
            (v, p)
        } else {
            std::thread::scope(|s| {
                let vh = s.spawn(|| vole_linked.finish_with_mac_link(&ch_bytes));
                let p = p256_p2.finish_linked(&mut whir_rng);
                (vh.join().expect("vole finish thread"), p)
            })
        };
        let (vole_proof, vole_macs) = vole_fin?;
        if vole_macs != p256_macs {
            return Err(PasskeyError::Prove("MAC link mismatch between binary VOLE and P-256 halves".into()));
        }

        Ok(ZkPasskeyProof { vole: vole_proof, p256: p256_proof, macs: p256_macs })
    }

    /// Verify a zero-knowledge passkey proof against `stmt` and `params`.
    pub fn verify(
        &self,
        stmt: &Statement,
        params: &panzk_voleith::Params,
        proof: &ZkPasskeyProof,
    ) -> Result<(), PasskeyError> {
        self.vole.check_statement(stmt)?;
        params
            .check_linked(LINK_RBR_BITS)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "vole", reason: format!("{e:?}") })?;

        // 1. Recompute the binary VOLE commitment directly from the proof.
        let vole_com = self.vole.linked_commitment(stmt, params, &proof.vole)?;

        // 2. Verify P-256 + MAC link against `vole_com` and `proof.macs`, recovering the exact
        //    joint Phase-2 challenge `ch_p256`.
        let ch_p256 = EcdsaLinkedCircuit::get()
            .verify_linked(&vole_com, &proof.macs, &proof.p256)
            .map_err(|e| PasskeyError::Rejected { coprocessor: "p256-link", reason: format!("{e:?}") })?;

        // 3. Verify the binary VOLE proof and its 384 late linear MAC claims at `ch_p256`.
        let ch_bytes = link_bytes(ch_p256);
        self.vole.verify_linked_with_mac_link(stmt, params, &proof.vole, &ch_bytes, &proof.macs)?;
        Ok(())
    }
}
