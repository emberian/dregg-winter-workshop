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
//! Because VOLEitH is HVZK, the WHIR PIOP is HVZK, and `m_r` is one-time-padded by fresh uniform
//! `b_r`, the composed proof leaks zero bits of `(r, s)`, `qx`, `qy`, `auth_data`,
//! `client_data_json`, or `blind` (twin distinguisher advantage = `0`).

use dsig_field::rng::XofRng;
use dsig_piop::ZkPiopProof;
use dsig_realcrypto::p256_link::{EcdsaLinkedCircuit, link_bytes};
use dsig_realcrypto::sha256::sha256;
use zeroize::Zeroizing;

use crate::mac;
use crate::statement::{AUTH_DATA_LEN, Assertion, COSE_KEY_LEN, Statement};
use crate::system::{COSE_CONSTANTS, COSE_X, COSE_Y, PasskeyError};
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

        // 1. Commit the binary half (including the 768 shared interface bits and 384 MAC mask bits).
        let vole_linked = self.vole.commit_linked(stmt, assertion, params, *vole_seed, *masks)?;
        let vole_com = vole_linked.commitment();

        // 2. Commit P-256 + MAC link over F_p, absorb `vole_com`, squeeze the joint Phase-2
        //    challenge `ch_p256`, and finish the hiding WHIR proof.
        let (p256_proof, p256_macs, ch_p256) = EcdsaLinkedCircuit::get()
            .prove_linked(&qx, &qy, &e, &assertion.sig_r, &assertion.sig_s, &*masks, &vole_com, &mut whir_rng)
            .ok_or_else(|| PasskeyError::Witness("P-256 signature failed FIPS 186-5 verification".into()))?;

        // 3. Finish the binary VOLE proof under the exact same joint Phase-2 challenge `ch_p256`.
        let ch_bytes = link_bytes(ch_p256);
        let (vole_proof, vole_macs) = vole_linked.finish_with_mac_link(&ch_bytes)?;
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
