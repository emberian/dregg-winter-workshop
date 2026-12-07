// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Off-chain channel exchange: the `DRGCHN01` stream user / worker sessions, the `KeygateSigner`
//! Unix-socket broker signer (`TAG_SIGN_CHANNEL_STATE = 4`), post-quantum `DRGTAB01` `PayWord`
//! payer / worker sessions, and the `DRGPOOL2` anonymous-pool coordinator.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::Duration;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_sdk::channel::{ix_open_anon_pool_channel, ChannelKeys};
use dreggference_sdk::pq_tab::{
    ix_claim_pq_tab_ticks, ix_open_pq_tab, pq_tab_chain_id, pq_tab_claim_checkpoints, pq_tab_pda,
};
use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, ix_deposit_anon_pool_leaf,
    ix_deposit_anon_pool_leaf_qsag_1tx, pool_nullifier_pda,
};
use dreggference_wire::anon_pool::{
    decode_qsag_spend_atomic_1tx, spend_ticket_nonce, AnonPoolError, AnonPoolParams, AnonPoolState,
    OpenAnonPoolChannelArgs, PoolAttester, PoolNullifierRecord, PoolOpenClaim, PoolQuorumPolicy,
    PoolVaultState, SparseAnonPoolTree,
};
use dreggference_wire::channel::{attest_message, sha256, ChannelState, Projection, ReceiptMmr};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::tab_escrow::{OpenPqTabArgs, TabEscrow, MAX_CLAIM_STEP_TICKS};
use dreggference_wire::tab_voucher::{
    CheckpointedTabPayer, TabTickFrame, TabTickVerifier, TabTickVoucher, TabVoucherError,
};
use dsig_field::dcbor::{self, Cbor};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use panzk_passkey::delegation::{PoolDelegationBundle, DEFAULT_STATEMENT_BASE};
use panzk_passkey::glue_gen::MAX_CDJ_LEN as MAX_ZK_CDJ_LEN;
use panzk_passkey::zk_passkey::PasskeyProfile;
use solana_address::Address;
use solana_instruction::Instruction;
use thiserror::Error;

use crate::inference::{
    build_merkle_tree, sha256_matrix_node, sha256_parts, stream_mask_digest, InferenceError,
    ROW_LEAF_DOMAIN,
};
use dark_pouw::stream_reinspire::{
    DirectStreamSketch, KskUpload, StreamLayerParams, StreamMaskPublic, StreamPending,
    StreamResponse,
};

const KEYGATE_TAG_SIGN_CHANNEL_STATE: u64 = 4;

#[derive(Debug, Error)]
pub enum ChannelSessionError {
    #[error("response is not a valid attestation by the channel's worker")]
    BadAttestation,
    #[error("response does not commit to the request and output received")]
    WrongStatement,
    #[error("fee {fee} exceeds the agreed {max}")]
    FeeTooHigh { fee: u64, max: u64 },
    #[error("compact b*-only pre-decrypt check failed on row {row}; challenge /evidence/row")]
    CompactCheckFailed { row: u32 },
    #[error("state signer refused: {0}")]
    Signer(String),
    #[error("the previous response has not been paid for")]
    AwaitingPayment,
    #[error("acknowledgement does not pay for the outstanding response: {0}")]
    BadAcknowledgement(&'static str),
    #[error("inference: {0}")]
    Inference(#[from] InferenceError),
}

/// Holds the channel user's state-signing key (local keypair or isolated `keygate` broker).
pub trait StateSigner {
    fn public_key(&self) -> [u8; 32];
    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        delta_fee: u64,
    ) -> Result<[u8; 64], String>;
}

/// Local in-process Ed25519 signing key.
pub struct LocalSigner(pub SigningKey);

impl StateSigner for LocalSigner {
    fn public_key(&self) -> [u8; 32] {
        self.0.verifying_key().to_bytes()
    }

    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        _delta_fee: u64,
    ) -> Result<[u8; 64], String> {
        Ok(self.0.sign(&state.message(channel)).to_bytes())
    }
}

impl<S: StateSigner + ?Sized> StateSigner for Box<S> {
    fn public_key(&self) -> [u8; 32] {
        (**self).public_key()
    }

    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        delta_fee: u64,
    ) -> Result<[u8; 64], String> {
        (**self).sign_state(channel, state, delta_fee)
    }
}

/// Isolated `keygate` Unix-socket channel state signer (`TAG_SIGN_CHANNEL_STATE = 4`).
/// Speaks keygate's exact length-prefixed JSON frame protocol (`u32 BE len || UTF-8 JSON`)
/// and canonical RFC 8949 dCBOR action `[4, channel_id, seq, cum_fee, delta_fee, mmr_root, leaf, 1]`.
pub struct KeygateSigner {
    sock_path: PathBuf,
    pubkey: [u8; 32],
}

impl KeygateSigner {
    pub fn connect(sock_path: impl AsRef<Path>, channel_id: &[u8; 32]) -> Result<Self, String> {
        let sock_path = sock_path.as_ref().to_path_buf();
        let req = serde_json::json!({
            "op": "channel-status",
            "channel_id": hex_encode(channel_id),
        });
        let resp = keygate_rpc(&sock_path, &req)?;
        if resp.get("type").and_then(|v| v.as_str()) != Some("channel") {
            return Err(format!("keygate channel-status refused: {resp}"));
        }
        let pk_hex = resp
            .get("signer_pubkey")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "keygate response missing signer_pubkey".to_string())?;
        let pubkey = hex_decode_fixed::<32>(pk_hex)?;
        Ok(Self { sock_path, pubkey })
    }

    /// Encode canonical dCBOR matching `keygate_solana_policy::channel::ChannelStateUpdate::to_dcbor_bytes`.
    pub fn encode_action_dcbor(
        channel: &[u8; 32],
        state: &ChannelState,
        delta_fee: u64,
        settled_freivalds_ok: bool,
    ) -> Vec<u8> {
        dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(KEYGATE_TAG_SIGN_CHANNEL_STATE),
            Cbor::Bytes(channel.to_vec()),
            Cbor::Uint(state.seq),
            Cbor::Uint(state.cum_fee),
            Cbor::Uint(delta_fee),
            Cbor::Bytes(state.settled_mmr_root.to_vec()),
            Cbor::Bytes(state.receipt_leaf.to_vec()),
            Cbor::Uint(u64::from(settled_freivalds_ok)),
        ]))
    }
}

impl StateSigner for KeygateSigner {
    fn public_key(&self) -> [u8; 32] {
        self.pubkey
    }

    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        delta_fee: u64,
    ) -> Result<[u8; 64], String> {
        let action = Self::encode_action_dcbor(channel, state, delta_fee, true);
        let req = serde_json::json!({
            "op": "channel-sign",
            "action": BASE64.encode(action),
        });
        let resp = keygate_rpc(&self.sock_path, &req)?;
        if resp.get("type").and_then(|v| v.as_str()) != Some("channel-signed") {
            return Err(format!("keygate channel-sign refused: {resp}"));
        }
        let pk_hex = resp
            .get("signer_pubkey")
            .and_then(|v| v.as_str())
            .ok_or("missing signer_pubkey")?;
        if hex_decode_fixed::<32>(pk_hex)? != self.pubkey {
            return Err("keygate signer_pubkey mismatch".into());
        }
        let msg_b64 = resp
            .get("message")
            .and_then(|v| v.as_str())
            .ok_or("missing message")?;
        let msg = BASE64.decode(msg_b64).map_err(|e| e.to_string())?;
        let expected_msg = state.message(channel);
        if msg.as_slice() != expected_msg.as_slice() {
            return Err("keygate signed unexpected message bytes".into());
        }
        let sig_hex = resp
            .get("signature")
            .and_then(|v| v.as_str())
            .ok_or("missing signature")?;
        let sig = hex_decode_fixed::<64>(sig_hex)?;
        verify(&self.pubkey, &expected_msg, &sig)
            .ok_or_else(|| "keygate returned invalid Ed25519 signature".to_string())?;
        Ok(sig)
    }
}

fn keygate_rpc(sock: &Path, req: &serde_json::Value) -> Result<serde_json::Value, String> {
    let mut stream = UnixStream::connect(sock)
        .map_err(|e| format!("connect keygate socket {}: {e}", sock.display()))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
    let body = serde_json::to_vec(req).map_err(|e| e.to_string())?;
    let len = u32::try_from(body.len()).map_err(|_| "request too large".to_string())?;
    stream
        .write_all(&len.to_be_bytes())
        .and_then(|_| stream.write_all(&body))
        .and_then(|_| stream.flush())
        .map_err(|e| format!("write keygate frame: {e}"))?;
    let mut len_buf = [0u8; 4];
    stream
        .read_exact(&mut len_buf)
        .map_err(|e| format!("read keygate length: {e}"))?;
    let rlen = u32::from_be_bytes(len_buf) as usize;
    if rlen == 0 || rlen > 1024 * 1024 {
        return Err(format!("invalid keygate frame length {rlen}"));
    }
    let mut rbuf = vec![0u8; rlen];
    stream
        .read_exact(&mut rbuf)
        .map_err(|e| format!("read keygate body: {e}"))?;
    serde_json::from_slice(&rbuf).map_err(|e| format!("parse keygate JSON: {e}"))
}

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

pub(crate) fn hex_decode_fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    let clean = s.strip_prefix("0x").unwrap_or(s);
    if clean.len() != N * 2 {
        return Err(format!("expected {} hex chars, got {}", N * 2, clean.len()));
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&clean[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("bad hex: {e}"))?;
    }
    Ok(out)
}

/// The worker's signed answer to prompt `seq`.
#[derive(Clone, Debug)]
pub struct AttestedResponse {
    pub seq: u64,
    pub projection: Projection,
    pub fee: u64,
    pub aux_tag: [u8; 32],
    pub attestation: [u8; 64],
}

/// The user's payment: a signed state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Acknowledgement {
    pub state: ChannelState,
    pub user_signature: [u8; 64],
}

/// A state both parties have signed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoSigned {
    pub state: ChannelState,
    pub user_signature: [u8; 64],
    pub worker_signature: [u8; 64],
}

fn row_leaf(row: u32, bytes: &[u8]) -> [u8; 32] {
    sha256_parts(&[ROW_LEAF_DOMAIN, &row.to_le_bytes(), bytes])
}

fn rows_root(b_i40: &[u8], m: usize) -> Option<[u8; 32]> {
    if m == 0 || b_i40.is_empty() || !b_i40.len().is_multiple_of(m) {
        return None;
    }
    let leaves: Vec<_> = b_i40
        .chunks_exact(b_i40.len() / m)
        .enumerate()
        .map(|(i, r)| row_leaf(i as u32, r))
        .collect();
    Some(build_merkle_tree(&leaves, sha256_matrix_node).last()?[0])
}

/// The paying side of a `DRGCHN01` channel.
pub struct UserChannel<S> {
    channel: [u8; 32],
    worker: [u8; 32],
    model_id: u64,
    max_fee: u64,
    signer: S,
    last: ChannelState,
    mmr: ReceiptMmr,
}

impl<S: StateSigner> UserChannel<S> {
    pub fn new(
        channel: [u8; 32],
        worker: [u8; 32],
        model_id: u64,
        max_fee: u64,
        signer: S,
    ) -> Self {
        Self {
            channel,
            worker,
            model_id,
            max_fee,
            signer,
            last: ChannelState {
                seq: 0,
                cum_fee: 0,
                settled_mmr_root: [0; 32],
                receipt_leaf: [0; 32],
            },
            mmr: ReceiptMmr::default(),
        }
    }

    pub fn next_seq(&self) -> u64 {
        self.last.seq + 1
    }

    pub fn last_state(&self) -> &ChannelState {
        &self.last
    }

    pub fn receipts(&self) -> &ReceiptMmr {
        &self.mmr
    }

    pub fn signer(&self) -> &S {
        &self.signer
    }

    /// Check worker attestation, `prompt_root`, `y_root`, `mask_digest` and the direct relation
    /// `b* = B_in W + H' ksk_b` strictly BEFORE decrypting or signing payment.
    ///
    /// `response.projection.response_root` must be the `y_root` of `resp`, so the signed receipt
    /// commits the worker to `Y = B_in W mod q`. On a failed relation the sketch retires (one
    /// blind shot for a cheater) and this returns
    /// `Err(ChannelSessionError::CompactCheckFailed { row })` with zero payment signed.
    #[allow(clippy::too_many_arguments)]
    pub fn accept_stream(
        &mut self,
        pending: &StreamPending,
        query: &[u8],
        lp: &StreamLayerParams,
        mask: &StreamMaskPublic,
        sketch: &DirectStreamSketch,
        ksk: &[KskUpload],
        response: &AttestedResponse,
        resp: &StreamResponse,
    ) -> Result<Acknowledgement, ChannelSessionError> {
        let p = &response.projection;
        let leaf = dreggference_wire::channel::flat_receipt_leaf(
            sha256,
            p,
            response.fee,
            &response.aux_tag,
        );
        let message = attest_message(&self.channel, response.seq, &leaf);
        verify(&self.worker, &message, &response.attestation)
            .ok_or(ChannelSessionError::BadAttestation)?;
        let m = p.m as usize;
        let (n, k) = (lp.n_cols, lp.k);
        let blocks = lp.blocks();
        if response.seq != self.next_seq()
            || p.model_id != self.model_id
            || p.n as usize != n
            || m == 0
            || ksk.len() != m
            || (resp.rows, resp.n_cols) != (m, n)
            || resp.b_star.len() != m * n
            || pending.centered().len() != m * k
            || rows_root(query, m) != Some(p.prompt_root)
            || p.response_root != resp.y_root
            || mask.a1.len() != blocks
            || mask.a2.len() != blocks
            || stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, mask)
                != lp.mask_digest
        {
            return Err(ChannelSessionError::WrongStatement);
        }
        if response.fee > self.max_fee {
            return Err(ChannelSessionError::FeeTooHigh {
                fee: response.fee,
                max: self.max_fee,
            });
        }
        for r in 0..m {
            if !sketch.verify_row(
                lp,
                &pending.centered()[r * k..(r + 1) * k],
                &resp.b_star[r * n..(r + 1) * n],
                &ksk[r],
            ) {
                return Err(ChannelSessionError::CompactCheckFailed { row: r as u32 });
            }
        }
        let mut mmr = self.mmr.clone();
        mmr.push(sha256, &leaf);
        let state = ChannelState {
            seq: response.seq,
            cum_fee: self
                .last
                .cum_fee
                .checked_add(response.fee)
                .ok_or(ChannelSessionError::WrongStatement)?,
            settled_mmr_root: mmr.root(sha256),
            receipt_leaf: leaf,
        };
        let user_signature = self
            .signer
            .sign_state(&self.channel, &state, response.fee)
            .map_err(ChannelSessionError::Signer)?;
        self.mmr = mmr;
        self.last = state;
        Ok(Acknowledgement {
            state,
            user_signature,
        })
    }
}

fn verify(key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> Option<()> {
    VerifyingKey::from_bytes(key)
        .ok()?
        .verify_strict(message, &Signature::from_bytes(signature))
        .ok()
}

/// The serving side of a `DRGCHN01` channel.
pub struct WorkerChannel {
    channel: [u8; 32],
    user: [u8; 32],
    model_id: u64,
    deposit_cap: u64,
    key: SigningKey,
    paid: Option<CoSigned>,
    owed: Option<(u64, u64, [u8; 32])>,
    mmr: ReceiptMmr,
}

impl WorkerChannel {
    pub fn new(
        channel: [u8; 32],
        user: [u8; 32],
        model_id: u64,
        deposit_cap: u64,
        key: SigningKey,
    ) -> Self {
        Self {
            channel,
            user,
            model_id,
            deposit_cap,
            key,
            paid: None,
            owed: None,
            mmr: ReceiptMmr::default(),
        }
    }

    pub fn latest(&self) -> Option<&CoSigned> {
        self.paid.as_ref()
    }

    pub fn receipts(&self) -> &ReceiptMmr {
        &self.mmr
    }

    /// Attest a stream response: the receipt binds the packed query rows to the `y_root` the
    /// worker committed for `Y = B_in W mod q`.
    #[allow(clippy::too_many_arguments)]
    pub fn attest_stream(
        &mut self,
        seq: u64,
        query: &[u8],
        resp: &StreamResponse,
        fee: u64,
        aux_tag: [u8; 32],
    ) -> Result<AttestedResponse, ChannelSessionError> {
        if self.owed.is_some() {
            return Err(ChannelSessionError::AwaitingPayment);
        }
        let (paid_seq, paid_fee) = self.paid.map_or((0, 0), |p| (p.state.seq, p.state.cum_fee));
        if seq <= paid_seq
            || paid_fee
                .checked_add(fee)
                .is_none_or(|total| total > self.deposit_cap)
            || resp.rows == 0
            || resp.n_cols == 0
        {
            return Err(ChannelSessionError::WrongStatement);
        }
        let projection = Projection {
            model_id: self.model_id,
            m: resp.rows as u32,
            n: resp.n_cols as u32,
            prompt_root: rows_root(query, resp.rows).ok_or(ChannelSessionError::WrongStatement)?,
            response_root: resp.y_root,
        };
        Ok(self.sign_projection(seq, projection, fee, aux_tag))
    }

    fn sign_projection(
        &mut self,
        seq: u64,
        projection: Projection,
        fee: u64,
        aux_tag: [u8; 32],
    ) -> AttestedResponse {
        let leaf =
            dreggference_wire::channel::flat_receipt_leaf(sha256, &projection, fee, &aux_tag);
        let attestation = self
            .key
            .sign(&attest_message(&self.channel, seq, &leaf))
            .to_bytes();
        self.owed = Some((seq, fee, leaf));
        AttestedResponse {
            seq,
            projection,
            fee,
            aux_tag,
            attestation,
        }
    }

    pub fn countersign(&mut self, ack: &Acknowledgement) -> Result<CoSigned, ChannelSessionError> {
        let bad = ChannelSessionError::BadAcknowledgement;
        let (seq, fee, leaf) = self.owed.ok_or(bad("nothing is owed"))?;
        let paid_fee = self.paid.map_or(0, |p| p.state.cum_fee);
        let mut mmr = self.mmr.clone();
        mmr.push(sha256, &leaf);
        let expected = ChannelState {
            seq,
            cum_fee: paid_fee + fee,
            settled_mmr_root: mmr.root(sha256),
            receipt_leaf: leaf,
        };
        if ack.state != expected {
            return Err(bad("state differs from the worker's own"));
        }
        let message = expected.message(&self.channel);
        verify(&self.user, &message, &ack.user_signature).ok_or(bad("user signature"))?;
        let signed = CoSigned {
            state: expected,
            user_signature: ack.user_signature,
            worker_signature: self.key.sign(&message).to_bytes(),
        };
        self.mmr = mmr;
        self.owed = None;
        self.paid = Some(signed);
        Ok(signed)
    }
}

// ---------------------------------------------------------------------------
// Post-quantum `DRGTAB01` Tab settlement
// ---------------------------------------------------------------------------

/// Errors of the payer / worker `PayWord` `Tab` sessions.
#[derive(Debug, Error)]
pub enum PqTabSessionError {
    #[error("escrow terms rejected: {0:?}")]
    Terms(dreggference_wire::tab_escrow::TabEscrowError),
    #[error("tab stream: {0}")]
    Stream(dreggference_wire::tab_voucher::TabVoucherError),
    #[error("escrow account is not a DRGTAB01 tab, or its chain_id does not match its terms")]
    EscrowMismatch,
}

/// Payer side of a `DRGTAB01` escrow: derives the escrow address and `chain_id`, commits the
/// `PayWord` root in `OPEN_PQ_TAB`, then streams `108 B` ticks to the worker.
pub struct PqTabPayer {
    program: Address,
    tab: Address,
    stream: CheckpointedTabPayer,
    open: OpenPqTabArgs,
    worker: Address,
}

/// `OPEN_PQ_TAB` terms chosen by the payer (everything except the derived `pay_root`).
#[derive(Clone, Copy, Debug)]
pub struct PqTabTerms {
    pub nonce: [u8; 32],
    pub allowance_id: [u8; 32],
    pub max_ticks: u32,
    pub unit_price: u64,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub payer_pq_root: [u8; 32],
    pub worker_ed448_id: [u8; 32],
}

impl PqTabPayer {
    pub fn new(
        program: Address,
        payer: &Address,
        worker: Address,
        terms: PqTabTerms,
        pay_seed: [u8; 32],
    ) -> Result<Self, PqTabSessionError> {
        let tab = pq_tab_pda(&program, payer, &terms.nonce).0;
        let chain_id = pq_tab_chain_id(
            &tab,
            &terms.allowance_id,
            &terms.payer_pq_root,
            &worker,
            &terms.worker_ed448_id,
        );
        let (stream, pay_root) = CheckpointedTabPayer::new(
            *tab.as_array(),
            terms.allowance_id,
            chain_id,
            terms.max_ticks,
            pay_seed,
        )
        .map_err(PqTabSessionError::Stream)?;
        let open = OpenPqTabArgs {
            nonce: terms.nonce,
            allowance_id: terms.allowance_id,
            pay_root,
            max_ticks: terms.max_ticks,
            unit_price: terms.unit_price,
            expiry_slot: terms.expiry_slot,
            claim_grace_slots: terms.claim_grace_slots,
            payer_pq_root: terms.payer_pq_root,
            worker_ed448_id: terms.worker_ed448_id,
        };
        Ok(Self { program, tab, stream, open, worker })
    }

    /// The escrow PDA, which is also the `PayWord` `tab_id`.
    pub fn tab(&self) -> Address {
        self.tab
    }

    pub fn open_args(&self) -> &OpenPqTabArgs {
        &self.open
    }

    /// `OPEN_PQ_TAB` signed and funded by `payer`.
    pub fn open_ix(&self, payer: &Address) -> Instruction {
        ix_open_pq_tab(&self.program, payer, &self.worker, &self.open)
    }

    /// Pay one more tick.
    pub fn next_tick(&mut self) -> Result<TabTickFrame, PqTabSessionError> {
        self.stream.next_tick().map_err(PqTabSessionError::Stream)
    }
}

/// Worker side of a `DRGTAB01` escrow, pinned to the terms read back from the chain: verifies
/// streamed ticks and turns its highest voucher into permissionless `CLAIM_PQ_TAB_TICKS`
/// checkpoints.
pub struct PqTabWorker {
    program: Address,
    tab: Address,
    worker: Address,
    chain_id: [u8; 32],
    settled_tick: u32,
    verifier: TabTickVerifier,
}

impl PqTabWorker {
    /// Pin a verifier to the escrow account bytes at `tab`. Refuses an escrow paying another
    /// worker, and recomputes `chain_id` from the committed terms.
    pub fn from_escrow(
        program: Address,
        tab: Address,
        worker: Address,
        account_data: &[u8],
    ) -> Result<Self, PqTabSessionError> {
        let escrow = TabEscrow::unpack(account_data).ok_or(PqTabSessionError::EscrowMismatch)?;
        let chain_id = pq_tab_chain_id(
            &tab,
            &escrow.allowance_id,
            &escrow.payer_pq_root,
            &worker,
            &escrow.worker_ed448_id,
        );
        if escrow.worker != *worker.as_array() || escrow.chain_id != chain_id {
            return Err(PqTabSessionError::EscrowMismatch);
        }
        // The verifier's chain starts at the on-chain checkpoint: local tick `k` is absolute tick
        // `settled_tick + k`, and its root is `last_preimage`.
        let verifier = TabTickVerifier::new(
            *tab.as_array(),
            escrow.allowance_id,
            chain_id,
            escrow.last_preimage,
            escrow.max_ticks - escrow.settled_tick,
            escrow.unit_price,
            MAX_CLAIM_STEP_TICKS,
        )
        .map_err(PqTabSessionError::Stream)?;
        Ok(Self {
            program,
            tab,
            worker,
            chain_id,
            settled_tick: escrow.settled_tick,
            verifier,
        })
    }

    pub fn tab(&self) -> Address {
        self.tab
    }

    /// Verify one tick from the payer; returns the ticks newly paid.
    pub fn verify_tick(&mut self, tick: &TabTickFrame) -> Result<u32, PqTabSessionError> {
        let local = TabTickFrame {
            tick: tick
                .tick
                .checked_sub(self.settled_tick)
                .ok_or(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick))?,
            ..*tick
        };
        self.verifier.verify_tick(&local).map_err(PqTabSessionError::Stream)
    }

    /// Highest tick verified so far (absolute, including the on-chain checkpoint).
    pub fn highest_tick(&self) -> u32 {
        self.settled_tick + self.verifier.highest_tick()
    }

    /// `CLAIM_PQ_TAB_TICKS` instructions settling every verified tick above `settled_tick`
    /// (one per `MAX_CLAIM_STEP_TICKS` steps, in order).
    pub fn claim_ixs(&self) -> Vec<Instruction> {
        let local = self.verifier.current_voucher();
        let voucher = TabTickVoucher {
            tick: self.settled_tick + local.tick,
            ..local
        };
        pq_tab_claim_checkpoints(&self.chain_id, self.settled_tick, &voucher)
            .iter()
            .map(|c| ix_claim_pq_tab_ticks(&self.program, &self.tab, &self.worker, c))
            .collect()
    }
}

// -----------------------------------------------------------------------------------------------
// `DRGPOOL2` Anonymous Merkle Pool Coordinator (`AnonPoolState` + `PoolNullifierRecord` + `panzk-passkey`)
// -----------------------------------------------------------------------------------------------

/// Maximum serialized `DRGDEL02` v3 [`PoolDelegationBundle`] accepted over HTTP (`768 KiB`).
pub const MAX_POOL_BUNDLE_BYTES: usize = 768 << 10;

/// Configuration for hosting a `DRGPOOL2` anonymous Merkle pool on a `dreggference-node`.
#[derive(Clone, Debug)]
pub struct AnonPoolPolicyConfig {
    pub pool_id: [u8; 32],
    pub depth: u8,
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub qsag_program_id: Option<Address>,
    pub rp_id: Vec<u8>,
    pub origin: String,
    pub require_uv: bool,
    pub min_epoch: u64,
    /// The pool's `(k, M, max_per_vendor)` open quorum (mirrors the on-chain `DRGPVLT3` vault).
    pub quorum: PoolQuorumPolicy,
    /// The pool's `M` pinned `VERIFIED_OPEN` attesters, in roster order.
    pub attesters: Vec<PoolAttester>,
    /// Base URLs of the other attesters' nodes (`POST /v1/pool/attest-open`), asked in parallel
    /// for the signatures an open needs beyond this node's own.
    pub attest_peers: Vec<String>,
    /// How long an open waits for `k` valid signatures before giving up. Collection returns as
    /// soon as the `k`-th arrives; only a pool with fewer than `k` live honest attesters waits
    /// this long.
    pub attest_deadline: std::time::Duration,
    /// Optional URL -> pinned attester Ed25519 pubkey mapping for `attest_peers`. When a peer URL
    /// is pinned here, responses claiming any other attester key are immediately blamed (preventing
    /// cross-peer key echoing and honest-peer framing).
    pub attest_peer_keys: BTreeMap<String, [u8; 32]>,
    /// Optional on-chain Solana Address Lookup Table address holding `anon_pool_open_lookup_addresses`,
    /// enabling `v0` transaction submission for `k = 4..=5` quorum opens under the 1,232 B MTU.
    pub lookup_table: Option<Address>,
}

/// Verified channel binding opened from a `DRGPOOL2` anonymous pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolChannelBinding {
    pub pool_id: [u8; 32],
    pub chan_nym: [u8; 32],
    pub nullifier: [u8; 32],
    pub channel_pda: [u8; 32],
    pub channel_nonce: [u8; 32],
    pub pk_chan: [u8; 32],
    pub refund_owner: [u8; 32],
    pub epoch: u64,
    pub denomination: u64,
    pub spent_slot: u64,
}

#[derive(Debug, Error)]
pub enum AnonPoolOpenError {
    #[error("NullifierAlreadySpent: pool nullifier has already been spent")]
    NullifierAlreadySpent,
    #[error("DepthMismatch: pool bundle depth {got} does not match expected {expected}")]
    DepthMismatch { expected: u8, got: usize },
    #[error("UnknownRoot: pool_root is not held in the DRGPOOL2 root rings")]
    UnknownRoot,
    #[error("PoolIdMismatch: bundle pool_id does not match pinned pool")]
    PoolIdMismatch,
    #[error("InvalidSpendTicketNonce: ticket_nonce must match canonical spend_ticket_nonce(pool_id)")]
    InvalidSpendTicketNonce,
    #[error("DenominationMismatch: amount {got} does not match pool denomination {expected}")]
    DenominationMismatch { expected: u64, got: u64 },
    #[error("InvalidFunding: {0}")]
    InvalidFunding(String),
    #[error("InsufficientVaultFunds: pool vault lacks denomination lamports")]
    InsufficientVaultFunds,
    #[error("InvalidBundle: {0}")]
    InvalidBundle(String),
    #[error("PolicyRejected: {0}")]
    PolicyRejected(String),
    #[error("ZkProofRejected: {0}")]
    ZkProofRejected(String),
    #[error("PoolError: {0:?}")]
    Pool(AnonPoolError),
}

impl AnonPoolOpenError {
    pub fn http_status(&self) -> &'static str {
        match self {
            Self::NullifierAlreadySpent => "409 Conflict",
            Self::PolicyRejected(_) | Self::ZkProofRejected(_) => "403 Forbidden",
            Self::DepthMismatch { .. }
            | Self::UnknownRoot
            | Self::PoolIdMismatch
            | Self::InvalidSpendTicketNonce
            | Self::DenominationMismatch { .. }
            | Self::InvalidFunding(_)
            | Self::InsufficientVaultFunds
            | Self::InvalidBundle(_)
            | Self::Pool(_) => "400 Bad Request",
        }
    }
}

/// Prepared, verified `OPEN_ANON_POOL_CHANNEL` transition ready to commit locally and/or submit
/// on-chain after [`ix_verified_open_attestation`](dreggference_sdk::channel::ix_verified_open_attestation)
/// carrying the vault's `k` vendor-diverse attesters' signatures over
/// `claim.verified_open_message()`.
#[derive(Clone, Debug)]
pub struct PreparedAnonPoolOpen {
    pub claim: PoolOpenClaim,
    pub binding: AnonPoolChannelBinding,
    pub nullifier_record: PoolNullifierRecord,
    pub open_args: OpenAnonPoolChannelArgs,
    pub open_ix: Instruction,
}

/// A bundle that verified for one open: its claim and the channel it opens.
struct VerifiedPoolBundle {
    claim: PoolOpenClaim,
    keys: ChannelKeys,
    pk_chan: [u8; 32],
    refund_owner: [u8; 32],
    epoch: u64,
}

/// Inclusion proof returned by [`AnonPoolLedger::merkle_proof_detailed`], automatically targeting
/// [`AnonPoolState::checkpoint_root_covering`] once available (`4,096`-deposit eviction protection)
/// and falling back to [`AnonPoolState::current_root`] before the next `64`-deposit checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolMerkleProof {
    pub merkle_sibs: Vec<[u8; 32]>,
    pub merkle_dirs: Vec<bool>,
    pub pool_root: [u8; 32],
    pub is_checkpoint_root: bool,
    pub checkpoint_root: Option<[u8; 32]>,
    pub current_root: [u8; 32],
}

/// Authoritative off-chain `DRGPOOL2` pool mirror paired with `SparseAnonPoolTree`,
/// `PoolVaultState` conservation tracking, and `PoolNullifierRecord` double-spend protection.
pub struct AnonPoolLedger {
    program_id: Address,
    worker: Address,
    model_id: u64,
    payer: Address,
    policy: AnonPoolPolicyConfig,
    rp_id_hash: [u8; 32],
    state: AnonPoolState<Box<[u8]>>,
    vault: PoolVaultState<Box<[u8]>>,
    tree: SparseAnonPoolTree,
    spent_nullifiers: BTreeMap<[u8; 32], PoolNullifierRecord>,
    in_flight_nullifiers: BTreeSet<[u8; 32]>,
    channels_by_nym: BTreeMap<[u8; 32], AnonPoolChannelBinding>,
}

/// Pre-checked anonymous-pool open carrying the decoded `DRGDEL02` bundle and derived claim/ix,
/// ready for lock-free zero-knowledge proof verification outside the `AnonPoolLedger` mutex.
pub struct PendingPoolOpen {
    bundle: PoolDelegationBundle,
    depth: usize,
    pool_id: [u8; 32],
    pub prepared: PreparedAnonPoolOpen,
}

impl PendingPoolOpen {
    /// Run the CPU-intensive `panzk-passkey` zero-knowledge verification with NO ledger lock held.
    pub fn verify_zk_proof(self) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        self.bundle
            .verify_with(self.depth, &self.pool_id, |pk, msg, sig| {
                verify(pk, msg, sig).is_some()
            })
            .map_err(|e| AnonPoolOpenError::ZkProofRejected(format!("{e:?}")))?;
        Ok(self.prepared)
    }
}

/// Pre-checked peer co-attestation bundle ready for lock-free ZK proof verification.
pub struct PendingPoolAttest {
    bundle: PoolDelegationBundle,
    depth: usize,
    pool_id: [u8; 32],
    claim: PoolOpenClaim,
}

impl PendingPoolAttest {
    /// Run the CPU-intensive `panzk-passkey` zero-knowledge verification with NO ledger lock held.
    pub fn verify_zk_proof(self) -> Result<PoolOpenClaim, AnonPoolOpenError> {
        self.bundle
            .verify_with(self.depth, &self.pool_id, |pk, msg, sig| {
                verify(pk, msg, sig).is_some()
            })
            .map_err(|e| AnonPoolOpenError::ZkProofRejected(format!("{e:?}")))?;
        Ok(self.claim)
    }
}

impl AnonPoolLedger {
    pub fn new(
        program_id: Address,
        worker: Address,
        model_id: u64,
        payer: Address,
        policy: AnonPoolPolicyConfig,
    ) -> Result<Self, AnonPoolError> {
        let (_, pool_bump) = anon_pool_pda(&program_id, &policy.pool_id);
        let (_, vault_bump) = anon_pool_vault_pda(&program_id, &policy.pool_id);
        let state = AnonPoolState::new_boxed(&AnonPoolParams {
            pool_id: policy.pool_id,
            payment_mint: NATIVE_SOL_MINT,
            denomination: policy.denomination,
            qsag_vault: policy.qsag_vault,
            depth: policy.depth,
            bump: pool_bump,
        })?;
        let vault = PoolVaultState::new_boxed(
            &policy.pool_id,
            vault_bump,
            &policy.quorum,
            &policy.attesters,
            dreggference_wire::ed25519_strict::strict_point,
        )?;
        let tree = SparseAnonPoolTree::new(usize::from(policy.depth))?;
        debug_assert_eq!(state.current_root(), tree.root());
        let rp_id_hash = sha256(&[&policy.rp_id]);
        Ok(Self {
            program_id,
            worker,
            model_id,
            payer,
            policy,
            rp_id_hash,
            state,
            vault,
            tree,
            spent_nullifiers: BTreeMap::new(),
            in_flight_nullifiers: BTreeSet::new(),
            channels_by_nym: BTreeMap::new(),
        })
    }

    /// Mirror on-chain `ROTATE_POOL_ATTESTER`: replace one pinned attester in `vault` while
    /// enforcing strict Ed25519 validity, uniqueness, and multi-vendor liveness.
    pub fn rotate_attester(
        &mut self,
        old_key: &[u8; 32],
        new_entry: PoolAttester,
    ) -> Result<(), AnonPoolOpenError> {
        self.vault
            .rotate_attester(old_key, new_entry, dreggference_wire::ed25519_strict::strict_point)
            .map_err(AnonPoolOpenError::Pool)?;
        if let Some(slot) = self.policy.attesters.iter_mut().find(|a| &a.key == old_key) {
            *slot = new_entry;
        }
        Ok(())
    }

    /// Release an in-flight nullifier reservation after a failed/aborted open attempt.
    pub fn release_in_flight(&mut self, nullifier: &[u8; 32]) {
        self.in_flight_nullifiers.remove(nullifier);
    }

    pub fn pool_id(&self) -> [u8; 32] {
        *self.state.pool_id()
    }

    pub fn state(&self) -> &AnonPoolState<Box<[u8]>> {
        &self.state
    }

    pub fn vault(&self) -> &PoolVaultState<Box<[u8]>> {
        &self.vault
    }

    pub fn policy(&self) -> &AnonPoolPolicyConfig {
        &self.policy
    }

    pub fn nullifier_record(&self, nullifier: &[u8; 32]) -> Option<&PoolNullifierRecord> {
        self.spent_nullifiers.get(nullifier)
    }

    pub fn binding_by_nym(&self, chan_nym: &[u8; 32]) -> Option<&AnonPoolChannelBinding> {
        self.channels_by_nym.get(chan_nym)
    }

    /// Record a fixed-denomination deposit leaf (direct signer or verified `qsag` `SPEND_ATOMIC_1TX`
    /// payload) and return `(leaf_index, new_root, deposit_ix)`.
    pub fn deposit_leaf(
        &mut self,
        id_leaf: [u8; 32],
        amount: u64,
        qsag_funding: Option<(u8, &[u8])>,
    ) -> Result<(u32, [u8; 32], Instruction), AnonPoolOpenError> {
        let denomination = self.state.denomination();
        let pool_id = *self.state.pool_id();
        let qsag_vault = *self.state.qsag_vault();
        if amount != denomination {
            return Err(AnonPoolOpenError::DenominationMismatch {
                expected: denomination,
                got: amount,
            });
        }
        let deposit_ix = match qsag_funding {
            Some((profile, ix_bytes)) => {
                if qsag_vault == [0u8; 32] {
                    return Err(AnonPoolOpenError::InvalidFunding(
                        "pool has no configured qsag_vault".into(),
                    ));
                }
                let decoded = decode_qsag_spend_atomic_1tx(ix_bytes, profile).ok_or_else(|| {
                    AnonPoolOpenError::InvalidFunding(
                        "invalid qsag SPEND_ATOMIC_1TX instruction payload".into(),
                    )
                })?;
                if decoded.amount != denomination {
                    return Err(AnonPoolOpenError::DenominationMismatch {
                        expected: denomination,
                        got: decoded.amount,
                    });
                }
                let qsag_prog = self
                    .policy
                    .qsag_program_id
                    .unwrap_or_else(|| Address::new_from_array(qsag_vault));
                ix_deposit_anon_pool_leaf_qsag_1tx(
                    &self.program_id,
                    &pool_id,
                    &qsag_prog,
                    &Address::new_from_array(qsag_vault),
                    id_leaf,
                )
            }
            None => ix_deposit_anon_pool_leaf(
                &self.program_id,
                &self.payer,
                &pool_id,
                id_leaf,
            ),
        };

        let (idx_p, root_p) = self
            .state
            .insert_leaf(id_leaf)
            .map_err(AnonPoolOpenError::Pool)?;
        let (idx_t, root_t) = self
            .tree
            .insert(id_leaf)
            .map_err(AnonPoolOpenError::Pool)?;
        debug_assert_eq!(idx_p, idx_t);
        debug_assert_eq!(root_p, root_t);
        let liability = self
            .vault
            .liability_lamports()
            .checked_add(denomination)
            .ok_or_else(|| AnonPoolOpenError::InvalidBundle("vault liability overflow".into()))?;
        self.vault.set_liability_lamports(liability);
        self.vault
            .set_total_deposits(self.vault.total_deposits().saturating_add(1));
        Ok((idx_p, root_p, deposit_ix))
    }

    /// Generate the `O(D)` `sol_blake3` Merkle inclusion proof for `leaf_index`, automatically
    /// targeting [`AnonPoolState::checkpoint_root_covering`] once a checkpoint covers `leaf_index`
    /// (`4,096`-deposit eviction resistance) and falling back to [`AnonPoolState::current_root`]
    /// before the next `64`-deposit checkpoint.
    pub fn merkle_proof_detailed(&self, leaf_index: u32) -> Option<AnonPoolMerkleProof> {
        let current_root = self.state.current_root();
        if let (Some(ckpt_n), Some(ckpt_root)) = (
            self.state.checkpoint_deposit_count_covering(leaf_index),
            self.state.checkpoint_root_covering(leaf_index),
        ) {
            let (merkle_sibs, merkle_dirs, opened_root) =
                self.tree.opening_at(leaf_index, ckpt_n)?;
            debug_assert_eq!(opened_root, ckpt_root);
            Some(AnonPoolMerkleProof {
                merkle_sibs,
                merkle_dirs,
                pool_root: ckpt_root,
                is_checkpoint_root: true,
                checkpoint_root: Some(ckpt_root),
                current_root,
            })
        } else {
            let (merkle_sibs, merkle_dirs) = self.tree.opening(leaf_index)?;
            Some(AnonPoolMerkleProof {
                merkle_sibs,
                merkle_dirs,
                pool_root: current_root,
                is_checkpoint_root: false,
                checkpoint_root: None,
                current_root,
            })
        }
    }

    /// Generate the `O(D)` `sol_blake3` Merkle inclusion proof `(merkle_sibs, merkle_dirs, root)`
    /// for `leaf_index` (preferring `checkpoint_root_covering(leaf_index)` once available).
    pub fn merkle_proof(&self, leaf_index: u32) -> Option<(Vec<[u8; 32]>, Vec<bool>, [u8; 32])> {
        let p = self.merkle_proof_detailed(leaf_index)?;
        Some((p.merkle_sibs, p.merkle_dirs, p.pool_root))
    }

    /// Verify a `panzk-passkey` `DRGDEL02` v3 [`PoolDelegationBundle`] + [`AnonPoolState::verify_open_claim`]
    /// without mutating state yet. Call [`Self::commit_open_channel`] to atomically record the
    /// [`PoolNullifierRecord`] and debit pool vault liability.
    /// Cheap metadata + policy + root + nullifier check under the ledger lock, atomically reserving
    /// `nullifier` in `in_flight_nullifiers` so concurrent double-opens cannot race quorum fan-out
    /// or submit duplicate on-chain transactions. Call [`PendingPoolOpen::verify_zk_proof`] AFTER
    /// dropping the ledger mutex, and call [`Self::release_in_flight`] if the open aborts before
    /// [`Self::commit_open_channel`].
    pub fn precheck_and_reserve_open_channel(
        &mut self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PendingPoolOpen, AnonPoolOpenError> {
        let (bundle, v) = self.precheck_open_bundle(
            bundle_bytes,
            open_slot,
            refund_owner,
            self.worker,
            self.model_id,
        )?;
        let claim = v.claim;
        let pool_id = claim.pool_id;
        if self.in_flight_nullifiers.contains(&claim.nullifier) {
            return Err(AnonPoolOpenError::NullifierAlreadySpent);
        }
        if self.vault.liability_lamports() < claim.amount {
            return Err(AnonPoolOpenError::InsufficientVaultFunds);
        }
        let (_, null_bump) = pool_nullifier_pda(&self.program_id, &pool_id, &claim.nullifier);
        let nullifier_record = PoolNullifierRecord {
            pool_id,
            nullifier: claim.nullifier,
            chan_nym: claim.chan_nym,
            channel_pda: claim.channel_pda,
            spent_slot: current_slot,
            bump: null_bump,
        };
        let open_args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            v.keys.nonce,
            v.pk_chan,
            v.refund_owner,
        );
        let open_ix = ix_open_anon_pool_channel(&self.program_id, &self.payer, &v.keys, &open_args);
        let binding = AnonPoolChannelBinding {
            pool_id,
            chan_nym: claim.chan_nym,
            nullifier: claim.nullifier,
            channel_pda: claim.channel_pda,
            channel_nonce: v.keys.nonce,
            pk_chan: v.pk_chan,
            refund_owner: v.refund_owner,
            epoch: v.epoch,
            denomination: claim.amount,
            spent_slot: current_slot,
        };
        self.in_flight_nullifiers.insert(claim.nullifier);
        Ok(PendingPoolOpen {
            bundle,
            depth: usize::from(self.state.depth()),
            pool_id,
            prepared: PreparedAnonPoolOpen {
                claim,
                binding,
                nullifier_record,
                open_args,
                open_ix,
            },
        })
    }

    pub fn prepare_open_channel(
        &self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        let (bundle, v) = self.precheck_open_bundle(
            bundle_bytes,
            open_slot,
            refund_owner,
            self.worker,
            self.model_id,
        )?;
        let claim = v.claim;
        let pool_id = claim.pool_id;
        if self.vault.liability_lamports() < claim.amount {
            return Err(AnonPoolOpenError::InsufficientVaultFunds);
        }
        bundle
            .verify_with(usize::from(self.state.depth()), &pool_id, |pk, msg, sig| {
                verify(pk, msg, sig).is_some()
            })
            .map_err(|e| AnonPoolOpenError::ZkProofRejected(format!("{e:?}")))?;
        let (_, null_bump) = pool_nullifier_pda(&self.program_id, &pool_id, &claim.nullifier);
        let nullifier_record = PoolNullifierRecord {
            pool_id,
            nullifier: claim.nullifier,
            chan_nym: claim.chan_nym,
            channel_pda: claim.channel_pda,
            spent_slot: current_slot,
            bump: null_bump,
        };
        let open_args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            v.keys.nonce,
            v.pk_chan,
            v.refund_owner,
        );
        let open_ix = ix_open_anon_pool_channel(&self.program_id, &self.payer, &v.keys, &open_args);
        let binding = AnonPoolChannelBinding {
            pool_id,
            chan_nym: claim.chan_nym,
            nullifier: claim.nullifier,
            channel_pda: claim.channel_pda,
            channel_nonce: v.keys.nonce,
            pk_chan: v.pk_chan,
            refund_owner: v.refund_owner,
            epoch: v.epoch,
            denomination: claim.amount,
            spent_slot: current_slot,
        };
        Ok(PreparedAnonPoolOpen {
            claim,
            binding,
            nullifier_record,
            open_args,
            open_ix,
        })
    }

    /// Cheap precheck for peer co-attestation so callers can drop the ledger lock before running
    /// [`PendingPoolAttest::verify_zk_proof`].
    pub fn precheck_attest_open(
        &self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        worker: Address,
        model_id: u64,
    ) -> Result<PendingPoolAttest, AnonPoolOpenError> {
        let (bundle, v) =
            self.precheck_open_bundle(bundle_bytes, open_slot, refund_owner, worker, model_id)?;
        Ok(PendingPoolAttest {
            bundle,
            depth: usize::from(self.state.depth()),
            pool_id: v.claim.pool_id,
            claim: v.claim,
        })
    }

    /// As one of the pool's attesters, verify the bundle of an open that `worker` serves on
    /// `model_id` (the channel PDA, and so the claim, binds the serving worker) and return the
    /// claim to sign. Nothing is recorded: the open's nullifier PDA is what makes it single-use.
    pub fn attest_open(
        &self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        worker: Address,
        model_id: u64,
    ) -> Result<PoolOpenClaim, AnonPoolOpenError> {
        self.precheck_attest_open(bundle_bytes, open_slot, refund_owner, worker, model_id)?
            .verify_zk_proof()
    }

    fn precheck_open_bundle(
        &self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        worker: Address,
        model_id: u64,
    ) -> Result<(PoolDelegationBundle, VerifiedPoolBundle), AnonPoolOpenError> {
        if bundle_bytes.len() > MAX_POOL_BUNDLE_BYTES {
            return Err(AnonPoolOpenError::InvalidBundle(
                "DRGDEL02 pool bundle exceeds 768 KiB limit".into(),
            ));
        }
        let bundle = PoolDelegationBundle::from_bytes(bundle_bytes)
            .map_err(|e| AnonPoolOpenError::InvalidBundle(format!("{e:?}")))?;

        if !matches!(
            bundle.profile,
            PasskeyProfile::Everyday80 | PasskeyProfile::Standard128
        ) {
            return Err(AnonPoolOpenError::PolicyRejected(
                "unsupported passkey proof profile".into(),
            ));
        }
        if bundle.base != DEFAULT_STATEMENT_BASE {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle statement base does not match DEFAULT_STATEMENT_BASE".into(),
            ));
        }
        if bundle.cdj_len == 0 || bundle.cdj_len > MAX_ZK_CDJ_LEN {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle clientDataJSON length out of bounds".into(),
            ));
        }
        if bundle.stored_sign_count != 0 {
            return Err(AnonPoolOpenError::PolicyRejected(
                "anonymous pool bundle must use canonical stored_sign_count == 0".into(),
            ));
        }
        if self.policy.require_uv && !bundle.require_uv {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle does not prove user verification (UV)".into(),
            ));
        }
        if sha256(&[&bundle.rp_id]) != self.rp_id_hash {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle rp_id does not match pinned relying party".into(),
            ));
        }
        if bundle.origin != self.policy.origin {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle origin does not match pinned origin".into(),
            ));
        }
        if bundle.epoch < self.policy.min_epoch {
            return Err(AnonPoolOpenError::PolicyRejected(format!(
                "bundle epoch {} is below min_epoch {}",
                bundle.epoch, self.policy.min_epoch
            )));
        }
        bundle
            .scope
            .validate(bundle.epoch)
            .map_err(|e| AnonPoolOpenError::InvalidBundle(format!("{e:?}")))?;

        // Fail-closed pool pinning checks BEFORE expensive proof verification.
        let pool_id = *self.state.pool_id();
        let depth = self.state.depth();
        let denomination = self.state.denomination();
        let qsag_vault = *self.state.qsag_vault();
        if bundle.pool.pool_id != pool_id {
            return Err(AnonPoolOpenError::PoolIdMismatch);
        }
        if bundle.pool.depth != usize::from(depth) {
            return Err(AnonPoolOpenError::DepthMismatch {
                expected: depth,
                got: bundle.pool.depth,
            });
        }
        let expected_spend_nonce = spend_ticket_nonce(&pool_id);
        if bundle.pool.ticket_nonce != expected_spend_nonce
            || bundle.pool.ticket_nonce == bundle.pool.channel_pda
        {
            return Err(AnonPoolOpenError::InvalidSpendTicketNonce);
        }
        if !self.state.is_known_root(&bundle.pool.pool_root) {
            return Err(AnonPoolOpenError::UnknownRoot);
        }
        if self.spent_nullifiers.contains_key(&bundle.pool.nullifier) {
            return Err(AnonPoolOpenError::NullifierAlreadySpent);
        }
        if bundle.scope.spend_cap == 0 || bundle.scope.spend_cap > denomination {
            return Err(AnonPoolOpenError::DenominationMismatch {
                expected: denomination,
                got: bundle.scope.spend_cap,
            });
        }

        let refund_owner_arr = refund_owner.unwrap_or(bundle.pk_chan);
        if bundle.pk_chan == [0u8; 32]
            || bundle.pk_chan == worker.to_bytes()
            || VerifyingKey::from_bytes(&bundle.pk_chan).is_err()
            || refund_owner_arr == [0u8; 32]
            || (qsag_vault != [0u8; 32] && refund_owner_arr == qsag_vault)
        {
            return Err(AnonPoolOpenError::InvalidBundle(
                "invalid pk_chan or refund_owner".into(),
            ));
        }

        let keys = ChannelKeys::new(
            self.program_id,
            Address::new_from_array(bundle.pk_chan),
            worker,
            Address::new_from_array(refund_owner_arr),
            model_id,
            open_slot,
        );
        let channel_pda = keys.address().to_bytes();
        if bundle.scope.channel_id != channel_pda || bundle.pool.channel_pda != channel_pda {
            return Err(AnonPoolOpenError::InvalidBundle(
                "bundle scope.channel_id / pool.channel_pda does not match derived DRGCHN01 PDA"
                    .into(),
            ));
        }

        let claim = PoolOpenClaim {
            pool_id,
            depth: bundle.pool.depth as u8,
            pool_root: bundle.pool.pool_root,
            ticket_nonce: bundle.pool.ticket_nonce,
            nullifier: bundle.pool.nullifier,
            chan_nym: bundle.pool.chan_nym,
            channel_pda,
            amount: denomination,
        };
        self.state
            .verify_open_claim(&claim, self.spent_nullifiers.contains_key(&claim.nullifier))
            .map_err(|e| match e {
                AnonPoolError::NullifierAlreadySpent => AnonPoolOpenError::NullifierAlreadySpent,
                AnonPoolError::DepthMismatch => AnonPoolOpenError::DepthMismatch {
                    expected: depth,
                    got: usize::from(claim.depth),
                },
                AnonPoolError::UnknownRoot => AnonPoolOpenError::UnknownRoot,
                AnonPoolError::PoolIdMismatch => AnonPoolOpenError::PoolIdMismatch,
                AnonPoolError::InvalidSpendTicketNonce => {
                    AnonPoolOpenError::InvalidSpendTicketNonce
                }
                AnonPoolError::DenominationMismatch => AnonPoolOpenError::DenominationMismatch {
                    expected: denomination,
                    got: claim.amount,
                },
                other => AnonPoolOpenError::Pool(other),
            })?;

        let verified = VerifiedPoolBundle {
            claim,
            keys,
            pk_chan: bundle.pk_chan,
            refund_owner: refund_owner_arr,
            epoch: bundle.epoch,
        };
        Ok((bundle, verified))
    }

    /// Atomically commit a [`PreparedAnonPoolOpen`] into the pool nullifier set & vault ledger.
    pub fn commit_open_channel(
        &mut self,
        prepared: &PreparedAnonPoolOpen,
    ) -> Result<(), AnonPoolOpenError> {
        let already_spent = self
            .spent_nullifiers
            .contains_key(&prepared.claim.nullifier);
        self.state
            .verify_open_claim(&prepared.claim, already_spent)
            .map_err(|e| match e {
                AnonPoolError::NullifierAlreadySpent => AnonPoolOpenError::NullifierAlreadySpent,
                other => AnonPoolOpenError::Pool(other),
            })?;
        let liability = self
            .vault
            .liability_lamports()
            .checked_sub(prepared.claim.amount)
            .ok_or(AnonPoolOpenError::InsufficientVaultFunds)?;
        self.vault.set_liability_lamports(liability);
        self.vault
            .set_total_opens(self.vault.total_opens().saturating_add(1));
        self.in_flight_nullifiers.remove(&prepared.claim.nullifier);
        self.spent_nullifiers
            .insert(prepared.claim.nullifier, prepared.nullifier_record);
        self.channels_by_nym
            .insert(prepared.binding.chan_nym, prepared.binding);
        Ok(())
    }

    /// Convenience helper combining [`Self::prepare_open_channel`] and [`Self::commit_open_channel`].
    pub fn verify_and_open_channel(
        &mut self,
        bundle_bytes: &[u8],
        open_slot: u64,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        let prepared =
            self.prepare_open_channel(bundle_bytes, open_slot, refund_owner, current_slot)?;
        self.commit_open_channel(&prepared)?;
        Ok(prepared)
    }
}

/// Parse instruction `ix_idx`'s raw data slice from a serialized Solana `Instructions` sysvar.
fn sysvar_ix_data(sysvar: &[u8], ix_idx: usize) -> Option<&[u8]> {
    let n = u16::from_le_bytes(sysvar.get(0..2)?.try_into().ok()?) as usize;
    if ix_idx >= n {
        return None;
    }
    let off = u16::from_le_bytes(sysvar.get(2 + ix_idx * 2..4 + ix_idx * 2)?.try_into().ok()?)
        as usize;
    let num_accts = u16::from_le_bytes(sysvar.get(off..off + 2)?.try_into().ok()?) as usize;
    let p = off.checked_add(2)?.checked_add(num_accts.checked_mul(33)?)?.checked_add(32)?;
    let dlen = u16::from_le_bytes(sysvar.get(p..p + 2)?.try_into().ok()?) as usize;
    sysvar.get(p + 2..p + 2 + dlen)
}

fn verify_full_ed25519_precompile(data: &[u8], sysvar: Option<&[u8]>) -> Result<(), ()> {
    if data.len() < 2 {
        return Err(());
    }
    let num_sigs = data[0] as usize;
    if num_sigs == 0 || data[1] != 0 {
        return Err(());
    }
    let header_end = 2usize
        .checked_add(num_sigs.checked_mul(14).ok_or(())?)
        .ok_or(())?;
    if data.len() < header_end {
        return Err(());
    }
    let slice_from = |ix: u16, off: usize, len: usize| -> Result<&[u8], ()> {
        let src = if ix == u16::MAX {
            data
        } else {
            let sv = sysvar.ok_or(())?;
            sysvar_ix_data(sv, usize::from(ix)).ok_or(())?
        };
        src.get(off..off.checked_add(len).ok_or(())?).ok_or(())
    };
    for i in 0..num_sigs {
        let base = 2 + i * 14;
        let sig_off = u16::from_le_bytes(data[base..base + 2].try_into().unwrap()) as usize;
        let sig_ix = u16::from_le_bytes(data[base + 2..base + 4].try_into().unwrap());
        let pk_off = u16::from_le_bytes(data[base + 4..base + 6].try_into().unwrap()) as usize;
        let pk_ix = u16::from_le_bytes(data[base + 6..base + 8].try_into().unwrap());
        let msg_off = u16::from_le_bytes(data[base + 8..base + 10].try_into().unwrap()) as usize;
        let msg_len = u16::from_le_bytes(data[base + 10..base + 12].try_into().unwrap()) as usize;
        let msg_ix = u16::from_le_bytes(data[base + 12..base + 14].try_into().unwrap());
        let sig_bytes: [u8; 64] = slice_from(sig_ix, sig_off, 64)?.try_into().map_err(|_| ())?;
        let pk_bytes: [u8; 32] = slice_from(pk_ix, pk_off, 32)?.try_into().map_err(|_| ())?;
        let msg = slice_from(msg_ix, msg_off, msg_len)?;
        let vk = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes).map_err(|_| ())?;
        let sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
        vk.verify_strict(msg, &sig).map_err(|_| ())?;
    }
    Ok(())
}

solana_program_runtime::declare_process_instruction!(
    FullEd25519SigVerifyPrecompile,
    2_280,
    |invoke_context| {
        let ix_ctx = invoke_context
            .transaction_context
            .get_current_instruction_context()?;
        let data = ix_ctx.get_instruction_data().to_vec();
        use solana_account::ReadableAccount;
        let sysvar_key = dreggference_sdk::instructions_sysvar_address();
        let sysvar_bytes = invoke_context
            .transaction_context
            .find_index_of_account(&sysvar_key)
            .and_then(|idx| {
                invoke_context
                    .transaction_context
                    .accounts()
                    .try_borrow(idx)
                    .ok()
                    .map(|acc| acc.data().to_vec())
            });
        verify_full_ed25519_precompile(&data, sysvar_bytes.as_deref())
            .map_err(|_| solana_program_runtime::__private::InstructionError::Custom(1))
    }
);

/// Install a spec-compliant `Ed25519SigVerify` precompile into `svm` supporting both inline
/// (`0xFFFF`) and cross-instruction (`Instructions` sysvar) pubkey/signature/message offsets.
pub fn install_full_ed25519_precompile(svm: &mut litesvm::LiteSVM) {
    use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
    svm.add_builtin(
        dreggference_sdk::ed25519_program_address(),
        FullEd25519SigVerifyPrecompile::register,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::UnixListener;

    #[test]
    fn keygate_signer_talks_tag4_dcbor_over_unix_socket() {
        let dir = tempfile::tempdir().unwrap();
        let sock = dir.path().join("keygate.sock");
        let listener = UnixListener::bind(&sock).unwrap();
        let sk = SigningKey::from_bytes(&[0x44; 32]);
        let pk = sk.verifying_key().to_bytes();
        let channel = [0xC4; 32];

        let srv = std::thread::spawn(move || {
            for _ in 0..2 {
                let (mut conn, _) = listener.accept().unwrap();
                let mut lb = [0u8; 4];
                conn.read_exact(&mut lb).unwrap();
                let len = u32::from_be_bytes(lb) as usize;
                let mut buf = vec![0u8; len];
                conn.read_exact(&mut buf).unwrap();
                let req: serde_json::Value = serde_json::from_slice(&buf).unwrap();
                let resp = match req["op"].as_str().unwrap() {
                    "channel-status" => serde_json::json!({
                        "type": "channel",
                        "signer_pubkey": hex_encode(&pk),
                        "policy_version": 1,
                        "last_seq": 0,
                        "last_cum_fee": 0,
                        "deposit_cap": 1_000_000,
                        "max_fee_per_prompt": 10_000,
                        "window_secs": 3600,
                        "window_fee_cap": 100_000,
                    }),
                    "channel-sign" => {
                        let raw = BASE64.decode(req["action"].as_str().unwrap()).unwrap();
                        let Cbor::Array(items) = dcbor::decode(&raw).unwrap() else {
                            panic!("expected dCBOR array");
                        };
                        assert_eq!(items[0], Cbor::Uint(4));
                        assert_eq!(items[7], Cbor::Uint(1));
                        let Cbor::Bytes(cid) = &items[1] else { panic!() };
                        let Cbor::Uint(seq) = items[2] else { panic!() };
                        let Cbor::Uint(cum) = items[3] else { panic!() };
                        let Cbor::Bytes(root) = &items[5] else { panic!() };
                        let Cbor::Bytes(leaf) = &items[6] else { panic!() };
                        let st = ChannelState {
                            seq,
                            cum_fee: cum,
                            settled_mmr_root: root.as_slice().try_into().unwrap(),
                            receipt_leaf: leaf.as_slice().try_into().unwrap(),
                        };
                        let msg = st.message(cid.as_slice().try_into().unwrap());
                        let sig = sk.sign(&msg).to_bytes();
                        serde_json::json!({
                            "type": "channel-signed",
                            "signer_pubkey": hex_encode(&pk),
                            "message": BASE64.encode(msg),
                            "signature": hex_encode(&sig),
                        })
                    }
                    other => panic!("unexpected op {other}"),
                };
                let body = serde_json::to_vec(&resp).unwrap();
                conn.write_all(&(body.len() as u32).to_be_bytes()).unwrap();
                conn.write_all(&body).unwrap();
            }
        });

        let mut signer = KeygateSigner::connect(&sock, &channel).unwrap();
        assert_eq!(signer.public_key(), pk);
        let st = ChannelState {
            seq: 1,
            cum_fee: 500,
            settled_mmr_root: [0xAA; 32],
            receipt_leaf: [0xBB; 32],
        };
        let sig = signer.sign_state(&channel, &st, 500).unwrap();
        assert!(verify(&pk, &st.message(&channel), &sig).is_some());
        srv.join().unwrap();
    }

    #[test]
    fn pq_tab_payer_worker_settle_from_on_chain_terms_and_resume_after_checkpoint() {
        use dreggference_wire::tab_escrow::{ClaimPqTabArgs, ix as tab_ix};
        use dreggference_wire::tab_voucher::keccak256_single_block;

        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let terms = PqTabTerms {
            nonce: [1; 32],
            allowance_id: [2; 32],
            max_ticks: 9_000,
            unit_price: 10,
            expiry_slot: 1_000,
            claim_grace_slots: 300,
            payer_pq_root: [6; 32],
            worker_ed448_id: [7; 32],
        };
        let mut payer_s = PqTabPayer::new(program, &payer, worker, terms, [8; 32]).unwrap();
        let (tab, bump) = pq_tab_pda(&program, &payer, &terms.nonce);
        assert_eq!(payer_s.tab(), tab);
        assert_eq!(payer_s.open_ix(&payer).data[0], tab_ix::OPEN_PQ_TAB);

        // What OPEN_PQ_TAB writes on chain.
        let mut escrow =
            TabEscrow::opened(sha256, tab.as_array(), *payer.as_array(), *worker.as_array(), payer_s.open_args(), bump);
        let mut data = vec![0u8; TabEscrow::LEN];
        escrow.pack(&mut data).unwrap();

        // An escrow naming another worker is refused.
        assert!(PqTabWorker::from_escrow(program, tab, Address::new_from_array([9; 32]), &data).is_err());

        let mut worker_s = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        for _ in 0..5_000 {
            worker_s.verify_tick(&payer_s.next_tick().unwrap()).unwrap();
        }
        let claims = worker_s.claim_ixs();
        assert_eq!(claims.len(), 2);
        let host = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        for ix in &claims {
            let args = ClaimPqTabArgs::decode(&ix.data[1..]).unwrap();
            escrow.claim(tab.as_array(), &args, host).unwrap();
        }
        assert_eq!(escrow.settled_tick, 5_000);

        // A worker restarted from the checkpointed account keeps verifying the same stream.
        escrow.pack(&mut data).unwrap();
        let mut resumed = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        assert!(resumed.claim_ixs().is_empty());
        let t = payer_s.next_tick().unwrap();
        assert_eq!(resumed.verify_tick(&t).unwrap(), 1);
        assert_eq!(resumed.highest_tick(), 5_001);
        let tail = resumed.claim_ixs();
        assert_eq!(tail.len(), 1);
        let args = ClaimPqTabArgs::decode(&tail[0].data[1..]).unwrap();
        assert_eq!(escrow.claim(tab.as_array(), &args, host), Ok(10));
    }
}
