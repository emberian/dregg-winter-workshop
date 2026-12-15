// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Wallet custody for an ordered Solana RFQ. Exchange invoices privately,
//! exchange proposals, review both locally, then release one proof per wallet.
//! Keep both encrypted proposals for recovery. Neither is evidence of append.

use super::{
    draw_os_bytes, seal_dreggfi_joinsplit_memo, DreggFiClientWallet, DreggFiRouterError as Error,
    DrgPool5Note, NoteDiscoveryEnvelope, Pool5Error, Pool5JoinSplitInput,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness, ProvedSlab, SolanaSecurityTier,
    SparsePool5Tree, WalletPublicDescriptor, Zeroizing,
};
use dreggference_wire::{
    pool5_discovery::{decode_v3_note, v3_envelope, TREE_POOL5_L1 as TREE},
    pool5_joinsplit::{
        pool5_joinsplit_memo_hash, prove_pool5_joinsplit_sbf, rfq, ExecutePool5JoinSplitArgs,
        Pool5JoinSplitForm::Banked,
    },
};

/// One locally held, already-funded note and its authenticated placement.
#[derive(Clone, Copy)]
pub struct Funding {
    pub note: DrgPool5Note,
    pub index: u32,
}

/// Public information sent to the peer and retained by the recipient.
/// Sending a proposal discloses the input nullifiers to the other party.
#[derive(Clone)]
pub struct Proposal {
    pub args: ExecutePool5JoinSplitArgs,
    pub envelopes: [Vec<u8>; 2],
}

impl Proposal {
    pub fn frames(&self) -> [&[u8]; 2] {
        [&self.envelopes[0], &self.envelopes[1]]
    }
}

/// Private wallet state. Dropping before proof release abandons the proposal.
/// After release only expiry or a confirmed competing spend revokes it.
pub struct Draft<'a> {
    wallet: &'a DreggFiClientWallet,
    witness: Pool5JoinSplitWitness,
    proposal: Proposal,
    invoice: DrgPool5Note,
    side: usize,
    expiry: u64,
}

/// Show locally to the user. Pin the digest for approval and retain the
/// encrypted proposals before releasing the proof.
#[derive(PartialEq, Eq)]
pub struct Review {
    pub digest: [u8; 32],
    pub scope: [u8; 32],
    pub expiry: u64,
    pub side: usize,
    pub pay: DrgPool5Note,
    pub receive: DrgPool5Note,
    pub change: u64,
}

impl DreggFiClientWallet {
    fn d12_inputs(
        &self,
        tree: &SparsePool5Tree,
        funding: Funding,
    ) -> Result<[Pool5JoinSplitInput; 2], Error> {
        if tree.depth() != 12 {
            return Err(Pool5Error::InvalidDepth.into());
        }
        let (path, _) = tree
            .opening(funding.index)
            .ok_or(Pool5Error::LeafIndexOutOfRange)?;
        let sk = self.custody.sk_spend();
        Ok([
            Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: *sk,
                guardian_policy_root: self.guardian_policy_root,
                note: funding.note,
                leaf_idx: funding.index.into(),
                path,
                bus_salt: draw_os_bytes()?,
            },
            Pool5JoinSplitInput::dummy_from_os(
                tree.depth(),
                *sk,
                self.guardian_policy_root,
                funding.note.asset_id,
            )?,
        ])
    }

    /// The receive invoice is created locally with a fresh salt. The pay
    /// invoice and pinned public descriptor come from the other wallet.
    #[allow(clippy::too_many_arguments)]
    pub fn draft_rfq(
        &self,
        scope: [u8; 32],
        tree: &SparsePool5Tree,
        funding: Funding,
        counterparty: &WalletPublicDescriptor,
        pay: DrgPool5Note,
        receive: DrgPool5Note,
        side: usize,
        expiry: u64,
    ) -> Result<Draft<'_>, Error> {
        if side > 1
            || expiry == 0
            || !pay.is_standard()
            || !receive.is_standard()
            || pay.amount == 0
            || receive.amount == 0
            || pay.asset_id == receive.asset_id
            || receive.owner_root != self.owner_root()
            || pay.owner_root != counterparty.owner_root
            || pay.owner_root == receive.owner_root
        {
            return Err(Error::InvalidConfig("invalid RFQ invoices, owner or slot"));
        }
        let change = funding
            .note
            .amount
            .checked_sub(pay.amount)
            .ok_or(Pool5Error::ConservationViolation)?;
        let notes = [
            pay,
            DrgPool5Note::standard(pay.asset_id, change, self.owner_root(), draw_os_bytes()?),
        ];
        let envelopes = [
            seal_dreggfi_joinsplit_memo(counterparty, &scope, &notes, TREE, 0)?,
            seal_dreggfi_joinsplit_memo(&self.descriptor(), &scope, &notes, TREE, 1)?,
        ];
        let hash = pool5_joinsplit_memo_hash(&[&envelopes[0], &envelopes[1]]);
        let witness = Pool5JoinSplitWitness {
            depth: tree.depth(),
            pool_root: tree.root(),
            pool_scope: scope,
            tx_asset_id: pay.asset_id,
            inputs: self.d12_inputs(tree, funding)?,
            out_note0: notes[0],
            out_note1: notes[1],
            relayer_terms: rfq::terms(&scope, hash),
        };
        let (stmt, _, _) = witness.build_statement_and_trace_in(Banked)?;
        let args = ExecutePool5JoinSplitArgs::from_public(&stmt, hash, 0);
        Ok(Draft {
            wallet: self,
            witness,
            proposal: Proposal { args, envelopes },
            invoice: receive,
            side,
            expiry,
        })
    }

    /// Ordinary single-note exit, also usable to cancel a pending trade.
    /// No RFQ route or peer data is required.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_d12_exit(
        &self,
        scope: [u8; 32],
        tree: &SparsePool5Tree,
        funding: Funding,
        recipient: [u8; 32],
        writer: [u8; 32],
        decimals: u8,
        tier: SolanaSecurityTier,
    ) -> Result<(ExecutePool5JoinSplitArgs, ProvedSlab), Error> {
        let note = funding.note;
        if note.amount == 0 || recipient == [0; 32] {
            return Err(Error::InvalidConfig("invalid exit amount or recipient"));
        }
        let witness = Pool5JoinSplitWitness {
            depth: tree.depth(),
            pool_root: tree.root(),
            pool_scope: scope,
            tx_asset_id: note.asset_id,
            inputs: self.d12_inputs(tree, funding)?,
            out_note0: DrgPool5Note::standard(
                note.asset_id,
                0,
                self.owner_root(),
                draw_os_bytes()?,
            ),
            out_note1: DrgPool5Note::standard(
                note.asset_id,
                0,
                self.owner_root(),
                draw_os_bytes()?,
            ),
            relayer_terms: Pool5JoinSplitRelayerTerms {
                recipient,
                relayer: writer,
                public_withdraw_amount: note.amount,
                relayer_fee: 0,
                memo_hash: [0; 32],
                target_chain_scope: scope,
            },
        };
        let entropy = Zeroizing::new(draw_os_bytes::<32>()?);
        let (stmt, _, proof) = prove_pool5_joinsplit_sbf(&witness, Banked, tier, &entropy)?;
        Ok((
            ExecutePool5JoinSplitArgs::from_public(&stmt, [0; 32], decimals),
            proof,
        ))
    }
}

impl Draft<'_> {
    pub fn proposal(&self) -> &Proposal {
        &self.proposal
    }

    /// Check the exact encrypted payment before authorizing the other party.
    /// The peer's proof and unspentness are checked at atomic execution.
    pub fn review(&self, peer: &Proposal, slot: u64) -> Result<Review, Error> {
        let scope = self.witness.pool_scope;
        let bad = Error::InvalidConfig("invalid or expired RFQ proposal");
        let own = &self.proposal.args;
        let raw = v3_envelope(&peer.envelopes[0], TREE, 0).ok_or_else(|| bad.clone())?;
        if slot > self.expiry
            || [own.nf0, own.nf1]
                .iter()
                .any(|nf| *nf == peer.args.nf0 || *nf == peer.args.nf1)
            || self.invoice.commitment() != peer.args.cm_out0
            || v3_envelope(&peer.envelopes[1], TREE, 1).is_none()
            || pool5_joinsplit_memo_hash(&peer.frames()) != peer.args.memo_hash
        {
            return Err(bad);
        }
        let envelope = NoteDiscoveryEnvelope::decode(raw).map_err(|_| bad.clone())?;
        let pt = self
            .wallet
            .custody
            .open_note_discovery(&envelope)
            .map_err(|_| bad.clone())?;
        let cm = [peer.args.cm_out0, peer.args.cm_out1];
        if decode_v3_note(&scope, TREE, 0, &cm, &pt) != Some(self.invoice) {
            return Err(bad);
        }
        let mut legs = [
            rfq::capsule(&self.proposal.args).ok_or_else(|| bad.clone())?,
            rfq::capsule(&peer.args).ok_or_else(|| bad.clone())?,
        ];
        legs.swap(0, self.side);
        let digest = rfq::quote(&scope, self.expiry, &legs).ok_or(bad)?;
        Ok(Review {
            digest,
            scope,
            expiry: self.expiry,
            side: self.side,
            pay: self.witness.out_note0,
            receive: self.invoice,
            change: self.witness.out_note1.amount,
        })
    }

    /// Consume the frozen witness and compare the final receipt to both the
    /// reviewed capsule and the exact route checked by the Solana consumer.
    pub fn approve(
        mut self,
        peer: &Proposal,
        accepted: &[u8; 32],
        slot: u64,
        tier: SolanaSecurityTier,
    ) -> Result<ProvedSlab, Error> {
        let review = self.review(peer, slot)?;
        if review.digest != *accepted {
            return Err(Error::InvalidConfig("RFQ changed after review"));
        }
        let a = &self.proposal.args;
        self.witness.relayer_terms = rfq::terms(accepted, a.memo_hash);
        let entropy = Zeroizing::new(draw_os_bytes::<32>()?);
        let (stmt, _, proof) = prove_pool5_joinsplit_sbf(&self.witness, Banked, tier, &entropy)?;
        if Some(stmt) != rfq::statement(&review.scope, accepted, a) {
            return Err(Error::InvalidConfig("RFQ statement drift"));
        }
        Ok(proof)
    }
}
