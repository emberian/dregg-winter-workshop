// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Exchange only invoices before proving. Retain a sealed backup per revision.
use super::{
    draw_os_bytes, seal_note_discovery, DreggFiClientWallet, DreggFiRouterError as Error,
    DrgPool5Note, NoteDiscoveryEnvelope, Pool5Error, Pool5JoinSplitInput,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness, ProvedSlab, SolanaSecurityTier,
    SparsePool5Tree, WalletPublicDescriptor, Zeroizing,
};
use dreggference_wire::{
    pool5::{pool5_input_index, pool5_nullifier, POOL5_NOTE_PREIMAGE_LEN},
    pool5_joinsplit::{
        pool5_joinsplit_memo_hash, prove_pool5_joinsplit_sbf, rfq, ExecutePool5JoinSplitArgs,
        Pool5JoinSplitForm::Banked,
    },
    pool_spend::quad_path_root,
};

/// One locally held, already-funded note and its authenticated placement.
#[derive(Clone, Copy)]
pub struct Funding {
    pub note: DrgPool5Note,
    pub index: u32,
}

/// Send privately. The nullifier is for the issuer's outgoing leg.
#[derive(Clone, Copy)]
pub struct Invoice {
    pub note: DrgPool5Note,
    pub order_nf: [u8; 32],
}

pub struct Draft {
    witness: Pool5JoinSplitWitness,
    review: Review,
    backup: Vec<u8>,
}

/// Approve the complete local review. Only the quote is shared.
#[derive(Clone, PartialEq, Eq)]
pub struct Review {
    pub quote: [u8; 32],
    pub args: ExecutePool5JoinSplitArgs,
    pub scope: [u8; 32],
    pub expiry: u64,
    pub side: usize,
    pub pay: DrgPool5Note,
    pub receive: DrgPool5Note,
    pub change: u64,
}

const BACKUP: &[u8; 8] = b"DRGRFQ02";

impl DreggFiClientWallet {
    /// The random invoice salt doubles as a unique salt for a zero-valued
    /// order input. Its nullifier is stable, its PoI blind is fresh.
    fn order_input(&self, note: DrgPool5Note) -> Result<Pool5JoinSplitInput, Error> {
        Ok(Pool5JoinSplitInput::dummy_with_salts(
            12,
            *self.custody.sk_spend(),
            self.guardian_policy_root,
            note.asset_id,
            note.salt,
            draw_os_bytes()?,
        ))
    }

    pub fn rfq_invoice(
        &self,
        scope: [u8; 32],
        asset: [u8; 32],
        amount: u64,
    ) -> Result<Invoice, Error> {
        if amount == 0 {
            return Err(Error::InvalidConfig("zero RFQ invoice"));
        }
        let note = DrgPool5Note::standard(asset, amount, self.owner_root(), draw_os_bytes()?);
        let order = self.order_input(note)?;
        let order_nf = pool5_nullifier(
            &order.sk_spend,
            &order.note.commitment(),
            pool5_input_index(order.leaf_idx, order.is_dummy),
            &scope,
        );
        Ok(Invoice { note, order_nf })
    }

    fn d12_inputs(
        &self,
        tree: &SparsePool5Tree,
        funding: Funding,
        order: Option<DrgPool5Note>,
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
            if let Some(invoice) = order {
                self.order_input(invoice)?
            } else {
                Pool5JoinSplitInput::dummy_from_os(
                    tree.depth(),
                    *sk,
                    self.guardian_policy_root,
                    funding.note.asset_id,
                )?
            },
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
        peer: Invoice,
        own: Invoice,
        side: usize,
        expiry: u64,
    ) -> Result<Draft, Error> {
        counterparty.verify()?;
        let pay = peer.note;
        let receive = own.note;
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
        let mut orders = [
            rfq::order(&pay.commitment(), &own.order_nf),
            rfq::order(&receive.commitment(), &peer.order_nf),
        ];
        orders.swap(0, side);
        let quote = rfq::quote(&scope, expiry, &orders)
            .ok_or(Error::InvalidConfig("invalid RFQ orders"))?;
        let mut pt = Zeroizing::new(Vec::with_capacity(41 + 2 * POOL5_NOTE_PREIMAGE_LEN));
        pt.extend_from_slice(BACKUP);
        pt.extend_from_slice(&quote);
        pt.push(side as u8);
        pt.extend_from_slice(&receive.preimage());
        pt.extend_from_slice(&notes[1].preimage());
        let me = self.descriptor();
        let backup = seal_note_discovery(&me.ek_1024, &me.dir_id, &pt)
            .and_then(|env| env.encode())
            .map_err(|e| Error::Passkey(format!("{e:?}")))?;
        let hash = pool5_joinsplit_memo_hash(&[&backup]);
        let witness = Pool5JoinSplitWitness {
            depth: tree.depth(),
            pool_root: tree.root(),
            pool_scope: scope,
            tx_asset_id: pay.asset_id,
            inputs: self.d12_inputs(tree, funding, Some(receive))?,
            out_note0: notes[0],
            out_note1: notes[1],
            relayer_terms: rfq::terms(&quote, hash),
        };
        let (stmt, _, _) = witness.build_statement_and_trace_in(Banked)?;
        let args = ExecutePool5JoinSplitArgs::from_public(&stmt, hash, 0);
        if rfq::capsule(&args) != Some(orders[side]) || args.nf0 == peer.order_nf {
            return Err(Error::InvalidConfig("RFQ order nullifier mismatch"));
        }
        Ok(Draft {
            witness,
            backup,
            review: Review {
                quote,
                scope,
                expiry,
                side,
                pay,
                receive,
                change,
                args,
            },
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
            inputs: self.d12_inputs(tree, funding, None)?,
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

impl DreggFiClientWallet {
    /// Use an authenticated successful exchange and trusted append tree.
    /// Returns incoming payment and change, including any zero change.
    pub fn recover_rfq(
        &self,
        scope: [u8; 32],
        tree: &SparsePool5Tree,
        expiry: u64,
        legs: &[ExecutePool5JoinSplitArgs; 2],
        first: u32,
        backup: &[u8],
    ) -> Result<[Funding; 2], Error> {
        let bad = || Error::InvalidConfig("wrong RFQ backup or append");
        let orders = [
            rfq::capsule(&legs[0]).ok_or_else(bad)?,
            rfq::capsule(&legs[1]).ok_or_else(bad)?,
        ];
        let quote = rfq::quote(&scope, expiry, &orders).ok_or_else(bad)?;
        let env = NoteDiscoveryEnvelope::decode(backup).map_err(|_| bad())?;
        let pt = self.custody.open_note_discovery(&env).map_err(|_| bad())?;
        if tree.depth() != 12
            || pt.len() != 41 + 2 * POOL5_NOTE_PREIMAGE_LEN
            || &pt[..8] != BACKUP
            || pt[8..40] != quote
            || pt[40] > 1
        {
            return Err(bad());
        }
        let side = usize::from(pt[40]);
        if pool5_joinsplit_memo_hash(&[backup]) != legs[side].memo_hash {
            return Err(bad());
        }
        let open = |raw: &[u8], leg: usize, change: bool| {
            let note =
                DrgPool5Note::from_preimage(raw.try_into().map_err(|_| bad())?).ok_or_else(bad)?;
            let cm = if change {
                legs[leg].cm_out1
            } else {
                legs[leg].cm_out0
            };
            let index = first
                .checked_add(2 * leg as u32 + u32::from(change))
                .ok_or_else(bad)?;
            let (path, _) = tree.opening(index).ok_or_else(bad)?;
            if !note.is_standard()
                || note.owner_root != self.owner_root()
                || note.commitment() != cm
                || quad_path_root(&cm, &path) != tree.root()
            {
                return Err(bad());
            }
            Ok(Funding { note, index })
        };
        let (payment, change) = pt[41..].split_at(POOL5_NOTE_PREIMAGE_LEN);
        Ok([open(payment, 1 - side, false)?, open(change, side, true)?])
    }
}

impl Draft {
    pub fn review(&self, slot: u64) -> Result<&Review, Error> {
        if slot > self.review.expiry {
            return Err(Error::InvalidConfig("expired RFQ"));
        }
        Ok(&self.review)
    }

    /// Retain each revision under its own review.args.memo_hash until the
    /// winning append is final. Replacement does not invalidate old proofs.
    pub fn backup(&self) -> &[u8] {
        &self.backup
    }

    /// Compare the entire local authorization and read back durable
    /// custody before releasing a proof. No peer data enters this step.
    pub fn approve(
        self,
        accepted: &Review,
        stored: &[u8],
        slot: u64,
        tier: SolanaSecurityTier,
    ) -> Result<ProvedSlab, Error> {
        if self.review(slot)? != accepted || stored != self.backup.as_slice() {
            return Err(Error::InvalidConfig("RFQ approval or backup mismatch"));
        }
        let entropy = Zeroizing::new(draw_os_bytes::<32>()?);
        let (stmt, _, proof) = prove_pool5_joinsplit_sbf(&self.witness, Banked, tier, &entropy)?;
        if Some(stmt) != rfq::statement(&accepted.scope, &accepted.quote, &accepted.args) {
            return Err(Error::InvalidConfig("RFQ statement drift"));
        }
        Ok(proof)
    }
}
