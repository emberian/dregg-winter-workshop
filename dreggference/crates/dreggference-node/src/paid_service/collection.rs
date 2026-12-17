//! Private wallet-to-prover boundary. The caller authenticates the latest
//! scope, root, unspent status and slot. Keep witnesses and notes off the
//! status channel. The host still checks the proof and consumes the nullifier.

use super::LiveLease;
use dreggference_wire::{
    pool5::{DrgPool5Note, POOL5_QUAD_DEPTH},
    pool5_payword::{
        Pool5PayWordSettleWitness, ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    pool_spend::{quad_path_root, QuadStep},
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;

impl LiveLease {
    /// Admit an unexpired channel against the same ordered local D12 ledger
    /// that will verify collection. The caller authenticates the ledger head,
    /// deployment and clock. This does not assert external finality.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_local(
        pool: &dreggference_sdk::dreggfi_router::ChainShieldedPool,
        scope: [u8; 32],
        asset: [u8; 32],
        index: u64,
        terms: super::Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        slot: u64,
    ) -> Result<Self, String> {
        if pool.pool_scope() != scope || pool.depth() != POOL5_QUAD_DEPTH {
            return Err("wrong local funding pool".into());
        }
        Self::admit_confirmed(
            scope,
            asset,
            index,
            terms,
            secret,
            salt,
            |leaf, nf, amount| {
                if pool.leaf_commitment(index) != Some(leaf)
                    || pool.is_nullifier_spent(&nf)
                    || pool.vault_balance(&asset) < amount
                {
                    return Err("missing, spent or underfunded local lease".into());
                }
                Ok(slot)
            },
        )
        .map(|(lease, _)| lease)
    }

    /// Cold timeout recovery never grants a service handle. Slot, membership,
    /// vault backing and nullifier status come from the same bank callback.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn timeout_confirmed(
        scope: [u8; 32],
        asset: [u8; 32],
        index: u64,
        terms: super::Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        binding: [u8; 32],
        check: impl FnOnce([u8; 32], [u8; 32], u64) -> Result<u64, String>,
    ) -> Result<(Pool5PayWordSettleWitness, u64), String> {
        let lease = Self::checked_opening(scope, asset, index, terms, secret, salt, check)?;
        let slot = lease.observed_slot;
        let root = quad_path_root(&lease.leaf, path);
        let witness = lease.timeout_witness(slot, root, index, path, custody, guardian, binding)?;
        Ok((witness, slot))
    }

    /// Use the latest cumulative DTIK0001 independently pinned by the payee.
    /// Draw a fresh salt for a new payout and retain it across retries of that
    /// payout. The route may replace the binding after sealing its envelopes.
    #[allow(clippy::too_many_arguments)]
    pub fn collection_witness(
        &self,
        frame: &[u8],
        root: [u8; 32],
        index: u64,
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        payee_salt: [u8; 24],
        binding: [u8; 32],
    ) -> Result<Pool5PayWordSettleWitness, String> {
        if payee_salt == [0; 24] || payee_salt == self.salt {
            return Err("fresh payout salt required".into());
        }
        let mut verifier = ShieldedPayWordVerifier::new(
            self.terms,
            self.scope,
            POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32,
        )
        .map_err(|_| "invalid channel")?;
        verifier
            .verify_wire_tick(frame)
            .map_err(|_| "invalid cumulative payment")?;
        let voucher = verifier.current_voucher();
        self.witness(
            root,
            index,
            path,
            custody,
            guardian,
            payee_salt,
            binding,
            voucher.tick.into(),
            voucher.preimage,
        )
    }

    /// The payer needs no worker frame to recover an expired reservation.
    /// Timeout and collection consume the same leaf. Reconcile before retry.
    #[allow(clippy::too_many_arguments)]
    pub fn timeout_witness(
        &self,
        slot: u64,
        root: [u8; 32],
        index: u64,
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        binding: [u8; 32],
    ) -> Result<Pool5PayWordSettleWitness, String> {
        if slot < self.terms.expiry_slot || slot < self.observed_slot {
            return Err("timeout unavailable at this slot".into());
        }
        // The payee output is disabled at k=0.
        self.witness(
            root,
            index,
            path,
            custody,
            guardian,
            [0; 24],
            binding,
            0,
            self.terms.pay_root,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn witness(
        &self,
        root: [u8; 32],
        index: u64,
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        payee_salt: [u8; 24],
        binding: [u8; 32],
        k: u64,
        tick_preimage: [u8; 32],
    ) -> Result<Pool5PayWordSettleWitness, String> {
        if index != self.index
            || index >= 1u64 << (2 * POOL5_QUAD_DEPTH)
            || path.len() != POOL5_QUAD_DEPTH
            || path
                .iter()
                .enumerate()
                .any(|(level, step)| step.position != ((index >> (2 * level)) & 3) as u8)
            || quad_path_root(&self.leaf, path) != root
        {
            return Err("wrong funded leaf, index or path".into());
        }
        let owner = if k == 0 {
            self.terms.payer_refund_owner_root
        } else {
            self.terms.payee_owner_root
        };
        if custody.owner_root(&guardian) != owner {
            return Err("wrong settlement authority".into());
        }
        let deposit_amt = self
            .terms
            .max_ticks
            .checked_mul(self.terms.unit_price)
            .ok_or("invalid reservation")?;
        Ok(Pool5PayWordSettleWitness {
            depth: POOL5_QUAD_DEPTH,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: root,
            pool_scope: self.scope,
            asset_id: self.asset,
            deposit_amt,
            salt_in: self.salt,
            leaf_idx: index,
            chan_secret: self.secret,
            terms: self.terms,
            path: path.to_vec(),
            k,
            tick_preimage,
            payee_salt,
            auth_sk: *custody.sk_spend(),
            auth_guardian_policy_root: guardian,
            binding,
        })
    }

    /// Private [worker proceeds, buyer refund] for recipient memo construction.
    /// Suppressed zero leaves must not receive an envelope. The refund salt is
    /// always the original private channel salt, including timeout.
    pub fn settlement_notes(
        &self,
        w: &Pool5PayWordSettleWitness,
    ) -> Result<[Option<DrgPool5Note>; 2], String> {
        if w.pool_scope != self.scope
            || w.asset_id != self.asset
            || w.terms != self.terms
            || w.leaf_idx != self.index
            || w.salt_in != self.salt
            || w.chan_secret != self.secret
            || w.k > self.terms.max_ticks
            || self.terms.max_ticks.checked_mul(self.terms.unit_price) != Some(w.deposit_amt)
        {
            return Err("settlement does not belong to this lease".into());
        }
        let paid = w.k * self.terms.unit_price;
        let refund = w.deposit_amt - paid;
        Ok([
            (paid != 0).then(|| {
                self.terms
                    .payee_proceeds_note(self.asset, paid, w.payee_salt)
            }),
            (refund != 0).then(|| self.terms.payer_refund_note(self.asset, refund, self.salt)),
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::{pool5::SparsePool5Tree, pool5_payword::ShieldedPayWordPayer};

    #[test]
    fn lease_witness_matches_circuit_and_rejects_substitution() {
        let buyer = FaceIdPrfCustody::from_prf_secret([11; 32]).unwrap();
        let worker = FaceIdPrfCustody::from_prf_secret([12; 32]).unwrap();
        let guardian = [9; 32];
        let mut payer = ShieldedPayWordPayer::new(
            [13; 32],
            [14; 32],
            5,
            2,
            500,
            worker.owner_root(&guardian),
            buyer.owner_root(&[0; 32]),
        )
        .unwrap();
        let terms = *payer.terms();
        let leaf = terms
            .channel_note([15; 32], 10, &[16; 32], [17; 24])
            .commitment();
        let lease = LiveLease {
            index: 1,
            observed_slot: 400,
            scope: [14; 32],
            leaf,
            asset: [15; 32],
            secret: [16; 32],
            salt: [17; 24],
            terms,
        };
        let mut tree = SparsePool5Tree::new(12).unwrap();
        tree.insert(leaf).unwrap();
        tree.insert(leaf).unwrap();
        let (path, root) = tree.opening(1).unwrap();
        let frame = payer.issue_tick(3).unwrap().to_wire_bytes();
        let collect = |wire: &[u8], r, idx, p: &[QuadStep], who: &FaceIdPrfCustody, g, s| {
            lease.collection_witness(wire, r, idx, p, who, g, s, [0; 32])
        };
        let salt = [18; 24];
        let witness = collect(&frame, root, 1, &path, &worker, guardian, salt).unwrap();
        let (claim, _) = witness.build_statement_and_trace().unwrap();
        let notes = lease.settlement_notes(&witness).unwrap();
        assert_eq!(notes.map(|n| n.unwrap().amount), [6, 4]);
        assert_eq!(
            notes.map(|n| n.unwrap().commitment()),
            [claim.payee_proceeds_cm, claim.payer_refund_cm]
        );
        assert!(collect(
            &frame,
            root,
            0,
            &tree.opening(0).unwrap().0,
            &worker,
            guardian,
            salt
        )
        .is_err());
        assert!(collect(&frame, [0; 32], 1, &path, &worker, guardian, salt).is_err());
        let mut changed = path.clone();
        changed[0].position |= 4;
        assert!(collect(&frame, root, 1, &changed, &worker, guardian, salt).is_err());
        assert!(collect(&frame, root, 1, &path, &buyer, guardian, salt).is_err());
        assert!(collect(&frame, root, 1, &path, &worker, [0; 32], salt).is_err());
        assert!(collect(&frame, root, 1, &path, &worker, guardian, lease.salt).is_err());
        let mut bad = frame;
        bad[107] ^= 1;
        assert!(collect(&bad, root, 1, &path, &worker, guardian, salt).is_err());
        let timeout = |slot, who: &FaceIdPrfCustody| {
            lease.timeout_witness(slot, root, 1, &path, who, [0; 32], [0; 32])
        };
        assert!(timeout(499, &buyer).is_err());
        assert!(timeout(500, &worker).is_err());
        let idle = timeout(500, &buyer).unwrap();
        assert_eq!(idle.build_statement_and_trace().unwrap().0.nf, claim.nf);
        assert_eq!(
            lease
                .settlement_notes(&idle)
                .unwrap()
                .map(|n| n.map(|x| x.amount)),
            [None, Some(10)]
        );
        let full = payer.issue_tick(5).unwrap().to_wire_bytes();
        let done = collect(&full, root, 1, &path, &worker, guardian, salt).unwrap();
        assert_eq!(
            lease
                .settlement_notes(&done)
                .unwrap()
                .map(|n| n.map(|x| x.amount)),
            [Some(10), None]
        );
    }
}

impl super::PaidWorker<'_> {
    /// Prepare an independently collectible claim from the durable worker tip
    /// and a fresh unspent observation. Hold this worker's journal lock until
    /// publication. Retain the payee salt and package path across retries.
    ///
    /// The initial proof and ciphertexts are randomized. On retry verify the
    /// saved job against the same private claim, never regenerate it. The
    /// downstream driver must still reconcile any broadcasts before submitting.
    /// `retained` keeps the proceeds with a retained exit ticket (`118`).
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_claim(
        &self,
        observed: &crate::inference_funding::CollectionLease,
        expected_tick: u32,
        response_digest: [u8; 32],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        payee_salt: [u8; 24],
        route: crate::chain::payword::Route,
        recipients: [Option<&dreggference_sdk::dreggfi_router::WalletPublicDescriptor>; 2],
        first_index: u64,
        tier: dsig_solana_wire::pcs::SolanaSecurityTier,
        output: &std::path::Path,
        retained: Option<crate::chain::payword::Ledger>,
    ) -> Result<super::SettlementPackage, String> {
        let (lease, root, path) = observed.claim_inputs(route)?;
        self.check_claim(lease, expected_tick, response_digest)?;
        let frame = self.paid_frame().ok_or("no verified payment")?;
        let witness = lease.collection_witness(
            &frame.to_wire_bytes(),
            root,
            lease.index,
            path,
            custody,
            guardian,
            payee_salt,
            [0; 32],
        )?;
        let notes = lease.settlement_notes(&witness)?;
        for (i, note) in notes.iter().enumerate() {
            if let Some(note) = note {
                let descriptor = recipients[i].ok_or("missing delivery key")?;
                if descriptor.owner_root != note.owner_root || descriptor.verify().is_err() {
                    return Err("wrong delivery key".into());
                }
            }
        }
        if output
            .try_exists()
            .map_err(|_| "cannot inspect claim destination")?
        {
            let package = super::SettlementPackage::load(output)?;
            package
                .job
                .verify_claim(&witness, route, tier)
                .map_err(|_| "saved claim differs from worker payment")?;
            return Ok(package);
        }
        let package = lease.prepare_job(route, &witness, recipients, first_index, tier, retained)?;
        package.save_new(output)?;
        Ok(package)
    }
}
