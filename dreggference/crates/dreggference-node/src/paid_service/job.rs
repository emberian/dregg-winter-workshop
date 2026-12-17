//! Move private settlement inputs into a public, retryable proof and its
//! encrypted output deliveries. Persist before the first signed packet.
use super::LiveLease;
use crate::chain::payword::{Job, Ledger, Route};
use dreggference_sdk::dreggfi_router::{
    seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, WalletPublicDescriptor,
};
use dreggference_wire::{
    pool5::DrgPool5Note, pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash, pool5_payword::Pool5PayWordSettleWitness,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use serde::{Deserialize, Serialize};
use std::{
    fs::File,
    io::{Read, Write},
    path::Path,
};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SettlementPackage {
    pub job: Job,
    pub envelopes: Vec<Vec<u8>>,
}

fn digest(envelopes: &[Vec<u8>]) -> [u8; 32] {
    pool5_joinsplit_memo_hash(&envelopes.iter().map(Vec::as_slice).collect::<Vec<_>>())
}

impl LiveLease {
    /// Route and recipient descriptors come from the local agreement. For
    /// single-output proofs the discovery hint uses the expected append slot.
    ///
    /// With `retained`, the collection keeps the worker's proceeds shielded
    /// with a retained exit ticket (`118`): the route's recipient becomes the
    /// ticket of this channel, and a sponsor submits the job only once the
    /// ticket's operator has approved it ([`Job::approve_retain`]).
    pub fn prepare_job(
        &self,
        route: Route,
        witness: &Pool5PayWordSettleWitness,
        recipients: [Option<&WalletPublicDescriptor>; 2],
        first_index: u64,
        tier: SolanaSecurityTier,
        retained: Option<Ledger>,
    ) -> Result<SettlementPackage, String> {
        SettlementPackage::prepare(
            route,
            witness,
            self.settlement_notes(witness)?,
            recipients,
            first_index,
            tier,
            retained,
        )
    }
}

impl SettlementPackage {
    /// For cold payer recovery the observer returns only a timeout witness.
    /// Reopening an expired leaf must never yield a new service capability.
    pub fn timeout(
        route: Route,
        witness: &Pool5PayWordSettleWitness,
        payer: &WalletPublicDescriptor,
        first_index: u64,
        tier: SolanaSecurityTier,
    ) -> Result<Self, String> {
        if witness.k != 0 {
            return Err("expected a timeout witness".into());
        }
        let note =
            witness
                .terms
                .payer_refund_note(witness.asset_id, witness.deposit_amt, witness.salt_in);
        Self::prepare(
            route,
            witness,
            [None, Some(note)],
            [None, Some(payer)],
            first_index,
            tier,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare(
        route: Route,
        witness: &Pool5PayWordSettleWitness,
        notes: [Option<DrgPool5Note>; 2],
        recipients: [Option<&WalletPublicDescriptor>; 2],
        first_index: u64,
        tier: SolanaSecurityTier,
        retained: Option<Ledger>,
    ) -> Result<Self, String> {
        let scope = &witness.pool_scope;
        let mut envelopes = Vec::new();
        for (i, note) in notes.iter().enumerate() {
            let Some(note) = note else { continue };
            if first_index
                .checked_add(envelopes.len() as u64)
                .is_none_or(|idx| idx >= 1 << 24)
            {
                return Err("no room for settlement outputs".into());
            }
            let owner = recipients[i].ok_or("missing settlement recipient")?;
            owner.verify().map_err(|_| "invalid settlement recipient")?;
            if owner.owner_root != note.owner_root {
                return Err("wrong settlement recipient".into());
            }
            let frame = if let [Some(a), Some(b)] = notes {
                seal_dreggfi_joinsplit_memo(owner, scope, &[a, b], TREE_POOL5_L1, i as u8)
            } else {
                seal_dreggfi_discovery_memo(
                    &owner.ek_1024,
                    &owner.dir_id,
                    scope,
                    note,
                    first_index,
                    &[],
                )
            };
            envelopes.push(frame.map_err(|_| "cannot seal PayWord output")?);
        }
        if envelopes.is_empty() {
            return Err("empty settlement".into());
        }
        let route = route
            .bind_delivery(digest(&envelopes))
            .map_err(|e| e.to_string())?;
        let job = match retained {
            Some(ledger) => Job::prove_retain(route, witness, tier, ledger),
            None => Job::prove(route, witness, tier),
        }
        .map_err(|e| e.to_string())?;
        Ok(Self { job, envelopes })
    }

    pub fn save_new(&self, path: &Path) -> Result<(), String> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
        // Large proof arrays otherwise generate a file write for each
        // integer and comma. Surface any buffered error before publishing.
        {
            let mut out = std::io::BufWriter::with_capacity(64 * 1024, &mut temp);
            serde_json::to_writer(&mut out, self).map_err(|e| e.to_string())?;
            out.flush().map_err(|e| e.to_string())?;
        }
        temp.as_file().sync_all().map_err(|e| e.to_string())?;
        temp.persist_noclobber(path)
            .map_err(|e| e.error.to_string())?;
        File::open(dir)
            .and_then(|d| d.sync_all())
            .map_err(|e| e.to_string())
    }

    /// Reject substitution of encrypted deliveries. Independently verify the
    /// deployment, proof and transaction before signing via the job driver.
    pub fn load(path: &Path) -> Result<Self, String> {
        let mut bytes = Vec::new();
        const LIMIT: u64 = 4 << 20;
        File::open(path)
            .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
            .map_err(|e| e.to_string())?;
        Self::parse(&bytes)
    }

    /// [`SettlementPackage::load`] for bytes received from the worker.
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > 4 << 20 {
            return Err("oversized settlement package".into());
        }
        let package: Self =
            serde_json::from_slice(bytes).map_err(|_| "invalid settlement package")?;
        if !(1..=2).contains(&package.envelopes.len())
            || digest(&package.envelopes) != package.job.memo_hash()
        {
            return Err("changed settlement envelopes".into());
        }
        Ok(package)
    }
}

#[test]
#[ignore = "depth-12 collection proof and independent wallet scans"]
fn offline_collection_reopens_for_both_wallets() {
    use dreggference_sdk::dreggfi_router::DreggFiClientWallet;
    use dreggference_wire::{
        pool5::{pool5_scope, SparsePool5Tree},
        pool5_payword::ShieldedPayWordPayer,
    };
    use panzk_passkey::prf_custody::FaceIdPrfCustody;
    let route = Route {
        program: [4; 32],
        pool_id: [3; 32],
        verifier: [5; 32],
        vk: [6; 32],
        recipient: [7; 32],
        recipient_token: None,
        memo_hash: [0; 32],
    };
    let scope = pool5_scope(&route.program, &[9; 32], &route.pool_id);
    let wallets =
        [11, 12].map(|seed| DreggFiClientWallet::from_webauthn_prf([seed; 32], None).unwrap());
    let [worker, buyer] = wallets.each_ref().map(|w| w.descriptor());
    let custody = FaceIdPrfCustody::from_prf_secret([11; 32]).unwrap();
    let mut payer = ShieldedPayWordPayer::new(
        [13; 32],
        scope,
        5,
        2,
        500,
        worker.owner_root,
        buyer.owner_root,
    )
    .unwrap();
    let terms = *payer.terms();
    let (asset, secret, salt) = ([15; 32], [16; 32], [17; 24]);
    let leaf = terms.channel_note(asset, 10, &secret, salt).commitment();
    let mut tree = SparsePool5Tree::new(12).unwrap();
    let (index, root) = tree.insert(leaf).unwrap();
    let lease = LiveLease {
        index: index.into(),
        observed_slot: 400,
        scope,
        leaf,
        asset,
        secret,
        salt,
        terms,
    };
    let frame = payer.issue_tick(3).unwrap().to_wire_bytes();
    let w = lease
        .collection_witness(
            &frame,
            root,
            index.into(),
            &tree.opening(index).unwrap().0,
            &custody,
            [0; 32],
            [18; 24],
            [0; 32],
        )
        .unwrap();
    let package = lease
        .prepare_job(
            route,
            &w,
            [Some(&worker), Some(&buyer)],
            1,
            SolanaSecurityTier::Everyday80,
            None,
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("collection.json");
    package.save_new(&path).unwrap();
    drop(package);
    let reopened = SettlementPackage::load(&path).unwrap();
    let tier = SolanaSecurityTier::Everyday80;
    reopened.job.verify_claim(&w, route, tier).unwrap();
    let mut pinned = reopened.job.route();
    reopened.job.verify_claim(&w, pinned, tier).unwrap();
    pinned.memo_hash[0] ^= 1;
    assert!(reopened.job.verify_claim(&w, pinned, tier).is_err());
    let statement = w.build_statement_and_trace().unwrap().0;
    let cms = [statement.payee_proceeds_cm, statement.payer_refund_cm];
    tree.insert(cms[0]).unwrap();
    let (_, out_root) = tree.insert(cms[1]).unwrap();
    let envelopes = &reopened.envelopes;
    for (i, wallet) in wallets.iter().enumerate() {
        let found = wallet
            .scan_joinsplit_memos(
                &scope,
                TREE_POOL5_L1,
                &out_root,
                1,
                &cms,
                [&tree.opening(1).unwrap().0, &tree.opening(2).unwrap().0],
                &reopened.job.memo_hash(),
                [&envelopes[0], &envelopes[1]],
            )
            .unwrap();
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].commitment, cms[i]);
        assert_eq!(found[0].note.amount, [6, 4][i]);
    }
}
