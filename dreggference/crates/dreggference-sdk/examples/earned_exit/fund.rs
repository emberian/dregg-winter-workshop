//! Payment receipt control. The fixture buyer authorizes two cumulative
//! units against recovered auction proceeds. No model or inference runs.
use super::{tier, Terms, QUOTE};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, ChainShieldedPool, DreggFiClientWallet};
use dreggference_wire::{
    pool5::pool5_nullifier,
    pool5_payword::{Pool5PayWordSettlePublic, ShieldedPayWordPayer, ShieldedPayWordVerifier},
};
use dsig_solana_wire::prover::ProvedSlab;
use std::{fs, io::Write, path::Path, time::Instant};

#[path = "../private_purchase/cold.rs"]
mod cold;
#[allow(dead_code)]
#[path = "../funded_inference/escrow.rs"]
pub(super) mod escrow;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const EARNED: u32 = 2;

fn root(n: u8) -> [u8; 32] {
    DreggFiClientWallet::from_webauthn_prf([n; 32], None)
        .expect("local wallet fixture")
        .descriptor()
        .owner_root
}

fn verify(terms: Terms, scope: [u8; 32], wire: &[u8]) -> Result<u32> {
    let mut verifier = ShieldedPayWordVerifier::new(terms, scope, EARNED)
        .map_err(|e| format!("voucher terms: {e:?}"))?;
    verifier
        .verify_wire_tick(wire)
        .map_err(|e| format!("voucher: {e:?}"))?;
    let tick = verifier.current_voucher().tick;
    if tick != EARNED {
        return Err("unexpected cumulative receipt".into());
    }
    Ok(tick)
}

/// Return the public pool for authenticated export by the producer. Only
/// the opening and highest verified receipt go in the worker's mailbox.
pub fn produce(worker_dir: &Path) -> Result<(ChainShieldedPool, [u8; 32], u64)> {
    use std::os::unix::fs::PermissionsExt;
    let meta = worker_dir.symlink_metadata()?;
    if !meta.is_dir()
        || meta.permissions().mode() & 0o077 != 0
        || fs::read_dir(worker_dir)?.next().is_some()
    {
        return Err("expected a fresh private worker directory".into());
    }
    let started = Instant::now();
    let (pool, delivery) = escrow::auction()?;
    let auction = started.elapsed();
    let mut payer = ShieldedPayWordPayer::new(
        draw_os_bytes().map_err(|e| format!("payment entropy: {e:?}"))?,
        pool.pool_scope(),
        5,
        2,
        500,
        escrow::worker_root()?,
        root(42),
    )
    .map_err(|e| format!("channel terms: {e:?}"))?;
    let terms = *payer.terms();
    let bank = escrow::fund(pool, delivery, terms)?;
    let leaf = bank.live_leaf(terms)?;
    let opening = bank.opening()?;
    let nf = pool5_nullifier(
        &terms.channel_key(&opening.secret),
        &leaf,
        opening.index.into(),
        &opening.scope,
    );
    cold::provision(worker_dir, opening, terms)?;
    let wire = payer
        .issue_tick(EARNED)
        .map_err(|e| format!("issue receipt: {e:?}"))?
        .to_wire_bytes();
    let earned = u64::from(verify(terms, bank.scope, &wire)?) * terms.unit_price;
    let mut receipt = fs::File::create_new(worker_dir.join("earned"))?;
    receipt.write_all(&wire)?;
    receipt.sync_all()?;
    fs::File::open(worker_dir)?.sync_all()?;
    eprintln!(
        "receipt fixture, auction and discovery {auction:?}, D12 funding and receipt {:?}",
        started.elapsed() - auction,
    );
    Ok((bank.into_funded_pool(), nf, earned))
}

/// Invoked in a fresh process after the producer exits. The cold helper
/// reconstructs the channel path, verifies the voucher and proves settlement.
pub fn prove(worker_dir: &Path) -> Result<()> {
    let started = Instant::now();
    let receipt = worker_dir.join("earned").symlink_metadata()?;
    if !receipt.is_file() || receipt.len() != 108 {
        return Err("expected one DTIK0001 receipt".into());
    }
    cold::prove(worker_dir)?;
    eprintln!("cold D12 receipt claim {:?}", started.elapsed());
    Ok(())
}

pub struct Claim {
    pub stmt: Pool5PayWordSettlePublic,
    pub proof: ProvedSlab,
    pub envelopes: Vec<Vec<u8>>,
}

pub fn parse(bytes: &[u8]) -> Result<Claim> {
    let escrow::Claim {
        stmt,
        proof,
        envelopes,
    } = cold::parse(bytes)?;
    Ok(Claim {
        stmt,
        proof,
        envelopes,
    })
}

#[test]
fn receipt_requires_exact_tick_channel_and_pool() {
    let mut payer =
        ShieldedPayWordPayer::new([1; 32], [2; 32], 5, 2, 500, [3; 32], [4; 32]).unwrap();
    let terms = *payer.terms();
    let first = payer.issue_tick(1).unwrap().to_wire_bytes();
    let mut second = payer.issue_tick(2).unwrap().to_wire_bytes();
    assert!(verify(terms, [2; 32], &first).is_err());
    assert_eq!(verify(terms, [2; 32], &second).unwrap(), 2);
    assert!(verify(terms, [5; 32], &second).is_err());
    let other = Terms {
        pay_root: [6; 32],
        ..terms
    };
    assert!(verify(other, [2; 32], &second).is_err());
    second[107] ^= 1;
    assert!(verify(terms, [2; 32], &second).is_err());
}
