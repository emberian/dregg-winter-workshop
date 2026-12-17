//! Re-admit a managed R1 buyer at the original funding pin and the locked
//! current head. The caller pins the market directory, terms and leaf and
//! binds the returned pin into its group. Workshop slot 450 is a fixture.
//! This checks local funding only. It grants no permission to release a tick.
use crate::paid_service::LiveLease;
use dreggference_sdk::dreggfi_router::{local_market::LocalMarket, WalletPublicDescriptor};
use dreggference_wire::{pool5::pool5_scope, pool5_payword::Pool5PayWordChannelTerms as Terms};
use std::{
    fs::{File, OpenOptions},
    io::Read,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};
use zeroize::Zeroizing;

type Word = [u8; 32];
const QUOTE: Word = [9; 32];

fn open(path: &Path) -> Result<File, String> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.nlink() != 1 {
        return Err("expected private R1 buyer file".into());
    }
    Ok(file)
}

fn take<const N: usize>(f: &mut File) -> Result<[u8; N], String> {
    let mut field = [0; N];
    f.read_exact(&mut field).map_err(|e| e.to_string())?;
    Ok(field)
}

fn end(f: &mut File) -> Result<(), String> {
    if f.read(&mut [0]).map_err(|e| e.to_string())? != 0 {
        return Err("trailing R1 opening or pin data".into());
    }
    Ok(())
}

pub fn check(outbox: &Path, terms: &Terms, scope: Word, leaf: Word) -> Result<Word, String> {
    let root = std::env::var_os("DREGG_MARKET_ROOT").ok_or("missing R1 market")?;
    check_at(Path::new(&root), outbox, terms, scope, leaf)
}

fn check_at(
    root: &Path,
    outbox: &Path,
    terms: &Terms,
    scope: Word,
    leaf: Word,
) -> Result<Word, String> {
    if scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || !matches!(terms.max_ticks, 1..=3 | 5)
        || terms.unit_price != 2
        || terms.expiry_slot != 500
        || leaf == [0; 32]
    {
        return Err("unexpected managed R1 terms".into());
    }
    let mut saved = open(&outbox.join("claim.pin"))?;
    let pin: Word = take(&mut saved)?;
    end(&mut saved)?;

    // Compare the SDK's PRIVPAY1 opening against independently supplied
    // terms. Derive path and funding position from the ordered ledger.
    let mut f = open(&outbox.join("opening"))?;
    if take::<8>(&mut f)? != *b"PRIVPAY1" {
        return Err("wrong R1 opening version".into());
    }
    let secret = Zeroizing::new(take::<32>(&mut f)?);
    let salt = Zeroizing::new(take::<24>(&mut f)?);
    let saved_scope: Word = take(&mut f)?;
    let index = u32::from_le_bytes(take(&mut f)?);
    let first = u32::from_le_bytes(take(&mut f)?);
    let funded_root: Word = take(&mut f)?;
    let pay_root: Word = take(&mut f)?;
    if saved_scope != scope || pay_root != terms.pay_root || *secret == [0; 32] {
        return Err("R1 opening differs from buyer authorization".into());
    }
    // private_purchase releases this lock before serve(). Never retain
    // it across a worker call, a child process or a voucher write.
    let market = LocalMarket::open(root)?;
    let funded = market.snapshot(pin)?;
    if funded.current_root() != funded_root
        || funded.tree().len() != first
        || index.checked_add(3) != Some(first)
    {
        return Err("wrong R1 funding checkpoint or channel position".into());
    }
    for pool in [&funded, market.pool().ok_or("empty R1 market")?] {
        let live = LiveLease::admit_local(
            pool,
            scope,
            QUOTE,
            index.into(),
            *terms,
            *secret,
            *salt,
            450,
        )?;
        if live.reservation_binding().2 != leaf {
            return Err("wrong funded R1 leaf".into());
        }
    }
    let (path, _) = funded.tree().opening(index).ok_or("missing R1 path")?;
    drop(market);
    for step in path {
        if take::<1>(&mut f)? != [step.position] {
            return Err("wrong R1 path position".into());
        }
        for sibling in step.siblings {
            if take::<32>(&mut f)? != sibling {
                return Err("wrong R1 path sibling".into());
            }
        }
    }
    for owner in [terms.payer_refund_owner_root, terms.payee_owner_root] {
        let wallet = WalletPublicDescriptor {
            pk_prf: take(&mut f)?,
            guardian_policy_root: take(&mut f)?,
            owner_root: take(&mut f)?,
            dir_id: take(&mut f)?,
            ek_1024: take(&mut f)?,
        };
        if wallet.owner_root != owner || wallet.verify().is_err() {
            return Err("wrong R1 wallet descriptor".into());
        }
    }
    end(&mut f)?;
    Ok(pin)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::dreggfi_router::{ChainDomain, ChainShieldedPool, DreggFiClientWallet};
    use dreggference_wire::pool5::DrgPool5Note;
    use std::fs;

    // Local funding-admission test only. Direct deposits stand in for the
    // three funding outputs. The managed purchase exercises the auction.
    #[test]
    fn requires_ordered_pin_and_exact_schedule_after_reopen() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let root = dir.join("market");
        let mut pool = ChainShieldedPool::new(
            ChainDomain::Solana {
                program_id: [1; 32],
                cluster_genesis: [2; 32],
                pool_id: [3; 32],
            },
            12,
        )
        .unwrap();
        let scope = pool.pool_scope();
        let wallet = |n| {
            DreggFiClientWallet::from_webauthn_prf([n; 32], None)
                .unwrap()
                .descriptor()
        };
        let buyer = wallet(42);
        let worker = wallet(43);
        let terms =
            Terms::open_registered(&[11; 32], 5, 2, 500, worker.owner_root, buyer.owner_root)
                .unwrap();
        let secret = [12; 32];
        let salt = [13; 24];
        let note = terms.channel_note(QUOTE, 10, &secret, salt);
        let leaf = note.commitment();
        pool.deposit_note(note).unwrap();
        let extra = |n| DrgPool5Note::standard(QUOTE, 1, buyer.owner_root, [n; 24]);
        pool.deposit_note(extra(14)).unwrap();
        pool.deposit_note(extra(15)).unwrap();
        let (_, pin) = pool.export_ledger().unwrap();
        let mut opening = b"PRIVPAY1".to_vec();
        opening.extend(secret);
        opening.extend(salt);
        opening.extend(scope);
        opening.extend(0u32.to_le_bytes());
        opening.extend(3u32.to_le_bytes());
        opening.extend(pool.current_root());
        opening.extend(terms.pay_root);
        for step in pool.tree().opening(0).unwrap().0 {
            opening.push(step.position);
            opening.extend(step.siblings.into_iter().flatten());
        }
        for w in [&buyer, &worker] {
            opening.extend(w.pk_prf);
            opening.extend(w.guardian_policy_root);
            opening.extend(w.owner_root);
            opening.extend(w.dir_id);
            opening.extend(w.ek_1024);
        }
        fs::write(dir.join("opening"), &opening).unwrap();
        fs::write(dir.join("claim.pin"), pin).unwrap();
        let check = |t: Terms| check_at(&root, dir, &t, scope, leaf);
        assert!(check(terms).is_err());
        assert_eq!(
            LocalMarket::open(&root)
                .unwrap()
                .commit(pool.clone())
                .unwrap(),
            pin
        );
        assert_eq!(check(terms), Ok(pin));
        assert!(check(Terms {
            max_ticks: 3,
            ..terms
        })
        .is_err());
        assert!(check(Terms {
            unit_price: 1,
            ..terms
        })
        .is_err());
        assert!(check_at(&root, dir, &terms, scope, [8; 32]).is_err());
        pool.deposit_note(extra(16)).unwrap();
        let later = LocalMarket::open(&root).unwrap().commit(pool).unwrap();
        assert_eq!(check(terms), Ok(pin));
        fs::write(dir.join("claim.pin"), later).unwrap();
        assert!(check(terms).is_err());
        fs::write(dir.join("claim.pin"), pin).unwrap();
        opening[8] ^= 1;
        fs::write(dir.join("opening"), opening).unwrap();
        assert!(check(terms).is_err());
    }
}
