//! Private single-lease workshop format. No buyer spending key or PayWord seed.
//! A fresh provider process gets only this directory and its own fixture PRF.
use super::{
    escrow::{Claim, Opening},
    QUOTE,
};
use dreggference_sdk::dreggfi_router::WalletPublicDescriptor;
use dreggference_wire::{
    pool5_payword::{Pool5PayWordChannelTerms as Terms, Pool5PayWordSettlePublic},
    pool_spend::{quad_path_root, QuadStep},
};
use dsig_solana_wire::prover::ProvedSlab;
use std::{
    fs,
    io::{Read, Write},
    path::Path,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn take<const N: usize>(src: &mut impl Read) -> Result<[u8; N]> {
    let mut b = [0; N];
    src.read_exact(&mut b)?;
    Ok(b)
}
fn wallet(src: &mut impl Read) -> Result<WalletPublicDescriptor> {
    let w = WalletPublicDescriptor {
        pk_prf: take(src)?,
        guardian_policy_root: take(src)?,
        owner_root: take(src)?,
        dir_id: take(src)?,
        ek_1024: take(src)?,
    };
    w.verify().map_err(|_| "invalid descriptor")?;
    Ok(w)
}
pub fn provision(dir: &Path, o: Opening, terms: Terms) -> Result<()> {
    let mut f = fs::File::create_new(dir.join("opening"))?;
    f.write_all(b"PRIVPAY1")?;
    for part in [
        &o.secret[..],
        &o.salt,
        &o.scope,
        &o.index.to_le_bytes(),
        &o.first.to_le_bytes(),
        &o.root,
        &terms.pay_root,
    ] {
        f.write_all(part)?;
    }
    assert_eq!(o.path.len(), 12);
    for s in o.path {
        f.write_all(&[s.position])?;
        for h in s.siblings {
            f.write_all(&h)?;
        }
    }
    for w in [o.buyer, o.worker] {
        for b in [
            &w.pk_prf[..],
            &w.guardian_policy_root,
            &w.owner_root,
            &w.dir_id,
            &w.ek_1024,
        ] {
            f.write_all(b)?;
        }
    }
    f.sync_all()?;
    fs::File::open(dir)?.sync_all()?;
    eprintln!("provider opening {} B", f.metadata()?.len());
    Ok(())
}
/// Keep the deployed fixture encoding. Capacity, rate and expiry must
/// come from the independently retained order and are bound by its leaf.
pub fn read_opening(
    dir: &Path,
    max_ticks: u64,
    unit_price: u64,
    expiry_slot: u64,
) -> Result<(Opening, Terms)> {
    let mut f = fs::File::open(dir.join("opening"))?;
    if &take::<8>(&mut f)? != b"PRIVPAY1" {
        return Err("wrong version".into());
    }
    let secret = take(&mut f)?;
    let salt = take(&mut f)?;
    let scope = take(&mut f)?;
    let index = u32::from_le_bytes(take(&mut f)?);
    let first = u32::from_le_bytes(take(&mut f)?);
    let root = take(&mut f)?;
    let pay_root = take(&mut f)?;
    let mut path = Vec::new();
    for i in 0..12 {
        let position = take::<1>(&mut f)?[0];
        if position != ((index >> (2 * i)) & 3) as u8 {
            return Err("wrong path".into());
        }
        path.push(QuadStep {
            position,
            siblings: [take(&mut f)?, take(&mut f)?, take(&mut f)?],
        });
    }
    let buyer = wallet(&mut f)?;
    let worker = wallet(&mut f)?;
    if f.read(&mut [0])? != 0 {
        return Err("wrong opening".into());
    }
    let terms = Terms {
        max_ticks,
        unit_price,
        expiry_slot,
        pay_root,
        payee_owner_root: worker.owner_root,
        payer_refund_owner_root: buyer.owner_root,
    };
    let reserved = terms
        .registered_amount()
        .map_err(|_| "invalid provisioned terms")?;
    let leaf = terms
        .channel_note(QUOTE, reserved, &secret, salt)
        .commitment();
    if quad_path_root(&leaf, &path) != root {
        return Err("missing channel".into());
    }
    let o = Opening {
        secret,
        salt,
        scope,
        index,
        first,
        root,
        path,
        buyer,
        worker,
    };
    Ok((o, terms))
}

pub fn write_claim(claim: Claim, mut out: impl Write) -> Result<()> {
    let Claim {
        stmt: s,
        proof: p,
        envelopes,
    } = claim;
    for b in [
        &s.pool_root[..],
        &s.pool_scope,
        &s.nf,
        &s.payee_proceeds_cm,
        &s.payer_refund_cm,
        &s.expiry_slot.to_le_bytes(),
        &s.settle_mode.to_le_bytes(),
        &s.binding,
        &p.vk_digest,
        &p.statements_root,
        &p.batch_count.to_le_bytes(),
        &[p.security_tier],
    ] {
        out.write_all(b)?;
    }
    if envelopes.len() != output_count(&s)? {
        return Err("inconsistent delivery count".into());
    }
    for b in std::iter::once(p.proof_bytes).chain(envelopes) {
        out.write_all(&u32::try_from(b.len())?.to_le_bytes())?;
        out.write_all(&b)?;
    }
    Ok(())
}
fn output_count(s: &Pool5PayWordSettlePublic) -> Result<usize> {
    let n = usize::from(s.payee_proceeds_cm != [0; 32]) + usize::from(s.payer_refund_cm != [0; 32]);
    if n == 0 {
        return Err("empty settlement".into());
    }
    Ok(n)
}

pub fn parse(mut src: &[u8]) -> Result<Claim> {
    let stmt = Pool5PayWordSettlePublic {
        pool_root: take(&mut src)?,
        pool_scope: take(&mut src)?,
        nf: take(&mut src)?,
        payee_proceeds_cm: take(&mut src)?,
        payer_refund_cm: take(&mut src)?,
        expiry_slot: u64::from_le_bytes(take(&mut src)?),
        settle_mode: u64::from_le_bytes(take(&mut src)?),
        binding: take(&mut src)?,
    };
    let vk_digest = take(&mut src)?;
    let statements_root = take(&mut src)?;
    let batch_count = u16::from_le_bytes(take(&mut src)?);
    let security_tier = take::<1>(&mut src)?[0];
    let mut field = || -> Result<Vec<u8>> {
        let n = u32::from_le_bytes(take(&mut src)?) as usize;
        let (b, next) = src.split_at_checked(n).ok_or("short claim")?;
        src = next;
        Ok(b.to_vec())
    };
    let proof = ProvedSlab {
        proof_bytes: field()?,
        vk_digest,
        statements_root,
        batch_count,
        security_tier,
    };
    let envelopes = (0..output_count(&stmt)?)
        .map(|_| field())
        .collect::<Result<Vec<_>>>()?;
    if !src.is_empty() {
        return Err("trailing claim".into());
    }
    Ok(Claim {
        stmt,
        proof,
        envelopes,
    })
}
