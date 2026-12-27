// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private market presentation. Both steps read the same profile, request, document and wallet
//! entropy. The first returns the challenge for the holder and caches the prepared witness state;
//! the second consumes that state (or rebuilds it on a direct finish call) and emits an `SQAD2`
//! admission.
use std::cell::RefCell;
use std::sync::Arc;

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mldsa65_dovetail::KeyData;
use zeroize::{Zeroize, Zeroizing};
use crate::bushel_host::digest50;
use crate::standard_vc::{self, Credential, Format, HolderMessage, Pending, Profile, Request};
use crate::wire::WireReader;

pub const TAG: &[u8; 8] = b"SSQVCJ01";
pub const SCOPED: &[u8; 8] = b"SSQVCJ02";
const PENDING_CACHE_TAG: &[u8] = b"solana2-prover/vc-pending/v1";

struct CachedPending {
    trade: bool,
    prefix_digest: [u8; 50],
    prefix_len: usize,
    pending: Pending<'static>,
    rng: XofRng,
    tier: BinZkProfile,
    issuer: Option<(Arc<KeyData>, Zeroizing<Vec<u8>>)>,
}

thread_local! {
    static PENDING_CACHE: RefCell<Option<CachedPending>> = const { RefCell::new(None) };
}

fn standard_admission_bytes(kind: u8, scope_tag: [u8; 32], bus_port_commit: [u8; 32], proof: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(5 + 1 + 64 + 4 + proof.len() + 1);
    out.extend_from_slice(b"SQAD2");
    out.push(kind);
    out.extend_from_slice(&scope_tag);
    out.extend_from_slice(&bus_port_commit);
    out.extend_from_slice(&(proof.len() as u32).to_le_bytes());
    out.extend_from_slice(proof);
    out.push(0);
    out
}

fn parse_prefix(
    r: &mut WireReader<'_>,
    trade: bool,
) -> Result<(Pending<'static>, XofRng, BinZkProfile, Option<(Arc<KeyData>, Zeroizing<Vec<u8>>)>), Box<dyn std::error::Error>> {
    let seed = Zeroizing::new(r.arr::<32>()?);
    if *seed == [0; 32] { return Err("missing presentation entropy".into()); }
    let profile = Profile::get_wire(r)?;
    let request = Request::get_wire(r)?;
    if trade != (request.scope == [0; 32]) { return Err("trade and scoped presentation requests require different scopes".into()); }
    let tier = BinZkProfile::from_id(r.u8()?).ok_or("unknown proof tier")?;
    let mut credential = Credential {
        doc: r.blob(1 << 14)?.to_vec(),
        signature: r.arr()?,
        disclosures: [r.blob(4096)?.to_vec(), r.blob(4096)?.to_vec()],
    };
    let issuer = match r.flag() {
        Ok(true) => {
            let key = match r.blob(4096).ok().and_then(KeyData::new) {
                Some(k) => k,
                None => { credential.zeroize_secrets(); return Err("invalid ML-DSA-65 issuer key".into()); }
            };
            let sig = match r.blob(4096) {
                Ok(b) => Zeroizing::new(b.to_vec()),
                Err(e) => { credential.zeroize_secrets(); return Err(e.into()); }
            };
            Some((key, sig))
        }
        Ok(false) => None,
        Err(e) => { credential.zeroize_secrets(); return Err(e.into()); }
    };
    let mut rng = XofRng::from_seed(*seed);
    let pending = Pending::new_owned(profile, request, credential, &mut rng)
        .map_err(|e| format!("Credential presentation: {e:?}"))?;
    Ok((pending, rng, tier, issuer))
}

fn read(bytes: &[u8], trade: bool) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let mut r = WireReader::new(bytes)?;
    let step = r.u8()?;
    if step == 2 {
        r.end()?;
        PENDING_CACHE.with(|c| { *c.borrow_mut() = None; });
        return Ok(Vec::new());
    }
    let finish = match step {
        0 => false,
        1 => true,
        _ => return Err("unknown presentation step".into()),
    };
    let error = |e| format!("Credential presentation: {e:?}");
    if !finish {
        PENDING_CACHE.with(|c| { *c.borrow_mut() = None; });
        let (pending, rng, tier, issuer) = parse_prefix(&mut r, trade)?;
        r.end()?;
        let challenge = pending.challenge().to_vec();
        let prefix = &bytes[1..];
        let entry = CachedPending {
            trade,
            prefix_digest: digest50(PENDING_CACHE_TAG, &[prefix]),
            prefix_len: prefix.len(),
            pending,
            rng,
            tier,
            issuer,
        };
        PENDING_CACHE.with(|c| { *c.borrow_mut() = Some(entry); });
        return Ok(challenge);
    }

    let cached = PENDING_CACHE.with(|c| c.borrow_mut().take());
    let (pending, mut rng, tier, issuer, mut tail) = match cached {
        Some(entry)
            if entry.trade == trade
                && bytes.len() > 1 + entry.prefix_len
                && digest50(PENDING_CACHE_TAG, &[&bytes[1..1 + entry.prefix_len]]) == entry.prefix_digest =>
        {
            (entry.pending, entry.rng, entry.tier, entry.issuer, WireReader::new(&bytes[1 + entry.prefix_len..])?)
        }
        _ => {
            let (pending, rng, tier, issuer) = parse_prefix(&mut r, trade)?;
            (pending, rng, tier, issuer, r)
        }
    };

    let mut holder = HolderMessage::get_wire(&mut tail)?;
    let sig = Zeroizing::new(tail.arr::<64>()?);
    if let Err(e) = tail.end() {
        if let HolderMessage::DcApiSdJwt { signed, .. } = &mut holder { signed.zeroize(); }
        return Err(e.into());
    }
    // Pending checks the scope after converting a raw SD-JWT binding
    // to its private form. The raw JWT never goes into the admission.

    let format = pending.profile().format;
    let (profile, request) = (pending.profile().clone(), pending.request().clone());

    let admission = if let Some((key, issuer_sig)) = issuer {
        // SVP3 hides the issuer signature challenge even when the venue asks for a scoped tag.
        let p = pending.prove_dovetail_blind(&key, &issuer_sig, holder, &sig, tier, &mut rng).map_err(error)?;
        standard_vc::verify_dovetail_blind(&profile, &key, &request, tier, &p).map_err(error)?;
        standard_admission_bytes(3, p.scope_tag, p.bus_port_commit, &p.to_bytes())
    } else {
        let p = pending.prove(holder, &sig, tier, &mut rng).map_err(error)?;
        standard_vc::verify(&profile, &request, tier, &p).map_err(error)?;
        let kind = match format { Format::SdJwt => 1, Format::Mdl => 2 };
        standard_admission_bytes(kind, p.scope_tag, p.bus_port_commit, &p.to_bytes())
    };
    Ok(admission)
}

pub fn answer(bytes: &[u8], trade: bool) -> Result<Vec<u8>, String> {
    read(bytes, trade).map_err(|e| e.to_string())
}
