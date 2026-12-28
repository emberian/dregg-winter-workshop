// SPDX-License-Identifier: AGPL-3.0-or-later
//! Erasure-free adaptive lattice threshold IBE (`pqtr-c1`, `panzk_zkvm::solana_squared::lattice_tibe`)
//! for unbounded Solana² mempool batches.
//!
//! Replaces 5.4 MB/seat `.reg` directories (256-batch limit + `GetSlotColumns` round-trip) with:
//! - ONE compact [`TibeMasterPkConfig`] in [`NetworkManifest::tibe_master_pk`] (`31,297 B` at
//!   `P_R4096*`, **0 `.reg` files on disk**);
//! - Unbounded `(instance, epoch, seq, batch_id)` batch identities up to `2^36` releases;
//! - **0 pre-trade `GetSlotColumns` round-trip** ([`TibeSender::seal_offline`]);
//! - Stake-weighted seating ([`Seating::by_stake`], `14c40ca9b5`);
//! - Durable post-lock `Lock`-before-`ω` -> `WCert` -> `Echo` quorum -> `ζ` extraction with pool
//!   share erasure and attributable off-polynomial blame;
//! - Deterministic FO-reopening [`TibeKeyPart`] with at most one `PostedKey` per batch on voids
//!   (`FalseVoid` refusal) and exact void-reserve accounting (`LatticeTibeMempool.lean`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dsig_solana_wire::bridge_vault::Handoff;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Lane, Payload, SealedOrder, SlotRules, slot_ticket};
use panzk_zkvm::solana_squared::lattice_tibe::{
    C1Params, CertifiedOmega, CombinedKey, DealerPoolPackage, Hash32, Hasher, IdentityKey,
    MasterPubKey, MasterSeatShare, Mpk, PoolSampler, PoolShare, PreShare, RelShare, RingCtx,
    ShamirCtx, TibeBatchId, TibeKeyPart, TibeProfile, TibeSetup, build_key_part, certify_omega,
    check_key_part, combine_zeta, dealer_deal_pool, encrypt_with_seed, order_aad, order_binding,
    public_epoch_seeds, receive_pool_share_weighted, run_epoch_dkg_weighted,
};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::slot_encrypt::blind::batch_id;
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{Unsealed, blind_fee_message};
use crate::config::{NetworkManifest, decode_hex_exact, write_private};
use crate::slots::{Asks, Payer, Seating, slot_fees};
use crate::wire::{BinReader, BinWriter};

/// Compact master public key stored directly in `NetworkManifest::tibe_master_pk` (**0 `.reg` files**).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TibeMasterPkConfig {
    /// Profile name (`"p-r4096-n4"`, `"p-r4096-n7"`, `"p-r4096"`, `"p-r4096-n2000"`, or `"d256-test"`).
    pub profile: String,
    /// Stake-weighted seat allocation (`Seating::by_stake` or `Seating::each`).
    pub seating: Seating,
    /// Self-describing [`MasterPubKey::to_bytes`] in hex (`31,297 B` for `P_R4096*`).
    pub mpk_hex: String,
    /// 32-byte [`MasterPubKey::digest`] pinned by wallets and `prover-wasm` (`SSQTIBE1`).
    pub mpk_digest_hex: String,
}

impl TibeMasterPkConfig {
    pub fn parsed_profile(&self) -> Result<TibeProfile, String> {
        TibeProfile::from_name(&self.profile).ok_or_else(|| format!("unknown tibe profile {}", self.profile))
    }

    pub fn master_pk(&self) -> Result<MasterPubKey, String> {
        let raw = hex::decode(self.mpk_hex.trim()).map_err(|e| format!("tibe_master_pk.mpk_hex: {e}"))?;
        let mpk = MasterPubKey::from_bytes(&raw).ok_or("tibe_master_pk.mpk_hex: malformed MasterPubKey")?;
        let want_profile = self.parsed_profile()?;
        if mpk.profile != want_profile {
            return Err("tibe_master_pk: profile tag disagrees with manifest profile".into());
        }
        let want_digest = decode_hex_exact::<32>("tibe_master_pk.mpk_digest_hex", &self.mpk_digest_hex)?;
        if mpk.digest() != want_digest {
            return Err("tibe_master_pk: digest does not match MasterPubKey".into());
        }
        Ok(mpk)
    }
}

/// Expanded committee TIBE context loaded strictly from `NetworkManifest::tibe_master_pk` (**0 disk reads**).
pub struct TibeKeys {
    pub config: TibeMasterPkConfig,
    pub setup: TibeSetup,
    pub ring: RingCtx,
    pub shamir: ShamirCtx,
    pub mpk: Mpk,
    pub roster: Handoff,
    pub seating: Seating,
    pub sampler: PoolSampler,
}

/// Per-member private TIBE key material (`keys_dir/tibe-seat-<member>.key`, `0600`).
#[derive(Clone, Debug)]
pub struct TibeMemberSecret {
    pub member: u32,
    pub profile: TibeProfile,
    pub mpk_digest: Hash32,
    pub seat_shares: Vec<MasterSeatShare>,
    pub prep_seed: Hash32,
    /// Pairwise erasure-free dealing roots `K_{member -> seat}` for every seat `0..N`.
    pub pairwise_out: Vec<Hash32>,
    /// Pairwise dealing roots `K_{dealer_member -> own_seat}` indexed `[dealer_member][local_seat_idx]`.
    pub pairwise_in: Vec<Vec<Hash32>>,
}

impl TibeMemberSecret {
    pub fn file(keys_dir: &Path, member: u32) -> PathBuf {
        keys_dir.join(format!("tibe-seat-{member}.key"))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let params = self.profile.params();
        let mut w = BinWriter::new();
        w.u8(self.profile as u8);
        w.u32(self.member);
        w.fixed(&self.mpk_digest);
        w.fixed(&self.prep_seed);
        w.u32(self.seat_shares.len() as u32);
        for s in &self.seat_shares {
            w.bytes(&s.to_bytes(&params));
        }
        w.u32(self.pairwise_out.len() as u32);
        for k in &self.pairwise_out {
            w.fixed(k);
        }
        w.u32(self.pairwise_in.len() as u32);
        for dealer_row in &self.pairwise_in {
            w.u32(dealer_row.len() as u32);
            for k in dealer_row {
                w.fixed(k);
            }
        }
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(bytes);
        let profile = TibeProfile::from_tag(r.u8()?)?;
        let params = profile.params();
        let member = r.u32()?;
        let mpk_digest: Hash32 = r.fixed()?;
        let prep_seed: Hash32 = r.fixed()?;
        let n_shares = r.u32().filter(|&n| n <= 2048)? as usize;
        let mut seat_shares = Vec::with_capacity(n_shares);
        for _ in 0..n_shares {
            let raw = r.vec(1 << 20)?;
            seat_shares.push(MasterSeatShare::from_bytes(&params, &raw)?);
        }
        let n_out = r.u32().filter(|&n| n <= 2048)? as usize;
        let mut pairwise_out = Vec::with_capacity(n_out);
        for _ in 0..n_out {
            pairwise_out.push(r.fixed()?);
        }
        let n_dealers = r.u32().filter(|&n| n <= 2048)? as usize;
        let mut pairwise_in = Vec::with_capacity(n_dealers);
        for _ in 0..n_dealers {
            let n_local = r.u32().filter(|&n| n <= 2048)? as usize;
            let mut row = Vec::with_capacity(n_local);
            for _ in 0..n_local {
                row.push(r.fixed()?);
            }
            pairwise_in.push(row);
        }
        r.is_empty().then_some(Self {
            member,
            profile,
            mpk_digest,
            seat_shares,
            prep_seed,
            pairwise_out,
            pairwise_in,
        })
    }

    pub fn load_for(keys: &TibeKeys, member: u32, path: &Path) -> Result<Self, String> {
        let raw = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let s = Self::from_bytes(&raw).ok_or_else(|| format!("{}: malformed TIBE member secret", path.display()))?;
        if s.member != member || s.profile != keys.setup.params.profile || s.mpk_digest != keys.mpk.digest {
            return Err(format!("{}: TIBE secret does not match this member or network manifest", path.display()));
        }
        let want_seats = keys.seating.of(member);
        // A dealer addresses every seat. Each recipient needs one root per
        // local seat from each dealer, even when members have different weights.
        if member as usize >= keys.seating.seats.len()
            || s.pairwise_out.len() != keys.setup.n
            || s.pairwise_in.len() != keys.seating.seats.len()
            || s.pairwise_in.iter().any(|row| row.len() != want_seats.len())
            || s.seat_shares.len() != want_seats.len()
            || !s.seat_shares.iter().zip(want_seats).all(|(sh, idx)| sh.seat == idx as usize)
        {
            return Err(format!("{}: TIBE secret seats do not match manifest seating", path.display()));
        }
        Ok(s)
    }

    /// Deal one fresh erasure-free Gaussian pool package for `pool` (zero randomness erasure needed, `Lemma X`).
    pub fn deal_pool(&self, keys: &TibeKeys, pool: u64) -> DealerPoolPackage {
        dealer_deal_pool(
            &keys.setup,
            &keys.ring,
            &keys.shamir,
            &keys.sampler,
            pool,
            self.member as usize,
            &self.prep_seed,
            &self.pairwise_out,
        )
    }

    /// Open committed DEM envelopes from `>= prep_min_qualified()` dealers and aggregate each owned seat's [`PoolShare`].
    pub fn receive_pool(
        &self,
        keys: &TibeKeys,
        pool: u64,
        packages: &[DealerPoolPackage],
    ) -> Result<Vec<(usize, PoolShare)>, String> {
        let mut out = Vec::with_capacity(self.seat_shares.len());
        for (local_idx, master_share) in self.seat_shares.iter().enumerate() {
            let mut refs = Vec::with_capacity(packages.len());
            for pkg in packages {
                let pw = *self
                    .pairwise_in
                    .get(pkg.dealer)
                    .and_then(|row| row.get(local_idx))
                    .ok_or_else(|| format!("missing pairwise root from dealer {}", pkg.dealer))?;
                let weight = keys.seating.seats.get(pkg.dealer).copied().unwrap_or(0) as usize;
                refs.push((pkg, pw, weight));
            }
            let ps = receive_pool_share_weighted(&keys.setup, &keys.ring, pool, master_share.seat, &refs)
                .map_err(|e| format!("tibe prep pool {pool} seat {}: {e:?}", master_share.seat))?;
            out.push((master_share.seat, ps));
        }
        Ok(out)
    }
}

/// Deterministic pairwise root between dealer member `dealer` and recipient seat `seat`, derived
/// during epoch keygen from the epoch seed and roster secrets (zero `.reg` files on disk).
fn pairwise_root(roster: &Handoff, master_seed: &Hash32, dealer: usize, seat: usize) -> Hash32 {
    Hasher::new(b"ssq/c1v2/pairwise-root")
        .hash(&roster.instance)
        .u64(roster.epoch)
        .hash(&roster.members_root)
        .hash(master_seed)
        .u64(dealer as u64)
        .u64(seat as u64)
        .finish()
}

/// Generate one compact `tibe_master_pk` + per-member `tibe-seat-<m>.key` files (`0600`) with **0 `.reg` files**.
pub fn keygen(
    roster: &Handoff,
    seating: &Seating,
    secrets: &[[u8; 32]],
    seed: Hash32,
    profile_override: Option<TibeProfile>,
    keys_dir: &Path,
) -> Result<TibeMasterPkConfig, String> {
    let n_seats: usize = seating.seats.iter().sum::<u32>() as usize;
    let threshold = seating.threshold as usize;
    if seating.seats.len() != roster.committee_size as usize || secrets.len() != roster.committee_size as usize {
        return Err("tibe keygen: roster/seating/secrets length mismatch".into());
    }
    let f = n_seats.checked_sub(threshold).ok_or("tibe keygen: threshold > seats")?;
    let profile = match profile_override {
        Some(p) => p,
        None => TibeProfile::for_committee(n_seats, f)
            .ok_or_else(|| format!("tibe keygen: no profile covers n={n_seats}, f={f}"))?,
    };
    let params = profile.params();
    let setup = TibeSetup::from_seating(params, n_seats, threshold)
        .map_err(|e| format!("tibe setup: {e:?}"))?;
    let ring = RingCtx::new(params);
    let shamir = ShamirCtx::new(params.q, setup.n);
    let sampler = PoolSampler::new(&params);
    let (rho_a, rho_t) = public_epoch_seeds(&roster.instance, roster.epoch, &roster.members_root);

    let dealer_seeds: Vec<(usize, usize, Hash32)> = secrets
        .iter()
        .enumerate()
        .map(|(m, sec)| {
            let s = Hasher::new(b"ssq/c1v2/member-dkg")
                .hash(&roster.instance)
                .u64(roster.epoch)
                .u64(m as u64)
                .hash(sec)
                .hash(&seed)
                .finish();
            (m, seating.seats[m] as usize, s)
        })
        .collect();
    let dkg = run_epoch_dkg_weighted(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dealer_seeds)
        .map_err(|e| format!("tibe dkg: {e:?}"))?;
    let mpk_digest = dkg.mpk.digest();
    let m_count = secrets.len();

    std::fs::create_dir_all(keys_dir).map_err(|e| format!("{}: {e}", keys_dir.display()))?;
    for m in 0..m_count {
        let range = seating.of(m as u32);
        let seat_shares: Vec<MasterSeatShare> = range
            .clone()
            .map(|seat| dkg.seat_shares[seat as usize].clone())
            .collect();
        let prep_seed = Hasher::new(b"ssq/c1v2/member-prep")
            .hash(&roster.instance)
            .u64(roster.epoch)
            .u64(m as u64)
            .hash(&secrets[m])
            .hash(&seed)
            .finish();
        let pairwise_out: Vec<Hash32> = (0..n_seats)
            .map(|seat| pairwise_root(roster, &seed, m, seat))
            .collect();
        let pairwise_in: Vec<Vec<Hash32>> = (0..m_count)
            .map(|dealer| {
                range
                    .clone()
                    .map(|seat| pairwise_root(roster, &seed, dealer, seat as usize))
                    .collect()
            })
            .collect();
        let member_secret = TibeMemberSecret {
            member: m as u32,
            profile,
            mpk_digest,
            seat_shares,
            prep_seed,
            pairwise_out,
            pairwise_in,
        };
        write_private(&TibeMemberSecret::file(keys_dir, m as u32), &member_secret.to_bytes())?;
    }

    Ok(TibeMasterPkConfig {
        profile: profile.as_str().into(),
        seating: seating.clone(),
        mpk_hex: hex::encode(dkg.mpk.to_bytes()),
        mpk_digest_hex: hex::encode(mpk_digest),
    })
}

/// Load [`TibeKeys`] purely from `NetworkManifest::tibe_master_pk` (**0 `.reg` files, 0 disk reads**).
pub fn load(m: &NetworkManifest) -> Result<Option<Arc<TibeKeys>>, String> {
    static LOADED: Mutex<BTreeMap<Hash32, Arc<TibeKeys>>> = Mutex::new(BTreeMap::new());
    let Some(cfg) = &m.tibe_master_pk else { return Ok(None) };
    let roster = m.handoff()?;
    let id = Hasher::new(b"ssq/c1v2/loaded-cache")
        .bytes(&serde_json::to_vec(cfg).map_err(|e| e.to_string())?)
        .bytes(&roster.to_bytes())
        .finish();
    let mut cache = LOADED.lock().map_err(|e| e.to_string())?;
    if let Some(k) = cache.get(&id) {
        return Ok(Some(k.clone()));
    }
    let mpk_raw = cfg.master_pk()?;
    let n_seats: usize = cfg.seating.seats.iter().sum::<u32>() as usize;
    if cfg.seating.seats.len() != roster.committee_size as usize
        || cfg.seating.threshold == 0
        || cfg.seating.threshold as usize > n_seats
    {
        return Err("tibe_master_pk: invalid seating".into());
    }
    let params = mpk_raw.profile.params();
    let setup = TibeSetup::from_seating(params, n_seats, cfg.seating.threshold as usize)
        .map_err(|e| format!("tibe setup: {e:?}"))?;
    let ring = RingCtx::new(params);
    let shamir = ShamirCtx::new(params.q, setup.n);
    let mpk = Mpk::new(&ring, mpk_raw);
    let sampler = PoolSampler::new(&params);
    let keys = Arc::new(TibeKeys {
        config: cfg.clone(),
        setup,
        ring,
        shamir,
        mpk,
        roster,
        seating: cfg.seating.clone(),
        sampler,
    });
    cache.insert(id, keys.clone());
    Ok(Some(keys))
}

impl TibeKeys {
    pub fn batch_tibe_id(b: &BlindBatch) -> TibeBatchId {
        TibeBatchId {
            instance: b.lane.instance,
            epoch: b.lane.epoch,
            seq: b.lane.seq,
            batch_id: batch_id(&b.lane, &b.prev),
        }
    }

    pub fn lane_tibe_id(lane: &Lane, anchor: &Digest) -> TibeBatchId {
        TibeBatchId {
            instance: lane.instance,
            epoch: lane.epoch,
            seq: lane.seq,
            batch_id: batch_id(lane, anchor),
        }
    }

    pub fn params(&self) -> &C1Params {
        &self.setup.params
    }

    /// Unbounded slot rules (`pairs = u32::MAX`, zero 256-batch cap!).
    pub fn rules(&self) -> SlotRules {
        SlotRules {
            overhead: self.setup.params.ciphertext_overhead() + 32,
            pairs: u32::MAX,
        }
    }

    /// Byte budget of the single `PostedKey` per batch carried only when a batch contains void orders.
    pub fn key_set(&self) -> usize {
        self.setup.posted_key_budget_bytes()
    }

    pub fn hall_bytes(&self, goods: usize) -> usize {
        self.setup.params.ciphertext_overhead()
            + 32
            + 1
            + panzk_unimodular_clearing::ticket::sealed_len(goods)
    }

    /// Lightweight metadata for clients (no `.reg` columns or Merkle paths needed).
    pub fn metadata_json(&self, lane: &Lane, prev: &Digest, pair: u32) -> Value {
        json!({
            "mode": "lattice_tibe",
            "profile": self.config.profile,
            "lane_hex": hex::encode(lane.bytes()),
            "anchor_hex": hex::encode(prev),
            "pair": pair,
            "unbounded": true,
            "mpk_digest_hex": self.config.mpk_digest_hex,
            "key_set_bytes": self.key_set(),
            "seats": self.setup.n,
            "threshold": self.setup.threshold,
        })
    }

    pub fn certify_omega(
        &self,
        b: &BlindBatch,
        pool: u64,
        shares: &[PreShare],
        salt: &Hash32,
    ) -> Result<CertifiedOmega, String> {
        let id = Self::batch_tibe_id(b).to_identity_bytes();
        certify_omega(&self.setup, &self.shamir, pool, &id, shares, salt)
            .map_err(|e| format!("tibe certify_omega: {e:?}"))
    }

    pub fn combine_zeta(
        &self,
        b: &BlindBatch,
        pool: u64,
        w: &panzk_zkvm::solana_squared::lattice_tibe::Poly,
        shares: &[RelShare],
        salt: &Hash32,
    ) -> Result<CombinedKey, String> {
        let id = Self::batch_tibe_id(b).to_identity_bytes();
        combine_zeta(&self.setup, &self.ring, &self.shamir, &self.mpk, pool, &id, w, shares, salt)
            .map_err(|e| format!("tibe combine_zeta: {e:?}"))
    }

    pub fn part(&self, b: &BlindBatch, key: &IdentityKey) -> Result<TibeKeyPart, String> {
        let id = Self::batch_tibe_id(b).to_identity_bytes();
        let orders_owned: Vec<(u32, &[u8], [u8; 36])> = b
            .slotted()
            .map(|o| (o.ticket, o.ciphertext.as_slice(), order_aad(o.ticket, &o.payer)))
            .collect();
        let orders: Vec<(u32, &[u8], &[u8])> = orders_owned
            .iter()
            .map(|(tk, ct, aad)| (*tk, *ct, aad.as_slice()))
            .collect();
        build_key_part(&self.ring, &self.mpk, &self.setup.key_bounds(), &id, key, &orders)
            .map_err(|e| format!("tibe build_key_part: {e:?}"))
    }

    pub fn read(&self, b: &BlindBatch, part: &TibeKeyPart) -> Result<Vec<Unsealed>, String> {
        let id = Self::batch_tibe_id(b).to_identity_bytes();
        let orders_vec: Vec<&SealedOrder> = b.slotted().collect();
        let orders_owned: Vec<(u32, &[u8], [u8; 36])> = orders_vec
            .iter()
            .map(|o| (o.ticket, o.ciphertext.as_slice(), order_aad(o.ticket, &o.payer)))
            .collect();
        let orders: Vec<(u32, &[u8], &[u8])> = orders_owned
            .iter()
            .map(|(tk, ct, aad)| (*tk, *ct, aad.as_slice()))
            .collect();
        let opened = check_key_part(
            &self.ring,
            &self.mpk,
            &self.setup.key_bounds(),
            &id,
            self.key_set(),
            &orders,
            part,
        )
        .map_err(|e| format!("tibe key part invalid: {e:?}"))?;
        let mut out = Vec::with_capacity(orders_vec.len());
        for (o, (_tk, pt_opt)) in orders_vec.into_iter().zip(opened) {
            match pt_opt {
                None => out.push(Unsealed { order: o.clone(), void: true, holds: None }),
                Some(raw) => {
                    let want_bind = order_binding(&id, o.ticket, &o.payer);
                    let holds = raw
                        .strip_prefix(&want_bind[..])
                        .and_then(Payload::from_bytes);
                    out.push(Unsealed { order: o.clone(), void: false, holds });
                }
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Wire codecs & signed committee messages for Prep / ω / Echo / ζ
// ---------------------------------------------------------------------------

pub fn encode_prep_package(pkg: &DealerPoolPackage) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(pkg.dealer as u32);
    w.u64(pkg.pool);
    w.u32(pkg.key_commits.len() as u32);
    for c in &pkg.key_commits {
        w.fixed(c);
    }
    w.u32(pkg.envelopes.len() as u32);
    for e in &pkg.envelopes {
        w.bytes(e);
    }
    w.finish()
}

pub fn decode_prep_package(bytes: &[u8]) -> Option<DealerPoolPackage> {
    let mut r = BinReader::new(bytes);
    let dealer = r.u32()? as usize;
    let pool = r.u64()?;
    let nc = r.u32().filter(|&n| n <= 2048)? as usize;
    let mut key_commits = Vec::with_capacity(nc);
    for _ in 0..nc {
        key_commits.push(r.fixed()?);
    }
    let ne = r.u32().filter(|&n| n <= 2048)? as usize;
    let mut envelopes = Vec::with_capacity(ne);
    for _ in 0..ne {
        envelopes.push(r.vec(2 << 20)?);
    }
    r.is_empty().then_some(DealerPoolPackage { dealer, pool, key_commits, envelopes })
}

pub fn encode_prep_bundle(pkgs: &[DealerPoolPackage]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(pkgs.len() as u32);
    for p in pkgs {
        w.bytes(&encode_prep_package(p));
    }
    w.finish()
}

pub fn decode_prep_bundle(bytes: &[u8]) -> Option<Vec<DealerPoolPackage>> {
    let mut r = BinReader::new(bytes);
    let n = r.u32().filter(|&n| n <= 2048)? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let raw = r.vec(16 << 20)?;
        out.push(decode_prep_package(&raw)?);
    }
    r.is_empty().then_some(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedOmega {
    pub member: u32,
    pub seq: u64,
    pub pool: u64,
    pub batch_root: Digest,
    pub shares: Vec<PreShare>,
    pub signature: [u8; 64],
}

impl SignedOmega {
    pub fn digest(member: u32, seq: u64, pool: u64, batch_root: &Digest, params: &C1Params, shares: &[PreShare]) -> Digest {
        let mut raw = Vec::new();
        raw.extend_from_slice(&(shares.len() as u32).to_le_bytes());
        for s in shares {
            let sb = s.to_bytes(params);
            raw.extend_from_slice(&(sb.len() as u32).to_le_bytes());
            raw.extend_from_slice(&sb);
        }
        dsig_field::keccak::digest50_framed(
            b"solana-squared.tibe-omega/v1",
            &[&member.to_le_bytes(), &seq.to_le_bytes(), &pool.to_le_bytes(), batch_root, &raw],
        )
    }

    pub fn sign(key: &SigningKey, member: u32, seq: u64, pool: u64, batch_root: Digest, params: &C1Params, shares: Vec<PreShare>) -> Self {
        let d = Self::digest(member, seq, pool, &batch_root, params, &shares);
        let signature = key.sign(&d).to_bytes();
        Self { member, seq, pool, batch_root, shares, signature }
    }

    pub fn verify(&self, roster: &[[u8; 32]], seating: &Seating, params: &C1Params) -> bool {
        let Some(pk) = roster.get(self.member as usize) else { return false };
        let mut seen_seats = BTreeSet::new();
        if self.shares.is_empty()
            || !self.shares.iter().all(|s| {
                s.pool == self.pool
                    && seating.holder(s.seat as u32) == Some(self.member)
                    && seen_seats.insert(s.seat)
            })
        {
            return false;
        }
        let d = Self::digest(self.member, self.seq, self.pool, &self.batch_root, params, &self.shares);
        signed_by(pk, &d, &self.signature)
    }

    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.member);
        w.u64(self.seq);
        w.u64(self.pool);
        w.fixed(&self.batch_root);
        w.u32(self.shares.len() as u32);
        for s in &self.shares {
            w.bytes(&s.to_bytes(params));
        }
        w.fixed(&self.signature);
        w.finish()
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(bytes);
        let member = r.u32()?;
        let seq = r.u64()?;
        let pool = r.u64()?;
        let batch_root: Digest = r.fixed()?;
        let n = r.u32().filter(|&n| n <= 2048)? as usize;
        let mut shares = Vec::with_capacity(n);
        for _ in 0..n {
            let raw = r.vec(1 << 20)?;
            shares.push(PreShare::from_bytes(params, &raw)?);
        }
        let signature: [u8; 64] = r.fixed()?;
        r.is_empty().then_some(Self { member, seq, pool, batch_root, shares, signature })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedEcho {
    pub member: u32,
    pub seq: u64,
    pub pool: u64,
    pub batch_root: Digest,
    pub w_digest: Hash32,
    pub signature: [u8; 64],
}

impl SignedEcho {
    pub fn digest(member: u32, seq: u64, pool: u64, batch_root: &Digest, w_digest: &Hash32) -> Digest {
        dsig_field::keccak::digest50_framed(
            b"solana-squared.tibe-echo/v1",
            &[&member.to_le_bytes(), &seq.to_le_bytes(), &pool.to_le_bytes(), batch_root, w_digest],
        )
    }

    pub fn sign(key: &SigningKey, member: u32, seq: u64, pool: u64, batch_root: Digest, w_digest: Hash32) -> Self {
        let d = Self::digest(member, seq, pool, &batch_root, &w_digest);
        let signature = key.sign(&d).to_bytes();
        Self { member, seq, pool, batch_root, w_digest, signature }
    }

    pub fn verify(&self, roster: &[[u8; 32]]) -> bool {
        let Some(pk) = roster.get(self.member as usize) else { return false };
        let d = Self::digest(self.member, self.seq, self.pool, &self.batch_root, &self.w_digest);
        signed_by(pk, &d, &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.member);
        w.u64(self.seq);
        w.u64(self.pool);
        w.fixed(&self.batch_root);
        w.fixed(&self.w_digest);
        w.fixed(&self.signature);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(bytes);
        let of = Self {
            member: r.u32()?,
            seq: r.u64()?,
            pool: r.u64()?,
            batch_root: r.fixed()?,
            w_digest: r.fixed()?,
            signature: r.fixed()?,
        };
        r.is_empty().then_some(of)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedZeta {
    pub member: u32,
    pub seq: u64,
    pub pool: u64,
    pub batch_root: Digest,
    pub w_digest: Hash32,
    pub shares: Vec<RelShare>,
    pub signature: [u8; 64],
}

impl SignedZeta {
    pub fn digest(member: u32, seq: u64, pool: u64, batch_root: &Digest, w_digest: &Hash32, params: &C1Params, shares: &[RelShare]) -> Digest {
        let mut raw = Vec::new();
        raw.extend_from_slice(&(shares.len() as u32).to_le_bytes());
        for s in shares {
            let sb = s.to_bytes(params);
            raw.extend_from_slice(&(sb.len() as u32).to_le_bytes());
            raw.extend_from_slice(&sb);
        }
        dsig_field::keccak::digest50_framed(
            b"solana-squared.tibe-zeta/v1",
            &[&member.to_le_bytes(), &seq.to_le_bytes(), &pool.to_le_bytes(), batch_root, w_digest, &raw],
        )
    }

    pub fn sign(key: &SigningKey, member: u32, seq: u64, pool: u64, batch_root: Digest, w_digest: Hash32, params: &C1Params, shares: Vec<RelShare>) -> Self {
        let d = Self::digest(member, seq, pool, &batch_root, &w_digest, params, &shares);
        let signature = key.sign(&d).to_bytes();
        Self { member, seq, pool, batch_root, w_digest, shares, signature }
    }

    pub fn verify(&self, roster: &[[u8; 32]], seating: &Seating, params: &C1Params) -> bool {
        let Some(pk) = roster.get(self.member as usize) else { return false };
        let mut seen_seats = BTreeSet::new();
        if self.shares.is_empty()
            || !self.shares.iter().all(|s| {
                s.pool == self.pool
                    && s.w_digest == self.w_digest
                    && seating.holder(s.seat as u32) == Some(self.member)
                    && seen_seats.insert(s.seat)
            })
        {
            return false;
        }
        let d = Self::digest(self.member, self.seq, self.pool, &self.batch_root, &self.w_digest, params, &self.shares);
        signed_by(pk, &d, &self.signature)
    }

    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.member);
        w.u64(self.seq);
        w.u64(self.pool);
        w.fixed(&self.batch_root);
        w.fixed(&self.w_digest);
        w.u32(self.shares.len() as u32);
        for s in &self.shares {
            w.bytes(&s.to_bytes(params));
        }
        w.fixed(&self.signature);
        w.finish()
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(bytes);
        let member = r.u32()?;
        let seq = r.u64()?;
        let pool = r.u64()?;
        let batch_root: Digest = r.fixed()?;
        let w_digest: Hash32 = r.fixed()?;
        let n = r.u32().filter(|&n| n <= 2048)? as usize;
        let mut shares = Vec::with_capacity(n);
        for _ in 0..n {
            let raw = r.vec(1 << 20)?;
            shares.push(RelShare::from_bytes(params, &raw)?);
        }
        let signature: [u8; 64] = r.fixed()?;
        r.is_empty().then_some(Self { member, seq, pool, batch_root, w_digest, shares, signature })
    }
}

pub fn encode_w_cert(params: &C1Params, omegas: &[SignedOmega]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(omegas.len() as u32);
    for o in omegas {
        w.bytes(&o.to_bytes(params));
    }
    w.finish()
}

pub fn decode_w_cert(params: &C1Params, bytes: &[u8]) -> Option<Vec<SignedOmega>> {
    let mut r = BinReader::new(bytes);
    let n = r.u32().filter(|&n| n <= 2048)? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let raw = r.vec(4 << 20)?;
        out.push(SignedOmega::from_bytes(params, &raw)?);
    }
    r.is_empty().then_some(out)
}

pub fn encode_echo_cert(echoes: &[SignedEcho]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(echoes.len() as u32);
    for e in echoes {
        w.bytes(&e.to_bytes());
    }
    w.finish()
}

pub fn decode_echo_cert(bytes: &[u8]) -> Option<Vec<SignedEcho>> {
    let mut r = BinReader::new(bytes);
    let n = r.u32().filter(|&n| n <= 2048)? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let raw = r.vec(1 << 16)?;
        out.push(SignedEcho::from_bytes(&raw)?);
    }
    r.is_empty().then_some(out)
}

// ---------------------------------------------------------------------------
// Zero-round-trip offline client sealer (`TibeSender`, 0 `GetSlotColumns` calls!)
// ---------------------------------------------------------------------------

/// Offline TIBE order sealer: needs ONLY `NetworkManifest::tibe_master_pk` and `(lane, anchor)`.
/// Zero `GetSlotColumns` round-trip, zero `.reg` files, zero 256-batch limit.
pub struct TibeSender {
    pub keys: Arc<TibeKeys>,
}

impl TibeSender {
    pub fn new(m: &NetworkManifest) -> Result<Self, String> {
        let keys = load(m)?.ok_or("this network has no tibe_master_pk")?;
        Ok(Self { keys })
    }

    /// Seal `plaintext` completely offline for `(lane, anchor)` with fresh 32-byte `tape`.
    pub fn seal_offline(
        &self,
        lane: Lane,
        anchor: &Digest,
        payer: &[u8; 32],
        plaintext: &[u8],
        tape: [u8; 32],
    ) -> Result<(Lane, u32, Vec<u8>), String> {
        if (lane.instance, lane.epoch) != (self.keys.roster.instance, self.keys.roster.epoch) {
            return Err("lane is of another instance or epoch".into());
        }
        let ticket = slot_ticket(&lane, anchor, payer);
        let id = TibeKeys::lane_tibe_id(&lane, anchor).to_identity_bytes();
        let bind = order_binding(&id, ticket, payer);
        let mut framed = Vec::with_capacity(32 + plaintext.len());
        framed.extend_from_slice(&bind);
        framed.extend_from_slice(plaintext);
        let aad = order_aad(ticket, payer);
        let ct = encrypt_with_seed(&self.keys.ring, &self.keys.mpk, &id, &framed, &aad, tape);
        Ok((lane, ticket, ct.to_bytes()))
    }

    /// Wrap an offline-sealed ciphertext into a signed [`SealedOrder`] with dual fee + void-reserve signatures.
    pub fn order(
        &self,
        inst: &Root,
        by: &Payer<'_>,
        asks: &Asks,
        (lane, ticket, ciphertext): (Lane, u32, Vec<u8>),
    ) -> Result<SealedOrder, String> {
        let payer = by.key.verifying_key().to_bytes();
        let key_set = self.keys.key_set() as u64;
        let fees = slot_fees(&asks.prices, key_set, ciphertext.len(), asks.bits, asks.tip)
            .ok_or("an amount")?;
        let [fee, void] = fees.map(|n| {
            blind_fee_message(inst, by.account, &payer, &by.commitment, by.nonce, by.slot, &ciphertext, n)
        });
        let sign = |m: &[u8]| by.key.sign(m).to_bytes();
        let (fee_signature, void_signature) = (sign(&fee), sign(&void));
        let mut o = SealedOrder {
            ticket,
            payer,
            ciphertext,
            bits: asks.bits,
            tip: asks.tip,
            fee,
            fee_signature,
            void: Some((void, void_signature)),
            signature: [0; 64],
        };
        o.signature = sign(&o.digest(&lane));
        Ok(o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    #[test]
    fn weighted_member_reload_checks_every_pairwise_dimension() {
        let tmp = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            producers: vec![1; 4], seats: 8, tickets: 4, max_seqs: 4, pool: false,
            drawn: Some([41; 32]), ..KeygenOptions::new(tmp.path().join("net"))
        }).unwrap();
        let keys = load(&made.manifest).unwrap().unwrap();
        let member = 2;
        let path = TibeMemberSecret::file(&made.keys_dir, member);
        let good = TibeMemberSecret::load_for(&keys, member, &path).unwrap();
        // Distinguish global seats, dealer members and seats of this member.
        assert_eq!((good.pairwise_out.len(), good.pairwise_in.len(), good.seat_shares.len()), (8, 4, 2));
        assert!(good.pairwise_in.iter().all(|row| row.len() == 2));
        let check = |s: &TibeMemberSecret| {
            let bytes = s.to_bytes();
            assert!(TibeMemberSecret::from_bytes(&bytes).is_some());
            write_private(&path, &bytes).unwrap();
            TibeMemberSecret::load_for(&keys, s.member, &path)
        };
        for extra in [false, true] {
            let mut s = good.clone();
            s.pairwise_out.resize(if extra { 9 } else { 7 }, [0; 32]);
            assert!(check(&s).is_err(), "outgoing roots, extra={extra}");
            let mut s = good.clone();
            s.pairwise_in.resize(if extra { 5 } else { 3 }, vec![[0; 32]; 2]);
            assert!(check(&s).is_err(), "dealer count, extra={extra}");
            let mut s = good.clone();
            s.pairwise_in[3].resize(if extra { 3 } else { 1 }, [0; 32]);
            assert!(check(&s).is_err(), "last dealer row, extra={extra}");
        }
        // Seating::of also returns an empty range for an index past the roster.
        let mut absent = good.clone();
        absent.member = 4;
        absent.seat_shares.clear();
        absent.pairwise_in.iter_mut().for_each(Vec::clear);
        assert!(check(&absent).is_err());
        assert!(check(&good).is_ok());
    }
}
