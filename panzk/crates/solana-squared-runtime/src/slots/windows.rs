// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rolling windows within one roster epoch. One pair per *nonempty*
//! batch. Start at half a window and allow a partial set at three
//! quarters (EpochKeyReplenishment.Keeps.more, rate = 1). At 256 pairs
//! the theorem's room condition is lag <= 63, not a timing guarantee.
//!
//! A batch names the files, in seat order. Arrival order never chooses a
//! committee. The members check the files before voting and certify the
//! resulting roots for senders once the selection is in the state.
//! The multi-megabyte registrations travel separately, by hash.

use super::*;
use crate::durable::Records;
use crate::wire::PayloadBytes;
use panzk_zkvm::solana_squared::operator::{Certificate, certified};
use panzk_zkvm::solana_squared::slot_encrypt::blind::WindowSeat;
use panzk_zkvm::solana_squared::slot_encrypt::seal::{ABSENT, window_word};
use zeroize::Zeroizing;

pub(crate) const WIDTH: u32 = EPOCH_SLOTS as u32;
pub(crate) const REPLENISH_AT: u32 = WIDTH / 2;

pub(crate) fn window(pair: u32) -> u32 { pair / WIDTH }
pub(crate) fn offset(pair: u32) -> u32 { pair % WIDTH }

pub(super) fn word(r: &Handoff, first: &Sealers, id: u32, next: &Sealers) -> Hash {
    window_word(&first.digest(), &r.instance, r.epoch, id, next)
}

/// An absent seat is empty. A present one names the exact proved file.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Plan {
    pub id: u32,
    pub files: Vec<String>,
}

impl Plan {
    pub(crate) fn due(&self, pair: u32) -> bool {
        let Some(start) = self.id.checked_sub(1).and_then(|w| w.checked_mul(WIDTH)) else { return false };
        let at = if self.files.iter().any(String::is_empty) { 3 * WIDTH / 4 } else { REPLENISH_AT };
        pair >= start + at
    }

    pub(crate) fn valid(&self, first: &SlotKeys) -> bool {
        self.id != 0 && self.id <= window(u32::MAX) && self.files.len() == first.sealers.roots.len()
            && self.files.iter().filter(|s| !s.is_empty()).count() >= first.seating.threshold as usize
            && self.files.iter().all(|s| s.is_empty() || decode_hex_exact::<32>("slot file", s).is_ok())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Offer {
    pub id: u32,
    pub seat: u32,
    pub member: SlotMember,
    pub signature_hex: String,
}

impl Offer {
    fn message(&self, first: &SlotKeys) -> Result<Hash, String> {
        let mut h = blake3::Hasher::new_derive_key("solana-squared-node slot registration v1");
        h.update(&first.roster.to_bytes()).update(&first.sealers.digest());
        h.update(&self.id.to_le_bytes()).update(&self.seat.to_le_bytes());
        h.update(&decode_hex_exact::<32>("slot file", &self.member.blake3_hex)?);
        h.update(&decode_hex_exact::<32>("slot root", &self.member.root_hex)?);
        Ok(h.finalize().into())
    }

    pub(crate) fn check(&self, first: &SlotKeys, roster: &[Hash]) -> Result<(), String> {
        let holder = first.seating.holder(self.seat).ok_or("unknown slot seat")?;
        let key = roster.get(holder as usize).ok_or("unknown holder")?;
        let sig = decode_hex_exact("slot registration signature", &self.signature_hex)?;
        if !signed_by(key, &self.message(first)?, &sig) {
            return Err("unsigned slot registration".into());
        }
        Ok(())
    }
}

/// Work on the existing key worker. Debug never prints seeds or files.
#[derive(Clone)]
pub(crate) struct Job {
    pub first: Arc<SlotKeys>,
    pub at: (u32, u32),
    pub seed: Option<Zeroizing<Hash>>,
    pub received: Option<(Offer, PayloadBytes)>,
}

impl std::fmt::Debug for Job {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "slot keys {:?}", self.at)
    }
}

pub(crate) struct Checked {
    pub offer: Offer,
    pub file: PayloadBytes,
    pub checked: WindowSeat,
}

impl Job {
    pub fn run(&self) -> Result<Checked, String> {
        let (id, seat) = self.at;
        let first = &self.first;
        let epoch = window_epoch(&first.roster, id);
        let setup = first.setup.clone();
        let (file, posted) = match &self.received {
            Some((_, file)) => (file.clone(), from_file(file.as_slice()).ok_or("malformed slot registration")?),
            None => {
                let seed = member_seed(&first.roster, seat, self.seed.as_ref().ok_or("missing window secret")?);
                let (r, _) = setup.register_seeded(&epoch, seat as usize, seed).map_err(|e| format!("slot registration: {e:?}"))?;
                (PayloadBytes::from(to_file(&r)), r)
            }
        };
        let checked = WindowSeat::check(setup, epoch, seat as usize, &posted).map_err(|e| format!("slot proof: {e:?}"))?;
        let member = SlotMember { blake3_hex: blake3::hash(file.as_slice()).to_hex().to_string(), root_hex: hex::encode(checked.root()) };
        let offer = match &self.received {
            Some((o, _)) if o.member == member && (o.id, o.seat) == self.at => o.clone(),
            Some(_) => return Err("slot registration does not match its signed root".into()),
            None => Offer { id, seat, member, signature_hex: String::new() },
        };
        Ok(Checked { offer, file, checked })
    }
}

pub(crate) struct Active {
    pub keys: SlotKeys,
    pub word: Hash,
    pub cert: Certificate,
    pub proof: Option<String>,
}

impl Active {
    pub fn endorse(&mut self, member: u32, sig: [u8; 64]) -> Result<(), String> {
        if self.proof.is_some() || self.cert.signatures.iter().any(|s| s.0 == member) {
            return Ok(());
        }
        if !self.cert.members.get(member as usize).is_some_and(|k| signed_by(k, &self.word, &sig)) {
            return Err("wrong slot window signature".into());
        }
        self.cert.signatures.push((member, sig));
        if certified(&self.keys.roster, &self.word, &self.cert) {
            let mut raw = Vec::new();
            crate::core::packed(&mut raw, &self.cert);
            self.proof = Some(hex::encode(raw));
        }
        Ok(())
    }
}

#[derive(Default)]
pub(crate) struct Windows {
    pub active: BTreeMap<u32, Active>,
    pub offers: BTreeMap<(u32, u32), Offer>,
    pending: BTreeMap<(u32, u32), WindowSeat>,
    pub working: std::collections::BTreeSet<(u32, u32)>,
    pub asked: BTreeMap<(u32, u32), u64>,
    pub told: u64,
}

fn file_path(dir: &Path, id: u32, seat: u32) -> PathBuf {
    dir.join("slot-windows").join(format!("{id}-{seat}.reg"))
}

impl Windows {
    pub fn save(&mut self, dir: &Path, first: &SlotKeys, mut result: Checked, own: Option<&SigningKey>) -> Result<(), String> {
        let o = &mut result.offer;
        if o.signature_hex.is_empty() {
            o.signature_hex = hex::encode(own.ok_or("no signer")?.sign(&o.message(first)?).to_bytes());
        }
        let at = (o.id, o.seat);
        let path = file_path(dir, o.id, o.seat);
        std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
        let mut w = BinWriter::new();
        w.bytes(&serde_json::to_vec(o).map_err(|e| e.to_string())?);
        w.bytes(result.file.as_slice());
        crate::durable::replace(&path, &path.with_extension("new"), &w.finish()).map_err(|e| e.to_string())?;
        self.offers.insert(at, result.offer);
        self.pending.insert(at, result.checked);
        Ok(())
    }

    pub fn load(dir: &Path, id: u32, seat: u32) -> Option<(Offer, PayloadBytes)> {
        let bytes = std::fs::read(file_path(dir, id, seat)).ok()?;
        let mut r = BinReader::new(&bytes);
        let offer: Offer = serde_json::from_slice(r.slice(1024)?).ok()?;
        let file = r.vec(16 << 20)?;
        (r.is_empty() && (offer.id, offer.seat) == (id, seat)).then(|| (offer, file.into()))
    }

    pub fn proposal(&self, first: &SlotKeys, pair: u32, next: u32) -> Option<Plan> {
        if pair < next.checked_sub(1)?.checked_mul(WIDTH)?.checked_add(REPLENISH_AT)? {
            return None;
        }
        let files = (0..first.sealers.roots.len() as u32).map(|i| {
            self.offers.get(&(next, i)).map(|o| o.member.blake3_hex.clone()).unwrap_or_default()
        }).collect();
        let plan = Plan { id: next, files };
        (plan.due(pair) && plan.valid(first)).then_some(plan)
    }

    pub fn has(&self, plan: &Plan) -> bool {
        plan.files.iter().enumerate().all(|(i, hash)| hash.is_empty()
            || self.offers.get(&(plan.id, i as u32)).is_some_and(|o| &o.member.blake3_hex == hash))
    }

    pub fn activate(&mut self, first: &SlotKeys, plan: &Plan, members: &[Hash], stakes: Vec<u64>) -> Result<(), String> {
        if self.active.contains_key(&plan.id) || !self.has(plan) {
            return Ok(());
        }
        if !plan.valid(first) { return Err("invalid slot window".into()); }
        let seats = plan.files.iter().enumerate().filter(|(_, f)| !f.is_empty())
            .map(|(i, _)| self.pending.remove(&(plan.id, i as u32)).ok_or("missing checked registration")).collect::<Result<Vec<_>, _>>()?;
        let (t, mode) = first.seating.how();
        let com = SlotBlindCommittee::from_window(first.setup.clone(), window_epoch(&first.roster, plan.id), t, mode, seats)
            .map_err(|e| format!("slot window: {e:?}"))?;
        let sealers = Sealers { roots: com.roots(), ..first.sealers.clone() };
        let word = word(&first.roster, &first.sealers, plan.id, &sealers);
        let keys = SlotKeys { id: plan.id, com, sealers, roster: first.roster, seating: first.seating.clone(), setup: first.setup.clone() };
        let cert = Certificate { members: members.to_vec(), stakes, signatures: vec![] };
        self.active.insert(plan.id, Active { keys, word, cert, proof: None });
        self.pending.retain(|at, _| at.0 != plan.id);
        Ok(())
    }

    pub fn retain(&mut self, dir: &Path, from: u32) {
        self.active.retain(|id, _| *id >= from);
        self.pending.retain(|at, _| at.0 >= from);
        self.asked.retain(|at, _| at.0 >= from);
        self.offers.retain(|&(id, seat), _| {
            if id < from { let _ = std::fs::remove_file(file_path(dir, id, seat)); }
            id >= from
        });
    }
}

/// Private material is local to a seat. Later windows have independent
/// durable seeds, never derivable from the long-lived voting key. On
/// replay, scrub retired seeds *before* reconstructing any unspent pair.
#[derive(Default)]
pub(crate) struct Secrets {
    disk: Option<Records>,
    pub next: u32,
    current: Option<(u32, Vec<Vec<Secret>>)>,
}

fn io(e: std::io::Error) -> String { format!("slot secrets: {e}") }

impl Secrets {
    pub fn open(dir: &Path, next: u32) -> Result<Self, String> {
        let mut s = Self { disk: Some(Records::open(&dir.join("slot-secrets")).map_err(io)?), next, current: None };
        s.retire(next)?;
        Ok(s)
    }

    pub fn seed(&mut self, id: u32, make: bool) -> Result<Zeroizing<Hash>, String> {
        if id == 0 || id < window(self.next) || id > window(self.next) + 1 {
            return Err("slot window outside the live range".into());
        }
        let disk = self.disk.as_mut().ok_or("slot secrets retired")?;
        let name = id.to_string();
        if let Some(raw) = disk.get(&name).map_err(io)? {
            let bytes = Zeroizing::new(raw);
            return Ok(Zeroizing::new(bytes.as_slice().try_into().map_err(|_| "invalid slot seed")?));
        }
        if !make { return Err("missing registered slot secret".into()); }
        let seed = Zeroizing::new(crate::cli::fresh_secret()?);
        disk.put(&name, &seed[..]).map_err(io)?;
        Ok(seed)
    }

    fn erase(&mut self, before: u32) -> Result<(), String> {
        if let Some(disk) = &mut self.disk {
            for name in disk.names().map_err(io)? {
                if name.parse::<u32>().is_ok_and(|id| id < before) {
                    // Records::put overwrites the superseded file before unlinking it.
                    disk.put(&name, &[]).map_err(io)?;
                    disk.remove(&name).map_err(io)?;
                }
            }
        }
        Ok(())
    }

    pub fn close(&mut self) -> Result<(), String> {
        self.current = None;
        self.erase(u32::MAX)?;
        self.disk = None;
        Ok(())
    }

    pub fn retire(&mut self, next: u32) -> Result<(), String> {
        let next = self.next.max(next);
        let id = window(next);
        if self.current.as_ref().is_some_and(|(w, _)| *w < id) { self.current = None; }
        if window(self.next) < id || self.current.is_none() { self.erase(id)?; }
        if let Some((_, pairs)) = &mut self.current {
            // Also puncture pairs skipped on a catch-up lock.
            pairs.iter_mut().take(offset(next) as usize).skip(offset(self.next) as usize).for_each(Vec::clear);
        }
        self.next = next;
        Ok(())
    }

    pub fn install(&mut self, keys: &SlotKeys, index: u32, master: Option<&Hash>) -> Result<(), String> {
        if window(self.next) != keys.id || self.current.is_some() { return Ok(()); }
        let seed;
        let mut pairs = if keys.id == 0 {
            keys.secrets(index, master.ok_or("missing first slot secret")?)?
        } else if keys.seating.of(index).any(|i| keys.sealers.roots[i as usize] != ABSENT) {
            seed = self.seed(keys.id, false)?;
            keys.secrets(index, &seed)?
        } else { vec![] };
        pairs.iter_mut().take(offset(self.next) as usize).for_each(Vec::clear);
        self.current = Some((keys.id, pairs));
        Ok(())
    }

    pub fn cover(&self, b: &BlindBatch) -> &[Secret] {
        self.current.as_ref().filter(|(id, _)| *id == window(b.pair) && b.pair >= self.next && b.slotted().next().is_some())
            .and_then(|(_, pairs)| pairs.get(offset(b.pair) as usize)).map_or(&[], Vec::as_slice)
    }

    pub fn release(&mut self, b: &BlindBatch) -> Option<Vec<SlotKey>> {
        b.slotted().next()?;
        let (id, pairs) = self.current.as_mut()?;
        if *id != window(b.pair) || b.pair < self.next { return None; }
        let of = std::mem::take(pairs.get_mut(offset(b.pair) as usize)?);
        let all: Vec<_> = of.into_iter().map(|s| (b.pair, s.release(&batch_id(&b.lane, &b.prev)))).collect();
        (!all.is_empty()).then_some(all)
    }
}
