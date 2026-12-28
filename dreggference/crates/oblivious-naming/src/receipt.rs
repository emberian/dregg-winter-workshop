// SPDX-License-Identifier: AGPL-3.0-or-later
//! A look-up that can be shown to somebody else: under the state after batch N, this name was of this record, or of nobody.
//!
//! A [`Receipt`] has the openings from a batch's header down: the directory's account in the ledger's state, the directory's roots in the account's commitment, and for each record of the
//! path its place in the trees, or the gap where it would be. [`Receipt::check`] takes the header from whoever checks and believes nothing else. It asks nobody.
//!
//! **The name.** The key of a path of one's own is a hash of it. The key of `@alice` comes from the directory's committee, so the receipt has the seats' answers to one blind
//! question about `alice` and what blinds it. Each answer has its proof under the committee that the directory's state pins, and whoever checks makes the key from them again. The
//! key of a secret name shows by itself, without what it is of ([`Named::Key`]).
//!
//! **What it does not say.** Not that the name is so now, nor that it was so in another batch. Not that the header is one that Solana settled: that is for whoever gives the header.
//! The vault has the first 32 bytes of the last settled batch's state ([`Checked::state`]), and the transaction that settled a batch has that batch's.

use dsig_sheetpan::sorted_gap_nft::Digest50;
use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use dsig_solana_wire::claim_run::Reader as Opening;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::wide;
use dsig_solana_wire::wind_out;

use crate::frame::Frame;
use crate::living::{NameLocator, RoutedCapSlot};
use crate::toprf::{ToprfClient, ToprfPublicParams, ToprfSeatShare};
use crate::tree::{Directory, Place, Start, Stopped, walk};
use crate::vpir::{DIR_STATE_PREIMAGE_BYTES, DirectoryPreimage, opened};
use crate::wire::Reader;
use crate::{NamingError, ledger};

const MAGIC: &[u8; 8] = b"DRGLKR01";
/// The largest receipt: a committee of ten has parameters of some megabytes.
pub const MAX_BYTES: usize = 24 << 20;
const MOST: usize = 1 + crate::tree::MAX_HOPS;

/// The committee's answers to one blind question, and the blinding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Asked {
    pub params: Vec<u8>,
    pub blind: [u8; 32],
    pub seats: Vec<u16>,
    pub shares: Vec<u8>,
}

/// What the receipt is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Named {
    /// A key alone. Whoever has the name knows its key; nobody else learns the name.
    Key { mode: u8, key: Digest50 },
    /// `@<owner>/<path>`.
    Own { owner: [u8; 32], path: String },
    /// `@handle`.
    Handle { handle: String, asked: Asked },
    /// `origin/handle`, which the site vouched for.
    Web { origin: String, handle: String, asked: Asked },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub instance: [u8; 32],
    /// The batch after which it was so.
    pub batch: u64,
    /// The path from the ledger's state to the directory's account ([`wind_out::account`]'s data).
    pub opening: Vec<u8>,
    pub frame: Frame,
    pub preimage: DirectoryPreimage,
    pub named: Named,
    /// The mounts from there on, and the slot, which may be empty.
    pub path: Vec<String>,
    pub slot: String,
    /// For each key that is read, in order, its place in the directory's trees ([`crate::vpir::opened`]).
    pub places: Vec<Vec<u8>>,
}

/// What a key alone shows of its entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub owner: [u8; 32],
    pub seq: u64,
    pub expiry: u64,
    /// Of the sealed record.
    pub sealed: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// The record at the end of the path, and the slot with what the path allows there: `None` where the path does not lead to such a slot, or the receipt is of the record.
    Record { place: Place, slot: Option<(RoutedCapSlot, u64)> },
    Ended(Stopped),
    /// Of a key alone.
    Entry(Option<Entry>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    pub batch: u64,
    /// The digest of the header, and the state after its batch as the vault on Solana has it.
    pub header: [u8; 32],
    pub state: [u8; 32],
    /// The directory's slot.
    pub slot: u64,
    /// On a completed walk, the verified parent of each segment in path order.
    /// No extra openings or claims are taken from the receipt.
    pub parents: Vec<Place>,
    pub answer: Answer,
}

const BAD: NamingError = NamingError::MalformedRecord("not a receipt of a look-up");
const fn refused(why: &'static str) -> NamingError {
    NamingError::PirDecodeFailed(why)
}

fn part(out: &mut Vec<u8>, b: &[u8]) {
    out.extend((b.len() as u32).to_le_bytes());
    out.extend(b);
}

fn text(r: &mut Reader<'_>) -> Option<String> {
    String::from_utf8(r.part(1024)?.to_vec()).ok()
}

impl Asked {
    fn write(&self, out: &mut Vec<u8>) {
        part(out, &self.params);
        out.extend(self.blind);
        out.push(self.seats.len() as u8);
        self.seats.iter().for_each(|s| out.extend(s.to_le_bytes()));
        part(out, &self.shares);
    }

    fn read(r: &mut Reader<'_>) -> Option<Self> {
        let (params, blind) = (r.part(MAX_BYTES)?.to_vec(), r.fixed()?);
        let seats = (0..r.take(1)?[0]).map(|_| r.fixed().map(u16::from_le_bytes)).collect::<Option<_>>()?;
        Some(Self { params, blind, seats, shares: r.part(MAX_BYTES)?.to_vec() })
    }

    /// The key of `of` and what its record is sealed under, by the committee that the state pins.
    fn keys(&self, pin: &Digest50, of: &NameLocator) -> Result<(Digest50, zeroize::Zeroizing<[u8; 32]>), NamingError> {
        let why = refused("the committee's answers are not of this name");
        let params = ToprfPublicParams::from_pinned_bytes(&self.params, pin).ok_or_else(|| why.clone())?;
        let (scope, input) = of.toprf_scope_and_input()?;
        let shares = ToprfSeatShare::read_shares(&self.shares).ok_or_else(|| why.clone())?;
        let keys = ToprfClient::again(&params, &scope, &input, &self.blind, &self.seats, &shares).map_err(|_| why)?;
        Ok((keys.name_key, keys.k_enc))
    }
}

impl Receipt {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.extend(self.instance);
        out.extend(self.batch.to_le_bytes());
        part(&mut out, &self.opening);
        out.extend(self.frame.to_bytes());
        out.extend(self.preimage);
        match &self.named {
            Named::Key { mode, key } => {
                out.extend([0, *mode]);
                out.extend(key);
            }
            Named::Own { owner, path } => {
                out.push(1);
                out.extend(owner);
                part(&mut out, path.as_bytes());
            }
            Named::Handle { handle, asked } => {
                out.push(2);
                part(&mut out, handle.as_bytes());
                asked.write(&mut out);
            }
            Named::Web { origin, handle, asked } => {
                out.push(3);
                part(&mut out, origin.as_bytes());
                part(&mut out, handle.as_bytes());
                asked.write(&mut out);
            }
        }
        out.push(self.path.len() as u8);
        self.path.iter().for_each(|s| part(&mut out, s.as_bytes()));
        part(&mut out, self.slot.as_bytes());
        out.push(self.places.len() as u8);
        self.places.iter().for_each(|p| part(&mut out, p));
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, NamingError> {
        fn read(b: &[u8]) -> Option<Receipt> {
            let mut r = Reader(b);
            if b.len() > MAX_BYTES || r.take(8)? != MAGIC {
                return None;
            }
            let (instance, batch, opening) = (r.fixed()?, r.u64()?, r.part(1 << 16)?.to_vec());
            let (frame, preimage) = (Frame::from_bytes(&r.fixed::<{ Frame::BYTES }>()?), r.fixed::<DIR_STATE_PREIMAGE_BYTES>()?);
            let named = match r.take(1)?[0] {
                0 => Named::Key { mode: r.take(1)?[0], key: r.fixed()? },
                1 => Named::Own { owner: r.fixed()?, path: text(&mut r)? },
                2 => Named::Handle { handle: text(&mut r)?, asked: Asked::read(&mut r)? },
                3 => Named::Web { origin: text(&mut r)?, handle: text(&mut r)?, asked: Asked::read(&mut r)? },
                _ => return None,
            };
            let path = (0..r.take(1)?[0]).map(|_| text(&mut r)).collect::<Option<_>>()?;
            let slot = text(&mut r)?;
            let n = r.take(1)?[0];
            if usize::from(n) > MOST {
                return None;
            }
            let places = (0..n).map(|_| r.part(1 << 16).map(<[u8]>::to_vec)).collect::<Option<_>>()?;
            r.0.is_empty().then_some(Receipt { instance, batch, opening, frame, preimage, named, path, slot, places })
        }
        read(b).ok_or(BAD)
    }

    /// What it shows under `header`, or why it shows nothing. The header is the caller's to trust.
    pub fn check(&self, header: &[u8; HEADER_BYTES]) -> Result<Checked, NamingError> {
        let h = Header::from_bytes(header);
        if h.seq != self.batch {
            return Err(refused("the receipt is of another batch"));
        }
        // The ledger's state has the directory's account, under a key of a circuit.
        let mut r = Opening(&self.opening);
        let rec = wind_out::account(&h.post_state, h.inbox, &mut r).ok().filter(|_| r.0.is_empty());
        let [key, _, kind, _, commitment, _] = rec.ok_or(refused("the account does not open under the header"))?;
        if wide(&key)[..32] != ledger::ACCOUNT || !matches!(kind[0], 5 | 6) {
            return Err(refused("the account is not the directory's"));
        }
        // Its commitment has the directory's state.
        let scope = ledger::scope(&self.instance);
        if self.frame.commitment(&scope, &self.preimage).as_ref().map(|c| &c[..]) != Some(&wide(&commitment)[..32]) {
            return Err(refused("the directory is not the account's"));
        }
        let pin: Digest50 = self.preimage[215..265].try_into().expect("50 bytes");
        let mut places = self.places.iter();
        let mut row = |key: &Digest50| -> Result<Option<Vec<u8>>, NamingError> {
            let p = places.next().ok_or(refused("the receipt ends before the path does"))?;
            Ok(opened(&self.preimage, key, p)?.map(<[u8]>::to_vec))
        };
        let mut parents = Vec::new();
        let answer = if let Named::Key { mode, key } = &self.named {
            if !self.path.is_empty() || !self.slot.is_empty() {
                return Err(BAD);
            }
            let row = row(key)?;
            let entry = row.map(|row| {
                let (h, blob) = crate::vpir::split_entry(&row)?;
                if h.mode_tag != *mode {
                    return Err(refused("the entry is of another kind of name"));
                }
                Ok(Entry { owner: h.owner_principal_commit, seq: h.record_seq, expiry: h.lease_expiry, sealed: h.living_ciphertext_digest(blob)? })
            });
            Answer::Entry(entry.transpose()?)
        } else {
            let (mode, (key, under)) = match &self.named {
                Named::Own { owner, path } => (1, NameLocator::ScopedPublic { owner_root: *owner, path: path.clone() }.derive_zero_committee_keys()?),
                Named::Handle { handle, asked } => (2, asked.keys(&pin, &NameLocator::GlobalHandle { handle: handle.clone() })?),
                Named::Web { origin, handle, asked } => (3, asked.keys(&pin, &NameLocator::WebAttested { origin: origin.clone(), handle: handle.clone() })?),
                Named::Key { .. } => unreachable!("above"),
            };
            let mut dir = Directory { scope, slot: self.slot_of_state(), row: &mut row };
            match walk(&mut dir, &Start { mode, key, sealed_under: &under }, &self.path)? {
                Err(s) => Answer::Ended(s),
                Ok(mut l) => {
                    let place = l.pop().expect("the first one");
                    parents = l;
                    let slot = if self.slot.is_empty() { None } else { place.slot(&self.slot).map(|(s, a)| (s.clone(), a)) };
                    Answer::Record { place, slot }
                }
            }
        };
        if places.next().is_some() {
            return Err(BAD);
        }
        Ok(Checked { batch: h.seq, header: h.digest(&HostKeccak256), state: h.post_state[..32].try_into().expect("32 bytes"), slot: self.slot_of_state(), parents, answer })
    }

    fn slot_of_state(&self) -> u64 {
        u64::from_le_bytes(self.preimage[381..389].try_into().expect("8 bytes"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::living::LivingPrincipalRecord;
    use crate::remote::active::{RecordServer, Records};
    use crate::toprf::{RateIssuer, RateTokenAdmission, ToprfCommitteeSetup};
    use crate::tree::End;
    use crate::vpir::{EpochContext, VpirSnapshot, seal_living_record};
    use dregg_authmesh::word::Route;
    use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from};
    use dsig_solana_wire::places::{EMPTY, found, place};
    use dsig_solana_wire::samasika::Tip;

    const INSTANCE: [u8; 32] = [21; 32];
    const SOL: RoutedCapSlot = RoutedCapSlot::ExternalChainVoucher { chain_id: 501, scheme_tag: 1, external_addr: [9; 32], vk_digest: [0; 32] };

    fn mount(segment: &str, child: u8, path: &str) -> RoutedCapSlot {
        let attenuated_ops_mask = Route::Chain.right() | Route::Mount.right();
        RoutedCapSlot::SubDirectoryMount { segment: segment.into(), child_owner_root: [child; 32], child_path: path.into(), attenuated_ops_mask }
    }

    fn dg(b: &[u8]) -> Dg {
        core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
    }

    /// A ledger whose only account is the directory's, after batch 40: the header, and the account's opening.
    fn ledger(address: &[u8; 32], commitment: &[u8; 32]) -> ([u8; HEADER_BYTES], Vec<u8>) {
        let (done, reg, slot, inbox) = ([5u64; 4], [6u64; 4], 77u64, 12u64);
        let rec = [dg(address), [1; 4], [5, 3, 0, 0], ZERO, dg(commitment), ZERO];
        let mut level = 0;
        let v = found::<()>(&place(&rec[0]), chain_from(ZERO, &rec), 1, || { level += 1; Ok(EMPTY[level - 1]) }).unwrap();
        let a = chain_from(ZERO, &[v, done, [8, inbox, 0, 0]]);
        let post = wide(&chain_from(ZERO, &[a, reg, [7, slot, 9, 0]]));
        let words = |d: &Dg| d.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let mut opening = [words(&done), words(&reg)].concat();
        [7u64, 8, slot, 9].iter().for_each(|n| opening.extend(n.to_le_bytes()));
        rec.iter().for_each(|r| opening.extend(words(r)));
        opening.extend(1u64.to_le_bytes());
        EMPTY.iter().for_each(|r| opening.extend(words(r)));
        let h = Header {
            instance: INSTANCE, epoch: 0, seq: 40, prev_state: [0; 50], post_state: post, zoda: [0; 144], inbox, inbox_chain: [0; 32], exits_root: [0; 32], exits_total: 0,
            tip: Tip::GENESIS, trail: [0; 32],
        };
        (h.to_bytes(), opening)
    }

    struct World { header: [u8; HEADER_BYTES], opening: Vec<u8>, frame: Frame, records: Records, asked: Asked }

    /// `@org` is principal 1 and mounts `team`, principal 2, who mounts `alice` unless `without`.
    fn world(without: bool) -> World {
        let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
        let p = &setup.public;
        let org = NameLocator::GlobalHandle { handle: "org".into() };
        let (scope, input) = org.toprf_scope_and_input().unwrap();
        let issuer = RateIssuer::new([99; 32]);
        let admission = RateTokenAdmission::new(7, issuer.issuer_pin());
        let blind = [3; 32];
        let (req, state) = ToprfClient::blind_deterministic(p, &scope, &input, issuer.issue(7, &[0, 1], [4; 32]).unwrap(), &blind).unwrap();
        let shares: Vec<_> = setup.seats[..2].iter().map(|s| s.evaluate_blind(p, &req, &[0, 1], &mut admission.clone()).unwrap()).collect();
        let keys = ToprfClient::unblind(p, &state, &[0, 1], &shares).unwrap();
        let asked = Asked { params: p.to_bytes(), blind, seats: vec![0, 1], shares: shares.iter().flat_map(ToprfSeatShare::to_bytes).collect() };
        let dir = ledger::scope(&INSTANCE);
        let row = |i: u64, owner: u8, mode: u8, key: &Digest50, under: &[u8; 32], slots| {
            let record = LivingPrincipalRecord { record_seq: 1, principal_pin: [owner; 32], edge_label: None, slots };
            seal_living_record(under, &dir, key, mode, i, 90, &record, [6; 24]).unwrap()
        };
        let own = |i, owner: u8, path: &str, slots| {
            let (key, under) = NameLocator::ScopedPublic { owner_root: [owner; 32], path: path.into() }.derive_zero_committee_keys().unwrap();
            row(i, owner, 1, &key, &under, slots)
        };
        let rows = vec![
            row(0, 1, 2, &keys.name_key, &keys.k_enc, vec![mount("team", 2, "team"), SOL]),
            own(1, 2, "team", if without { vec![] } else { vec![mount("alice", 3, "alice")] }),
            own(2, 3, "alice", vec![SOL, RoutedCapSlot::ShieldedPay { address: Box::new(crate::PaymentAddress([1; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])), fmd_detect_tag: [2; 32], pool_home: [3; 32] }]),
        ];
        let context = EpochContext { queue_head: [0; 50], toprf_key_commit: *p.key_commit(), batch_seq: 0 };
        let snapshot = VpirSnapshot::living(dir, 7, context, rows).unwrap();
        let server = RecordServer::from_snapshot(&snapshot, Some(p)).unwrap();
        let records = Records::read(&server.descriptor, &crate::sha256(&server.descriptor), &dir).unwrap();
        let n = |i: u8| [i; 32];
        let frame = Frame {
            studio: n(30), doors: n(31), cred_shape: n(32), edit_pin: n(33), gate_pin: n(34), studio_pin: n(35), treasury: n(36), price: 5, max_term: 6, grace_slots: 7,
            roster: n(37), mail_root: n(38), v2_chain: n(39), next_free: 4, live_count: 3, meta_slot: records.slot(), mail_count: 0,
        };
        let (header, opening) = ledger(&ledger::ACCOUNT, &frame.commitment(&dir, records.preimage()).unwrap());
        World { header, opening, frame, records, asked }
    }

    impl World {
        fn receipt(&self, named: Named, path: &[&str], slot: &str, keys: &[Digest50]) -> Receipt {
            Receipt {
                instance: INSTANCE, batch: 40, opening: self.opening.clone(), frame: self.frame.clone(), preimage: *self.records.preimage(), named,
                path: path.iter().map(|s| s.to_string()).collect(), slot: slot.into(), places: keys.iter().map(|k| self.records.place(k).unwrap()).collect(),
            }
        }
        fn org(&self) -> Digest50 {
            self.asked.keys(&self.preimage_pin(), &NameLocator::GlobalHandle { handle: "org".into() }).unwrap().0
        }
        fn preimage_pin(&self) -> Digest50 {
            self.records.preimage()[215..265].try_into().unwrap()
        }
        fn handle(&self, h: &str) -> Named {
            Named::Handle { handle: h.into(), asked: self.asked.clone() }
        }
    }

    fn own(owner: u8, path: &str) -> Digest50 {
        NameLocator::ScopedPublic { owner_root: [owner; 32], path: path.into() }.derive_zero_committee_keys().unwrap().0
    }

    #[test]
    fn a_receipt_shows_a_path_with_the_header_alone() {
        let w = world(false);
        let keys = [w.org(), own(2, "team"), own(3, "alice")];
        let r = w.receipt(w.handle("org"), &["team", "alice"], "sol", &keys);
        let bytes = r.to_bytes();
        let c = Receipt::from_bytes(&bytes).unwrap().check(&w.header).unwrap();
        assert_eq!((c.batch, &c.state[..]), (40, &Header::from_bytes(&w.header).post_state[..32]));
        assert_eq!(c.parents.iter().map(|p| p.key).collect::<Vec<_>>(), keys[..2]);
        assert_eq!(c.parents[0].record.find_mount("team").unwrap().child, [2; 32]);
        assert_eq!(c.parents[1].record.find_mount("alice").unwrap().child, [3; 32]);
        assert_eq!(c.parents[1].authority, Route::Chain.right() | Route::Mount.right());
        let Answer::Record { place, slot } = c.answer else { panic!("a record") };
        assert_eq!((place.owner, slot), ([3; 32], Some((SOL, Route::Chain.right()))));
        // The mounts let nobody through to her payment address.
        let pay = w.receipt(w.handle("org"), &["team", "alice"], "pay", &keys).check(&w.header).unwrap();
        assert!(matches!(pay.answer, Answer::Record { slot: None, .. }));

        // Whatever else is said with these openings is refused.
        let no = |r: &Receipt| r.check(&w.header).unwrap_err();
        no(&Receipt { named: w.handle("orb"), ..r.clone() });
        no(&Receipt { path: vec!["team".into()], ..r.clone() });
        no(&Receipt { places: r.places[..2].to_vec(), ..r.clone() });
        no(&Receipt { places: vec![r.places[0].clone(), r.places[2].clone(), r.places[1].clone()], ..r.clone() });
        no(&Receipt { batch: 41, ..r.clone() });
        no(&Receipt { instance: [22; 32], ..r.clone() });
        no(&Receipt { frame: Frame { doors: [1; 32], ..r.frame.clone() }, ..r.clone() });
        let mut later = Header::from_bytes(&w.header);
        later.post_state[0] ^= 1;
        assert!(r.check(&later.to_bytes()).is_err());
        assert!(Receipt::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        // Another account with the same commitment is not the directory.
        let (header, opening) = ledger(&[1; 32], &w.frame.commitment(&ledger::scope(&INSTANCE), w.records.preimage()).unwrap());
        assert!(Receipt { opening, ..r }.check(&header).is_err());
    }

    #[test]
    fn a_receipt_shows_that_nobody_was_there() {
        let w = world(true);
        let gone = w.receipt(w.handle("org"), &["team", "alice"], "sol", &[w.org(), own(2, "team")]).check(&w.header).unwrap();
        assert!(gone.parents.is_empty());
        assert_eq!(gone.answer, Answer::Ended(Stopped { at: 2, why: End::NoMount }));
        // A key that nobody has, and one that somebody has, by themselves.
        let key = |owner, path| Named::Key { mode: 1, key: own(owner, path) };
        let none = w.receipt(key(4, "bob"), &[], "", &[own(4, "bob")]).check(&w.header).unwrap();
        assert_eq!(none.answer, Answer::Entry(None));
        let some = w.receipt(key(3, "alice"), &[], "", &[own(3, "alice")]).check(&w.header).unwrap();
        assert!(matches!(some.answer, Answer::Entry(Some(Entry { owner, seq: 1, .. })) if owner == [3; 32]));
        // The gap of one key says nothing of another that is there.
        assert!(w.receipt(key(3, "alice"), &[], "", &[own(4, "bob")]).check(&w.header).is_err());
        let by_name = Named::Own { owner: [4; 32], path: "bob".into() };
        assert_eq!(w.receipt(by_name, &[], "", &[own(4, "bob")]).check(&w.header).unwrap().answer, Answer::Ended(Stopped { at: 0, why: End::Absent }));
    }
}
