// SPDX-License-Identifier: AGPL-3.0-or-later
//! One process per operator. The relay only frames and fans out signed messages.
//! For a single-machine rehearsal, keygen uses the same messages in memory.

use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::{
    flow_curve::{FlowKeyDeal, FlowSeatSecret},
    flow_handover::ceremony::{Fault, MAX_FRAME, MAX_RECEIPT, MAX_SEATS, Member, Operator, Plan, Public},
    operator::roster_root,
    slot_encrypt::opens,
};

use crate::config::{NetworkManifest, decode_hex_exact, load_ed25519_signing_key, write_private};
use crate::slots::Seating;

type Hash = [u8; 32];
const TIMEOUT: Duration = Duration::from_secs(600);

fn fault(e: Fault) -> String { format!("flow ceremony {e:?}") }
fn io(e: std::io::Error) -> String { format!("flow ceremony I/O {e}") }

/// How many of the `n` members open a sum of orders, each with one share: more than two thirds of them, or, where they vote for `stakes`, as many as every quorum of the stake has. `None`: with
/// these stakes no number of equal shares opens for every quorum and for no third.
pub(super) fn threshold(n: usize, stakes: &[u64]) -> Option<usize> {
    if stakes.is_empty() { Some(FlowKeyDeal::default_supermajority_threshold(n)) } else { opens(n, 0, stakes) }
}

pub(super) fn validate(n: usize, stakes: &[u64], pool: bool) -> Result<(), String> {
    if threshold(n, stakes).is_none() {
        return Err(super::uneven(stakes, "private orders", "--no-pool"));
    }
    if !pool || !(1..=MAX_SEATS).contains(&n) {
        return Err(format!("flow requires a public pool and 1 to {MAX_SEATS} members"));
    }
    Ok(())
}

pub(super) fn window(batches: u64) -> Result<u32, String> {
    u32::try_from(batches).ok().filter(|s| (1..=panzk_zkvm::solana_squared::flow_share_proof::MOST_SLOTS).contains(s))
        .ok_or_else(|| "invalid Flow proof window".to_string())
}

fn store(keys: &Path, seat: FlowSeatSecret) -> Result<(), String> {
    let path = keys.join(format!("committee-{}.flow.key", seat.seat));
    write_private(&path, &seat.to_bytes().ok_or("flow share needs single-use pads")?)
}

fn public_keys(p: &Public) -> (String, String) {
    (hex::encode(p.key().to_bytes()), hex::encode(p.checks().to_bytes()))
}

/// Derive a sound Flow `Seating` (`1..=MAX_SEATS` virtual seats) for `n` operators with optional
/// unequal stakes: unit seats when `threshold(n, stakes)` exists, or `Seating::by_stake` (up to
/// [`MAX_SEATS`]) so every `> 2/3` stake quorum opens and no `<= 1/3` stake coalition opens.
#[allow(dead_code)]
pub(super) fn seating_for(n: usize, stakes: &[u64]) -> Option<Seating> {
    if !(1..=MAX_SEATS).contains(&n) {
        return None;
    }
    if let Some(t) = threshold(n, stakes) {
        return Some(Seating {
            seats: vec![1; n],
            threshold: t as u32,
        });
    }
    if stakes.len() != n {
        return None;
    }
    let total = stakes.iter().try_fold(0u64, |acc, s| acc.checked_add(*s))?;
    for cap in (n as u32).max(16)..=(MAX_SEATS as u32) {
        if let Some(s) = Seating::by_stake(cap, stakes) {
            let sum = s.seats.iter().try_fold(0usize, |acc, &k| acc.checked_add(k as usize))?;
            if (1..=MAX_SEATS).contains(&sum)
                && u64::from(s.threshold) * 2 > sum as u64
                && s.opens(stakes, total)
                && s.shut(stakes, total)
            {
                return Some(s);
            }
        }
    }
    None
}

/// Convenience for localnet, whose founder already makes and keeps every committee identity.
pub(super) fn local(instance: Hash, stakes: &[u64], members: &[(SigningKey, Hash)], keys: &Path, batches: u64,
    fresh: impl Fn(&str) -> Result<Hash, String>) -> Result<Option<(String, String)>, String> {
    let n = members.len();
    if n > MAX_SEATS { return Ok(None); }
    let t = threshold(n, stakes).ok_or("no threshold for these stakes")?;
    let seating = Seating { seats: vec![1; n], threshold: t as u32 };
    local_with_seating(instance, members, &seating, keys, batches, fresh)
}

/// Localnet Flow ceremony over an explicit stake-weighted [`Seating`] (up to [`MAX_SEATS`] virtual seats).
pub(super) fn local_with_seating(
    instance: Hash, members: &[(SigningKey, Hash)], seating: &Seating, keys: &Path, batches: u64,
    mut fresh: impl FnMut(&str) -> Result<Hash, String>,
) -> Result<Option<(String, String)>, String> {
    let Some(total_seats) = seating.seats.iter().try_fold(0usize, |acc, &k| acc.checked_add(k as usize)) else {
        return Ok(None);
    };
    if seating.seats.len() != members.len() || !(1..=MAX_SEATS).contains(&total_seats) {
        return Ok(None);
    }
    let ops = members.iter().enumerate().map(|(i, (key, _))| {
        Ok(Operator::new(key.clone(), fresh(&format!("flow operator {i}"))?))
    }).collect::<Result<Vec<_>, String>>()?;
    let roster = members.iter().zip(&ops).map(|((key, _), op)| {
        Member::verify(key.verifying_key().to_bytes(), &op.registration()).map_err(fault)
    }).collect::<Result<Vec<_>, _>>()?;
    let slots = window(batches)?;
    let plan = Plan::new_seated(
        instance,
        fresh("flow attempt")?,
        0,
        slots,
        seating.threshold as usize,
        &seating.seats,
        roster,
        None,
    ).map_err(fault)?;
    let owners: Vec<usize> = seating
        .seats
        .iter()
        .enumerate()
        .flat_map(|(op_idx, &count)| std::iter::repeat_n(op_idx, count as usize))
        .collect();
    let (public, pending) = std::thread::scope(|scope| {
        let plan = &plan;
        let ops = &ops;
        let work = owners.iter().enumerate().map(|(seat_idx, &op_idx)| {
            scope.spawn(move || plan.deal(seat_idx as u16, &ops[op_idx]))
        }).collect::<Vec<_>>();
        let messages = work.into_iter().map(|w| w.join().unwrap_or(Err(Fault::LocalKey))).collect::<Result<Vec<_>, _>>()?;
        let transcript = &plan.collect(&messages)?;
        let pending = std::thread::scope(|s| {
            let work = owners.iter().enumerate().map(|(seat_idx, &op_idx)| {
                s.spawn(move || transcript.receive(seat_idx as u16, &ops[op_idx]))
            }).collect::<Vec<_>>();
            work.into_iter().map(|w| w.join().unwrap_or(Err(Fault::LocalKey))).collect::<Result<Vec<_>, _>>()
        })?;
        let receipts = pending.iter().map(|s| s.receipt().to_vec()).collect::<Vec<_>>();
        Ok((transcript.finish(&receipts)?, pending))
    }).map_err(fault)?;
    for p in pending { store(keys, p.activate(&public).map_err(fault)?)?; }
    fs::write(keys.with_file_name("flow.public"), public.to_bytes()).map_err(io)?;
    fs::write(keys.with_file_name("flow.digest"), hex::encode(public.digest())).map_err(io)?;
    Ok(Some(public_keys(&public)))
}

#[derive(Debug, clap::Subcommand)]
pub enum Action {
    /// Serve one TCP exchange. Set old-dealers to the previous threshold for a reshare.
    Relay {
        #[arg(long)]
        listen: SocketAddr,
        #[arg(long)]
        seats: usize,
        #[arg(long, default_value_t = 0)]
        old_dealers: usize,
    },
    /// Join as one new seat (--identity) or one old dealer (--old-share).
    Join {
        /// The receiving roster's manifest, with its vault address and committee identities.
        #[arg(long)]
        network: PathBuf,
        #[arg(long)]
        relay: SocketAddr,
        /// Unique attempt name agreed by all participants. Change it on every retry.
        #[arg(long)]
        attempt: String,
        /// Committee Ed25519 key for this receiving seat.
        #[arg(long, required_unless_present = "old_share", conflicts_with = "old_share", requires = "out_dir")]
        identity: Option<PathBuf>,
        /// Write only this member's key and the common public result to a new directory.
        #[arg(long)]
        out_dir: Option<PathBuf>,
        /// Pinned flow.public of the preceding epoch.
        #[arg(long, requires_all = ["pin", "quorum"])]
        previous: Option<PathBuf>,
        /// Digest agreed when the preceding epoch was installed, in hex.
        #[arg(long, requires = "previous")]
        pin: Option<String>,
        /// Selected old seats in increasing order, comma separated.
        #[arg(long, value_delimiter = ',', requires = "previous")]
        quorum: Vec<u16>,
        /// Old dealer role only. Path to this old seat's private committee-I.flow.key.
        #[arg(long, requires = "previous", conflicts_with = "out_dir")]
        old_share: Option<PathBuf>,
    },
}

impl Action {
    pub fn run(self) -> Result<(), String> {
        match self {
            Self::Relay { listen, seats, old_dealers } => relay_once(TcpListener::bind(listen).map_err(io)?, seats, old_dealers),
            Self::Join { network, relay, attempt, identity, out_dir, previous, pin, quorum, old_share } => {
                let mut manifest = NetworkManifest::load(network)?;
                let ids = manifest.member_pubkeys()?;
                validate(ids.len(), &manifest.stakes(), manifest.genesis_pool.is_some())?;
                manifest.step_chain()?;
                let handoff = manifest.handoff()?;
                if handoff.instance != manifest.vault_address()? || handoff.committee_size as usize != ids.len()
                    || handoff.members_root != roster_root(&ids, &manifest.stakes())
                    || manifest.members.iter().enumerate().any(|(i, m)| m.index as usize != i) {
                    return Err("flow roster differs from the manifest handoff".into());
                }
                if attempt.is_empty() { return Err("give this attempt a name".into()); }
                let parent = previous.map(|path| {
                    let pin = decode_hex_exact("pin", pin.as_deref().ok_or("missing previous digest")?)?;
                    Public::from_bytes(pin, &read_bounded(&path)?).map_err(fault)
                }).transpose()?;
                let (first, batches) = match &parent {
                    Some(old) => (old.checks().first + u64::from(old.checks().slots), manifest.max_seqs_per_epoch),
                    None => (0, manifest.first_epoch_seqs.unwrap_or(manifest.max_seqs_per_epoch)),
                };
                let role = if let Some(path) = old_share {
                    let mut bytes = read_bounded(&path)?;
                    let old = FlowSeatSecret::from_bytes(&bytes);
                    bytes.fill(0);
                    Role::Old(old.map_err(|e| format!("old seat {e:?}"))?)
                } else {
                    let identity = load_ed25519_signing_key(identity.ok_or("missing identity")?)?;
                    let seat = ids.iter().position(|k| *k == identity.verifying_key().to_bytes()).ok_or("identity outside roster")?;
                    let out = out_dir.as_ref().ok_or("missing output directory")?;
                    if out.exists() { return Err(format!("choose a new output directory, {} exists", out.display())); }
                    Role::New(seat as u16, Operator::new(identity, super::fresh_secret()?))
                };
                let threshold = threshold(ids.len(), &manifest.stakes()).ok_or("no threshold for these stakes")?;
                let session = Session {
                    instance: manifest.vault_address()?, ids, attempt: *blake3::hash(attempt.as_bytes()).as_bytes(),
                    first, slots: window(batches)?, threshold,
                    previous: parent.as_ref().map(|p| (p, quorum)),
                };
                if let Some((public, seat)) = session.join(relay, role)? {
                    let dir = out_dir.ok_or("missing output directory")?;
                    fs::create_dir(&dir).map_err(io)?;
                    store(&dir.join("keys"), seat)?;
                    fs::write(dir.join("flow.public"), public.to_bytes()).map_err(io)?;
                    fs::write(dir.join("flow.digest"), hex::encode(public.digest())).map_err(io)?;
                    if parent.is_none() {
                        let pool = manifest.genesis_pool.as_mut().ok_or("missing pool")?;
                        let (key, checks) = public_keys(&public);
                        pool.flow_epoch_key_hex = Some(key);
                        pool.flow_share_keys_hex = Some(checks);
                        manifest.save(dir.join("network.toml"))?;
                    } else {
                        fs::write(dir.join("flow.epoch"), public.key().to_bytes()).map_err(io)?;
                        fs::write(dir.join("flow.checks"), public.checks().to_bytes()).map_err(io)?;
                    }
                    println!("Compare and pin this Flow digest before installing the epoch  {}", hex::encode(public.digest()));
                }
                Ok(())
            }
        }
    }
}

fn read_bounded(path: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    fs::File::open(path).map_err(io)?.take(MAX_FRAME as u64 + 1).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len() > MAX_FRAME { return Err("oversize flow file".into()); }
    Ok(bytes)
}


enum Role {
    New(u16, Operator),
    Old(FlowSeatSecret),
}

struct Session<'a> {
    instance: Hash,
    ids: Vec<Hash>,
    attempt: Hash,
    first: u64,
    slots: u32,
    threshold: usize,
    previous: Option<(&'a Public, Vec<u16>)>,
}

impl Session<'_> {
    fn join(&self, addr: SocketAddr, role: Role) -> Result<Option<(Public, FlowSeatSecret)>, String> {
        let n = self.ids.len();
        let mut stream = socket(TcpStream::connect_timeout(&addr, Duration::from_secs(30)).map_err(io)?)?;
        match &role {
            Role::New(i, op) => {
                stream.write_all(&[0, *i as u8]).map_err(io)?;
                send(&mut stream, &op.registration())?;
            }
            Role::Old(old) => stream.write_all(&[1, old.seat as u8]).map_err(io)?,
        }
        let roster = self.ids.iter().map(|&id| {
            Member::verify(id, &read(&mut stream, 2048)?).map_err(fault)
        }).collect::<Result<Vec<_>, String>>()?;
        let plan = Plan::new(self.instance, self.attempt, self.first, self.slots,
            self.threshold, roster, self.previous.clone()).map_err(fault)?;
        match role {
            Role::Old(secret) => {
                send(&mut stream, &plan.reshare(&secret, super::fresh_secret()?).map_err(fault)?)?;
                Ok(None)
            }
            Role::New(seat, op) => {
                if self.previous.is_none() { send(&mut stream, &plan.deal(seat, &op).map_err(fault)?)?; }
                let deals = receive(&mut stream, plan.dealers().len(), plan.frame_limit())?;
                let transcript = plan.collect(&deals).map_err(fault)?;
                let pending = transcript.receive(seat, &op).map_err(fault)?;
                send(&mut stream, pending.receipt())?;
                let receipts = receive(&mut stream, n, MAX_RECEIPT)?;
                let public = transcript.finish(&receipts).map_err(fault)?;
                let secret = pending.activate(&public).map_err(fault)?;
                Ok(Some((public, secret)))
            }
        }
    }
}

fn socket(s: TcpStream) -> Result<TcpStream, String> {
    s.set_nonblocking(false).map_err(io)?;
    s.set_read_timeout(Some(TIMEOUT)).map_err(io)?;
    s.set_write_timeout(Some(TIMEOUT)).map_err(io)?;
    Ok(s)
}

fn send(stream: &mut TcpStream, frame: &[u8]) -> Result<(), String> {
    if frame.len() > MAX_FRAME { return Err("flow frame too large".into()); }
    stream.write_all(&(frame.len() as u32).to_le_bytes()).and_then(|_| stream.write_all(frame)).map_err(io)
}

fn read(stream: &mut TcpStream, max: usize) -> Result<Vec<u8>, String> {
    let mut len = [0; 4];
    stream.read_exact(&mut len).map_err(io)?;
    let n = u32::from_le_bytes(len) as usize;
    if n == 0 || n > max { return Err("invalid flow frame length".into()); }
    let mut frame = vec![0; n];
    stream.read_exact(&mut frame).map_err(io)?;
    Ok(frame)
}

fn receive(stream: &mut TcpStream, count: usize, max: usize) -> Result<Vec<Vec<u8>>, String> {
    (0..count).map(|_| read(stream, max)).collect()
}

fn broadcast(peers: &mut [TcpStream], messages: &[Vec<u8>]) -> Result<(), String> {
    for peer in peers {
        for message in messages { send(peer, message)?; }
    }
    Ok(())
}

/// The two routing bytes only select a socket. Every client checks the actual signer against
/// its own roster, and the previous Flow signing keys identify the old dealers.
pub(super) fn relay_once(listener: TcpListener, n: usize, old_dealers: usize) -> Result<(), String> {
    // It has no manifest, and carries public and encrypted messages alone. Each operator that joins looks at the stakes itself.
    validate(n, &[], true)?;
    if old_dealers > MAX_SEATS { return Err("invalid old quorum size".into()); }
    listener.set_nonblocking(true).map_err(io)?;
    let deadline = Instant::now() + TIMEOUT;
    let mut new = std::collections::BTreeMap::new();
    let mut old = std::collections::BTreeMap::new();
    while new.len() + old.len() < n + old_dealers {
        if Instant::now() >= deadline { return Err("flow registration deadline elapsed".into()); }
        let mut stream = match listener.accept() {
            Ok((s, _)) => socket(s)?,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(20));
                continue;
            }
            Err(e) => return Err(io(e)),
        };
        let mut route = [0; 2];
        stream.read_exact(&mut route).map_err(io)?;
        let [role, i] = route;
        let group = match role {
            0 if usize::from(i) < n => &mut new,
            1 if usize::from(i) < MAX_SEATS && old.len() < old_dealers => &mut old,
            _ => return Err("unexpected flow route".into()),
        };
        if group.insert(i, stream).is_some() { return Err(format!("duplicate flow route {role}/{i}")); }
    }
    let old_routes = old.keys().copied().collect::<Vec<_>>();
    let mut seats = new.into_values().collect::<Vec<_>>();
    let mut old = old.into_values().collect::<Vec<_>>();
    // A routing failure names the socket only. Only verified frames establish a signer.
    let inputs = |sockets: &mut [TcpStream], phase: &str, routes: &[u8], max| {
        sockets.iter_mut().enumerate().map(|(i, s)| {
            read(s, max).map_err(|e| format!("{phase} on route {}: {e}", routes.get(i).copied().unwrap_or(i as u8)))
        }).collect::<Result<Vec<_>, String>>()
    };
    let registrations = inputs(&mut seats, "registration", &[], 2048)?;
    broadcast(&mut seats, &registrations)?;
    broadcast(&mut old, &registrations)?;
    let dealers = if old.is_empty() { &mut seats } else { &mut old };
    let packets = inputs(dealers, "deal", &old_routes, MAX_FRAME)?;
    broadcast(&mut seats, &packets)?;
    let receipts = inputs(&mut seats, "receipt", &[], MAX_RECEIPT)?;
    broadcast(&mut seats, &receipts)
}
