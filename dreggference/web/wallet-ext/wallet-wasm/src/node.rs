// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node of the pinned network answers, checked against its committee, and the L1 transactions of the wallet's own.
//!
//! **A node is not believed.** [`Account::verify`] takes a batch header by [`light::verify`] and opens the account under that header's
//! state by the code that L1 opens it with ([`wind_out::account`]). [`Exits::read`] takes what a batch pays only when it is the header's
//! root. A node that has no account, or keeps one back, cannot be caught here: nothing proves an absence.
//!
//! **What is made here is read as if a page had made it.** [`Deposit`] and [`Claim`] give an unsigned transaction. The wallet shows and
//! signs it by [`crate::intent::review`], which knows nothing of where it came from.

use dsig_solana_wire::bridge_vault::{
    B_CLAIMED, B_DIGEST, B_EXITS, B_PAYER, B_SETTLER, BATCH_LEN, BATCH_SEED, CLAIM, DEPOSIT, DEPOSIT_SEED, EXIT_DEPTH, HEADER_BYTES, Header, MAX_EXITS, MOST_AT_ONCE, V_DEPOSITS, V_SEQ, VAULT_SEED, VAULT_SPACE,
    exit_leaf, exit_node, paid_to,
};
use dsig_solana_wire::claim_run::{Reader, dg};
use dsig_solana_wire::crossing::{AWAY, HOME, S_DATA, S_KEY, S_MARK, S_OWNER, S_PHASE, S_VAULT, SHELL_SEED, TAKEN, marked};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{BACK, Crossing, EMPTY_DATA, VALUE};
use dsig_solana_wire::wind_out;
use ed25519_dalek::VerifyingKey;
use sha2::{Digest as _, Sha256};

use crate::engine::step::{short, wide};
use crate::engine::{solana_key, NATIVE};
use crate::intent::{KeyDesc, Pins, pinned};
use crate::json::{Bytes, Hex, Num};
use crate::light;
use crate::solana::{BUDGET, SYSTEM, base58};
use dsig_solana_wire::claim_run::BRIDGE;

type Address = [u8; 32];

// --- Accounts ---

record! {
    /// The bytes of a Solana account that came down, and the number it left L1 under.
    #[derive(Clone, Debug)]
    pub told struct Held {
        owner: Hex<32>,
        data: Bytes,
        number: Num,
    }
}

record! {
    /// An account as a node shows it, beside the [`light::Package`] of the batch it is of.
    #[derive(Clone, Debug)]
    pub told struct Account {
        address: Hex<32>,
        /// What opens it: the kind of an escape, which is not looked at, and [`wind_out::account`]'s data.
        opening: Bytes,
        held: Option<Held>,
    }
}

record! {
    /// An account the committee's header has.
    #[derive(Debug)]
    pub struct Shown {
        pub seq: Num,
        pub lamports: Num,
        pub asset: Num,
        pub tokens: Num,
        /// Of an account under a key: its updates so far, its state, and whether the key is one of this wallet's.
        pub nonce: Option<Num>,
        pub commitment: Option<Hex<50>>,
        pub mine: bool,
        /// What the account is under.
        pub under: Option<Hex<32>>,
        /// A Solana account of lamports alone, which nobody but its address's key moves.
        pub plain: bool,
        /// Of a Solana account that came down.
        pub held: Option<Held>,
    }
}

impl Account {
    pub fn at(&self) -> [u8; 32] {
        self.address.0
    }

    pub fn verify(&self, anchor: &[u8; light::ANCHOR_BYTES], package: &[u8], me: Option<&Address>, one_time: Option<&[u8; 32]>) -> Result<Shown, String> {
        let h = light::verify(anchor, package)?;
        let mut r = Reader(self.opening.0.get(1..).ok_or("Not an account's opening.")?);
        let rec = wind_out::account(&h.post_state.0, h.inbox.0, &mut r).ok().filter(|_| r.0.is_empty());
        let [key, x, m, _, commitment, port] = rec.ok_or("The account does not open under the committee's header.")?;
        if key != short(&solana_key(&self.address.0)) {
            return Err("The node shows another account.".into());
        }
        let shown = |lamports, asset, tokens| Shown {
            seq: h.seq, lamports: Num(lamports), asset: Num(asset), tokens: Num(tokens), nonce: None, commitment: None, mine: false, under: None, plain: false, held: None,
        };
        match m[0] {
            1 if self.held.is_none() && x == EMPTY_DATA => Ok(Shown { plain: true, ..shown(m[1], NATIVE, 0) }),
            1..=3 => {
                let held = self.held.as_ref().ok_or("The node does not show whose the account is.")?;
                if marked(held.number.0, &held.owner.0, &held.data.0) != x {
                    return Err("The account's bytes are not the ones the committee's header has.".into());
                }
                Ok(Shown { held: Some(held.clone()), ..if m[0] == 2 { shown(m[1], m[2], m[3]) } else { shown(m[1], NATIVE, 0) } })
            }
            5 | 6 => {
                let mine = me.is_some_and(|a| x == short(&KeyDesc::Signer { key: Hex(*a) }.digest())) || one_time.is_some_and(|k| x == dg(k));
                let holds = match port[0] {
                    0 => shown(0, NATIVE, 0),
                    1 => shown(port[1], NATIVE, 0),
                    _ => shown(port[1], port[2], port[3]),
                };
                Ok(Shown { nonce: Some(Num(m[1])), commitment: Some(Hex(wide(&commitment))), mine, under: Some(Hex(wide(&x)[..32].try_into().expect("32 bytes"))), ..holds })
            }
            _ => Err("An account of a kind the wallet does not know.".into()),
        }
    }
}

record! {
    /// What the shell of an account that crosses says on L1.
    #[derive(Debug)]
    pub struct Away {
        /// `taken`, `away`, `home` or `fetched`.
        pub phase: String,
        pub owner: Hex<32>,
        pub number: Num,
        pub bytes: usize,
    }
}

/// The shell `data` of the account at `address`, of the pinned vault.
pub fn shell(address: &Address, data: &[u8], pins: &Pins) -> Result<Away, String> {
    let vault = pinned(pins.vault, "vault")?.0;
    if data.len() < S_DATA || !data.starts_with(SHELL_SEED) || data[S_KEY..S_OWNER] != *address || data[S_VAULT..S_KEY] != vault {
        return Err("Not the account's shell at the pinned vault.".into());
    }
    let phase = match data[S_PHASE] {
        TAKEN => "taken",
        AWAY => "away",
        HOME => "home",
        _ => "fetched",
    };
    Ok(Away { phase: phase.into(), owner: Hex(data[S_OWNER..S_OWNER + 32].try_into().expect("32 bytes")), number: Num(le(data, S_MARK)), bytes: data.len() - S_DATA })
}

// --- Places on L1 ---

fn le(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

/// The address of the pinned program with these seeds: of the first bump, from 255 down, whose digest is no point of the curve.
pub(crate) fn derived(seeds: &[&[u8]], program: &Address) -> Address {
    with_bump(seeds, program).0
}

pub(crate) fn with_bump(seeds: &[&[u8]], program: &Address) -> (Address, u8) {
    let at = |bump: u8| -> Address {
        let h = seeds.iter().fold(Sha256::new(), |h, s| h.chain_update(s));
        h.chain_update([bump]).chain_update(program).chain_update(b"ProgramDerivedAddress").finalize().into()
    };
    (0..=255).rev().map(|b| (at(b), b)).find(|(a, _)| VerifyingKey::from_bytes(a).is_err()).expect("half of all digests are no points")
}

fn batch_record(pins: &Pins, seq: u64) -> Result<Address, String> {
    Ok(derived(&[BATCH_SEED, &pinned(pins.vault, "vault")?.0, &seq.to_le_bytes()], &pinned(pins.bridge, "bridge")?.0))
}

record! {
    /// Addresses on L1, in base 58.
    #[derive(Debug)]
    pub struct Places {
        pub vault: String,
        /// Where the record can be of what the batch pays: at the batch, or at one before it that was settled with it at once, the nearest first. It is closed when all in it is claimed.
        pub records: Vec<String>,
        /// The shell of an account that crosses.
        pub shell: Option<String>,
    }
}

pub fn places(pins: &Pins, seq: Option<Num>, account: Option<Hex<32>>) -> Result<Places, String> {
    let bridge = pinned(pins.bridge, "bridge")?.0;
    Ok(Places {
        vault: base58(&pinned(pins.vault, "vault")?.0),
        records: match seq {
            Some(s) => (s.0.saturating_sub(MOST_AT_ONCE as u64 - 1)..=s.0).rev().map(|n| Ok(base58(&batch_record(pins, n)?))).collect::<Result<_, String>>()?,
            None => vec![],
        },
        shell: account.map(|a| base58(&derived(&[SHELL_SEED, &a.0], &bridge))),
    })
}

record! {
    /// The pinned vault's account on L1.
    #[derive(Debug)]
    pub struct Vault {
        /// Batches settled, and entries of its queue.
        pub settled: Num,
        pub deposits: Num,
    }
}

pub fn vault(data: &[u8]) -> Result<Vault, String> {
    if data.len() != VAULT_SPACE || !data.starts_with(VAULT_SEED) {
        return Err("Not a vault of this version.".into());
    }
    Ok(Vault { settled: Num(le(data, V_SEQ)), deposits: Num(le(data, V_DEPOSITS)) })
}

// --- Transactions ---

struct Instruction<'a> {
    program: Address,
    /// Each with whether it signs and whether it is written.
    accounts: &'a [(Address, bool, bool)],
    data: Vec<u8>,
}

fn compact(out: &mut Vec<u8>, n: usize) {
    if n < 0x80 { out.push(n as u8) } else { out.extend([n as u8 | 0x80, (n >> 7) as u8]) }
}

/// Compute units for a call of the vault's program.
const UNITS: u32 = 400_000;

/// An unsigned transaction on L1 that `payer` pays for and signs alone.
fn transaction(payer: &Address, blockhash: &Address, call: Instruction<'_>) -> Bytes {
    let budget = Instruction { program: BUDGET, accounts: &[], data: [&[2][..], &UNITS.to_le_bytes()].concat() };
    message(payer, blockhash, &[budget, call])
}

/// The same with these instructions alone, for L1 or for the ledger, by its lifetime.
fn message(payer: &Address, lifetime: &Address, instructions: &[Instruction<'_>]) -> Bytes {
    compile(payer, lifetime, instructions, false)
}

/// A single custody instruction. The encrypted inbox exceeds a legacy packet even with an empty body.
pub(crate) fn custody_transaction(
    payer: &Address, lifetime: &Address, program: Address,
    metas: &[dsig_solana_wire::bridge_vault::V3AccountMeta], data: Vec<u8>,
) -> Bytes {
    let accounts: Vec<_> = metas.iter().map(|m| (m.pubkey, m.is_signer, m.is_writable)).collect();
    let call = Instruction { program, accounts: &accounts, data };
    if call.data.len() > 1232 {
        compile(payer, lifetime, &[call], true)
    } else {
        let budget = Instruction { program: BUDGET, accounts: &[], data: [&[2][..], &CUSTODY_UNITS.to_le_bytes()].concat() };
        message(payer, lifetime, &[budget, call])
    }
}

const CUSTODY_UNITS: u32 = 1_400_000;

fn compile(payer: &Address, lifetime: &Address, instructions: &[Instruction<'_>], v1: bool) -> Bytes {
    let all = || instructions.iter();
    let mut keys = vec![(*payer, true, true)];
    for (k, signs, written) in all().flat_map(|i| i.accounts.iter().copied()).chain(all().map(|i| (i.program, false, false))) {
        match keys.iter_mut().find(|e| e.0 == k) {
            Some(e) => (e.1, e.2) = (e.1 | signs, e.2 | written),
            None => keys.push((k, signs, written)),
        }
    }
    keys.sort_by_key(|e| (!e.1, !e.2));
    let count = |f: fn(&(Address, bool, bool)) -> bool| keys.iter().filter(|e| f(e)).count() as u8;
    let at = |k: &Address| keys.iter().position(|e| e.0 == *k).expect("a key of the message") as u8;
    let signers = count(|e| e.1);
    let header = [signers, count(|e| e.1 && !e.2), count(|e| !e.1 && !e.2)];
    if v1 {
        // SIMD-0385. Fixed-width instruction headers precede all payloads.
        // Bits 2 and 3 request compute and loaded account bytes. Both default to zero.
        let mut out = vec![0x81];
        out.extend(header);
        out.extend(12u32.to_le_bytes());
        out.extend(lifetime);
        out.extend([instructions.len() as u8, keys.len() as u8]);
        keys.iter().for_each(|e| out.extend(e.0));
        out.extend(CUSTODY_UNITS.to_le_bytes());
        out.extend((64u32 << 20).to_le_bytes());
        for i in all() {
            out.extend([at(&i.program), i.accounts.len() as u8]);
            out.extend((i.data.len() as u16).to_le_bytes());
        }
        for i in all() {
            out.extend(i.accounts.iter().map(|a| at(&a.0)));
            out.extend(&i.data);
        }
        out.resize(out.len() + 64 * signers as usize, 0);
        return Bytes(out);
    }
    let mut out = [vec![signers], vec![0; 64 * signers as usize], header.to_vec()].concat();
    compact(&mut out, keys.len());
    keys.iter().for_each(|e| out.extend(e.0));
    out.extend(lifetime);
    compact(&mut out, instructions.len());
    for i in all() {
        out.push(at(&i.program));
        compact(&mut out, i.accounts.len());
        out.extend(i.accounts.iter().map(|a| at(&a.0)));
        compact(&mut out, i.data.len());
        out.extend(&i.data);
    }
    Bytes(out)
}

record! {
    /// Lamports of this wallet's address on L1 for an account of the ledger, given back to that address if no batch takes them. The blob
    /// is the vault's account.
    #[derive(Clone, Copy, Debug)]
    pub struct Deposit {
        to: Hex<32>,
        lamports: Num,
        blockhash: Hex<32>,
    }
}

impl Deposit {
    pub fn transaction(&self, pins: &Pins, me: &Address, data: &[u8]) -> Result<Bytes, String> {
        let (program, at) = (pinned(pins.bridge, "bridge")?.0, pinned(pins.vault, "vault")?.0);
        let entry = derived(&[DEPOSIT_SEED, &at, &vault(data)?.deposits.0.to_le_bytes()], &program);
        let data = [&[DEPOSIT][..], &self.lamports.0.to_le_bytes(), &solana_key(&self.to.0), me].concat();
        let accounts = [(*me, true, true), (at, false, true), (entry, false, true), (SYSTEM, false, false)];
        Ok(transaction(me, &self.blockhash.0, Instruction { program, accounts: &accounts, data }))
    }
}

/// The message for the ledger by which `lamports` of the wallet's Solana account there go to its address on L1, unsigned. `nonce` tells it from
/// another like it.
pub fn home(pins: &Pins, me: &Address, lamports: Num, nonce: Num) -> Result<Bytes, String> {
    let name = pins.solana.ok_or("the pinned network runs no Solana messages")?.0;
    let lifetime: Address = [&name[..24], &nonce.0.to_le_bytes()].concat().try_into().expect("32 bytes");
    let data = [&[1][..], &lamports.0.to_le_bytes(), me].concat();
    Ok(message(me, &lifetime, &[Instruction { program: BRIDGE, accounts: &[(*me, true, true)], data }]))
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub told struct Paid {
        to: Hex<32>,
        lamports: Num,
        /// Of a [`Crossing`].
        kind: Num,
        data: Hex<32>,
    }
}

record! {
    /// What a batch pays, as a node says it.
    #[derive(Clone, Debug)]
    pub told struct Exits {
        header: Hex<HEADER_BYTES>,
        exits: Vec<Paid>,
    }
}

/// The root over `exits` where L1 settles them at once from batch `first` on, and the path of each.
fn tree(exits: &[Paid], vault: &Address, first: u64) -> Result<(Address, Vec<[Address; EXIT_DEPTH]>), String> {
    if exits.len() > MAX_EXITS {
        return Err("More exits than a settlement has.".into());
    }
    let (k, mut level) = (HostKeccak256, vec![[0; 32]; MAX_EXITS]);
    for (i, (leaf, x)) in level.iter_mut().zip(exits).enumerate() {
        let x = Crossing { to: short(&solana_key(&x.to.0)), n: x.lamports.0, kind: x.kind.0, data: dg(&x.data.0) };
        *leaf = exit_leaf(&k, vault, first, i as u32, &x);
    }
    let mut paths = vec![[[0; 32]; EXIT_DEPTH]; exits.len()];
    for d in 0..EXIT_DEPTH {
        paths.iter_mut().enumerate().for_each(|(i, p)| p[d] = level[(i >> d) ^ 1]);
        level = level.chunks(2).map(|c| exit_node(&k, &c[0], &c[1])).collect();
    }
    Ok((level[0], paths))
}

impl Exits {
    /// The header, whose exits these are.
    fn read(&self, pins: &Pins) -> Result<Header, String> {
        let h = Header::from_bytes(&self.header.0);
        if h.instance != pinned(pins.vault, "vault")?.0 {
            return Err("The batch is of another vault.".into());
        }
        if tree(&self.exits, &h.instance, h.seq)?.0 != h.exits_root {
            return Err("The exits are not the ones the batch's header has.".into());
        }
        Ok(h)
    }

    /// Checked against the header: the number of each exit that pays `to` lamports alone.
    pub fn paying(&self, pins: &Pins, to: &Address) -> Result<Vec<usize>, String> {
        self.read(pins)?;
        Ok(self.exits.iter().enumerate().filter(|(_, x)| x.to.0 == *to && matches!(x.kind.0, VALUE | BACK)).map(|x| x.0).collect())
    }
}

/// Which exits the batch's record has as claimed. The record is closed, and `record` empty, when all are.
pub fn claimed(record: &[u8], index: usize) -> bool {
    record.get(B_CLAIMED + index / 8).is_none_or(|b| b >> (index % 8) & 1 == 1)
}

record! {
    /// Batches after one another that L1 settled at once, most often one. What they all pay is in one record, at the number of the first.
    #[derive(Clone, Debug)]
    pub struct AtOnce {
        of: Vec<Exits>,
    }
}

/// What a record says of [`AtOnce`]: the batches' payments in order, their paths, and where those of batch `seq` begin.
struct Recorded {
    first: Header,
    all: Vec<Paid>,
    paths: Vec<[Address; EXIT_DEPTH]>,
    from: usize,
}

impl AtOnce {
    /// Whether `record` is of these batches and no more: its digest is the last one's.
    pub fn is_whole(&self, record: &[u8]) -> Result<bool, String> {
        let last = self.of.last().ok_or("No batch.")?;
        Ok(record.get(B_DIGEST..B_EXITS) == Some(&Header::from_bytes(&last.header.0).digest(&HostKeccak256)[..]))
    }

    fn read(&self, pins: &Pins, seq: u64, record: &[u8]) -> Result<Recorded, String> {
        let headers = self.of.iter().map(|x| x.read(pins)).collect::<Result<Vec<_>, _>>()?;
        let first = *headers.first().ok_or("No batch.")?;
        if headers.windows(2).any(|h| h[1].seq != h[0].seq + 1 || h[1].trail != h[0].leaves(&HostKeccak256)) || !self.is_whole(record)? {
            return Err("These are not the batches that Solana settled at once.".into());
        }
        let before = headers.iter().position(|h| h.seq == seq).ok_or("The batch is not among those that Solana settled at once.")?;
        let all: Vec<Paid> = self.of.iter().flat_map(|x| x.exits.iter().cloned()).collect();
        let (root, paths) = tree(&all, &first.instance, first.seq)?;
        if record.get(B_EXITS..B_SETTLER) != Some(&root[..]) {
            return Err("The exits are not the ones that Solana has.".into());
        }
        Ok(Recorded { first, all, paths, from: self.of[..before].iter().map(|x| x.exits.len()).sum() })
    }

    /// Whether exit `index` of batch `seq` is claimed.
    pub fn is_claimed(&self, pins: &Pins, seq: u64, index: usize, record: &[u8]) -> Result<bool, String> {
        Ok(claimed(record, self.read(pins, seq, record)?.from + index))
    }
}

record! {
    /// L1's payment of exit `index` of batch `seq`, which anybody may ask for. The blob is the record of the batches that settled with it.
    #[derive(Clone, Debug)]
    pub struct Claim {
        of: AtOnce,
        seq: Num,
        index: usize,
        blockhash: Hex<32>,
    }
}

impl Claim {
    pub fn transaction(&self, pins: &Pins, me: &Address, record: &[u8]) -> Result<Bytes, String> {
        let record: &[u8; BATCH_LEN] = record.try_into().map_err(|_| "The batch is not settled, or all it pays is claimed.")?;
        let r = self.of.read(pins, self.seq.0, record)?;
        let (h, index) = (r.first, r.from + self.index);
        let (x, path) = r.all.get(index).zip(r.paths.get(index)).ok_or("No exit of that number.")?;
        if claimed(record, index) {
            return Err("The exit is claimed already.".into());
        }
        let data = [&[CLAIM][..], &h.seq.to_le_bytes(), &(index as u32).to_le_bytes(), &x.lamports.0.to_le_bytes(), &x.kind.0.to_le_bytes(), &x.data.0, path.as_flattened()].concat();
        let payer: Address = record[B_PAYER..B_PAYER + 32].try_into().expect("32 bytes");
        let accounts = [(h.instance, false, true), (batch_record(pins, h.seq)?, false, true), (paid_to(record, &x.to.0), false, true), (payer, false, true)];
        Ok(transaction(me, &self.blockhash.0, Instruction { program: pinned(pins.bridge, "bridge")?.0, accounts: &accounts, data }))
    }
}
