// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the emitted SSQBDEC1 program, including the actual query loop, and
//! what it refuses. A changed payload goes to the host verifier and to the
//! program, and both have to refuse it. Every refused transaction has to
//! stop at one of the program's own checks and leave the state account as
//! it was.
use dsig_lastproof::hash::digests;
use dsig_solana_wire::{
    field::Ext3 as E,
    ssqbdec1::{self, BATCH, CRANKS, Circuit, Error, Frame, HEADER, PAYLOAD, PROOF_PREFIX},
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::sync::LazyLock;

const ID: Address = Address::new_from_array([174; 32]);
const PROOF: Address = Address::new_from_array([175; 32]);
const STATE: Address = Address::new_from_array([176; 32]);
const ELSEWHERE: Address = Address::new_from_array([177; 32]);
const HEIR: Address = Address::new_from_array([178; 32]);
const BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const STATE_LEN: usize = 448;
const LAMPORTS: u64 = 4_000_000_000;
/// A check of the program that does not hold loads from this address.
const FAULT: &str = "at address 0xdead00000000";

/// The four batch digests follow the fields of the transcript.
const DIGESTS: usize = 1304;
const QUERY: usize = 2960;
const BATCH_BYTES: usize = BATCH * QUERY;
/// Where a stage begins in a query, its leaf bytes and its siblings: five
/// stages of the witness, then five of the structure.
const STAGES: [(usize, usize, usize); 10] = [
    (0, 48, 8),
    (304, 48, 7),
    (576, 48, 6),
    (816, 48, 5),
    (1024, 48, 4),
    (1200, 96, 12),
    (1680, 96, 10),
    (2096, 96, 8),
    (2448, 96, 6),
    (2736, 96, 4),
];

fn sha(b: &[u8]) -> [u8; 32] {
    let mut d = [0; 32];
    digests(b, b.len(), std::slice::from_mut(&mut d));
    d
}

// Four independent row constraints. Every public word has a nonzero
// coefficient. Use non-base-field values to exercise the tower operations.
// The matrices do not depend on the frame, the witness does.
fn sample(frame: &Frame) -> (Circuit, [E; 32]) {
    let mut m = [[E::ZERO; 256]; 4];
    let mut w = [E::ZERO; 32];
    for g in 0..4 {
        let mut a = E::ZERO;
        for i in 0..8 {
            let j = 8 * g + i;
            let c = E([1 + j as u64, 1, 0]);
            m[0][g + 4 * (2 * j + 1)] = c;
            a += c * E([
                u64::from_le_bytes(frame[8 * j..8 * j + 8].try_into().unwrap()),
                0,
                0,
            ]);
        }
        w[g] = E([41 + g as u64, 3, 5]);
        w[g + 4] = a * w[g] + E::ONE;
        m[1][g + 8 * g] = E::ONE;
        m[2][g + 8 * (g + 4)] = E::ONE;
        m[3][g] = E::ONE;
    }
    (Circuit(m), w)
}

/// A frame, the key of the sample circuit and an accepted payload.
struct Proved {
    frame: Frame,
    key: [u8; 32],
    payload: Vec<u8>,
}

fn proved(frame: Frame) -> Proved {
    let (c, w) = sample(&frame);
    let key = c.key_id(sha);
    let payload = c.prove(sha, key, &frame, &w).unwrap();
    assert_eq!(payload.len(), PAYLOAD);
    assert_eq!(HEADER, DIGESTS + 32 * CRANKS);
    assert_eq!(PAYLOAD, HEADER + CRANKS * BATCH_BYTES);
    let mut end = 0;
    for (at, leaf, siblings) in STAGES {
        assert_eq!(at, end);
        end = at + leaf + 32 * siblings;
    }
    assert_eq!(end, QUERY);
    let mut again = payload.clone();
    (0..CRANKS).for_each(|b| redigest(&mut again, b));
    assert_eq!(again, payload);
    assert_eq!(own_key(&payload), key);
    Proved {
        frame,
        key,
        payload,
    }
}

static ONE: LazyLock<Proved> =
    LazyLock::new(|| proved(std::array::from_fn(|i| (i * 17 + 33) as u8)));
static TWO: LazyLock<Proved> =
    LazyLock::new(|| proved(std::array::from_fn(|i| (i * 29 + 5) as u8)));

/// Write the digest of a batch as the payload now has it, so that a change
/// inside the batch reaches the checks of its queries.
fn redigest(payload: &mut [u8], batch: usize) {
    let at = HEADER + batch * BATCH_BYTES;
    let digest = sha(&payload[at..at + BATCH_BYTES]);
    payload[DIGESTS + 32 * batch..][..32].copy_from_slice(&digest);
}

/// The key the program derives and writes to the state: it pins none.
fn own_key(payload: &[u8]) -> [u8; 32] {
    let mut b = b"SSQBMOS2".to_vec();
    for word in [2u64, 6, (CRANKS * BATCH) as u64 + (4 << 32)] {
        b.extend(word.to_le_bytes());
    }
    b.extend(&payload[256..368]);
    sha(&b)
}

/// The host verifier on what the program is given: a payload alone, under
/// the frame and the key that the payload names.
fn host(payload: &[u8]) -> Result<ssqbdec1::Openings, Error> {
    let frame: Frame = payload[..256].try_into().unwrap();
    ssqbdec1::verify(sha, own_key(payload), &frame, payload)
}

/// The units a transaction used, with the error and log of a failed one.
/// A program that faults is charged its whole budget; the units it had used
/// until then are in its log line.
type Sent = Result<u64, (u64, String)>;

struct World {
    svm: LiteSVM,
    faults: Vec<String>,
}

impl World {
    fn new() -> (Self, Keypair) {
        let mut svm = LiteSVM::new();
        svm.add_program_from_file(
            ID,
            concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/decider.so"),
        )
        .unwrap();
        let mut world = Self {
            svm,
            faults: vec![],
        };
        let payer = world.fund();
        world.reset();
        (world, payer)
    }

    fn fund(&mut self) -> Keypair {
        let key = Keypair::new();
        self.svm.airdrop(&key.pubkey(), 10_000_000_000).unwrap();
        key
    }

    fn put(&mut self, at: Address, owner: Address, data: Vec<u8>) {
        let account = Account {
            data,
            owner,
            lamports: LAMPORTS,
            ..Account::default()
        };
        self.svm.set_account(at, account).unwrap()
    }

    /// The state account as the first call has to find it.
    fn reset(&mut self) {
        self.put(STATE, ID, vec![0; STATE_LEN])
    }

    fn upload(&mut self, payload: &[u8]) {
        self.upload_after([0; PROOF_PREFIX], payload)
    }

    fn upload_after(&mut self, prefix: [u8; PROOF_PREFIX], payload: &[u8]) {
        self.put(PROOF, Address::default(), [&prefix[..], payload].concat())
    }

    fn state(&self) -> Vec<u8> {
        self.svm.get_account(&STATE).unwrap().data
    }

    fn status(&self) -> u64 {
        u64::from_le_bytes(self.state()[..8].try_into().unwrap())
    }

    fn send_all(&mut self, signers: &[&Keypair], calls: Vec<Instruction>) -> Sent {
        let mut ixs = vec![Instruction {
            program_id: BUDGET,
            accounts: vec![],
            data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
        }];
        ixs.extend(calls);
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(
            &ixs,
            Some(&signers[0].pubkey()),
            signers,
            self.svm.latest_blockhash(),
        );
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => {
                let logged = |line: &String| -> Option<u64> {
                    let units = line.strip_prefix("Program ")?.split(" consumed ").nth(1)?;
                    units.split(' ').next()?.parse().ok()
                };
                let units = e.meta.logs.iter().find_map(logged);
                Err((
                    units.unwrap_or(e.meta.compute_units_consumed),
                    format!("{:?} {:?}", e.err, e.meta.logs),
                ))
            }
        }
    }

    fn send(&mut self, signers: &[&Keypair], accounts: Vec<AccountMeta>, data: &[u8]) -> Sent {
        let call = Instruction {
            program_id: ID,
            accounts,
            data: data.to_vec(),
        };
        self.send_all(signers, vec![call])
    }

    /// The accounts of call 1 or 3 as the program wants them.
    fn accounts(payer: &Keypair, call: u8) -> Vec<AccountMeta> {
        let mut accounts = vec![
            AccountMeta::new_readonly(PROOF, false),
            AccountMeta::new(STATE, false),
        ];
        if call == 1 {
            accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
        }
        accounts
    }

    fn call(&mut self, payer: &Keypair, call: u8) -> Sent {
        self.send(&[payer], Self::accounts(payer, call), &[call])
    }

    fn expect(&mut self, holds: bool, what: impl FnOnce() -> String) {
        if !holds {
            self.faults.push(what())
        }
    }

    /// A refusal is a failed check of the program, with the state account
    /// as it was before. Returns the units the transaction used until then.
    fn refusal(&mut self, what: &str, before: Option<Account>, sent: Sent) -> u64 {
        self.expect(self.svm.get_account(&STATE) == before, || {
            format!("{what}: a refused transaction changed the state account")
        });
        match sent {
            Ok(_) => {
                self.faults.push(format!("{what}: accepted"));
                0
            }
            Err((units, why)) => {
                self.expect(why.contains(FAULT), || {
                    format!("{what}: failed, but at no check of the program: {why}")
                });
                units
            }
        }
    }

    fn refused(
        &mut self,
        what: &str,
        signers: &[&Keypair],
        accounts: Vec<AccountMeta>,
        data: &[u8],
    ) -> u64 {
        let before = self.svm.get_account(&STATE);
        let sent = self.send(signers, accounts, data);
        self.refusal(what, before, sent)
    }

    fn refused_call(&mut self, what: &str, payer: &Keypair, call: u8) -> u64 {
        self.refused(what, &[payer], Self::accounts(payer, call), &[call])
    }

    /// What the state account holds once a call has taken `p`.
    fn holds(&self, opener: &Keypair, p: &Proved, status: u64) {
        let s = self.state();
        assert_eq!(s.len(), STATE_LEN);
        assert_eq!(s[..8], status.to_le_bytes());
        assert_eq!(s[8..40], p.key);
        assert_eq!(s[40..72], PROOF.to_bytes());
        assert_eq!(s[72..104], sha(&p.payload[..HEADER]));
        assert_eq!(s[104..136], opener.pubkey().to_bytes());
        assert_eq!(s[136..392], p.frame);
        assert_eq!(s[392..] == [0; 56], status == 2);
    }

    /// Give a payload to a new state account: call 1, then call 3 until the
    /// program has decided or refuses. Returns how many calls it accepted
    /// and the units of the call it refused.
    fn run(&mut self, what: &str, payer: &Keypair, payload: &[u8]) -> (usize, u64) {
        self.reset();
        self.upload(payload);
        for (i, status) in [3u64, 4, 5, 2].into_iter().enumerate() {
            let before = self.svm.get_account(&STATE);
            match self.call(payer, if i == 0 { 1 } else { 3 }) {
                Ok(_) => assert_eq!(self.status(), status, "{what}"),
                sent => return (i, self.refusal(what, before, sent)),
            }
        }
        (CRANKS, 0)
    }

    /// One changed payload. The host verifier has to refuse it with `error`
    /// under the key and frame the payload names, and when those are not
    /// the ones of `p`, under the ones of `p` too. The program has to accept
    /// `calls` calls of it, refuse the next and so never decide. Returns the
    /// units of the refused call.
    fn both_refuse(
        &mut self,
        what: &str,
        payer: &Keypair,
        p: &Proved,
        changed: &[u8],
        error: Error,
        calls: usize,
    ) -> u64 {
        let said = host(changed).err();
        self.expect(said == Some(error), || {
            format!("{what}: the host verifier said {said:?}, not {error:?}")
        });
        if changed[..368] != p.payload[..368] {
            self.expect(
                ssqbdec1::verify(sha, p.key, &p.frame, changed).is_err(),
                || format!("{what}: the host verifier accepts it under the pinned key"),
            );
        }
        let (accepted, units) = self.run(what, payer, changed);
        self.expect(accepted == calls, || {
            format!("{what}: the program accepted {accepted} calls, not {calls}")
        });
        self.expect(accepted == CRANKS || self.status() != 2, || {
            format!("{what}: the program decided")
        });
        units
    }

    fn done(self) {
        assert!(self.faults.is_empty(), "{:#?}", self.faults);
    }
}

fn flipped(payload: &[u8], byte: usize, bit: usize) -> Vec<u8> {
    let mut changed = payload.to_vec();
    changed[byte] ^= 1 << bit;
    changed
}

#[test]
fn ssqbdec1_four_cranks() {
    let frame = std::array::from_fn(|i| (i * 17 + 33) as u8);
    let (c, w) = sample(&frame);
    let key = c.key_id(sha);
    assert_eq!(c.prove(sha, [0; 32], &frame, &w), Err(Error::Key));
    assert_eq!(
        c.prove(sha, key, &frame, &[E::ZERO; 32]),
        Err(Error::Gate(0))
    );
    let started = std::time::Instant::now();
    let payload = c.prove(sha, key, &frame, &w).unwrap();
    eprintln!(
        "SSQBDEC1 proof {} bytes in {:?}",
        payload.len(),
        started.elapsed()
    );
    let openings = ssqbdec1::verify(sha, key, &frame, &payload).unwrap();
    assert_eq!(openings.witness_root, ssqbdec1::witness_root(sha, &w));
    assert_eq!(openings.structure_root, c.registration(sha)[80..]);
    assert_eq!(
        ssqbdec1::verify(sha, [0; 32], &frame, &payload),
        Err(Error::Key)
    );
    // Check the Merkle paths and links at all ten stage offsets. Recompute
    // the enclosing batch digest to isolate the trajectory checks.
    for off in [0, 304, 576, 816, 1024, 1200, 1680, 2096, 2448, 2736] {
        let mut changed = payload.clone();
        changed[ssqbdec1::HEADER + off] ^= 1;
        let digest = sha(&changed[ssqbdec1::HEADER..ssqbdec1::HEADER + 97680]);
        changed[1304..1336].copy_from_slice(&digest);
        assert_eq!(
            ssqbdec1::verify(sha, key, &frame, &changed),
            Err(Error::Opening)
        );
    }
    let p = Proved {
        frame,
        key,
        payload,
    };
    let (mut world, payer) = World::new();
    world.upload(&flipped(&p.payload, 64, 0));
    world.refused_call("frame byte 64", &payer, 1);
    world.upload(&p.payload);
    let mut cus = vec![];
    for (i, status) in [3u64, 4, 5, 2].into_iter().enumerate() {
        if i == 3 {
            world.upload(&flipped(&p.payload, PAYLOAD - 1, 0));
            world.refused_call("the last byte of the payload", &payer, 3);
            world.upload(&p.payload);
        }
        cus.push(world.call(&payer, if i == 0 { 1 } else { 3 }).unwrap());
        world.holds(&payer, &p, status);
    }
    assert_eq!(cus.len(), ssqbdec1::CRANKS);
    eprintln!(
        "SSQBDEC1 crank CU {cus:?}, total {}",
        cus.iter().sum::<u64>()
    );
    world.refused_call("call 3 of a decided state", &payer, 3);
    let me = AccountMeta::new(payer.pubkey(), true);
    world
        .send(
            &[&payer],
            vec![me.clone(), AccountMeta::new(STATE, false), me],
            &[2],
        )
        .unwrap();
    assert!(
        world
            .svm
            .get_account(&STATE)
            .is_none_or(|a| a.lamports == 0)
    );
    world.done();
}

/// Where call 1 stops, in the order in which the program reaches the places.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    Descriptor,
    Outer,
    Inner,
    Query,
}

/// The fields of the transcript, [0..1304) of the payload: name, offset,
/// length, what the host verifier says of a change in it, and where the
/// program stops. A change before the first sumcheck test moves its
/// challenges; one after it is found by the second; the last structure root
/// is absorbed after both and found by the first query.
fn fields() -> Vec<(String, usize, usize, Error, Stop)> {
    use {Error::*, Stop::*};
    let mut fields = Vec::new();
    let mut field = |name: String, at: usize, len: usize, error: Error, stop: Stop| {
        fields.push((name, at, len, error, stop))
    };
    for i in 0..32 {
        field(format!("frame word {i}"), 8 * i, 8, Sumcheck, Outer);
    }
    for i in 0..10 {
        field(
            format!("descriptor word {i}"),
            256 + 8 * i,
            8,
            Layout,
            Descriptor,
        );
    }
    field("structure root 0".into(), 336, 32, Sumcheck, Outer);
    field("witness root 0".into(), 368, 32, Sumcheck, Outer);
    for (m, at) in [400, 472].into_iter().enumerate() {
        for c in 0..3 {
            let name = format!("outer message {m}, coefficient {c}");
            field(name, at + 24 * c, 24, Sumcheck, Outer);
        }
    }
    field("structure root 1".into(), 544, 32, Sumcheck, Inner);
    for i in 0..4 {
        field(format!("gate claim {i}"), 576 + 24 * i, 24, Sumcheck, Outer);
    }
    for (m, at) in [672, 720, 832, 912, 1024, 1104].into_iter().enumerate() {
        for c in 0..2 {
            let name = format!("inner message {m}, coefficient {c}");
            field(name, at + 24 * c, 24, Sumcheck, Inner);
        }
    }
    for (i, at) in [768, 880, 960, 1072].into_iter().enumerate() {
        field(format!("witness root {}", i + 1), at, 32, Sumcheck, Inner);
    }
    for (i, at) in [800, 992].into_iter().enumerate() {
        field(format!("structure root {}", i + 2), at, 32, Sumcheck, Inner);
    }
    field("structure root 4".into(), 1152, 32, Opening, Query);
    for i in 0..5 {
        field(
            format!("final value {i}"),
            1184 + 24 * i,
            24,
            Sumcheck,
            Inner,
        );
    }
    fields
}

/// A bit in the first and in the last byte of every field before the batch
/// digests: call 1 refuses each, and stops where that field is first used.
#[test]
fn call_1_refuses_a_change_in_any_field_of_the_transcript() {
    let p = &*ONE;
    let fields = fields();
    let mut tiled = vec![0u8; DIGESTS];
    for (_, at, len, ..) in &fields {
        tiled[*at..at + len].iter_mut().for_each(|n| *n += 1);
    }
    assert!(tiled.iter().all(|&n| n == 1));
    let (mut world, payer) = World::new();
    let mut units = vec![];
    for (name, at, len, error, stop) in &fields {
        for (byte, bit) in [(*at, 0), (at + len - 1, 7)] {
            let what = format!("{name}, byte {byte} bit {bit}");
            let changed = flipped(&p.payload, byte, bit);
            let used = world.both_refuse(&what, &payer, p, &changed, *error, 0);
            units.push((*stop, used));
        }
    }
    let stopped = |stop: Stop| units.iter().filter(move |u| u.0 == stop).map(|u| u.1);
    let ranges = [Stop::Descriptor, Stop::Outer, Stop::Inner, Stop::Query]
        .map(|s| (s, stopped(s).min().unwrap(), stopped(s).max().unwrap()));
    eprintln!("units of a refused call 1, by where it stops: {ranges:?}");
    world.expect(ranges.windows(2).all(|r| r[0].2 < r[1].1), || {
        format!("call 1 does not stop where the changed field is first used: {ranges:?}")
    });
    // The ten descriptor words are compared one after the other.
    let words: Vec<u64> = stopped(Stop::Descriptor).collect();
    world.expect(
        words
            .chunks(2)
            .zip(words.chunks(2).skip(1))
            .all(|(a, b)| a[0] == a[1] && a[1] < b[0]),
        || format!("the descriptor words are not compared in turn: {words:?}"),
    );
    world.done();
}

/// A changed batch digest is found by the call that reads its batch, and
/// by none before it: the digests are not part of the transcript.
#[test]
fn a_batch_digest_is_checked_by_the_call_of_its_batch() {
    let p = &*ONE;
    let (mut world, payer) = World::new();
    for batch in 0..CRANKS {
        let at = DIGESTS + 32 * batch;
        for (byte, bit) in [(at, 0), (at + 31, 7)] {
            let what = format!("digest of batch {batch}, byte {byte} bit {bit}");
            let changed = flipped(&p.payload, byte, bit);
            world.both_refuse(&what, &payer, p, &changed, Error::Batch, batch);
            let status = world.status();
            world.expect(status == [0, 3, 4, 5][batch], || {
                format!("{what}: status {status}")
            });
        }
    }
    world.done();
}

/// One bit of a batch, twice. With the old digest the batch is refused
/// before its queries are read. With the digest of the changed batch only
/// the checks of a query can refuse. Returns the units of both refusals.
fn changed_in_batch(
    world: &mut World,
    payer: &Keypair,
    what: &str,
    batch: usize,
    byte: usize,
) -> (u64, u64) {
    let p = &*ONE;
    let mut changed = flipped(&p.payload, HEADER + batch * BATCH_BYTES + byte, byte % 8);
    let old = format!("{what}, old digest");
    let unread = world.both_refuse(&old, payer, p, &changed, Error::Batch, batch);
    redigest(&mut changed, batch);
    let read = world.both_refuse(what, payer, p, &changed, Error::Opening, batch);
    (unread, read)
}

/// In the first and the last query of a batch, a bit in every element of
/// the leaf and in the first and last sibling of each of the ten stages.
/// The call stops later for each later stage and query. A sibling is found
/// when the root is compared, and so is an element of the leaf, except the
/// one that the stage before has to fold to: that one is found before the
/// leaf is hashed, which is the link between the two stages refusing by
/// itself. The first stage of the witness and of the structure has none.
fn every_stage_is_checked(batch: usize) {
    let (mut world, payer) = World::new();
    let mut unread = vec![];
    let mut before = 0;
    for query in [0, BATCH - 1] {
        let mut units: Vec<Vec<u64>> = vec![];
        for (stage, (at, leaf, siblings)) in STAGES.into_iter().enumerate() {
            let elements =
                (0..leaf / 24).map(|e| (format!("element {e}"), at + 24 * e + 23 * (e % 2)));
            let ends = [
                ("first sibling".to_string(), at + leaf),
                ("last sibling".to_string(), at + leaf + 32 * siblings - 1),
            ];
            let mut used = vec![];
            for (name, byte) in elements.chain(ends) {
                let what = format!("batch {batch}, query {query}, stage {stage}, {name}");
                let byte = query * QUERY + byte;
                let (old, new) = changed_in_batch(&mut world, &payer, &what, batch, byte);
                unread.push(old);
                used.push(new);
            }
            units.push(used);
        }
        eprintln!("batch {batch}, query {query}: units of a refusal at each stage {units:?}");
        let first = *units[0].iter().min().unwrap();
        world.expect(unread[0] < first && before < first, || {
            format!(
                "batch {batch}, query {query}: a stage refuses at {first} units, the digest at {}, the query before at {before}",
                unread[0]
            )
        });
        for (stage, used) in units.iter().enumerate() {
            let what = format!("batch {batch}, query {query}, stage {stage}");
            if stage > 0 {
                let earlier = units[stage - 1].iter().max().unwrap();
                let later = used.iter().min().unwrap();
                world.expect(earlier < later, || {
                    format!("{what} refuses at {later} units, the stage before it at {earlier}")
                });
            }
            let (leaf, path) = used.split_at(used.len() - 2);
            let root = path[0];
            let linked = leaf.iter().filter(|&&u| u < root).count();
            world.expect(
                path[1] == root && leaf.iter().all(|&u| u <= root) && linked == usize::from(stage % 5 != 0),
                || format!("{what}: {linked} elements of the leaf are refused before the root is compared: {used:?}"),
            );
        }
        before = *units.iter().flatten().max().unwrap();
    }
    world.expect(unread.iter().all(|&u| u == unread[0]), || {
        format!("the digest of batch {batch} is not compared at one place: {unread:?}")
    });
    world.done();
}

#[test]
fn every_stage_of_a_query_is_checked_by_call_1() {
    every_stage_is_checked(0)
}

#[test]
fn every_stage_of_a_query_is_checked_by_call_3() {
    every_stage_is_checked(1)
}

/// The same checks reach the first and the last byte of the two last
/// batches, and the last call decides nothing when they fail.
#[test]
fn the_ends_of_the_last_batches_are_checked() {
    let (mut world, payer) = World::new();
    for batch in 2..CRANKS {
        let what = format!("batch {batch}, first byte");
        let (old, first) = changed_in_batch(&mut world, &payer, &what, batch, 0);
        let what = format!("batch {batch}, last byte");
        let (same, last) = changed_in_batch(&mut world, &payer, &what, batch, BATCH_BYTES - 1);
        world.expect(old == same && old < first && first < last, || {
            format!("batch {batch}: refused at {old} and {same} units with the old digest, at {first} and {last} with the new")
        });
    }
    world.done();
}

/// A prover whose trees are of other tables than the ones it argues about.
/// Every path of its proof holds, every link between two stages, and both
/// sumcheck tests: only the comparison of the last fold of a tree with the
/// final value of the argument can refuse. One proof opens a witness that
/// does not satisfy the circuit; the other is under the key of a circuit
/// that the witness does not satisfy.
#[test]
fn trees_of_other_tables_than_the_argument_are_refused() {
    let p = &*ONE;
    let (c, w) = sample(&p.frame);
    let mut opened = w;
    opened[0] += E::ONE;
    assert_eq!(c.prove(sha, p.key, &p.frame, &opened), Err(Error::Gate(0)));
    let witness = c
        .prove_committing(sha, p.key, &p.frame, &w, &c, &opened)
        .unwrap();
    let mut committed = Circuit(c.0);
    committed.0[3][0] += E::ONE;
    let key = committed.key_id(sha);
    assert_eq!(committed.prove(sha, key, &p.frame, &w), Err(Error::Gate(0)));
    let structure = c
        .prove_committing(sha, key, &p.frame, &w, &committed, &w)
        .unwrap();
    assert_eq!(own_key(&structure), key);

    let (mut world, payer) = World::new();
    // The last stage of the witness is stage 4 of a query, that of the
    // structure stage 9.
    for (name, forged, last) in [("witness", &witness, 4), ("structure", &structure, 9)] {
        let what = format!("{name} trees of other tables");
        let stop = world.both_refuse(&what, &payer, p, forged, Error::Opening, 0);
        // In the first query a changed sibling of that stage is found
        // before, when its root is compared; a change in what follows the
        // stage is not read at all.
        let (at, leaf, siblings) = STAGES[last];
        let mut units = [0; 2];
        for (i, byte) in [at + leaf, at + leaf + 32 * siblings]
            .into_iter()
            .enumerate()
        {
            let what = format!("{what}, byte {byte} of the first query");
            let mut changed = flipped(forged, HEADER + byte, 0);
            redigest(&mut changed, 0);
            let (accepted, used) = world.run(&what, &payer, &changed);
            world.expect(accepted == 0, || {
                format!("{what}: accepted {accepted} calls")
            });
            units[i] = used;
        }
        eprintln!(
            "{what}: refused at {stop} units, the root of the last stage at {}, the next read at {}",
            units[0], units[1]
        );
        world.expect(units[0] < stop && units[1] == stop, || {
            format!(
                "{what}: refused at {stop} units, the root of the last stage at {}, the next read at {}",
                units[0], units[1]
            )
        });
    }
    world.done();
}

/// After call 1 the state names one proof account and one header. Call 3
/// takes no other, and reads nothing of the 64 bytes before the payload.
#[test]
fn later_calls_take_only_the_proof_that_call_1_saw() {
    let (one, two) = (&*ONE, &*TWO);
    assert_eq!(one.key, two.key);
    assert_ne!(one.frame, two.frame);
    assert!(host(&two.payload).is_ok());
    let (mut world, payer) = World::new();
    world.upload(&one.payload);
    let accepted = world.call(&payer, 1).unwrap();
    world.holds(&payer, one, 3);

    world.upload(&two.payload);
    let swapped = world.refused_call("another accepted proof of the same key", &payer, 3);
    // No call reads the digest of a batch that is not its own, and no
    // challenge depends on one: here the pinned header digest alone refuses.
    for batch in [0, 2, 3] {
        world.upload(&flipped(&one.payload, DIGESTS + 32 * batch, 0));
        let what = format!("digest of batch {batch} changed after call 1");
        let used = world.refused_call(&what, &payer, 3);
        world.expect(used.abs_diff(swapped) < 100, || {
            format!("{what}: refused at {used} units, a swapped header at {swapped}")
        });
    }

    world.upload(&one.payload);
    world.put(
        ELSEWHERE,
        Address::default(),
        [&[0; PROOF_PREFIX][..], &one.payload].concat(),
    );
    let elsewhere = vec![
        AccountMeta::new_readonly(ELSEWHERE, false),
        AccountMeta::new(STATE, false),
    ];
    let moved = world.refused(
        "the same bytes at another address",
        &[&payer],
        elsewhere,
        &[3],
    );
    eprintln!("units: call 1 {accepted}, another address {moved}, another header {swapped}");
    world.expect(moved < swapped && 10 * swapped < accepted, || {
        format!(
            "the pins are not compared before the proof is read: {moved}, {swapped}, {accepted}"
        )
    });

    // The prefix is no part of the statement: any 64 bytes do.
    for (i, status) in [4u64, 5, 2].into_iter().enumerate() {
        let mut prefix = [0; PROOF_PREFIX];
        prefix[[0, 31, 63][i]] ^= 1 << (3 * i);
        world.upload_after(prefix, &one.payload);
        world.call(&payer, 3).unwrap();
        world.holds(&payer, one, status);
    }
    world.done();
}

/// Calls out of turn, instruction data that is no call, and accounts that
/// are not the ones a call takes.
#[test]
fn calls_out_of_turn_and_wrong_accounts_are_refused() {
    let one = &*ONE;
    let (mut world, payer) = World::new();
    let other = world.fund();
    let proof = AccountMeta::new_readonly(PROOF, false);
    let state = AccountMeta::new(STATE, false);
    let signer = AccountMeta::new_readonly(payer.pubkey(), true);
    let stranger = AccountMeta::new_readonly(other.pubkey(), false);
    let three = vec![proof.clone(), state.clone(), signer.clone()];
    let two = vec![proof.clone(), state.clone()];
    let me = [&payer];
    world.upload(&one.payload);

    // Status 0.
    world.refused("call 3 before call 1", &me, two.clone(), &[3]);
    let no_calls: [&[u8]; 5] = [&[], &[0], &[4], &[1, 0], &[3, 0]];
    for data in no_calls {
        for accounts in [&two, &three] {
            let what = format!("data {data:?} with {} accounts", accounts.len());
            world.refused(&what, &me, accounts.clone(), data);
        }
    }
    world.refused("call 1 with two accounts", &me, two.clone(), &[1]);
    for call in [1, 3] {
        let four = [&three[..], &[stranger.clone()][..]].concat();
        world.refused(
            &format!("call {call} with four accounts"),
            &me,
            four,
            &[call],
        );
        let one_account = vec![proof.clone()];
        world.refused(
            &format!("call {call} with one account"),
            &me,
            one_account,
            &[call],
        );
    }
    let unsigned = vec![proof.clone(), state.clone(), stranger.clone()];
    world.refused(
        "call 1 whose third account has not signed",
        &me,
        unsigned,
        &[1],
    );
    let read_only = AccountMeta::new_readonly(STATE, false);
    let fixed = vec![proof.clone(), read_only.clone(), signer.clone()];
    world.refused("call 1 with a state that is not writable", &me, fixed, &[1]);
    let same = vec![read_only.clone(), state.clone(), signer.clone()];
    world.refused("call 1 with the state as its own proof", &me, same, &[1]);
    let twice = vec![
        proof.clone(),
        AccountMeta::new(PROOF, false),
        signer.clone(),
    ];
    world.refused("call 1 with the proof as its own state", &me, twice, &[1]);
    world.put(STATE, Address::new_from_array([9; 32]), vec![0; STATE_LEN]);
    world.refused(
        "call 1 with a state of another program",
        &me,
        three.clone(),
        &[1],
    );
    for len in [STATE_LEN - 1, STATE_LEN + 1] {
        world.put(STATE, ID, vec![0; len]);
        world.refused(
            &format!("call 1 with a state of {len} bytes"),
            &me,
            three.clone(),
            &[1],
        );
    }
    world.reset();
    let short = one.payload[..PAYLOAD - 1].to_vec();
    let long = [&one.payload[..], &[0]].concat();
    for payload in [&short, &long] {
        world.upload(payload);
        let what = format!(
            "call 1 with a proof of {} bytes",
            PROOF_PREFIX + payload.len()
        );
        world.refused(&what, &me, three.clone(), &[1]);
    }
    // With the accounts as they should be, the same call is accepted.
    world.upload(&one.payload);
    world.call(&payer, 1).unwrap();
    world.holds(&payer, one, 3);

    // Status 3.
    world.refused("call 1 at status 3", &me, three.clone(), &[1]);
    world.refused("call 3 with three accounts", &me, three.clone(), &[3]);
    let fixed = vec![proof.clone(), read_only.clone()];
    world.refused("call 3 with a state that is not writable", &me, fixed, &[3]);
    for payload in [&short, &long] {
        world.upload(payload);
        let what = format!(
            "call 3 with a proof of {} bytes",
            PROOF_PREFIX + payload.len()
        );
        world.refused(&what, &me, two.clone(), &[3]);
    }
    world.upload(&one.payload);
    for status in [4, 5, 2] {
        world.call(&payer, 3).unwrap();
        world.holds(&payer, one, status);
    }

    // Status 2.
    world.refused("call 1 of a decided state", &me, three.clone(), &[1]);
    world.refused("call 3 of a decided state", &me, two.clone(), &[3]);
    world.done();
}

/// Call 2 gives the lamports of the state to a recipient and clears it, for
/// the signer of call 1 alone and at any status but 0.
#[test]
fn only_the_opener_closes_and_the_recipient_gets_everything() {
    let one = &*ONE;
    let (mut world, payer) = World::new();
    let other = world.fund();
    let me = [&payer];
    let state = AccountMeta::new(STATE, false);
    let heir = AccountMeta::new(HEIR, false);
    let opener = |signs| AccountMeta::new(payer.pubkey(), signs);
    let close = vec![opener(true), state.clone(), heir.clone()];
    world.upload(&one.payload);

    world.refused("close at status 0", &me, close.clone(), &[2]);
    // Unreachable, and here only the status can refuse: the opener is named.
    let mut named = vec![0; STATE_LEN];
    named[104..136].copy_from_slice(&payer.pubkey().to_bytes());
    world.put(STATE, ID, named);
    world.refused(
        "close at status 0 with the opener named",
        &me,
        close.clone(),
        &[2],
    );

    world.reset();
    world.call(&payer, 1).unwrap();
    world.holds(&payer, one, 3);
    let theirs = vec![
        AccountMeta::new(other.pubkey(), true),
        state.clone(),
        heir.clone(),
    ];
    world.refused("close by another signer", &[&other], theirs, &[2]);
    let unsigned = vec![opener(false), state.clone(), heir.clone()];
    world.refused(
        "close naming the opener, who has not signed",
        &[&other],
        unsigned,
        &[2],
    );
    let to_itself = vec![opener(true), state.clone(), state.clone()];
    world.refused("close to the state itself", &me, to_itself, &[2]);
    let fixed = vec![
        opener(true),
        state.clone(),
        AccountMeta::new_readonly(HEIR, false),
    ];
    world.refused(
        "close to a recipient that is not writable",
        &me,
        fixed,
        &[2],
    );
    let no_heir = vec![opener(true), state.clone()];
    world.refused("close with two accounts", &me, no_heir, &[2]);

    // The opener abandons the run. A transfer in the same transaction keeps
    // the account, so that its cleared data can be read.
    let held = world.svm.get_account(&STATE).unwrap().lamports;
    let kept = 1_000_000_000u64;
    let calls = vec![
        Instruction {
            program_id: ID,
            accounts: close.clone(),
            data: vec![2],
        },
        Instruction {
            program_id: Address::default(),
            accounts: vec![opener(true), state.clone()],
            data: [&2u32.to_le_bytes()[..], &kept.to_le_bytes()].concat(),
        },
    ];
    world.send_all(&me, calls).unwrap();
    assert_eq!(world.svm.get_balance(&HEIR), Some(held));
    let closed = world.svm.get_account(&STATE).unwrap();
    assert_eq!(closed.lamports, kept);
    assert_eq!(closed.data, vec![0; STATE_LEN]);
    world.refused(
        "call 3 of a closed state",
        &me,
        World::accounts(&payer, 3),
        &[3],
    );
    world.refused("close of a closed state", &me, close.clone(), &[2]);
    world.done();
}

/// Two statements with their own witnesses are each decided, and the state
/// holds the frame of each.
#[test]
fn two_statements_are_each_decided() {
    let (mut world, payer) = World::new();
    for (p, prefix) in [(&*ONE, 0), (&*TWO, 255)] {
        let opened = host(&p.payload).unwrap();
        assert_eq!(opened.witness_root, p.payload[368..400]);
        world.reset();
        world.upload_after([prefix; PROOF_PREFIX], &p.payload);
        for (i, status) in [3u64, 4, 5, 2].into_iter().enumerate() {
            world.call(&payer, if i == 0 { 1 } else { 3 }).unwrap();
            world.holds(&payer, p, status);
        }
        assert_eq!(world.state()[136..392], p.frame);
    }
    assert_ne!(ONE.frame, TWO.frame);
    assert_ne!(ONE.payload[368..400], TWO.payload[368..400]);
    world.done();
}
