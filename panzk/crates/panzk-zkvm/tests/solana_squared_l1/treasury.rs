// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury that replaces its own key in a vault that takes nobody's word for it (`solana_squared::step::l1_floor`, Lean
//! `SolanaSquaredBook/L1Vault`).
//!
//! Needs `scripts/emit-all panzk/zklean-vaultfloor panzk/solana-squared-l1`; the receiver's hiding certificates are made once and kept in
//! `SSQ_ADMISSIONS`.

use dsig_solana_wire::claim_run::Refused as Unshown;
use panzk_zkvm::solana_squared::self_upgrade::{Candidate, Candidates, Operator, Treasury, interface, receiver};
use panzk_zkvm::solana_squared::step::l1_claims::Wires;
use panzk_zkvm::solana_squared::step::l1_floor;
use panzk_zkvm::solana_squared::step::span::Span;
use panzk_zkvm::solana_squared::vault::FloorInterface;
use panzk_zkvm::sem_vm::SemVmBinPcsProof;
use panzk_zkvm::zolean::zklean_semvm_program;

use super::*;

const ALL: [usize; 4] = [0, 1, 2, 3];
const TREASURY: Address = [0x7E; 32];
const FUNDS: u64 = 10_000_000;

fn artifacts() -> std::path::PathBuf {
    root().join("panzk/crates/panzk-zkvm/artifacts")
}

/// The proof for L1 that the kernel accepts the Lean proof `stem`, over the interface or over the one without liveness. It is kept beside the
/// hiding ones once made: the native verifier takes a kept one here, and L1 checks it whatever its origin.
fn certificate(face: &FloorInterface, stem: &str) -> L1Proof {
    let read = |n: &str| std::fs::read_to_string(artifacts().join(n)).unwrap_or_else(|e| panic!("{n}: {e} (scripts/emit-all panzk/zklean-vaultfloor)"));
    let tables = ZkLeanTables::parse(&read(&format!("{stem}.zlwit"))).unwrap();
    let weak = panzk_zkvm::floor_checker::ZkLeanFace::parse(&read("zklean_vaultfloor_weak.zlface")).unwrap().holographic_env(&Default::default()).unwrap();
    let env = if stem.ends_with("_weak") { &weak } else { face.env() };
    let wit = ZoleanWitness::from_zlwit_in_env(&tables, env, &Default::default()).unwrap();
    let (exec, _) = wit.execute(env).unwrap();
    let name = blake3::hash(&[&exec.statement.settled_root.map(u64::to_le_bytes).concat()[..], &exec.statement.fuel_out.to_le_bytes(), zklean_semvm_program().book_digest()].concat());
    let file = std::env::var_os("SSQ_ADMISSIONS").map(|d| std::path::PathBuf::from(d).join(format!("{stem}-{}.l1", &name.to_hex()[..16])));
    if let Some(proof) = file.as_ref().and_then(|f| std::fs::read(f).ok()).and_then(|b| SemVmBinPcsProof::decode(&b)) {
        let p = L1Proof { program: zklean_semvm_program(), statement: exec.statement, proof, opening: Opening1::COMMON };
        p.verify().unwrap();
        return p;
    }
    let p = l1_floor::prove(env, &wit, Opening1::COMMON, [8; 32]).unwrap();
    if let Some(f) = file {
        std::fs::write(f, p.proof.to_bytes()).unwrap();
    }
    p
}

/// A span with its claims and what shows them.
struct Shown {
    batch: Batch,
    proofs: Vec<Proof>,
    wires: Wires,
    exits: Vec<Exit>,
}

/// The people the treasury pays.
fn people() -> [Address; 5] {
    [0xA1, 0xA2, 0xA3, 0xA4, 0xA5].map(|n| [n; 32])
}

/// Three batches as one span: the treasury is made under v1, funded, and pays v1's one amount; its key is replaced by `next`; and with
/// `pays` it pays four people in one update, which v1 cannot.
fn span(op: &mut Operator, t: &mut Treasury, v1: &Candidate, next: (&Candidate, VkDesc), pays: bool, queue: Vec<Deposit>) -> Shown {
    let (mut span, mut proofs, mut wires, mut exits) = (None::<Span>, Vec::new(), Wires::new(), Vec::new());
    for i in 0..if pays { 3 } else { 2 } {
        let mut d = op.draft();
        match i {
            0 => {
                d.create(t, v1).unwrap();
                d.deposits(queue.clone()).unwrap();
                d.pay(t, &[(people()[0], 3_000)]).unwrap();
            }
            1 => {
                let owner = t.owner.clone();
                d.upgrade(t, &next.1, &owner, Some((next.0.statement.clone(), next.0.cert.clone()))).unwrap();
                t.circuit = next.0.circuit.clone();
            }
            _ => d.pay(t, &[(people()[1], 5_000), (people()[2], 1_234), (people()[3], 4_321), (people()[4], 2_500)]).unwrap(),
        }
        let (batch, p, w, e) = d.for_l1();
        op.ledger = batch.ledger().clone();
        wires.extend(w.into_iter().map(|(i, w)| (i + proofs.len(), w)));
        proofs.extend(p);
        exits.extend(e);
        match &mut span {
            None => span = Some(Span::new(batch)),
            Some(s) => s.push(batch).unwrap(),
        }
    }
    Shown { batch: span.unwrap().into_whole(), proofs, wires, exits }
}

/// L1 with a vault that names the checker of floors, the certificates' key sealed in it.
struct Bench {
    l: L1,
    world: World,
    op: Operator,
    floors: L1Key,
    batches: [u8; 32],
    genesis: Digest,
}

impl Bench {
    /// `key` is the certificates' key and `book` its circuits' rows, `batches` the digest of the batches'.
    fn new(face: &FloorInterface, key: &[u64], book: &[u64], batches: [u8; 32]) -> Self {
        let vault = L1::vault_address();
        let mut world = receiver(&artifacts()).unwrap();
        let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(key)].concat());
        let mut op = Operator::new(&vault.to_bytes(), E80);
        op.of.floors = Some(world.add_checker(face.checker(&digest)));
        let genesis = op.ledger.commitment();
        let mut l = L1::open_with(&genesis, settle::name(&H, &op.of.instance(), &batches));
        l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
        l.deposit(FUNDS, TREASURY);
        people().iter().for_each(|k| drop(l.svm.airdrop(&Pubkey::new_from_array(*k), 1_000_000).unwrap()));
        let floors = l.seal_key(key.to_vec(), book);
        assert_eq!(floors.digest, digest);
        Bench { l, world, op, floors, batches, genesis }
    }

    /// Have L1 check a certificate, up to the end.
    fn certify(&mut self, p: &L1Proof, salt: u8) -> (Pubkey, Spent) {
        let words = p.words().unwrap();
        let (check, opened) = self.l.upload(&self.floors, &words, salt);
        let (s, _) = self.l.check(&self.floors, check, &words).unwrap();
        (check, Spent { calls: s.calls + opened.calls, units: s.units + opened.units, most: s.most })
    }

    /// Check the proof of `batch` and tell L1 its flows. It is settled when its claims are established.
    fn prove(&mut self, s: &Shown, salt: u8) -> (Pubkey, Header, Spent) {
        let (counts, programs) = room("claims");
        let (proof, after) = s.batch.clone().prove_l1(Opening1::COMMON, &counts, [salt; 32]).unwrap();
        let (words, key) = (proof.words().unwrap(), self.l.seal(&proof, &programs));
        assert_eq!(key.digest, self.batches);
        let (check, _) = self.l.upload(&key, &words, salt);
        let (spent, _) = self.l.check(&key, check, &words).unwrap();
        let exits: Vec<Crossing> = s.exits.iter().map(|e| e.crossing()).collect();
        // The telling ends with a settlement without claims, which is refused.
        assert_eq!(self.l.tell(check, &[entry(root_of(&TREASURY), FUNDS)], &exits, &[self.batches]).unwrap_err(), no(Unchecked::Claims));
        (check, header_of(&self.l, &self.genesis, after.commitment(), &s.exits), spent)
    }

    fn denied(&mut self, h: &Header, check: Pubkey) {
        let cert = self.l.certificate(h, &ALL);
        assert_eq!(error_of(self.l.settle_with(h, &cert, true, &[check])), DENIED);
        assert_eq!(self.l.place().seq, 0, "nothing settled");
    }
}

/// The digest of the key of the claims' room, from any proof in it.
fn batches_key(s: &Shown) -> [u8; 32] {
    let (counts, programs) = room("claims");
    let (p, _) = s.batch.clone().prove_l1(Opening1::COMMON, &counts, [1; 32]).unwrap();
    H.keccak256(&[&[0xFF; 4][..], machine::bytes(&p.key(&programs).unwrap())].concat())
}

/// Three batches settle by one proof, and in them a treasury is made, replaces its verifier key by a `.zolean` proof and pays under the
/// new one. L1 checks the two certificates, writes the statements they are of, evaluates the two updates and reads the owner's
/// signatures. The committee's four signatures settle nothing while one of these is missing.
///
/// And four signatures settle no bad upgrade: a circuit that goes one lamport over the floor, whose certificate is genuine and of a
/// larger floor, or that is shown by the good circuit's; and one that never pays, with a genuine proof that it is safe.
#[test]
fn l1_admits_a_treasurys_key_itself() {
    let t0 = Instant::now();
    let face = interface(&artifacts()).unwrap();
    let c = Candidates::load(&artifacts(), std::env::var_os("SSQ_ADMISSIONS").map(std::path::PathBuf::from).as_deref()).unwrap();
    let programs = room_programs(l1_floor::ROOM);
    let owner = user(0x0A);
    let treasury = || Treasury { address: TREASURY, floor: face.floor_digest(&c.v1.floor), owner: owner.clone(), circuit: c.v1.circuit.clone(), released: 0 };
    let [fixed, split, over, dead] = ["fixed", "split", "over", "dead_weak"].map(|s| certificate(&face, &format!("zklean_vaultfloor_{s}")));
    let key = fixed.key(&programs).unwrap();
    for p in [&split, &over, &dead] {
        assert!(p.key(&programs).unwrap() == key, "a room has one key");
    }
    println!("four certificates proved for L1 in {:?}: {} to {} bytes; the key {} bytes", t0.elapsed(), 8 * fixed.words().unwrap().len(), 8 * split.words().unwrap().len(), 8 * key.len());
    let queue = vec![Deposit::value(FUNDS, solana_key(&TREASURY))];
    let batches = {
        let mut op = Operator::new(&L1::vault_address().to_bytes(), E80);
        let mut t = treasury();
        let next = t.desc_of(&c.v2.circuit);
        batches_key(&span(&mut op, &mut t, &c.v1, (&c.v2, next), true, queue.clone()))
    };

    // The honest span.
    let mut b = Bench::new(&face, &key, &programs.book, batches);
    let mut t = treasury();
    let next = t.desc_of(&c.v2.circuit);
    let s = span(&mut b.op, &mut t, &c.v1, (&c.v2, next), true, queue.clone());
    let made = s.batch.claims().to_vec();
    assert_eq!((made.len(), t.released), (5, 16_055));
    claims::discharge(&b.world, &b.op.of, &made, &ClaimBundle { proofs: s.proofs.clone(), pq: None }).unwrap();
    let script = l1_claims::script(&b.world, &b.op.of, &made, &s.proofs, &s.wires).unwrap();
    let opening = l1_claims::opening(&b.world, &b.op.of, &script).unwrap();
    let floor = face.floor_digest(&c.v1.floor);
    let of = |x: &Candidate| (floor, x.circuit.digest());
    // What L1 will find, found here first.
    let key_words = std::array::from_fn(|i| u64::from_le_bytes(b.floors.digest[8 * i..8 * i + 8].try_into().unwrap()));
    let here = [(of(&c.v1), &fixed), (of(&c.v2), &split)].map(|(k, p)| (k, l1_claims::finished(&key_words, &p.statement)));
    assert_eq!(l1_claims::rehearse(&b.world, &b.op.of, &script, &here.into()).unwrap(), l1_claims::digest(&b.op.of, &made).unwrap());

    let (check, h, proved) = b.prove(&s, 50);
    b.denied(&h, check);
    let (one, spent) = b.certify(&fixed, 51);
    println!("a certificate checked on L1: {} units in {} transactions, at most {}", spent.units, spent.calls, spent.most);
    let (two, _) = b.certify(&split, 52);
    b.l.checks = [(of(&c.v1), one), (of(&c.v2), two)].into();
    let (a, r) = b.l.open_claims(&opening, &script, &[], 70);
    r.unwrap();
    let (last, first) = script.shows.split_last().unwrap();
    for (show, claim) in first.iter().zip(&made) {
        let s = b.l.show(a, &script, show, &[]).unwrap();
        println!("  {}: {} units in {} transactions, at most {}", format!("{claim:?}").split(' ').next().unwrap(), s.units, s.calls, s.most);
        assert!(!matches!(show, Show::Admitted { .. }) || s.calls == 1, "a floor of a thousand lamports is shown in one call");
    }
    assert_eq!(b.l.settle_check(check, &[batches], Some(a)).unwrap_err(), no(Unchecked::Claims), "one left out");
    b.denied(&h, check);
    // The last update with one wire changed, and with one lamport more: L1 evaluates the gates.
    for at in [1 + 32 + 96 + 40 + 50 + 8, last_byte(last)] {
        let mut bent = last.clone();
        if let Show::Call { data, .. } = &mut bent {
            data[at] ^= 1;
        }
        let e = b.l.show(a, &script, &bent, &[]).unwrap_err();
        assert!(e.ends_with(&unshown(Unshown::Program)), "{e}");
    }
    // Claims opened for a checker of another key, or of other ids, are another ledger's, and there the good certificate shows nothing.
    let checker = opening.len() - dsig_solana_wire::vault_floor::CHECKER;
    for (salt, at) in [(71, checker), (72, opening.len() - 1)] {
        let mut other = opening.clone();
        other[at] ^= 1;
        let (o, r) = b.l.open_claims(&other, &script, &[], salt);
        r.unwrap();
        let e = b.l.show(o, &script, &script.shows[0], &[]).unwrap_err();
        assert!(e.ends_with(&unshown(Unshown::Floor)), "{e}");
        assert_eq!(b.l.settle_check(check, &[batches], Some(o)).unwrap_err(), no(Unchecked::Claims));
    }
    b.l.show(a, &script, last, &[]).unwrap();
    b.l.settle_check(check, &[batches], Some(a)).unwrap();
    let cert = b.l.certificate(&h, &ALL);
    b.l.settle_with(&h, &cert, true, &[check]).unwrap();
    for i in 0..s.exits.len() {
        b.l.claim(&h, &s.exits, i, s.exits[i].amount).unwrap();
    }
    let got = people().map(|k| b.l.svm.get_balance(&Pubkey::new_from_array(k)).unwrap() - 1_000_000);
    assert_eq!(got, [3_000, 5_000, 1_234, 4_321, 2_500]);
    println!("three batches with the upgrade settled; their proof took {} units", proved.units);

    // Bad upgrades, each in a span whose own proof is good, all four signatures under its header.
    let lax = |circuit: &panzk_zkvm::vk_refine::CircuitDesc| VkDesc::Vault { floor, circuit: circuit.digest(), owner: addr(&owner) };
    for (what, bad, own) in [("one lamport over", &c.over, &over), ("never pays", &c.dead, &dead)] {
        let mut b = Bench::new(&face, &key, &programs.book, batches);
        let mut t = treasury();
        let s = span(&mut b.op, &mut t, &c.v1, (bad, lax(&bad.circuit)), false, queue.clone());
        let made = s.batch.claims().to_vec();
        assert_eq!(made.len(), 4);
        // Whoever makes the script is as corrupt: the calls are written by hand from the good ones.
        let (mut shows, opening) = {
            let keep = [0usize, 1, 2];
            let part: Vec<Claim> = keep.iter().map(|i| made[*i].clone()).collect();
            let proofs: Vec<Proof> = keep.iter().map(|i| s.proofs[*i].clone()).collect();
            claims::discharge(&b.world, &b.op.of, &part, &ClaimBundle { proofs: proofs.clone(), pq: None }).unwrap();
            let script = l1_claims::script(&b.world, &b.op.of, &part, &proofs, &s.wires).unwrap();
            let opening = l1_claims::opening(&b.world, &b.op.of, &script).unwrap();
            (script, opening)
        };
        let (check, h, _) = b.prove(&s, 50);
        let (one, _) = b.certify(&fixed, 51);
        let (good, _) = b.certify(&split, 52);
        let (its, _) = b.certify(own, 53);
        // A check begun and not finished, of the best certificate there is.
        let words = split.words().unwrap();
        let (begun, _) = b.l.upload(&b.floors, &words, 54);
        let bytes = written(&b.floors.words, &words);
        b.l.crank(&b.floors, begun, &pieces::id(bytes), Some((0, &bytes[..PIECE]))).unwrap();
        b.l.checks = [(of(&c.v1), one)].into();
        let (a, r) = b.l.open_claims(&opening, &shows, &[], 70);
        r.unwrap();
        for show in shows.shows.clone() {
            b.l.show(a, &shows, &show, &[]).unwrap();
        }
        let claim = |count: u64| {
            let data = [&addr(&owner)[..], &1_000u64.to_le_bytes(), &count.to_le_bytes(), &bad.circuit.code()].concat();
            Show::Admitted { floor, circuit: bad.circuit.digest(), numbers: Vec::new(), data }
        };
        // Under the treasury's floor there is no certificate: not its own, nor the good circuit's, nor an unfinished one, nor an account
        // that is no check.
        for beside in [its, good, begun, check, a] {
            b.l.checks.insert((floor, bad.circuit.digest()), beside);
            let e = b.l.show(a, &shows, &claim(20), &[]).unwrap_err();
            assert!(e.ends_with(&unshown(Unshown::Floor)) || beside == a, "{what}: {e}");
        }
        assert_eq!(b.l.settle_check(check, &[batches], Some(a)).unwrap_err(), no(Unchecked::Claims), "{what}");
        b.denied(&h, check);
        // Under the floor its certificate is of, L1 takes it, and finds another claim than the batch's.
        if what == "one lamport over" {
            b.l.checks.insert((floor, bad.circuit.digest()), its);
            b.l.show(a, &shows, &claim(21), &[]).unwrap();
            assert_eq!(b.l.settle_check(check, &[batches], Some(a)).unwrap_err(), no(Unchecked::Claims), "{what}: another floor");
            b.denied(&h, check);
        }
        shows.shows.clear();
        println!("refused with four of four signatures: {what}");
    }
}

/// Where the last byte of a call's data is.
fn last_byte(s: &Show) -> usize {
    let Show::Call { data, .. } = s else { panic!("a call") };
    data.len() - 8
}
