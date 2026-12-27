// SPDX-License-Identifier: AGPL-3.0-or-later
//! SemVm host for the public append and wallet-local opening relations.
//! Each verifier selects the book from its local Lean build and reconstructs
//! every public input. No root, book or profile is taken from the proof.
use super::{Anchor, Append, GlobalSpend, GlobalVerifier, Hash, Witness, DEPTH, at};
use super::super::{shielded_note::{hash32, words, sync::WIDTH}, step::{Root, chain, FUEL}};
use dsig_realcrypto::pq_multikey_fmd::{MultiKeyFmdSecret, ServerDetectionKey};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::digest50_to_words;
use panzk_vm::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions,
    SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

const TAG: u64 = 0x53535146524f4e32;

/// Receiver-computed roots and arguments. Each append proof covers one
/// payment with its sidecar. An interval must chain these in order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Claim {
    before: Root,
    input: Root,
    after: Root,
}

fn frame(i: u32, pool: &Hash, archive: &Hash, global: &GlobalVerifier) -> Root {
    words(&hash32(b"SSQROOT2", &[&u64::from(i).to_le_bytes(),pool,archive,&global.commitment()]))
}

impl Claim {
    pub fn append(global: &GlobalVerifier, i: u32, roots: [&Hash;2], pins: [&Hash;2], cm: &Hash, filter: &Hash) -> Option<Self> {
        if i >= super::CAP { return None; }
        Some(Self {
            before: frame(i, roots[0], pins[0], global),
            input: chain(&[[TAG,i.into(),0,0], words(cm), words(pins[1]), words(filter)]),
            after: frame(i+1, roots[1], pins[1], global),
        })
    }

    pub fn spend(a: &Anchor, pin: &Hash, nk: &Hash, post: &GlobalVerifier) -> Self {
        Self { before: frame(a.next, &a.root, pin, &a.global),
            input: words(&hash32(b"SSQSPND2", &[nk])),
            after: frame(a.next, &a.root, pin, post) }
    }

    pub fn opening(a: &Anchor, pin: &Hash, i: u32, cm: &Hash, nk: &Hash, salt: &Hash) -> Self {
        let bound = frame(a.next, &a.root, pin, &a.global);
        let input = words(&hash32(b"SSQOPEN2", &[salt,cm,&u64::from(i).to_le_bytes(),nk]));
        Self { before: bound, input, after: bound }
    }

    fn run(&self, book: &SemVmProgram, tape: Vec<u64>) -> Result<SemExecution, SemVmError> {
        if book.state_abi() != Some(StateAbi { nargs: 4, nouts: 0 }) { return Err(SemVmError::Codec); }
        let exec = book.execute_with_args(0,0,0,&self.input,FUEL,self.before,tape)?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != self.after {
            return Err(SemVmError::Execution("sync root or request mismatch".into()));
        }
        Ok(exec)
    }

    /// Use fresh secret proof entropy. The opening tape must never be sent
    /// to a mirror. The public append tape is identical for all wallets.
    pub fn prove(&self, book: &SemVmProgram, tape: Vec<u64>, entropy: Hash) -> Result<Vec<u8>, SemVmError> {
        let exec = self.run(book, tape)?;
        let policy = SemHidingPolicy::new(BinZkProfile::Standard128, Destination::Offchain);
        let proof = book.prove(&exec, &SemProveOptions::new(policy,entropy))?;
        Ok([&exec.statement.ret0.to_le_bytes()[..], &exec.statement.fuel_out.to_le_bytes(), &proof.to_bytes()].concat())
    }

    pub fn verify(&self, book: &SemVmProgram, bytes: &[u8]) -> Result<(), SemVmError> {
        if book.state_abi() != Some(StateAbi { nargs: 4, nouts: 0 }) { return Err(SemVmError::Codec); }
        let (ret, bytes) = bytes.split_first_chunk().ok_or(SemVmError::Codec)?;
        let (fuel, bytes) = bytes.split_first_chunk().ok_or(SemVmError::Codec)?;
        let proof = SemVmZkProof::from_bytes(bytes).ok_or(SemVmError::Codec)?;
        let s = SemVmStatement {
            entry_region: 0, arg0: 0, arg1: 0, fuel_limit: FUEL, pre_root: self.before,
            ret0: u64::from_le_bytes(*ret), fuel_out: u64::from_le_bytes(*fuel),
            outcome: SemOutcome::Ok, settled_root: self.after, args: self.input.to_vec(), outs: vec![],
        };
        book.verify(&s, &proof, &SemHidingPolicy::new(BinZkProfile::Standard128, Destination::Offchain))
    }
}

/// Verify linked proof-carrying transitions against two independently
/// pinned endpoints. The verifier selects every local program and claim
/// (including the expected input digest) separately from the proof bytes.
/// Cost is linear in the number of transitions.
pub fn verify_interval(start: &Anchor, end: &Anchor, pins: [&Hash;2],
                       steps: &[(Claim, &SemVmProgram, &[u8])]) -> Result<(), SemVmError> {
    let mut current = frame(start.next, &start.root, pins[0], &start.global);
    for (claim, program, proof) in steps {
        if current != claim.before { return Err(SemVmError::Codec); }
        claim.verify(program, proof)?;
        current = claim.after;
    }
    if current != frame(end.next, &end.root, pins[1], &end.global) {
        return Err(SemVmError::Codec);
    }
    Ok(())
}

/// The digest comes from the receiver's own Lean build. Never take a
/// digest from the proof or the mirror. A plain append book cannot
/// serve as evidence about a detector, even with a matching state ABI.
#[derive(Clone, Copy)]
pub struct FilterBook<'a>(&'a SemVmProgram, [u8;3]);

impl<'a> FilterBook<'a> {
    pub fn pinned(program: &'a SemVmProgram, local_digest: &[u8], key: &ServerDetectionKey)
            -> Result<Self, SemVmError> {
        let raw = key.to_bytes();
        let params = [raw[8],raw[9],raw[10]];
        let name = format!("oblivious_fmd_append_v3_{}_{}_{}", params[0],params[1],params[2]);
        if program.name() != name || program.book_digest().as_slice() != local_digest
            || program.state_abi() != Some(StateAbi { nargs: 4, nouts: 0 }) {
            return Err(SemVmError::Codec);
        }
        Ok(Self(program, params))
    }
}

/// One mirror's proof on a public append. The response never includes its
/// secret detector, the Boolean result or the envelope. Separate operators
/// must produce these independently, including for non-matches.
pub struct MirrorReceipt {
    pub envelope: Hash,
    pub binding: Hash,
    pub proof: Vec<u8>,
}

impl super::super::shielded_note::sync::Entry {
    /// Single-detector prover input, only on a mirror holding the archive.
    pub fn prove_filter(&self, book: &FilterBook<'_>,
            before: &Anchor, pin: &Hash, append: &Append,
            key: &ServerDetectionKey, entropy: Hash)
            -> Option<(Anchor, Hash, MirrorReceipt)> {
        book.prove_entry(before,pin,append,&self.row,self.sidecar(),key,entropy).ok()
    }
}

impl FilterBook<'_> {
    /// Recompute the bit and both outgoing roots from the actual row.
    /// Use independent secret prover entropy on every call.
    pub fn prove_entry(&self, before: &Anchor, pin: &Hash, append: &Append,
            row: &[u8], side: &[u8], key: &ServerDetectionKey, entropy: Hash)
            -> Result<(Anchor, Hash, MirrorReceipt), SemVmError> {
        use dsig_realcrypto::pq_multikey_fmd::{FmdTag,payment_digest};
        if entropy == [0;32] || self.1 != key.to_bytes()[8..11] ||
           !side.starts_with(b"SSQFMD01") || side.len() != 8249 + 4*usize::from(self.1[0]) ||
           side[56] != self.1[0] || row.len() != WIDTH ||
           row[32..40] != u64::from(before.next).to_le_bytes() ||
           !at(before.next,&append.path) { return Err(SemVmError::Codec); }
        let tag = FmdTag::from_bytes(&side[48..]).ok_or(SemVmError::Codec)?;
        let context: &[u8;40] = side[8..48].try_into().unwrap();
        let payment = payment_digest(context.first_chunk().unwrap(),
            u64::from_le_bytes(*context.last_chunk().unwrap()), &row[40..WIDTH-25]);
        let hit = key.test_for(&tag,&payment);
        let envelope = hash32(b"SSQENV02",&[row]);
        let binding = filter_binding(key,context,&append.cm,&envelope,hit);
        let next_pin = hash32(b"SSQNOTE2",&[pin,row,side]);
        let next = Anchor { next: before.next+1, global: before.global.clone(),
            root: super::quad_path_root(&append.cm,&append.path) };
        super::advance(before,&next,core::slice::from_ref(append),&[],&[]).ok_or(SemVmError::Codec)?;
        let c = Claim::append(&before.global,before.next,[&before.root,&next.root],
            [pin,&next_pin],&append.cm,&binding).ok_or(SemVmError::Codec)?;
        let tape = filtered_tape(&before.global,pin,row,side,append,key,hit).ok_or(SemVmError::Codec)?;
        let proof = c.prove(self.0,tape,entropy)?;
        Ok((next,next_pin,MirrorReceipt { envelope,binding,proof }))
    }
}

/// Public metadata for a dense run of tagged payments. Each mirror sends
/// one capability-bound digest and proof per append, including misses.
/// The wallet never sends back the intersection.
pub struct FilteredStep<'a> {
    pub cm: Hash,
    /// Digest of the canonical base row, without mutable Merkle siblings.
    pub envelope: Hash,
    pub pool: Hash,
    pub archive: Hash,
    pub replies: &'a [(Hash, &'a [u8])],
}

/// Authenticate every bit before using the intersection. Programs are
/// locally emitted filtered books in the wallet schedule's order. Both
/// ledger endpoints and the old and new record counts are pinned by the
/// caller. The first pin is the prefix under the *new* header. This
/// variant handles a dense append-only segment in one detection epoch.
/// Reject missing, mixed-schedule or legacy records instead of treating
/// them as misses. Work and proof bytes grow with the append count.
pub fn verified_candidates(start: &Anchor, end: &Anchor, pins: [&Hash;2], counts: [usize;2],
        vault: &Hash, epoch: u64, secret: &MultiKeyFmdSecret,
        books: &[FilterBook<'_>], steps: &[FilteredStep<'_>])
        -> Result<Vec<(usize, u32, Hash, Hash)>, SemVmError> {
    if start.global != end.global || end.next > super::CAP ||
       end.next.checked_sub(start.next).map(|n| n as usize) != Some(steps.len()) ||
       counts[1].checked_sub(counts[0]) != Some(steps.len()) || counts[1] > end.next as usize {
        return Err(SemVmError::Codec);
    }
    let keys = secret.detection_keys();
    if books.len() != keys.len() ||
       !books.iter().zip(&keys).all(|(b,k)| b.1 == k.to_bytes()[8..11]) {
        return Err(SemVmError::Codec);
    }
    let mut context = [0;40];
    context[..32].copy_from_slice(vault);
    context[32..].copy_from_slice(&epoch.to_le_bytes());
    let (mut root,mut pin) = (start.root,*pins[0]);
    let mut matches = Vec::new();
    for (j,step) in steps.iter().enumerate() {
        if step.replies.len() != keys.len() { return Err(SemVmError::Codec); }
        let i = start.next + j as u32;
        let mut candidate = true;
        for ((key,book),(digest,wire)) in keys.iter().zip(books).zip(step.replies) {
            let hit = *digest == filter_binding(key,&context,&step.cm,&step.envelope,true);
            let miss = *digest == filter_binding(key,&context,&step.cm,&step.envelope,false);
            if hit == miss { return Err(SemVmError::Codec); }
            let claim = Claim::append(&start.global,i,[&root,&step.pool],[&pin,&step.archive],
                &step.cm,digest).ok_or(SemVmError::Codec)?;
            claim.verify(book.0, wire)?;
            candidate &= hit;
        }
        if candidate { matches.push((counts[0]+j,i,step.cm,step.envelope)); }
        (root,pin) = (step.pool,step.archive);
    }
    if root != end.root || pin != *pins[1] { return Err(SemVmError::Codec); }
    Ok(matches)
}

/// The public mirror sends identical deltas to every wallet. Verify the
/// append receipts and the exact path deltas against the same endpoints
/// before releasing either the new positions or refreshed witnesses.
/// The nullifier changes are independently replayed against end.global.
pub fn advance_filtered(start: &Anchor, end: &Anchor, pins: [&Hash;2], counts: [usize;2],
        vault: &Hash, epoch: u64, secret: &MultiKeyFmdSecret,
        books: &[FilterBook<'_>], steps: &[FilteredStep<'_>], appends: &[Append],
        spends: &[GlobalSpend], wallet: &[Witness])
        -> Result<(Vec<(usize,u32,Hash,Hash)>, Vec<Option<Witness>>), SemVmError> {
    if steps.len() != appends.len() || !steps.iter().zip(appends).all(|(s,a)| s.cm == a.cm) {
        return Err(SemVmError::Codec);
    }
    let updated = super::advance(start, end, appends, spends, wallet).ok_or(SemVmError::Codec)?;
    let boundary = Anchor { next: end.next, root: end.root, global: start.global.clone() };
    let positions = verified_candidates(start, &boundary, pins, counts, vault, epoch, secret, books, steps)?;
    Ok((positions, updated))
}

fn push_bytes(tape: &mut Vec<u64>, b: &[u8]) {
    for part in b.chunks(8) {
        let mut x = [0;8];
        x[..part.len()].copy_from_slice(part);
        tape.push(u64::from_le_bytes(x));
    }
    if tape.len() % 2 == 1 { tape.push(0); }
}

pub fn public_tape(global: &GlobalVerifier, pin: &Hash, filter: &Hash, row: &[u8], sidecar: &[u8], append: &Append) -> Option<Vec<u64>> {
    if row.len() != WIDTH || row[..32] != append.cm || sidecar.len() > 8377 { return None; }
    let i = u32::try_from(u64::from_le_bytes(row[32..40].try_into().ok()?)).ok()?;
    if !at(i, &append.path) { return None; }
    let mut tape = [words(pin), words(filter)].concat();
    for s in &append.path {
        for j in 0..3 {
            tape.extend(if j < usize::from(s.position) { words(&s.siblings[j]) } else { [0;4] });
        }
    }
    push_bytes(&mut tape, row);
    push_bytes(&mut tape, sidecar);
    push_bytes(&mut tape, &global.commitment());
    Some(tape)
}

/// Compute the public binding independently on the wallet using its
/// own member capability and the bit recovered from that mirror.
pub fn filter_binding(key: &ServerDetectionKey, context: &[u8;40], cm: &Hash, envelope: &Hash, hit: bool) -> Hash {
    let raw = key.to_bytes();
    let mut meta = [0;8];
    meta[..3].copy_from_slice(&raw[8..11]);
    hash32(b"SSQFMDB3", &[&meta,&raw[11..43],&raw[43..],context,cm,envelope,&u64::from(hit).to_le_bytes()])
}

/// Only this member's private prover sees this tape. The public input
/// contains a binding to the bit and the capability, never the tape.
pub fn filtered_tape(global: &GlobalVerifier, pin: &Hash, row: &[u8], side: &[u8], append: &Append,
                     key: &ServerDetectionKey, hit: bool) -> Option<Vec<u64>> {
    let raw = key.to_bytes();
    if side.len() != 8249 + 4*usize::from(raw[8]) { return None; }
    let envelope = hash32(b"SSQENV02",&[row]);
    let binding = filter_binding(key, side[8..48].try_into().ok()?, &append.cm, &envelope, hit);
    let mut tape = public_tape(global, pin, &binding, row, side, append)?;
    push_bytes(&mut tape, &raw[11..]);
    Some(tape)
}

pub fn spend_tape(a: &Anchor, pin: &Hash, s: &GlobalSpend) -> Option<Vec<u64>> {
    let mut check = a.global.clone();
    check.spend(s).ok()?;
    let [head,tail] = s.insert.updates.as_slice() else { return None; };
    let mut tape = vec![u64::from(a.next),a.global.next(),head.idx,0];
    for h in [&a.root,pin,&s.nk] { tape.extend(words(h)); }
    for h in [a.global.root(),&head.old_leaf.lo,&head.old_leaf.hi].into_iter()
        .chain(&head.siblings).chain(&tail.siblings) { tape.extend(digest50_to_words(h)); }
    if tape.len() % 2 == 1 { tape.push(0); }
    Some(tape)
}

pub fn private_tape(a: &Anchor, pin: &Hash, w: &Witness, salt: &Hash) -> Option<Vec<u64>> {
    if !a.accepts(w) || salt == &[0;32] { return None; }
    let mut tape = vec![a.next.into(), w.index.into(), a.global.next(), w.gap.idx];
    for h in [&w.cm, &w.nk, salt] { tape.extend(words(h)); }
    for s in &w.path { tape.extend(s.siblings.iter().flat_map(words)); }
    debug_assert_eq!(tape.len(), 16 + 12*DEPTH);
    for h in [&w.gap.leaf.lo, &w.gap.leaf.hi].into_iter().chain(&w.gap.siblings) {
        tape.extend(digest50_to_words(h));
    }
    if tape.len() % 2 == 1 { tape.push(0); }
    tape.extend(words(pin));
    Some(tape)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::global_nullifiers::{GlobalVerifier, GlobalArchive};
    use dreggference_wire::pool5::SparsePool5Tree;

    // Generate the five shapes with the Lean target oblivious-sync-emit. The
    // proof and the bytecode are outputs of this test, never repository inputs.
    #[test]
    #[ignore = "requires the five SSQ_*_BOOK paths from oblivious-sync-emit"]
    fn emitted_sync_books_match_live_openings() {
        let load = |var| SemVmProgram::from_lean_state_book_bytes(
            &std::fs::read(std::env::var_os(var).unwrap()).unwrap()).unwrap();
        let public = load("SSQ_APPEND_BOOK");
        let private = load("SSQ_OPEN_BOOK");
        let filtered = load("SSQ_FILTER_BOOK");
        let mut t = SparsePool5Tree::new(DEPTH).unwrap();
        let mut archive = GlobalArchive::with_bounds(4,40);
        let mut gv = GlobalVerifier::with_bounds(4,40);
        for i in 1..=7 { gv.spend(&archive.insert(&[i;32]).unwrap()).unwrap(); }
        for i in 1..=19 { t.insert([i;32]).unwrap(); }
        let before = t.root();
        let cm = [91;32];
        let (index, root) = t.insert(cm).unwrap();
        let append = Append { cm, path: t.opening(index).unwrap().0 };
        let mut row = [0;WIDTH];
        row[..32].copy_from_slice(&cm);
        row[32..40].copy_from_slice(&u64::from(index).to_le_bytes());
        let side = [27;49];
        let pin = [13;32];
        let filter = [24;32];
        let after = hash32(b"SSQNOTE2", &[&pin,&row,&side]);
        let claim = Claim::append(&gv,index,[&before,&root],[&pin,&after],&cm,&filter).unwrap();
        let a = Anchor { root, next: index+1, global: gv };
        assert!(verify_interval(&a,&a,[&pin,&after],&[]).is_err());
        assert!(verify_interval(&a,&a,[&pin,&pin],&[]).is_ok());
        let salt = [41;32];
        let nk = [22;32];
        let w = Witness { cm, index, path: append.path.clone(), nk, gap: archive.open(&nk).unwrap() };
        let opening = Claim::opening(&a, &after, index, &cm, &nk, &salt);
        // Both variable-length suffixes in this fixture begin on an odd
        // cell. A hash port would read its second half from the wrong cell.
        let mut unpinned = private_tape(&a,&after,&w,&salt).unwrap();
        assert_eq!((unpinned.len()-4) % 4, 2);
        *unpinned.last_mut().unwrap() ^= 1;
        assert!(opening.run(&private,unpinned).is_err());
        use super::super::super::shielded_note::sync;
        let vault = [77;32];
        assert!(sync::schedule(&[99;32], &vault, 7, &[]).is_none());
        let detectors = sync::schedule(&[99;32], &vault, 7, &[3;3]).unwrap();
        let key = detectors.detection_key(1).unwrap();
        let pinned = FilterBook::pinned(&filtered, filtered.book_digest(), &key).unwrap();
        assert!(FilterBook::pinned(&public, public.book_digest(), &key).is_err());
        assert!(FilterBook::pinned(&filtered, public.book_digest(), &key).is_err());
        assert!(FilterBook::pinned(&filtered, filtered.book_digest(), &detectors.detection_key(0).unwrap()).is_err());
        let frame = &row[40..WIDTH-25];
        let tag = sync::flag(&detectors.public_key(), &vault, 7, frame, &[22;32]);
        let tagged = [b"SSQFMD01".as_slice(), &vault, &7u64.to_le_bytes(), &tag].concat();
        let tagged_pin = hash32(b"SSQNOTE2", &[&pin, &row, &tagged]);
        let kem = [&row[40..WIDTH-65], &tagged].concat();
        let entries = [sync::Entry::new(&cm,index.into(),&kem,&[0;40],None).unwrap()];
        let prefix = sync::snapshot_prefix(&vault,7,4,&[cm],&[],&entries,0).unwrap();
        assert_eq!(sync::snapshot(&vault,7,4,&[cm],&[],&entries),
            hash32(b"SSQNOTE2", &[&prefix,&row,&tagged]));
        assert!(sync::snapshot_prefix(&vault,7,4,&[cm],&[],&entries,2).is_none());
        let envelope = hash32(b"SSQENV02",&[&row]);
        let fclaim = |hit| Claim::append(&a.global,index,[&before,&root],[&pin,&tagged_pin],&cm,
            &filter_binding(&key,tagged[8..48].try_into().unwrap(),&cm,&envelope,hit)).unwrap();
        let ftape = |hit| filtered_tape(&a.global,&pin,&row,&tagged,&append,&key,hit).unwrap();
        assert_eq!((ftape(true).len()-8) % 4, 2);
        assert!(fclaim(false).run(&filtered, ftape(false)).is_err());
        let mut wrong_envelope = envelope;
        wrong_envelope[0] ^= 1;
        let altered = filter_binding(&key,tagged[8..48].try_into().unwrap(),&cm,&wrong_envelope,true);
        let wrong = Claim::append(&a.global,index,[&before,&root],[&pin,&tagged_pin],&cm,&altered).unwrap();
        let mut forged = ftape(true);
        forged[4..8].copy_from_slice(&words(&altered));
        assert!(wrong.run(&filtered, forged).is_err());
        let mut other = ftape(true);
        other[369] ^= 1; // wrong detection epoch
        assert!(fclaim(true).run(&filtered, other).is_err());
        let origin = Anchor { root: before, next: index, global: a.global.clone() };
        let mut exhausted = origin.clone();
        exhausted.next = u32::MAX;
        let mut past_end = row;
        past_end[32..40].copy_from_slice(&u64::from(u32::MAX).to_le_bytes());
        assert!(pinned.prove_entry(&exhausted,&pin,&append,&past_end,&tagged,&key,[1;32]).is_err());
        assert!(verified_candidates(&origin, &a, [&pin,&tagged_pin], [0,1], &vault, 7,
            &detectors, &[pinned;3], &[]).is_err());
        let absent = FilteredStep { cm, envelope, pool: root, archive: tagged_pin, replies: &[] };
        assert!(verified_candidates(&origin, &a, [&pin,&tagged_pin], [0,1], &vault, 7,
            &detectors, &[pinned;3], &[absent]).is_err());
        if std::env::var_os("SSQ_PROVE_INTERSECTION").is_some() {
            let zero = load("SSQ_FILTER0_BOOK");
            let two = load("SSQ_FILTER2_BOOK");
            let keys = detectors.detection_keys();
            let books = [&zero,&filtered,&two].into_iter().zip(&keys).map(|(b,k)|
                FilterBook::pinned(b,b.book_digest(),k).unwrap()).collect::<Vec<_>>();
            let receipts = books.iter().zip(&keys).enumerate().map(|(i,(book,k))| {
                let (tip,new_pin,receipt) = entries[0].prove_filter(book,&origin,&pin,&append,k,[i as u8+1;32]).unwrap();
                assert_eq!(receipt.envelope,envelope);
                eprintln!("detector {i} proof {} bytes",receipt.proof.len());
                assert!(tip == a && new_pin == tagged_pin);
                receipt
            }).collect::<Vec<_>>();
            let mut wires = receipts.iter().map(|r| (r.binding, r.proof.as_slice())).collect::<Vec<_>>();
            let recover = |replies: &[(Hash,&[u8])]| {
                let step = FilteredStep { cm,envelope,pool:root,archive:tagged_pin,replies };
                advance_filtered(&origin,&a,[&pin,&tagged_pin],[0,1],&vault,7,&detectors,
                    &books,&[step],core::slice::from_ref(&append),&[],&[])
            };
            assert_eq!(recover(&wires).unwrap().0,vec![(0,index,cm,envelope)]);
            assert!(recover(&wires[..2]).is_err());
            wires[1].0 = filter_binding(&key,tagged[8..48].try_into().unwrap(),&cm,&envelope,false);
            assert!(recover(&wires).is_err());
        }
        let spend = load("SSQ_SPEND_BOOK");
        let grow = load("SSQ_GROW_BOOK");
        let mut pre = a.clone();
        let prove = std::env::var_os("SSQ_PROVE_SYNC").is_some();
        let mut interval = Vec::new();
        let mut last = claim;
        assert_eq!(opening.before, claim.after);
        for i in 8..=16 {
            let change = archive.insert(&[i;32]).unwrap();
            let mut post = pre.global.clone();
            post.spend(&change).unwrap();
            let c = Claim::spend(&pre,&after,&change.nk,&post);
            assert_eq!(last.after,c.before);
            let mut tape = spend_tape(&pre,&after,&change).unwrap();
            let b = if i == 16 { &grow } else { &spend };
            c.run(b,tape.clone()).unwrap();
            if prove {
                let wire = c.prove(b,tape.clone(),[i;32]).unwrap();
                eprintln!("global spend at {i} proof {} bytes",wire.len());
                interval.push((c,b,wire));
            }
            tape[37] ^= 1;
            assert!(c.run(b,tape).is_err());
            last = c;
            pre.global = post;
        }
        if prove {
            let steps = interval.iter().map(|(c,b,w)| (*c,*b,w.as_slice())).collect::<Vec<_>>();
            verify_interval(&a,&pre,[&after,&after],&steps).unwrap();
            assert!(verify_interval(&a,&pre,[&after,&after],&steps[1..]).is_err());
            assert!(verify_interval(&a,&pre,[&after,&after],&steps[..steps.len()-1]).is_err());
        }
        for (b, c, mut tape, changes) in [
            (&filtered, fclaim(true), ftape(true), [4,156,372,1406]),
            (&public, claim, public_tape(&a.global,&pin,&filter,&row,&side,&append).unwrap(), [4,156,164,364]),
            (&private, opening, private_tape(&a,&after,&w,&salt).unwrap(), [1,8,16,174]),
        ] {
            c.run(b, tape.clone()).unwrap_or_else(|err| panic!("{}: {err:?}", b.name()));
            eprintln!("{} passed native execution",b.name());
            for i in changes {
                tape[i] ^= 1;
                assert!(c.run(b, tape.clone()).is_err());
                tape[i] ^= 1;
            }
            if prove {
                let wire = c.prove(b, tape, [19;32]).unwrap();
                c.verify(b, &wire).unwrap();
                let mut wrong = c;
                wrong.input[0] ^= 1;
                assert!(wrong.verify(b, &wire).is_err());
                eprintln!("SemVm sync proof {} bytes", wire.len());
            }
        }
    }
}
