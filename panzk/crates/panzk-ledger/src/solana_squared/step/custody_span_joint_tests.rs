// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::{
    slot_encrypt::L1WindowKeys,
    step::{Auth, Keys as Signer, StepLeg, Transaction, account, closed::custody::opening},
};
use dsig_solana_wire::{bridge_vault::SettleStatementV3, kept::Accounts, samasika::Tip};
use std::path::Path;

const VAULT: Hash = [0x5a; 32];
const WHO: [u64; 4] = [404, 4, 4, 4];

fn window_keys() -> L1WindowKeys {
    L1WindowKeys {
        seed: [21; 32],
        epoch: 0,
        threshold: 2,
        tickets_log2: 4,
        slabs_log2: 2,
        first_slab: 0,
        roots: vec![[2; 32], [3; 32], [4; 32], [5; 32]],
    }
}

struct Fixture {
    pre: Ledger,
    head: VaultV3,
    pending: Vec<InboxRecordV3>,
    batches: Vec<Batch>,
    archive: Vec<(Header, Vec<u8>, ProvingTape)>,
    approval: Approval,
    input: [u8; host::INPUT],
    public: [u64; host::PUBLIC_WORDS],
    trail: Hash,
    windows: L1WindowEpoch,
}

fn row(batch: &Batch, pre: &Ledger, seq: u64, trail: Hash, inbox_chain: Hash) -> (Header, Vec<u8>) {
    let at = Place { instance: VAULT, epoch: 0, seq, tip: Tip::GENESIS, trail, inbox_chain };
    let body = batch.published();
    let zoda = publish(&body).unwrap().0;
    let h = header_of(&at, pre.inbox, &pre.commitment(), &batch.ledger().commitment(), batch.deposits(), &[], zoda).unwrap();
    (h, body)
}

impl Fixture {
    fn new(early: bool) -> Self {
        Self::build(early, false)
    }

    fn build(early: bool, claimed: bool) -> Self {
        Self::physical(&[(early, claimed), (!early, claimed)], claimed.then_some(35))
    }

    fn physical(actions: &[(bool, bool)], signer: Option<u8>) -> Self {
        let names = opening(&VAULT, [2; 50]);
        let inst = names.instance();
        let genesis = Ledger::genesis(vec![(WHO, account(&[1; 4], &[0; 4]))], &[]).unwrap();
        let mut prior = Batch::new(inst, &genesis);
        prior.tick();
        let trail = row(&prior, &genesis, 0, [0; 32], [0; 32]).0.leaves(&HostKeccak256);
        let pre = prior.ledger().clone();
        let mut post = pre.clone();
        let mut end = trail;
        let mut link = [0; 32];
        let mut archive = Vec::new();
        let mut batches = Vec::new();
        for (i, &(pay, claimed)) in actions.iter().enumerate() {
            let mut batch = Batch::new(inst, &post);
            if pay {
                batch.deposit(WHO, 11).unwrap();
            } else {
                batch.tick();
            }
            if claimed {
                let salt = [31 + i as u64; 4];
                let leg = StepLeg { key: WHO, commitment: salt, moves: Default::default(), auth: Auth::Claimed };
                batch.transaction(&Transaction { salt, legs: vec![leg], ..Default::default() }).unwrap();
            }
            let (h, body) = row(&batch, &post, 1 + i as u64, end, link);
            post = batch.ledger().clone();
            end = h.leaves(&HostKeccak256);
            link = h.inbox_chain;
            archive.push((h, body, batch.proving_tape()));
            batches.push(batch);
        }
        let mut rec = InboxRecordV3 {
            seq: 0,
            posted_slot: 40,
            mint: [0; 32],
            amount: 11,
            refund_to: bytes(&WHO),
            l2_recipient: bytes(&WHO),
            kind: 0,
            decimals: 0,
            payload_hash: [0; 32],
            chain: [0; 32],
        };
        rec.chain = vault::inbox_chain_link_v3(
            &HostKeccak256,
            &[0; 32],
            0,
            40,
            &rec.mint,
            11,
            &rec.refund_to,
            &rec.l2_recipient,
            0,
            0,
            &rec.payload_hash,
        );
        let windows = L1WindowEpoch::new(window_keys()).unwrap();
        // Distinct members sign the two alternatives, with the same committee.
        let claimed_signer = signer.map(|seed| Signer::new([seed; 32]));
        let a = claimed_signer.as_ref().unwrap_or_else(|| Signer::sizing());
        let b = Signer::new([19; 32]);
        let nonce = CHANGE_FROM / 16 + u64::from(actions.len().next_power_of_two().ilog2());
        let mut approval = Approval { threshold: 1, members: vec![(a.vk(), None), (b.vk(), None)], nonce };
        let head = VaultV3 {
            authority: [1; 32],
            namespace: [2; 32],
            decider_program: [3; 32],
            trampoline_program: [4; 32],
            vk_hash: [5; 32],
            escape_vk_hash: [6; 32],
            committee_root: approval.root().unwrap(),
            epoch_enc_key_hash: windows.key_hash(),
            state_root: bytes(&pre.root()),
            epoch: 0,
            batch_seq: 1,
            inbox_seq: 1,
            inbox_chain: rec.chain,
            consumed_seq: 0,
            last_l1_ref_slot: 39,
            last_settle_slot: 39,
            lag_slots: 1,
            allow_forced_public_tx: false,
            force_window: 20,
            wind_slots: 80,
            sol_reserve: 11,
            bump: 1,
            frozen: false,
            last_inbox_progress_slot: 39,
            forced_fee: 0,
            seal_window_log2: 4,
        };
        let s = SettleStatementV3 {
            instance_id: VAULT,
            pre_root: head.state_root,
            post_root: bytes(&post.root()),
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: vault::exit_v3_root(&HostKeccak256, &VAULT, &[]),
            exits_count: 0,
            exits_sol_total: 0,
            proved_committee_root: head.committee_root,
            consumed_inbox_chain: rec.chain,
            consumed_to: 1,
            l1_ref_slot: 42,
        };
        let data = bytes(&chain(&archive.iter().map(|(h, _, _)| key(&data_root(&h.zoda))).collect::<Vec<_>>()));
        let word = settlement_word(&s, &data, nonce, &inst);
        if actions[0].0 {
            approval.members[0].1 = a.sign(nonce, &word);
        } else {
            approval.members[1].1 = b.sign(nonce, &word);
        }

        // Independent byte writer using the offsets of History::finish.
        let mut input = [0; host::INPUT];
        input[..8].copy_from_slice(b"SSQJNT01");
        input[8..264].copy_from_slice(&s.to_bytes());
        input[264] = 1;
        input[272] = 1;
        input[280] = u8::try_from(1 + actions.len()).unwrap();
        input[296..328].copy_from_slice(&trail);
        input[328..360].copy_from_slice(&end);
        input[392..424].copy_from_slice(&link);
        input[424..456].copy_from_slice(&bytes(&inst));
        input[464..496].copy_from_slice(&head.committee_root);
        input[496..528].copy_from_slice(&head.epoch_enc_key_hash);
        input[528] = 4;
        input[576..].copy_from_slice(&on_solana::kept(&post.beside(), &post.net_since(&pre).unwrap()));
        let public = host::Opening::read(&input).unwrap().public_words(&HostKeccak256);
        Self { pre, head, pending: vec![rec], batches, archive, approval, input, public, trail, windows }
    }

    fn rows(&self) -> Vec<Archived<'_>> {
        self.archive.iter().map(|(header, body, tape)| Archived { header, body, tape }).collect()
    }

    fn request<'a>(&'a self, archive: &'a [Archived<'a>]) -> Request<'a> {
        let prior = Predecessor {
            vault: VAULT,
            head: &self.head,
            installed: opening(&VAULT, [2; 50]),
            first: 1,
            trail: self.trail,
            link: [0; 32],
            record_link: [0; 32],
            headers: Schedule { first: 32, each: 32 },
            custody: Schedule { first: 16, each: 16 },
            windows: Some(&self.windows),
            flow: Flow::Unavailable,
        };
        Request {
            prior,
            pre: &self.pre,
            archive,
            batches: &self.batches,
            pending: &self.pending,
            approval: Some(&self.approval),
            input: &self.input,
            public: &self.public,
        }
    }

    fn table(&self) -> Kept {
        let records = self.pre.all_entries().unwrap().into_iter().map(|e| e.record).collect();
        Kept { accounts: Accounts::new(records).unwrap(), blocks: self.pre.beside() }
    }
}

#[test]
fn claimed_history_binds_each_header_and_the_joined_claim_and_flow_order() {
    let f = Fixture::build(true, true);
    let rows = f.rows();
    let req = f.request(&rows);
    let c = req.check_history().unwrap();
    assert!(req.check().is_err()); // The original entry still refuses claims.
    let tape = c.tape;
    assert_eq!(tape.claims.len(), 2);
    assert_ne!(tape.claims[0], tape.claims[1]);
    for (i, batch) in f.batches.iter().enumerate() {
        assert_eq!(batch.claims(), &tape.claims[i..=i]);
    }
    assert!(check_shown(&tape.claims, &[]).is_err());
    assert!(check_shown(&tape.claims, &[Shown::Left, Shown::Left]).is_err());
    assert!(check_shown(&[], &[]).is_err());

    let st = tape.run().unwrap().statement;
    check_step(&tape, &st).unwrap();
    let mut wrong = tape.clone();
    wrong.claims.swap(0, 1);
    assert!(check_step(&wrong, &st).is_err());
    let mut wrong = tape.clone();
    let Claim::Leg { vk, .. } = &mut wrong.claims[0] else { panic!("expected leg") };
    vk[0] ^= 1;
    assert!(check_step(&wrong, &st).is_err());
    for i in [0, 1, 5, 9] {
        let mut wrong = st.clone();
        wrong.outs[i] ^= 1;
        assert!(check_step(&tape, &wrong).is_err());
    }

    let mut prior = req.prior;
    prior.trail[0] ^= 1;
    assert!(Request { prior, ..req }.check_history().is_err());
    let mut reversed = f.rows();
    reversed.reverse();
    assert!(Request { archive: &reversed, ..req }.check_history().is_err());
    let mut altered = f.rows();
    let mut other = altered[0].tape.clone();
    other.claims[0] = tape.claims[1].clone();
    assert_eq!(other.published(), altered[0].body);
    altered[0].tape = &other;
    assert!(Request { archive: &altered, ..req }.check_history().is_err());
}

#[test]
fn grouped_tapes_cover_whole_headers_and_preserve_the_claim_boundary() {
    // A deposit, then a claimed leg in each of two different slots.
    let f = Fixture::physical(&[(true, false), (false, true), (false, true)], Some(36));
    let rows = f.rows();
    let req = f.request(&rows);
    let c = req.check_history().unwrap();
    let group = |batches| Group { batches, room: "open", shown: &[], entropy: [[0; 32]; 2] };
    let groups = [group(2), group(1)];
    let parts = group_tapes(&rows, &groups).unwrap();
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[0].acts, rows[0].tape.acts + rows[1].tape.acts);
    assert_eq!(parts[0].post, rows[1].tape.post);
    assert_eq!(parts[0].post, parts[1].pre);
    assert_eq!(parts[0].deposits, c.tape.deposits);
    assert_eq!(parts[0].deposits.len(), 1);
    assert!(parts[1].deposits.is_empty());
    assert_eq!(parts[0].claims, f.batches[1].claims());
    assert_eq!(parts[1].claims, f.batches[2].claims());
    assert_ne!(parts[0].claims, parts[1].claims);
    let step = parts[0].run().unwrap().statement;
    check_step(&parts[0], &step).unwrap();
    check_step(&parts[1], &parts[1].run().unwrap().statement).unwrap();
    let mut changed = parts[0].clone();
    changed.claims = parts[1].claims.clone();
    assert!(check_step(&changed, &step).is_err());
    let mut joined = parts[0].clone();
    joined.push(parts[1].clone()).unwrap();
    assert_eq!(joined, c.tape);

    assert!(group_tapes(&rows, &[]).is_err());
    assert!(group_tapes(&rows, &[group(3)]).is_err());
    for (a, b) in [(0, 3), (3, 0), (1, 1), (2, 2), (1, usize::MAX)] {
        assert!(group_tapes(&rows, &[group(a), group(b)]).is_err());
    }
    // The same headers cut at a different boundary can have the same
    // combined tape. Here that would leave no claim for the first closing.
    let shifted = group_tapes(&rows, &[group(1), group(2)]).unwrap();
    assert!(shifted[0].claims.is_empty());
    assert_eq!(shifted[1].claims, c.tape.claims);
    assert!(check_shown(&shifted[0].claims, &[]).is_err());
    let mut reversed = f.rows();
    reversed.swap(1, 2);
    assert!(Request { archive: &reversed, ..req }.check_history().is_err());
}

#[test]
fn same_endpoints_require_the_actual_archive_and_predecessor() {
    let a = Fixture::new(true);
    let b = Fixture::new(false);
    let (ar, br) = (a.rows(), b.rows());
    let (x, y) = (a.request(&ar), b.request(&br));
    let (u, v) = (x.check().unwrap(), y.check().unwrap());
    assert_eq!(a.public[..32], b.public[..32]);
    assert_eq!(u.section, v.section);
    assert_ne!(a.public[32..], b.public[32..]);
    assert_ne!(u.data, v.data);
    let start =
        host::cuts::Cut { position: host::cuts::Position::read(VAULT, &a.head), next: 1, trail: a.trail, deposit_chain: [0; 32] };
    let end = start.advance(&u.opening).unwrap();
    let other = start.advance(&v.opening).unwrap();
    assert_eq!(end.position, other.position);
    assert_ne!(end.trail, other.trail);
    let digest = bytes(&a.public[32..].try_into().unwrap());
    let read = |body: &[u8]| {
        host::cuts::recover(start, end.position, |vault, batch| {
            assert_eq!((*vault, batch), (VAULT, 1));
            host::cuts::open_digest(&HostKeccak256, &digest, body)
        })
    };
    assert_eq!(read(&a.input), Some(end));
    assert_eq!(read(&b.input), None);
    assert_eq!(read(&[]), None);
    assert!(Request { archive: &br, ..x }.check().is_err());
    assert!(Request { archive: &ar, ..y }.check().is_err());
    assert!(Request { approval: y.approval, ..x }.check().is_err());
    assert!(Request { input: y.input, public: y.public, ..x }.check().is_err());
    assert!(Request { archive: &ar[..1], ..x }.check().is_err());
    let mut rows = a.rows();
    rows.swap(0, 1);
    assert!(Request { archive: &rows, ..x }.check().is_err());
    let mut body = a.archive[0].1.clone();
    body.push(0);
    let mut rows = a.rows();
    rows[0].body = &body;
    assert!(Request { archive: &rows, ..x }.check().is_err());
    // A tape with identical published words can still misreport the flows.
    let mut tape = ar[0].tape.clone();
    tape.deposits.clear();
    assert_eq!(tape.published(), ar[0].body);
    let mut rows = a.rows();
    rows[0].tape = &tape;
    assert!(Request { archive: &rows, ..x }.check().is_err());
    // Aligned trailer and matching tape, but no matching ZODA publication.
    let mut tape = ar[0].tape.clone();
    tape.far.push([7; 4]);
    let body = tape.published();
    let mut rows = a.rows();
    rows[0].tape = &tape;
    rows[0].body = &body;
    assert!(Request { archive: &rows, ..x }.check().is_err());
    let first = a.archive[0].0;
    for h in [
        Header { seq: 0, ..first },
        Header { trail: [5; 32], ..first },
        Header { inbox: 0, ..first },
        Header { prev_state: [5; 50], ..first },
        Header { post_state: [5; 50], ..first },
        Header { zoda: [0; 144], ..first },
        Header { exits_total: 1, ..first },
    ] {
        let mut rows = a.rows();
        rows[0].header = &h;
        assert!(Request { archive: &rows, ..x }.check().is_err());
    }
    let different = L1WindowEpoch::new(L1WindowKeys { first_slab: 1, ..window_keys() }).unwrap();
    let p = x.prior;
    let split = Schedule { first: 2, each: 8 };
    for prior in [
        Predecessor { trail: [9; 32], ..p },
        Predecessor { link: [9; 32], ..p },
        Predecessor { headers: split, ..p },
        Predecessor { custody: split, ..p },
        // Same epoch at both endpoints but different signing numbers.
        Predecessor { custody: p.headers, ..p },
        Predecessor { first: u64::MAX, ..p },
        Predecessor { windows: None, ..p },
        Predecessor { windows: Some(&different), ..p },
        Predecessor { flow: Flow::Independent([3; 32]), ..p },
        Predecessor { installed: opening(&VAULT, [7; 50]), ..p },
    ] {
        assert!(Request { prior, ..x }.check().is_err());
    }
    assert!(Request { pending: &[], ..x }.check().is_err());
    for head in [
        VaultV3 { frozen: true, ..a.head },
        VaultV3 { epoch: 1, ..a.head },
        VaultV3 { batch_seq: 2, ..a.head },
        VaultV3 { seal_window_log2: 3, ..a.head },
        VaultV3 { inbox_chain: [7; 32], ..a.head },
        VaultV3 { committee_root: [6; 32], ..a.head },
    ] {
        assert!(Request { prior: Predecessor { head: &head, ..p }, ..x }.check().is_err());
    }
    // Rehash a false context. This tests the producer beyond the public word comparison.
    for offset in [280, 296, 328, 360, 392, 424, 456, 464, 496, 528, 576] {
        let mut input = a.input;
        input[offset] ^= 1;
        let public = host::Opening::read(&input).unwrap().public_words(&HostKeccak256);
        assert!(Request { input: &input, public: &public, ..x }.check().is_err(), "byte {offset}");
    }
}

#[test]
fn partial_consumption_still_opens_the_pending_suffix_to_the_tip() {
    let a = Fixture::new(true);
    let rows = a.rows();
    let x = a.request(&rows);
    let first = a.pending[0];
    let mut last = InboxRecordV3 { seq: 1, posted_slot: 43, ..first };
    last.chain = vault::inbox_chain_link_v3(
        &HostKeccak256,
        &first.chain,
        last.seq,
        last.posted_slot,
        &last.mint,
        last.amount,
        &last.refund_to,
        &last.l2_recipient,
        last.kind,
        last.decimals,
        &last.payload_hash,
    );
    let head = VaultV3 { inbox_seq: 2, inbox_chain: last.chain, sol_reserve: 22, ..a.head };
    let pending = [first, last];
    let request = Request { prior: Predecessor { head: &head, ..x.prior }, pending: &pending, ..x };
    assert_eq!(request.check().unwrap().records, &[first]);
    assert!(Request { pending: &pending[..1], ..request }.check().is_err());
    last.amount += 1;
    assert!(Request { pending: &[first, last], ..request }.check().is_err());
}

#[test]
fn both_sponge_tapes_include_the_last_delimiter() {
    // 24 net writes end on a block boundary. 55 leave just one byte.
    for size in [128, 135, 136, 271, 321, 514, 608, 128 + 193 * 24, 128 + 193 * 55] {
        let mut heap = vec![0; 6];
        let data: Vec<_> = (0..size).map(|i| i as u8).collect();
        let (p, out, blocks) = sponge(&mut heap, &data).unwrap();
        assert_eq!(p % 2, 0);
        assert_eq!(blocks as usize, size / 136 + 1);
        let padded: Vec<_> = heap[2 * p as usize..][..17 * blocks as usize].iter().copied().flat_map(u64::to_le_bytes).collect();
        assert_eq!(&padded[..size], &data);
        assert_eq!(padded[size], if size % 136 == 135 { 129 } else { 1 });
        assert_eq!(padded.last().unwrap() & 128, 128);
        let at = 2 * (out + 11 * (blocks - 1)) as usize;
        assert_eq!(heap[at..at + 4], key(&HostKeccak256.keccak256(&data)));
    }
}

#[test]
fn empty_and_mixed_record_extensions_preserve_the_old_heap() {
    let pre = Ledger::genesis(vec![(WHO, account(&[1; 4], &[0; 4]))], &[]).unwrap();
    let mut b = Batch::new([2; 4], &pre);
    b.tick();
    let unchanged = b.ledger().clone();
    b.deposit(WHO, 11).unwrap();
    b.deposit([17; 4], 12).unwrap();
    b.deposit(WHO, 13).unwrap();
    for (post, count) in [(&unchanged, 0), (b.ledger(), 2)] {
        let net = post.net_since(&pre).unwrap();
        assert_eq!(net.len(), count);
        let section = on_solana::kept_bytes(&post.beside(), &net);
        let mut heap: Vec<u64> = (0..62).collect();
        let old = heap.clone();
        extend(&mut heap, &net, &section, post, &[3; host::INPUT]).unwrap();
        assert_eq!(&heap[..18], &old[..18]);
        assert_eq!(&heap[19..old.len()], &old[19..]);
        let meta = &heap[2 * heap[18] as usize..][..8];
        assert_eq!(meta[1], count as u64);
        assert_eq!(meta[6] as usize, section.len() / 136 + 1);
        for i in [0, 4, 7] {
            assert_eq!(meta[i] % 2, 0);
        }
        let p = 2 * meta[0] as usize;
        let post_acc = 2 * meta[7] as usize;
        assert_eq!(&heap[post_acc..post_acc + 4], &post.accounts_root());
        assert_eq!(
            heap[p..][..(16 + count * 24)].iter().copied().flat_map(u64::to_le_bytes).collect::<Vec<_>>(),
            section[..128 + count * 192]
        );
        for (i, e) in net.iter().enumerate() {
            let pair = 2 * (meta[2] as usize + i);
            let old = 2 * heap[pair] as usize;
            let way = 2 * heap[pair + 1] as usize;
            assert_eq!(old % 4, 0);
            assert_eq!(way % 4, 0);
            if e.new {
                assert_eq!(old, p + 16 + 24 * i);
            } else {
                assert_eq!(&heap[old..old + 24], e.old.as_ref().unwrap().as_flattened());
            }
            let siblings = 2 * heap[way] as usize;
            assert_eq!(&heap[siblings..siblings + 4], &e.siblings()[0][0]);
        }
    }
}

/// Run with the private caller emitter's .semstate and sibling .digest.
/// Deliberately fails without the requested program. No registered artifact.
#[test]
#[ignore = "requires SSQ_JOINT_BOOK and proves two transparent step children"]
fn emitted_joint_entry_checks_both_histories_and_net_writes() {
    let path = std::path::PathBuf::from(std::env::var_os("SSQ_JOINT_BOOK").expect("private caller path"));
    let raw = std::fs::read(&path).unwrap();
    let hex = std::fs::read_to_string(path.with_extension("digest")).unwrap();
    let mut pin = [0u8; dsig_binfield::BIN_DIGEST_BYTES];
    assert_eq!(hex.trim().len(), pin.len() * 2);
    for (i, b) in pin.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
    }
    let book = JointBook::load(&raw, &pin).unwrap();
    pin[0] ^= 1;
    assert!(JointBook::load(&raw, &pin).is_err());
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
    let keys = Keys::read(&dir.join("verifier")).unwrap();
    let old = std::fs::read(dir.join(super::super::SPAN_BOOK)).unwrap();
    let v3 = SemVmProgram::from_lean_state_book_bytes(&old).unwrap();
    assert!(JointBook::load(&old, v3.book_digest()).is_err());
    // Both spans use the same installed pre-rotation deal. These two
    // headers have keys at absolute positions 1 and 2, with no Flow legs.
    use crate::solana_squared::{flow_curve::FlowKeyDeal, flow_share_proof::FlowShareKeys};
    let deal = FlowKeyDeal::deal_seeded([8; 32], 4, 3, 1, 2).unwrap();
    let reference = FlowShareKeys::deal(&deal, 1, 2).unwrap().epoch_ref(0, &deal.epoch_key);
    let mut a = Fixture::new(true);
    let mut b = Fixture::new(false);
    for f in [&mut a, &mut b] {
        f.input[536] = 2;
        f.input[544..576].copy_from_slice(&reference);
        f.public = host::Opening::read(&f.input).unwrap().public_words(&HostKeccak256);
    }
    let (ar, br) = (a.rows(), b.rows());
    let (mut x, mut y) = (a.request(&ar), b.request(&br));
    assert!(x.check().is_err());
    x.prior.flow = Flow::Independent(reference);
    y.prior.flow = Flow::Independent(reference);
    let (exec, plan) = book.run(&keys, &x, a.table(), "small", [81; 32]).unwrap();
    assert_eq!(bytes(&plan.after.root()), a.input[72..104]);
    assert_eq!(&exec.statement.outs, &a.public[12..]);
    let encoded = exec.statement.to_bytes();
    let run: Vec<_> = encoded.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes).collect();
    assert_eq!(encoded.len(), 43 * 8);
    assert_eq!(&run[..4], &[24, 0, 0, 1 << 32]);
    assert_eq!(run[10], 0);
    assert_eq!(&run[15..19], &a.public[..4]);
    assert_eq!(&run[4..8], &a.public[4..8]);
    assert_eq!(&run[11..15], &a.public[8..12]);
    assert_eq!(&run[19..39], &a.public[12..32]);
    assert_eq!(&run[39..], &a.public[32..]);
    assert_eq!(exec.activation_counts[9], 1);
    assert_eq!(exec.activation_counts[22..26], [1, 8, 1, 87]);
    eprintln!(
        "early joint activations {:?}, J {:?}, input LE64 {:?}",
        exec.activation_counts,
        &a.public[32..],
        a.input.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes).collect::<Vec<_>>()
    );
    drop(exec);

    let (c, arena) = book.prepare(&keys, &y, "small", [82; 32]).unwrap();
    let exec = book.execute(&c.opening, arena.clone()).unwrap();
    assert_eq!(&exec.statement.outs, &b.public[12..]);
    assert_eq!(a.public[..32], b.public[..32]);
    assert_ne!(a.public[32..], b.public[32..]);
    eprintln!(
        "late joint activations {:?}, J {:?}, input LE64 {:?}",
        exec.activation_counts,
        &b.public[32..],
        b.input.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes).collect::<Vec<_>>()
    );
    drop(exec);

    // A valid opening of the other history has the same S and net records.
    // Even with that opening's own sponge trace, the host must reject its J.
    let mut swapped = arena.clone();
    let ext = arena[18] as usize * 2;
    let (p, out, _) = sponge(&mut swapped, &a.input).unwrap();
    swapped[ext + 4..ext + 6].copy_from_slice(&[p, out]);
    assert!(book.execute(&c.opening, swapped).is_err());

    // These changes bypass the checked producer. Demand VM refusal, even
    // before comparing its output with the host's public digest.
    let ptr = |i: usize| arena[ext + i] as usize * 2;
    let (p, pairs, joint) = (ptr(0), ptr(2), ptr(4));
    let old_record = arena[pairs] as usize * 2;
    let s = c.opening.statement();
    for (why, index) in [
        ("old record", old_record + 4),
        ("post header", p + 8),
        ("new flag", p + 40),
        ("record padding", p + 41),
        ("statement", joint + 9),
        ("empty interval", joint + 35),
        ("cursor", joint + 36),
        ("installed", joint + 53),
        ("Flow mode", joint + 67),
        ("kept", joint + 72),
        ("joint padding", joint + 76),
    ] {
        let mut wrong = arena.clone();
        if (joint..joint + 76).contains(&index) {
            // A consistent sponge rules out rejection merely for stale round states.
            let mut input = b.input;
            let byte = 8 * (index - joint);
            input[byte] ^= if index == joint + 35 { 2 } else { 1 };
            let (p, out, _) = sponge(&mut wrong, &input).unwrap();
            wrong[ext + 4..ext + 6].copy_from_slice(&[p, out]);
        } else {
            wrong[index] ^= 1;
        }
        let got = book
            .program
            .execute_with_args(ENTRY, 0, 0, &key(&s.instance_id), FUEL, key(&s.pre_root), wrong)
            .unwrap_or_else(|e| panic!("execution error for {why}: {e:?}"));
        assert_eq!(got.statement.outcome, SemOutcome::Trap, "{why}");
    }
}
