// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::{bridge_vault::SettleStatementV3, samasika::Tip};
use panzk_zkvm::solana_squared::step::Batch;

const START: Cut = Cut { next: 6, trail: [11; 32], link: [12; 32] };
const CONTEXT: Context = Context {
    vault: [1; 32], step: [3, 4, 5, 6],
    headers: Shares { first: 32, each: 32 }, custody: Shares { first: 5, each: 8 },
    flow: Flow::Independent([15; 32]),
};
const KEPT: Hash = [16; 32];

fn before() -> VaultV3 {
    VaultV3 {
        authority: [1; 32], namespace: [2; 32], decider_program: [3; 32], trampoline_program: [4; 32],
        vk_hash: [5; 32], escape_vk_hash: [6; 32], committee_root: [7; 32], epoch_enc_key_hash: [8; 32],
        state_root: bytes(&Ledger::default().root()), epoch: 1, batch_seq: 2, inbox_seq: 1,
        inbox_chain: [9; 32], consumed_seq: 0, last_l1_ref_slot: 0, last_settle_slot: 0,
        lag_slots: 1, allow_forced_public_tx: false, force_window: 20, wind_slots: 80,
        sol_reserve: 11, bump: 1, frozen: false, last_inbox_progress_slot: 0, forced_fee: 0, seal_window_log2: 4,
    }
}

fn leaf(h: &History, pay: bool) -> (Header, Vec<u8>) {
    let mut batch = Batch::new(h.context.step, &h.ledger);
    if pay { batch.deposit([7, 0, 0, 0], 11).unwrap(); } else { batch.tick(); }
    let data = batch.published();
    let (deposits, exits) = flows_of(&data).unwrap();
    let place = Place {
        instance: h.context.vault, epoch: h.context.headers.epoch_of(h.end.next),
        seq: h.end.next, tip: Tip::GENESIS, trail: h.end.trail, inbox_chain: h.end.link,
    };
    let header = header_of(&place, h.ledger.inbox, &h.ledger.commitment(), &batch.ledger().commitment(),
        &deposits, &exits, publish(&data).unwrap().0).unwrap();
    (header, data)
}

fn history(order: &[bool]) -> History {
    let mut h = History::begin(CONTEXT, START, &Ledger::default());
    for &pay in order {
        let (header, data) = leaf(&h, pay);
        h.append(&header, &data).unwrap();
    }
    h
}

// The same V3 endpoints for deposit-then-tick and tick-then-deposit.
// This fixture exercises the opening only. It supplies no proof or signatures.
fn statement(h: &History) -> Settlement {
    let s = SettleStatementV3 {
        instance_id: h.context.vault, pre_root: h.pre, post_root: bytes(&h.ledger.root()),
        next_committee_or_enc_update: [0; 32], exits_merkle_root: clean::root(&h.context.vault, &[]).unwrap(),
        exits_count: 0, exits_sol_total: 0, proved_committee_root: before().committee_root,
        consumed_inbox_chain: if h.ledger.inbox == h.consumed { [0; 32] } else { before().inbox_chain },
        consumed_to: h.ledger.inbox, l1_ref_slot: 42,
    };
    let data = match h.roots.as_slice() { [x] => *x, many => span_data(many) };
    Settlement { statement: s, data, nonce: 0, word: [0; 4] }
}

#[test]
fn equal_endpoints_do_not_identify_a_history() {
    let a = history(&[true, false]);
    let b = history(&[false, true]);
    let (s, t) = (statement(&a), statement(&b));
    assert_eq!(s.statement, t.statement);
    assert_eq!(a.end.link, b.end.link);
    assert_eq!(a.end.next, b.end.next);
    assert_ne!(a.end.trail, b.end.trail);
    assert!(a.opening(&before(), &t, KEPT).is_err());
    assert!(b.opening(&before(), &s, KEPT).is_err());
    let x = a.opening(&before(), &s, KEPT).unwrap();
    let y = b.opening(&before(), &t, KEPT).unwrap();
    assert_eq!(x.end().next, 8);
    assert_eq!(&x.input[..328], &y.input[..328]);
    assert_eq!(&x.input[360..], &y.input[360..]);
    assert_ne!(x.digest(), y.digest());
    assert!(!x.matches(&y.input, y.digest()));
    assert!(!x.matches(&x.input, y.digest()));
    assert_eq!(hex::encode(x.digest()), "1eb7e4b882b9793c1a3667186e1abc9f96d19c877f7cb08e9036f00e341c8215");
    assert_eq!(hex::encode(y.digest()), "83722069b548ce13fab48765d87b492d80f9dc1a93d7de8282f9dd6eda821983");
}

#[test]
fn exact_word_layout_and_prior_policy() {
    let h = history(&[true, false]);
    let mut s = statement(&h);
    let v = before();
    let x = h.opening(&v, &s, KEPT).unwrap();
    // Assemble by LE64 words, independently of the byte offsets.
    let mut words = vec![0x3130544e4a515353u64];
    words.extend(s.statement.to_words());
    words.extend([2, 6, 8, 0]);
    let dg = |b: &Hash| dsig_solana_wire::claim_run::dg(b);
    for d in [START.trail, h.end.trail, START.link, h.end.link] { words.extend(dg(&d)); }
    words.extend(CONTEXT.step);
    words.push(1);
    words.extend(dg(&[7; 32]));
    words.extend(dg(&[8; 32]));
    words.extend([4, 2]);
    words.extend(dg(&[15; 32]));
    words.extend(dg(&KEPT));
    assert_eq!(words.len(), 76);
    let flat: Vec<u8> = words.into_iter().flat_map(u64::to_le_bytes).collect();
    assert!(x.matches(&flat, x.digest()));
    let matches = |input: &[u8]| x.matches(input, x.digest());
    assert!(!matches(&flat[..607]));
    assert!(!matches(&[flat.as_slice(), &[0]].concat()));
    for word in 0..76 {
        let mut other = x.input;
        other[word * 8 + 7] ^= 1;
        assert!(!matches(&other));
        assert_ne!(HostKeccak256.keccak256(&other), x.digest());
    }
    for prior in [
        VaultV3 { batch_seq: u64::MAX, ..v }, VaultV3 { epoch: 0, ..v },
        VaultV3 { batch_seq: 1, ..v }, VaultV3 { committee_root: [0; 32], ..v },
        VaultV3 { inbox_chain: [12; 32], ..v }, VaultV3 { last_l1_ref_slot: 43, ..v },
        VaultV3 { seal_window_log2: 9, ..v }, VaultV3 { consumed_seq: 1, ..v },
        VaultV3 { state_root: [4; 32], ..v }, VaultV3 { frozen: true, ..v },
    ] { assert!(h.opening(&prior, &s, KEPT).is_err()); }
    let moved = h.opening(&VaultV3 { batch_seq: 3, ..v }, &s, KEPT).unwrap();
    assert_ne!(x.digest(), moved.digest());
    s.statement.exits_sol_total = 1;
    assert!(h.opening(&v, &s, KEPT).is_err());
    let mut h = history(&[true]);
    let mut s = statement(&h);
    h.opening(&v, &s, KEPT).unwrap();
    s.data = span_data(&h.roots);
    assert!(h.opening(&v, &s, KEPT).is_err());
    s.data = h.roots[0];
    h.context.flow = Flow::Coupled([0; 32]);
    assert!(h.opening(&v, &s, KEPT).is_err());
    h.context.flow = Flow::Coupled([1; 32]);
    assert!(h.opening(&VaultV3 { seal_window_log2: 0, ..v }, &s, KEPT).is_err());
    assert!(h.opening(&v, &s, KEPT).is_ok());
}

#[test]
fn an_invalid_leaf_never_advances_either_chain() {
    let mut h = history(&[]);
    assert!(h.finish(&before(), &statement(&h)).is_err());
    let (head, mut body) = leaf(&h, true);
    let alt = leaf(&h, false).1;
    assert!(h.append(&head, &alt).is_err());
    body.push(0);
    assert!(h.append(&head, &body).is_err());
    body.pop();
    for wrong in [
        Header { seq: 7, ..head }, Header { epoch: 1, ..head }, Header { trail: [0; 32], ..head },
        Header { inbox_chain: [0; 32], ..head }, Header { exits_total: 1, ..head },
        Header { post_state: [0; 50], ..head }, Header { instance: [9; 32], ..head },
    ] { assert!(h.append(&wrong, &body).is_err()); }
    assert_eq!(h.end, START);
    h.append(&head, &body).unwrap();
    let good = h.end;
    assert!(h.append(&head, &body).is_err());
    h.context.headers = Shares { first: 7, each: 8 };
    let (switched, next_data) = leaf(&h, false);
    assert!(h.append(&switched, &next_data).is_err());
    h.context.headers = CONTEXT.headers;
    h.context.custody = Shares { first: 7, each: 8 };
    let (second, data) = leaf(&h, false);
    assert!(h.append(&second, &data).is_err());
    assert_eq!(h.end, good);
}

#[test]
fn two_settlements_nine_headers_two_deposits() {
    let each = Shares { first: 16, each: 16 };
    let ctx = Context { custody: each, flow: Flow::Unavailable, ..CONTEXT };
    let mut ledger = Ledger::default();
    let mut cut = Cut::default();
    for (raw, past) in [(0, 1), (1, 9)] {
        let prior = VaultV3 {
            batch_seq: raw, epoch: 0, state_root: bytes(&ledger.root()),
            consumed_seq: ledger.inbox, inbox_seq: raw + 1, ..before()
        };
        let mut h = History::begin(ctx, cut, &ledger);
        for seq in cut.next..past {
            let (head, data) = leaf(&h, seq == 0 || seq == 7);
            h.append(&head, &data).unwrap();
        }
        let s = statement(&h);
        let opening = h.finish(&prior, &s).unwrap();
        // The same account is new at the first settlement, then updated.
        let changes = h.ledger.net_since(&ledger).unwrap();
        assert_eq!(changes.len(), 1);
        assert_eq!(changes[0].new, raw == 0);
        assert_eq!(&opening.input[576..], &on_solana::kept(&h.ledger.beside(), &changes));
        cut = opening.end();
        ledger = h.ledger;
        assert_eq!((cut.next, ledger.inbox), (past, raw + 1));
        assert_ne!(cut.link, prior.inbox_chain);
    }
}

/// The V3 approval already covers the ordered data. It does not say how
/// many settlements preceded the signed interval, or what its prior trail
/// was. Drive the actual assembler and quorum signer to test that boundary.
#[test]
fn an_approval_covers_the_data_but_not_the_prior_cut() {
    use crate::book::{DeskState, Env, PublicPart, assemble};
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::L1ExecutionKind;
    use crate::quorum_seat::{SeatKeys, nonce_of};
    use panzk_zkvm::solana_squared::step::approval::settlement_word;

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false, custody: true, batch_circuit: Some([1; 32]),
        max_rounds: 1, max_seqs: 16, ticket_bits: 0, tickets: 8, slot_len: 1,
        execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let ctx = Context {
        vault: m.vault_address().unwrap(), step: m.step_chain().unwrap().instance(),
        headers: m.shares(), custody: m.vault_shares(), flow: Flow::Unavailable,
    };
    let quorum = m.step_quorum().unwrap().unwrap();
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();
    let mut cut = Cut::default();
    let mut seats: Vec<_> = (0..4).map(|i| {
        SeatKeys::open(&made.keys_dir.join(format!("committee-{i}.step.key")), &ctx.step).unwrap()
    }).collect();
    // A pair of headers can be settled singly or together. In either case
    // the next approval is for the same logical header, with the same nonce.
    for (raw, past, level) in [(0, 2, 1), (1, 3, 0)] {
        let prior = VaultV3 {
            state_root: bytes(&state.ledger.root()), epoch: 0, batch_seq: raw,
            committee_root: quorum.root(), inbox_seq: 0, inbox_chain: [0; 32], ..before()
        };
        let mut history = History::begin(ctx, cut, &state.ledger);
        for seq in cut.next..past {
            let public = PublicPart { slot: seq + 1, prices: [1, 1, 1000], ..Default::default() };
            let a = assemble(&mut env, &state, &public, &[], false).unwrap();
            history.push(&a).unwrap();
            state = a.after;
        }
        let mut s = statement(&history);
        s.statement.proved_committee_root = quorum.root();
        s.statement.exits_merkle_root = clean::root(&ctx.vault, &[]).unwrap();
        s.nonce = nonce_of(&ctx.custody, cut.next, level).unwrap();
        s.word = settlement_word(&s.statement, &s.data, s.nonce, &ctx.step);
        let signed = seats.iter_mut().enumerate().map(|(i, k)| (i as u32, k.sign(s.nonce, &s.word).unwrap())).collect();
        let approval = quorum.approval(&signed, s.nonce).unwrap();
        approval.check(&prior.committee_root, &s.word).unwrap();
        let mut wrong = s.data;
        wrong[0] ^= 1;
        assert!(approval.check(&prior.committee_root, &settlement_word(&s.statement, &wrong, s.nonce, &ctx.step)).is_err());

        let opening = history.finish(&prior, &s).unwrap();
        cut = opening.end();
        assert_eq!(cut, Cut { next: state.seq, trail: state.trail, link: state.inbox_chain });
        if raw == 1 {
            let separate = history.finish(&VaultV3 { batch_seq: 2, ..prior }, &s).unwrap();
            assert_eq!(opening.end(), separate.end());
            assert_ne!(opening.digest(), separate.digest());
        }
    }
}

#[test]
fn the_joint_suffix_is_the_replayed_net_change() {
    let prior = VaultV3 { inbox_seq: 2, ..before() };
    let h = history(&[true, false, true]);
    let s = statement(&h);
    let opening = h.finish(&prior, &s).unwrap();
    let key = [7, 0, 0, 0];
    let records = h.ledger.all_entries().unwrap();
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].record[0], key);
    assert_eq!(records[0].record[2][1], 22);
    let mut bytes = h.ledger.beside().to_bytes().to_vec();
    bytes.extend(dsig_solana_wire::kept::record_bytes(&records[0].record));
    bytes.push(1);
    assert_eq!(&opening.input[576..], &HostKeccak256.keccak256(&bytes));
    let mut interleaved = bytes.clone();
    interleaved[128..].rotate_right(1);
    assert_ne!(&opening.input[576..], &HostKeccak256.keccak256(&interleaved));
    for pos in [0, 128, 320] {
        let mut changed = bytes.clone();
        changed[pos] ^= 1;
        let wrong = h.opening(&prior, &s, HostKeccak256.keccak256(&changed)).unwrap();
        assert!(!opening.matches(&wrong.input, wrong.digest()));
    }
    let idle = history(&[false]);
    let x = idle.finish(&before(), &statement(&idle)).unwrap();
    assert_eq!(&x.input[576..], &HostKeccak256.keccak256(&idle.ledger.beside().to_bytes()));
}
