// SPDX-License-Identifier: AGPL-3.0-or-later
//! Many batches settled by one proof (`solana_squared::step::span`, Lean `SolanaSquaredBook/BatchSpan`).

use panzk_zkvm::solana_squared::step::span::Span;

use super::*;

const ALL: [usize; 4] = [0, 1, 2, 3];

/// `k` batches of a hundred actions, one after another: in each a deposit, three transfers of two legs, eight payments to `to` and 88
/// transactions of one leg that moves nothing.
fn hundreds(c: &mut Child, k: usize, to: Address) -> Span {
    let mut batches = (0..k).map(|_| {
        let mut b = c.batch();
        b.deposit(root_of(&A), 20_000_000).unwrap();
        for i in 0..99 {
            let t = match i {
                0..3 => c.transaction(&b, &[(0, -1_000), (1, 1_000)], vec![]),
                3..11 => c.transaction(&b, &[(0, -1_000_000)], vec![(root_of(&to), 1_000_000)]),
                _ => c.transaction(&b, &[(i % 2, 0)], vec![]),
            };
            b.transaction(&t).unwrap();
        }
        c.ledger = b.ledger().clone();
        b
    });
    let mut span = Span::new(batches.next().unwrap());
    batches.for_each(|b| span.push(b).unwrap());
    span
}

fn paid_by(span: &Span) -> Paid {
    let (deposits, exits) = span.flows();
    Paid { batch: span.whole().clone(), deposits: deposits.to_vec(), exits: exits.to_vec() }
}

/// The opening of a span's proof here, at the rate `2^-4` unless `SSQ_SPAN_RATE` names another: a lower one has a longer codeword, and
/// takes more memory than a test has.
fn opening() -> Opening1 {
    let log_inv_rate = std::env::var("SSQ_SPAN_RATE").map_or(4, |r| r.parse().unwrap());
    Opening1 { target: BinTarget::Common128, shape: ChainOpening { log_inv_rate, ..ChainOpening::EVEN } }
}

fn settle_hundreds<E: SemField>(k: usize) -> Cost {
    let id = solana_key(&L1::vault_address().to_bytes());
    let span = hundreds(&mut step_ledger(id), k, addr(&users().bob));
    assert_eq!((span.batches().len(), span.batches().iter().map(|p| p.acts).sum::<u64>()), (k, 100 * k as u64));
    settle_paid::<E>("span", &step_ledger(id), 100 * k, paid_by(&span), opening(), false).0
}

/// Ten batches of a hundred actions settle by one proof over `GF(2^192)` at the Common128 target. The check costs L1 little more than one
/// batch's does, some 65 million units; the vault ends at the last batch's root, and the exits are claimed under the one settlement.
#[test]
fn ten_batches_settle_by_one_proof() {
    let cost = settle_hundreds::<BinExt192>(10);
    assert!(cost.units < 90_000_000, "{cost:?}");
}

/// The same over `GF(2^320)`.
#[test]
#[ignore = "for the qualification table"]
fn ten_batches_settle_by_one_proof_over_320_bits() {
    settle_hundreds::<BinExt>(10);
}

/// Whoever signs, L1 refuses a span with one batch's exits or deposit left out of what it is told, a proof of the batches after one that
/// is missing, and a header that stops at a root in the middle. Three batches of three actions, in the large room.
#[test]
fn l1_refuses_a_span_with_a_batch_missing() {
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));
    let id = solana_key(&vault.to_bytes());
    let genesis = step_ledger(id).ledger;
    let mut c = step_ledger(id);
    let batches: [Batch; 3] = std::array::from_fn(|_| {
        let b = paid(&mut c, 1, bob).batch;
        c.ledger = b.ledger().clone();
        b
    });
    let of = |bs: &[Batch]| {
        let mut s = Span::new(bs[0].clone());
        bs[1..].iter().for_each(|b| s.push(b.clone()).unwrap());
        s
    };
    let span = of(&batches);
    let middle = step::wide(&span.batches()[1].post);
    let (counts, programs) = room::<BinExt192>("large");
    let Paid { deposits, exits, .. } = paid_by(&span);
    let (proof, after) = span.prove_l1_in::<BinExt192>(Opening1::COMMON, &counts, [5; 32]).unwrap();
    // A proof of the last two alone is as good a proof. It begins where L1 is not.
    let (late, late_after) = of(&batches[1..]).prove_l1_in::<BinExt192>(Opening1::COMMON, &counts, [6; 32]).unwrap();
    assert_eq!(after.root(), late_after.root());
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis.commitment(), step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    deposits.iter().for_each(|d| l.deposit(d.1, A));
    let key = l.seal(&proof, &programs);
    let words = proof.words().unwrap();
    let above = |e: &[(Root, u64)]| e.iter().map(|e| Exit { recipient: bob, amount: e.1 }).collect::<Vec<_>>();
    // What a check is told stays told, so each telling has a check of its own.
    for (salt, d, e) in [(60, &deposits[..], [&exits[..1], &exits[2..]].concat()), (61, &deposits[1..], exits.clone())] {
        let (check, _) = l.upload(&key, &words, salt);
        l.check(&key, check, &words).unwrap();
        // The last call of the telling is the settlement of the check, which compares.
        assert_eq!(l.tell(check, d, &e, &[digest]).unwrap_err(), no(Unchecked::Flows));
        let h = header_of(&l, &genesis.commitment(), after.commitment(), &above(&e));
        assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &ALL), true, &[check])), DENIED);
    }
    let words_late = late.words().unwrap();
    let (check, _) = l.upload(&key, &words_late, 62);
    l.check(&key, check, &words_late).unwrap();
    l.tell(check, &deposits[1..], &exits[1..], &[digest]).unwrap();
    let h = header_of(&l, &genesis.commitment(), after.commitment(), &above(&exits[1..]));
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &ALL), true, &[check])), DENIED);
    // The whole span under a header that stops at the second batch's root, and then under its own.
    let (check, _) = l.upload(&key, &words, 63);
    l.check(&key, check, &words).unwrap();
    l.tell(check, &deposits, &exits, &[digest]).unwrap();
    let good = header_of(&l, &genesis.commitment(), after.commitment(), &above(&exits));
    let h = Header { post_state: middle, ..good };
    assert_eq!(error_of(l.settle_with(&h, &l.certificate(&h, &ALL), true, &[check])), DENIED);
    l.settle_with(&good, &l.certificate(&good, &ALL), true, &[check]).unwrap();
    for i in 0..3 {
        l.claim(&good, &above(&exits), i, 1_000_000).unwrap();
    }
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)), Some(3_000_000));
}
