// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the paired receiver before constructing either directory program.
//! These deterministic fixtures exercise the two exits from an existing
//! board. They do not certify a registration or install a directory key.

use std::{fs, path::Path};
use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::{
    NATIVE, evm_onboarding::memo_digest, shielded_note::{pay_to, receive, words},
    step::{
        Root, ZERO, h, tx_of, last_wire::LastWireProof,
        closing::{Place, descriptor, directory::{
            Binding, DirectoryMeta, Frame, Pins,
            gifts::{
                Act, Beside, Brings, Gifts, Payee, Terms, pay_salt, policy, root_bytes, seed_lock,
                delivery::{DELIVERY, PAYMENTS, Payment, prove_delivery},
            },
        }},
    },
};

const DIRECTORY: Root = [9, 10, 11, 12];
const NOTES: Root = [8, 1, 1, 1];
const INSTANCE: Root = [1, 2, 3, 4];
const NONCE: u64 = 8;
const VALUE: u64 = 500;

fn note(seed: u8) -> (DrgPool5Note, Root) {
    let sk = [seed; 32];
    let wallet = Wallet::from_seed(&[seed + 1; 32], &pool5_pk_prf(&sk));
    let address = wallet.address(&wallet.index(&[seed; 8]));
    let (note, record) = pay_to(&address, NATIVE, VALUE, &[seed + 2; 32]).unwrap();
    assert_eq!(record.cm, note.commitment());
    let memo = words(&memo_digest(&record.kem[..], &record.body));
    let received = receive(&wallet, &sk, &[record]);
    assert_eq!(received.len(), 1);
    assert_eq!(received[0].1.note.commitment(), note.commitment());
    (note, memo)
}

fn record(verifiers: &Path, name: &str, proof: LastWireProof) {
    proof.verify().expect("native verification of the recorded proof");
    let dir = verifiers.join(name);
    fs::create_dir_all(&dir).unwrap();
    for (file, data) in proof.files().unwrap() {
        fs::write(dir.join(file), data).unwrap();
    }
    println!("{name} verified, {} outputs, {} proof bytes", proof.statement.outs.len(), proof.proof.to_bytes().len());
}

fn digest(verifiers: &Path, name: &str) -> Root {
    let pin = descriptor(verifiers, name).unwrap().digest();
    assert_ne!(pin, ZERO);
    println!("{name} descriptor {pin:016x?}");
    pin
}

fn record_payments(books: &Path, verifiers: &Path) {
    let pin = digest(verifiers, DELIVERY);
    assert_eq!(fs::read(verifiers.join(DELIVERY).join("pin.bin")).unwrap(), root_bytes(&pin));
    let (refund, back_memo) = note(24);
    let (graduate, memo) = note(31);
    let id = [1, 2, 3, 4];
    let seed = [71, 72, 73, 74];
    let t = Terms {
        id, policy: policy([21; 4], [22; 4]), sealed: [23; 4], lock: seed_lock(seed, id),
        notes: NOTES, back: words(&refund.commitment()), back_memo, value: VALUE, expires: 20,
    };
    let payee = Payee { note: words(&graduate.commitment()), memo, to: [33; 4] };
    let (held, _) = Gifts::default().after(&Act::Lock(t), 1).unwrap();
    let (approved, _) = held.after(&Act::Approve(t, payee), 2).unwrap();
    let pins = Pins { authority: [3; 4], edit: [4; 4], gate: [5; 4], studio: [6; 4] };
    for (name, gifts, act, brings, slot, entropy) in [
        (PAYMENTS[0], &approved, Act::Graduate(t, payee), Brings::Seed(Some(seed), graduate), 5, [4; 32]),
        (PAYMENTS[1], &held, Act::Refund(t), Brings::Back(refund), t.expires, [2; 32]),
    ] {
        let meta = DirectoryMeta {
            gap_root: [1; 50], next_free: 1, rec_root: [2; 50], live_count: 0,
            nf_root: ZERO, meta_slot: slot, mail_count: gifts.held(), mail_root: gifts.root(), v2_chain: [6; 4],
        };
        let beside = Beside { state: [40; 4], meta };
        let before = Frame {
            directory: h(beside.state, meta.commitment()), studio: [8; 4], doors: [9; 4], config: pins.config(),
        };
        let tx = Payment::tx(&act, DIRECTORY, NONCE, pin).unwrap();
        let binding = Binding { instance: INSTANCE, tx, account: DIRECTORY, nonce: NONCE, slot };
        let (payment, closed) = Payment::new(pins, binding, before, beside, gifts, act, &brings, pin).unwrap();
        assert_eq!(closed.held(), 0);
        assert!(closed.after(&act, slot).is_err(), "replayed closed gift");
        let refused = |b, a, witness: &Brings, helper| {
            assert!(Payment::new(pins, b, before, beside, gifts, a, witness, helper).is_err());
        };
        refused(Binding { nonce: NONCE + 1, ..binding }, act, &brings, pin);
        refused(binding, act, &brings, [123; 4]);
        refused(binding, act, &brings, ZERO);
        refused(Binding { tx: act.tx(DIRECTORY, NONCE, ZERO).unwrap(), ..binding }, act, &brings, pin);
        let mut short = *payment.note();
        short.amount -= 1;
        match act {
            Act::Graduate(_, p) => {
                refused(binding, act, &Brings::Seed(None, graduate), pin);
                refused(binding, act, &Brings::Seed(Some(seed), refund), pin);
                refused(binding, act, &Brings::Seed(Some(seed), short), pin);
                refused(binding, Act::Graduate(t, Payee { memo: ZERO, ..p }), &brings, pin);
            }
            Act::Refund(_) => {
                refused(Binding { slot: t.expires - 1, ..binding }, act, &brings, pin);
                refused(binding, act, &Brings::Back(graduate), pin);
                refused(binding, act, &Brings::Back(short), pin);
                refused(binding, Act::Refund(Terms { back_memo: ZERO, ..t }), &brings, pin);
            }
            _ => unreachable!(),
        }
        let proof = payment.debit(books, entropy).unwrap();
        // Prove at the derived account, with its own count, after pinning the sizing run.
        let helper = payment.paired(books, 3, &descriptor(verifiers, DELIVERY).unwrap(), [entropy[0] + 7; 32]).unwrap();
        helper.proof.verify().unwrap();
        let d = &proof.statement.outs;
        let h = &helper.proof.statement.outs;
        assert_eq!(d.len(), 17);
        assert_eq!(h.len(), 22);
        assert_eq!(&d[3..7], &h[3..7]);
        assert_eq!(&h[9..13], &payment.home());
        assert_eq!(&h[17..21], &NOTES);
        assert_eq!(h[21], VALUE);
        assert_eq!(h[21], 0u64.wrapping_sub(d[1]));
        assert_eq!(&h[..3], &[0; 3]);
        println!("{name} paired proof verified and negative controls passed");
        assert_eq!(proof.statement.outs[1], 0u64.wrapping_sub(VALUE));
        record(verifiers, name, proof);
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [base, mode] = args.as_slice() else { panic!("record_gift_delivery ARTIFACTS helper|pin|payments|digests") };
    let books = Path::new(base).join("polytope_margin");
    let verifiers = Path::new(base).join("sem_vm/verifier");
    match mode.as_str() {
        "helper" => {
            // Only a sizing run. The actual address is derived once this descriptor exists.
            let key = [41; 4];
            let (n, _) = note(31);
            let salt = pay_salt(&words(&n.commitment()), NONCE);
            let tx = tx_of(&salt, &[], [DIRECTORY, key, NOTES].into_iter());
            let place = Place { tx, inst: INSTANCE, key, nonce: 3, slot: 5 };
            let proof = prove_delivery(&books, DIRECTORY, NONCE, NOTES, place, &n, [3; 32]).unwrap();
            assert_eq!(proof.statement.outs[21], VALUE);
            record(&verifiers, DELIVERY, proof);
        }
        "pin" => {
            let pin = digest(&verifiers, DELIVERY);
            fs::write(verifiers.join(DELIVERY).join("pin.bin"), root_bytes(&pin)).unwrap();
        }
        "payments" => record_payments(&books, &verifiers),
        "digests" => {
            for name in [DELIVERY, PAYMENTS[0], PAYMENTS[1]] {
                digest(&verifiers, name);
            }
        }
        _ => panic!("unknown gift recording stage"),
    }
}
