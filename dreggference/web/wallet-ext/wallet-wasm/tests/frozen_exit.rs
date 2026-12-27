// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests for in-WASM frozen-vault exit authorization (`Request::FrozenExit`):
//! - W2: refuses signing a foreign address under a one-time key so one key never signs two messages;
//! - W3: signs rotated one-time keys (generation 1 after `change_key`) when given `vk` + `nonce`;
//! - W4: emits exact 105-byte `unmade_hex` for unmade accounts (`nonce: None`) and payment links;
//! - Verifies payment-link derivation matches `in_vault("link", vault, seed)`.

use solana2_wallet::engine::step;
use solana2_wallet::intent::{FrozenAccountReq, FrozenExit, Pins, Request, review};
use solana2_wallet::json::{Hex, Num, Value, hex};
use solana2_wallet::keys::{Keys, in_vault};

fn run_exit(keys: &Keys, pins: &Pins, fx: FrozenExit) -> Result<Value, String> {
    let req = Request::FrozenExit(Box::new(fx));
    let rev = review(&req, pins, &keys.account(), keys.notes());
    if let Some(why) = rev.refused {
        return Err(why);
    }
    keys.authorize(&req, pins, &rev.shown.0, &[0x99; 32])
}

#[test]
fn one_time_frozen_exit_refuses_foreign_address_and_emits_unmade_and_gen1() {
    let keys = Keys::new(&[0x33; 32]);
    let vault = [0x44; 32];
    let to = [0x55; 32];
    let pins = Pins { vault: Some(Hex(vault)), ..Pins::default() };
    let first = keys.one_time(Some(&vault)).unwrap();
    let home = step::account_at(&first.vk());

    // W2: a foreign address under one_time=true MUST be refused so one key cannot sign two messages.
    let bad = run_exit(
        &keys,
        &pins,
        FrozenExit {
            to: Hex(to),
            account: Some(FrozenAccountReq { address: Hex([0xAB; 32]), one_time: true, vk: None, nonce: None }),
            links: None,
            notes: None,
        },
    );
    assert!(bad.is_err(), "foreign address must be refused under one_time=true");

    // W4: unmade account (nonce=None) returns 105-byte unmade_hex + unmade link with matching derivation.
    let ok0 = run_exit(
        &keys,
        &pins,
        FrozenExit {
            to: Hex(to),
            account: Some(FrozenAccountReq { address: Hex(home), one_time: true, vk: None, nonce: None }),
            links: Some(vec![Hex([0x77; 32])]),
            notes: None,
        },
    )
    .expect("gen-0 home account + link succeed");
    let Value::Record(fields) = &ok0 else { panic!("record") };
    let acc = &fields.iter().find(|(k, _)| k == "account").unwrap().1;
    let Value::Record(af) = acc else { panic!("account record") };
    let unmade_s = af.iter().find(|(k, _)| k == "unmade_hex").unwrap().1.as_str().unwrap();
    assert_eq!(unmade_s.len(), dsig_solana_wire::wind_out::UNMADE * 2);

    // Link entry carries exact address + 105-byte unmade_hex matching `in_vault("link", ...)`.
    let links = &fields.iter().find(|(k, _)| k == "links").unwrap().1;
    let Value::List(l_list) = links else { panic!("links list") };
    assert_eq!(l_list.len(), 1);
    let Value::Record(lf) = &l_list[0] else { panic!("link record") };
    let link_expected = step::account_at(&step::Keys::new(*in_vault("link", &vault, &[0x77; 32])).vk());
    assert_eq!(lf.iter().find(|(k, _)| k == "address_hex").unwrap().1.as_str().unwrap(), hex(&link_expected));
    assert_eq!(lf.iter().find(|(k, _)| k == "unmade_hex").unwrap().1.as_str().unwrap().len(), dsig_solana_wire::wind_out::UNMADE * 2);

    // W3: after change_key (generation 1), passing vk + nonce signs with generation 1 and unmade_hex is null.
    let gen1 = first.next(0, 0).expect("gen-1 key");
    let gen1_vk: [u8; 32] = step::wide(&gen1.vk())[..32].try_into().unwrap();
    let gen1_nonce = gen1.first_nonce();
    let ok1 = run_exit(
        &keys,
        &pins,
        FrozenExit {
            to: Hex(to),
            account: Some(FrozenAccountReq {
                address: Hex(home),
                one_time: true,
                vk: Some(Hex(gen1_vk)),
                nonce: Some(Num(gen1_nonce)),
            }),
            links: None,
            notes: None,
        },
    )
    .expect("gen-1 rotated account succeeds");
    let Value::Record(f1) = &ok1 else { panic!("record") };
    let Value::Record(af1) = &f1.iter().find(|(k, _)| k == "account").unwrap().1 else { panic!("account") };
    assert_eq!(af1.iter().find(|(k, _)| k == "generation").unwrap().1.as_str().unwrap(), "1");
    assert!(matches!(af1.iter().find(|(k, _)| k == "unmade_hex").unwrap().1, Value::Null));
}
