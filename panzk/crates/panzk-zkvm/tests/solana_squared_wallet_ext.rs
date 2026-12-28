// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the browser wallet (`dreggference/web/wallet-ext`) signs and checks is what a receiver of SolanaSquared signs and checks. Its
//! module `wallet-wasm` writes the vectors: `WRITE_FIXTURES=1 cargo test` there.

use std::collections::BTreeMap;

use dsig_binfield::{TensorZodaPlan, ZodaSampleProof, ZodaSecurityTarget};
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::{HANDOFF_BYTES, HANDOFF_TAG, HEADER_BYTES, Header, MAX_MEMBERS};
use dsig_solana_wire::claim_run::{Reader, Refused};
use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::evidence::{VkDesc, exits_of, handover_tx, tx_digest};
use panzk_zkvm::solana_squared::guarded_wallet::{Devices, Formula, Move, Policy, Request, Slot, State};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Keyset, check_signed};
use panzk_zkvm::solana_squared::step::claims::{Claim, consent_digest};
use panzk_zkvm::solana_squared::step::rights::StepRightsBook;
use panzk_zkvm::solana_squared::step::{Keys, Moves, Root, home_of, short, sig_ok, tx_of, wide};
use panzk_zkvm::solana_squared::{Delta, Digest, LegStatement, solana_key};
use pqtr_sched::Commitment;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn vectors() -> BTreeMap<&'static str, Vec<Vec<u8>>> {
    let lines = include_str!("../../../../dreggference/web/wallet-ext/fixtures/vectors.txt").lines();
    lines.map(|l| l.split_once(' ').expect("a name")).map(|(name, rest)| (name, rest.split(' ').map(unhex).collect())).collect()
}

#[test]
fn the_browser_wallets_signatures_are_the_receivers() {
    let v = vectors();
    let mut keys = DeviceKeys::default();
    let device = keys.add(&v["public_key"][0]).expect("an ML-DSA-65 key");
    let ed: [u8; 32] = v["ed25519"][0].clone().try_into().unwrap();
    let wallet = Keyset { need: 1, devices: vec![device] };
    let of_devices = |name: &str, digest: &Digest| {
        assert_eq!(v[name][0], digest, "{name}");
        check_signed(&keys, &wallet, digest, &vec![(0, v[name][1].clone())]).unwrap();
    };
    let of_ed25519 = |name: &str, digest: &Digest| {
        assert_eq!(v[name][0], digest, "{name}");
        assert!(signed_by(&ed, digest, &v[name][1].clone().try_into().unwrap()), "{name}");
    };

    let (key, inst, zero) = (solana_key(&[2; 32]), short(&solana_key(&[10; 32])), [0; 50]);
    let root = |b: u8| short(&solana_key(&[b; 32]));
    let message = &v["message"][0];
    assert_eq!(exits_of(message).unwrap().iter().map(|e| (e.recipient, e.amount)).collect::<Vec<_>>(), [([5; 32], 5)]);
    let deltas = vec![Delta { asset: 0, delta: -5000 }];
    of_devices("kernel_leg", &LegStatement { tx: tx_digest(message), key, nonce: 3, slot: 4, before: zero, after: zero, deltas }.digest());

    let step = |tx, commitment: &Digest, lamports, before: &Digest, vk: &Digest, nonce, slot| {
        let moves = Moves { lamports, asset: 0, amount: 0 };
        wide(&Claim::Leg { tx, key: root(2), commitment: short(commitment), moves, before: short(before), vk: short(vk), nonce, slot }.digest(&inst).unwrap())
    };
    let tx = tx_of(&root(1), &[Crossing::value(root(5), 5000)], [root(2)].into_iter());
    of_devices("step_leg", &step(tx, &zero, -5000, &zero, &VkDesc::PqWallet(wallet.clone()).digest(), 3, 4));

    // Seven of the right 3 that the account `[6; 32]` issues come, and two of its right 4 go back: the book of the transaction has the issuer's side of each beside the holder's.
    let mut book = StepRightsBook::default();
    book.issue(root(6), 3, root(2), 7).unwrap();
    book.issue(root(6), 4, root(2), -2).unwrap();
    let tx = tx_of(&root(1), &[], [root(2), root(6)].into_iter());
    let moves = Moves { lamports: -5000, asset: 9, amount: -60 };
    let claim = Claim::Leg { tx, key: root(2), commitment: short(&zero), moves, before: short(&zero), vk: short(&VkDesc::Signer(ed).digest()), nonce: 3, slot: 4 };
    of_ed25519("rights_leg", &book.message(&inst, &claim).unwrap());

    // The floor of a treasury, whose interface's digest is `[1; 50]`.
    let floor = digest50_framed(b"solana-squared.vault-floor/v1", &[&[1; 50], &5000u64.to_le_bytes(), &4u64.to_le_bytes()]);
    let next = VkDesc::Vault { floor, circuit: [2; 50], owner: ed }.digest();
    of_ed25519("kernel_handover", &handover_tx(&[11; 50], &key, 9, &next));
    of_ed25519("step_handover", &consent_digest(&inst, &root(2), &short(&next), 9));

    let guardian_root = include_str!("../../../../dreggference/web/wallet-ext/fixtures/guardian.txt").lines().find_map(|l| l.strip_prefix("root ")).unwrap();
    let policy = Policy {
        guardians: vec![Commitment { member: 9, chain_id: 77, epoch: 3, count: 5, root: unhex(guardian_root).try_into().unwrap() }],
        posters: vec![device],
        recovery: Formula::Threshold(2, vec![Formula::Guardian(0), Formula::After(100)]),
        delay: 20,
    };
    let devices = Devices { keys: vec![device, [3; 50]], need: 2, freeze: 1 };
    let slots = vec![Slot { count: 2, request: Some(Request { lane: 1, devices: devices.clone(), posted_at: 50 }) }];
    let before = State { devices, keyset_epoch: 1, freeze_epoch: 2, frozen: false, slots };
    let after = before.next(&policy, 100, &Move::Freeze).unwrap();
    let tx = tx_of(&root(1), &[], [root(2)].into_iter());
    of_devices("guarded_freeze", &step(tx, &after.commitment(), 0, &before.commitment(), &VkDesc::GuardedWallet(policy).digest(), 1, 100));
}

/// The seed of the link `[6; 32]`'s one-time keys in the vault `[8; 32]` (`wallet-wasm/src/keys.rs` `in_vault`).
fn link_seed() -> [u8; 32] {
    let mut x = dsig_field::keccak::TurboShake256::new(0x1f);
    x.absorb(b"solana2-wallet/webauthn-prf/v1");
    for part in [&b"link/vault"[..], &[8; 32]] {
        x.absorb(&(part.len() as u16).to_le_bytes());
        x.absorb(part);
    }
    x.absorb(&[6; 32]);
    let mut out = [0; 32];
    x.squeeze(&mut out);
    out
}

/// Each signature is good up to the slot 4, which it carries. An account of one-time keys pays out to L1, into a link, and is paid out of one that somebody tried to take from before.
#[test]
fn the_browser_wallets_one_time_keys_sign_the_legs_of_the_step_ledger() {
    let v = vectors();
    let root = |b: &[u8]| short(&solana_key(&b.try_into().unwrap()));
    let inst = root(&[10; 32]);
    let keys = Keys::new(link_seed());
    let state: Root = [1, 0, 0, 0];
    // Each account is at the address of its key; the first that signed is the wallet's own.
    let [me, link] = [root(&v["update_leave"][1]), keys.vk()].map(|vk| home_of(&vk, None, &state, 0));
    for (name, exits, legs) in [
        ("update_leave", vec![Crossing::value(root(&[5; 32]), 5000)], vec![(me, -5007, 3)]),
        ("update_give", vec![], vec![(me, -5007, 3), (link, 5000, 0)]),
        ("update_take", vec![], vec![(link, -5007, 2), (me, 5000, 3)]),
    ] {
        let tx = tx_of(&root(&[1; 32]), &exits, legs.iter().map(|g| g.0));
        assert_eq!(v[name].len(), 3 * legs.len(), "{name}");
        for ((key, lamports, nonce), signed) in legs.into_iter().zip(v[name].chunks(3)) {
            let vk = root(&signed[1]);
            let leg = Claim::Leg { tx, key, commitment: state, moves: Moves::lamports(lamports), before: state, vk, nonce, slot: 4 };
            let digest = leg.digest(&inst).unwrap();
            assert_eq!(wide(&digest)[..32], signed[0][..], "{name}");
            if key == link {
                let s = keys.sign(nonce, &digest).unwrap();
                assert!(vk == keys.vk() && sig_ok(&vk, nonce, &digest, &s));
                assert_eq!(digest50_framed(b"signature", &[&s.to_bytes_until(4)])[..], signed[2][..], "{name}");
            }
        }
    }
}

/// What the wallet does with an agent is signed as the transaction that the agent's own rule makes of the move.
#[test]
fn the_browser_wallets_letters_are_the_agents_moves() {
    use panzk_zkvm::solana_squared::agent::{Agent, Due, Letter, Move as Deed, Opening, Way};
    let v = vectors();
    let root = |b: &[u8]| short(&solana_key(&b.try_into().unwrap()));
    let (state, agent): (Root, _) = ([1, 0, 0, 0], solana_key(&[7; 32]));
    let vk = root(&v["update_agent_mail"][1]);
    let me = home_of(&vk, None, &state, 0);
    let due = |to| Due { to, lamports: 5000, way: Way::Here, last: 77 };
    let before = Agent { dues: vec![due([9; 50]), due([9; 50]), due(wide(&me))], ..Agent::default() };
    let number = u64::from_le_bytes([1; 8]);
    let letter = Letter { sender: wide(&me), words: vec![1, 500_000_000, u64::from_le_bytes(*b"please?\0")], fee: 5000 };
    for (name, m, lamports) in [
        ("update_agent_mail", Deed::Mail(letter), -5000),
        ("update_agent_fund", Deed::Fund { from: wide(&me), lamports: 5000 }, -5000),
        ("update_agent_crank", Deed::Crank { keeper: wide(&me), opening: Opening::default(), shown: None }, 5000),
        ("update_agent_collect", Deed::Collect { place: 2 }, 5000),
    ] {
        let tx = m.asks(&agent, &before, number).unwrap().tx();
        let leg = Claim::Leg { tx, key: me, commitment: state, moves: Moves::lamports(lamports), before: state, vk, nonce: 3, slot: 4 };
        assert_eq!((v[name].len(), &wide(&leg.digest(&root(&[10; 32])).unwrap())[..32]), (3, &v[name][0][..]), "{name}");
    }
}

/// The wallet's compact certificate (`wallet-wasm/src/light.rs`, `write_cert`). Even a roster with one vote each has a stake flag.
fn skip_wallet_certificate(r: &mut Reader<'_>) -> Result<(), Refused> {
    let (members, signers) = (r.u8()? as usize, r.u8()? as usize);
    assert!(members <= MAX_MEMBERS && signers <= members);
    r.take(32 * members)?;
    match r.u8()? {
        0 => (),
        1 => { r.take(8 * members)?; }
        _ => return Err(Refused::Shape),
    }
    r.take((1 + 64) * signers)?;
    Ok(())
}

/// The sample in the wallet's package opens under its header and fails under the next sequence number.
#[test]
fn the_browser_wallet_samples_a_batch_as_a_light_client_does() -> Result<(), Refused> {
    let file = include_str!("../../../../dreggference/web/wallet-ext/fixtures/light.json");
    let package = unhex(file.split("\"package\":\"").nth(1).unwrap().split('"').next().unwrap());
    let mut r = Reader(&package);
    let handoffs = r.u8()?;
    for _ in 0..handoffs {
        assert!(r.take(HANDOFF_BYTES)?.starts_with(HANDOFF_TAG));
        r.take(32)?; // Closing batch digest.
        skip_wallet_certificate(&mut r)?;
    }
    let mut header = Header::from_bytes(r.take(HEADER_BYTES)?.try_into().unwrap());
    skip_wallet_certificate(&mut r)?;
    let word_vars = r.u8()?;
    assert_eq!((handoffs, header.seq, word_vars), (2, 41, 8));
    let published = r.take(50)?.try_into().unwrap();
    let plan = TensorZodaPlan::for_word_table(word_vars as usize, 2, ZodaSecurityTarget::Das128).unwrap();
    let a = Availability { word_vars, published, sample: ZodaSampleProof::from_bytes(&plan, r.0).unwrap() };
    assert!(a.sample_ok(&header));
    header.seq += 1;
    assert!(!a.sample_ok(&header));
    Ok(())
}

/// A wallet of three devices (`wallet-wasm/src/port.rs`, `fixtures/port.txt`). What a device signs there is the message that the program's own turn has, of the state that the program
/// comes to; the emitted program takes each turn on the wallet's signatures; and the verifier that the wallet pins, of which it makes the account's key and address, is the one that Lean emits.
#[test]
fn the_browser_wallets_port_turns_are_the_programs() {
    use panzk_zkvm::solana_squared::step::{Signature, closing};
    use panzk_zkvm::solana_squared::wallet_authority_account::{Action, Policy, SHAPE, State, Turn};

    let lines = include_str!("../../../../dreggference/web/wallet-ext/fixtures/port.txt").lines();
    let v: BTreeMap<&str, Vec<&str>> = lines.map(|l| l.split_once(' ').expect("a name")).map(|(name, rest)| (name, rest.split(' ').collect())).collect();
    let root = |s: &str| -> Root {
        let b = unhex(s);
        std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
    };
    let descriptor = closing::descriptor(std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/verifier")), SHAPE).unwrap();
    assert_eq!(root(v["shape"][0]), descriptor.digest(), "SHAPE in wallet-wasm/src/port.rs is not the name of the emitted descriptor");
    use dsig_solana_wire::escape_item::port;
    assert_eq!(port::SHAPE, descriptor.digest(), "the frozen port must recognize the existing live descriptor");
    let devices: [Root; 3] = std::array::from_fn(|i| root(v["devices"][i]));
    let of = |b: u8| short(&solana_key(&[b; 32]));
    let policy = Policy { charter: of(1), devices, payee: of(5), window: 10, per_tx: 5_000_000, hot: 8_000_000, standard: 12_000_000, freeze_for: 3, drawdown: 20_000_000 };
    let first = State::default();
    let vk = policy.key(&descriptor).bound_vk();
    let [a, b, c] = devices;
    let blocks = [policy.charter, a, b, c, policy.payee, [policy.window, policy.per_tx, policy.hot, policy.standard], [policy.freeze_for, policy.drawdown, 0, 0]];
    assert_eq!(port::key(&blocks), vk, "the frozen port must open the unchanged live key");
    let account = home_of(&vk, None, &first.commitment(), 0);
    assert_eq!(v["account"].iter().map(|s| root(s)).collect::<Vec<_>>(), [policy.terms(), vk, account, first.commitment()]);
    let mut before = first;
    for (name, nonce, slot, action, amount, fee) in [("hot", 0, 1, Action::Hot, 5_000_000, 5_000), ("standard", 1, 2, Action::Standard, 7_000_000, 5_000),
        ("freeze", 2, 3, Action::Freeze, 0, 0), ("cold", 3, 4, Action::Cold, 30_000_000, 5_000), ("thaw", 4, 5, Action::Thaw, 0, 0)] {
        let turn = Turn { policy: policy.clone(), before: before.clone(), next_wallet: before.wallet, account, instance: of(10), nonce, slot, action, amount, fee, salt: of(9) };
        let (m, after) = (turn.message().unwrap(), turn.after().unwrap());
        assert_eq!([root(v[name][0]), root(v[name][1])], [m, after.commitment()], "{name}");
        let signatures: [Option<Signature>; 3] = std::array::from_fn(|i| (v[name][2 + i] != "-").then(|| Signature::from_bytes(&unhex(v[name][2 + i])).unwrap()));
        for (s, key) in signatures.iter().zip(&devices) {
            assert!(s.as_ref().is_none_or(|s| sig_ok(key, nonce, &m, s)), "{name}");
        }
        // The emitted program on what the wallet signed, with nothing of the host's between.
        turn.run(&signatures).unwrap_or_else(|e| panic!("{name}: the program refuses the wallet's turn: {e:?}"));
        before = after;
    }
}
