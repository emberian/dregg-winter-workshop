// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the book's immediate transitions and rollback boundary. Proof generation
//! and witness verification belong to the assembly tests alongside this one.
use super::*;
use crate::seeded::{Rng, check};

fn balance(a: &Account, asset: u64) -> [i128; 2] {
    let port = a.holds();
    [net(&port, NATIVE), net(&port, asset)]
}

fn total(l: &Ledger, asset: u64) -> [i128; 2] {
    // Notes and venues are accounts. Visit each exactly once.
    l.accounts().fold([0; 2], |sum, (_, a)| {
        let held = balance(a, asset);
        [sum[0] + held[0], sum[1] + held[1]]
    })
}

struct Owner {
    key: Root,
    signer: SigningKey,
}

impl Owner {
    fn public(&self) -> String {
        hex::encode(self.signer.verifying_key().to_bytes())
    }

    fn sign(&self, w: &Work, tx: Root, moves: Moves) -> String {
        let digest = w.batch.leg_digest(&tx, &self.key, &PLAIN, &moves).unwrap();
        hex::encode(self.signer.sign(&wide(&digest)).to_bytes())
    }
}

fn create(w: &mut Work, env: &Env, n: u8) -> Owner {
    let signer = SigningKey::from_bytes(&[n; 32]);
    let vk = vk_of(&VkDesc::Signer(signer.verifying_key().to_bytes()));
    let key = home_of(&vk, None, &PLAIN, 0);
    let owner = Owner { key, signer };
    let action = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(owner.public()) };
    w.try_append(|w| w.act(env, &action, Beside::default())).unwrap();
    assert_eq!(balance(w.batch.ledger().get(&key).unwrap(), env.pool.as_ref().unwrap().amm.asset), [0; 2]);
    owner
}

fn history(env: &mut Env, genesis: &DeskState, faucet: &SigningKey, words: &[u64]) -> Vec<Root> {
    let p = env.pool.clone().unwrap();
    let asset = p.amm.asset;
    let mut owners = vec![Owner { key: key_of(&p.faucet), signer: faucet.clone() }];
    // A real venue reserve, and enough for a nonzero transfer, shield and exit
    // even in the shortest case. The local token supply exists at genesis.
    let reserve = genesis.pool.unwrap().lamports;
    let deposits = [(p.pool, reserve), (owners[0].key, 1_000_000)];
    let entries = deposits.map(|(k, n)| Entry { of: Deposit::value(n, wide(&k)), brings: vec![] });
    let mut w = Draft::new(env, genesis, &entries).unwrap().w;
    let mut incoming = i128::from(reserve) + 1_000_000;
    let opening = total(&genesis.ledger, asset);
    let mut fees = 0;
    let mut exits = Vec::new();
    let mut roots = vec![w.batch.ledger().root()];
    owners.push(create(&mut w, env, 1));
    // The second owner has nothing yet. A refused shield has already
    // staged a note by the time the debit fails. Both must roll back.
    let from = &owners[1];
    let rejected = MempoolAction::Shield {
        from: from.key, from_new_commitment: PLAIN, notes: vec![PaidNote {
            asset: NATIVE, amount: 1, owner_hex: from.public(), salt_hex: hex::encode([0; 24]),
        }], records: vec![], fee: 0, auth_hex: hex::encode([0; 64]), signer_pubkey_hex: Some(from.public()),
    };
    let root = w.batch.ledger().root();
    assert!(w.try_append(|w| w.act(env, &rejected, Beside::default())).is_err());
    assert_eq!(w.batch.ledger().root(), root);
    assert_eq!(w.state.notes.as_ref().unwrap().notes(), 0);
    roots.push(root);
    // Exercise each path, then let the words interleave them freely.
    let ops = [2, 3, 4, 5, 6].into_iter().chain(words.iter().map(|n| n % 7));
    for (step, op) in ops.enumerate() {
        let mut r = Rng(words[step % words.len()] ^ (step as u64).rotate_left(32));
        let before = w.batch.ledger().clone();
        let mut i = if step < 5 { 0 } else { r.below(owners.len() as u64) as usize };
        let n = 1 + r.below(10_000);
        let mut touched = vec![];
        if op == 0 {
            let owner = create(&mut w, env, owners.len() as u8);
            touched.push(owner.key);
            owners.push(owner);
        } else if op == 1 || op == 5 {
            let to = owners[i].key;
            let mut d = Deposit::value(n, wide(&to));
            if op == 5 {
                // The wire returns L1 tokens whole, with mint and decimals.
                let decimals = r.below(19) as u8;
                d.kind = dsig_solana_wire::ledger_run::token_kind(decimals);
                d.what = [r.next(), 1, 2, 3];
                d.back = [step as u8 + 1; 32];
                d.asset = asset;
                exits.push(Crossing::token_back(key_of(&d.back), n, decimals, d.what));
            } else {
                incoming += i128::from(n);
                touched.push(to);
            }
            w.take_in(env, before.inbox, &Entry { of: d, brings: vec![] }).unwrap();
            assert_eq!(w.batch.ledger().inbox, before.inbox + 1);
        } else {
            let fee = 1 + r.below(50);
            let tokens = if op == 2 || (op == 3 && r.below(2) == 0) { 1 + r.below(1000) } else { 0 };
            let cash = if op == 3 && tokens > 0 { 0 } else { n };
            let funds = |k| balance(before.get(&k).unwrap(), asset);
            if funds(owners[i].key)[0] < i128::from(cash + fee) || funds(owners[i].key)[1] < i128::from(tokens) {
                i = 0;
            }
            let from = &owners[i];
            let to = &owners[(i + 1 + r.below(owners.len() as u64 - 1) as usize) % owners.len()];
            let currency = if tokens == 0 { NATIVE } else { asset };
            let debit = Moves { lamports: -((cash + fee) as i64), asset: currency, amount: -(tokens as i64) };
            let action = if op == 3 {
                let note = PaidNote {
                    asset: currency, amount: cash + tokens, owner_hex: to.public(),
                    salt_hex: hex::encode([step as u8 + 1; 24]),
                };
                let nonce = vk_account(&before, &from.key).unwrap().nonce;
                let salt = amm::shield_salt(&[note.note().unwrap()], nonce);
                let tx = tx_of(&salt, &[], [from.key, p.notes].into_iter());
                touched.push(p.notes);
                MempoolAction::Shield {
                    from: from.key, from_new_commitment: PLAIN, notes: vec![note], records: vec![], fee,
                    auth_hex: from.sign(&w, tx, debit), signer_pubkey_hex: Some(from.public()),
                }
            } else {
                let exit = op == 4;
                let salt = [r.next(), step as u64, 1, 2];
                let pay = exit.then(|| Crossing::value(to.key, cash));
                let tx = tx_of(&salt, pay.as_slice(), std::iter::once(from.key).chain((!exit).then_some(to.key)));
                let mut auth = from.sign(&w, tx, debit);
                let mut signers = from.public();
                if let Some(x) = pay {
                    exits.push(x);
                } else {
                    let credit = Moves { lamports: cash as i64, asset: currency, amount: tokens as i64 };
                    auth.push_str(&format!(",{}", to.sign(&w, tx, credit)));
                    signers.push_str(&format!(",{}", to.public()));
                    touched.push(to.key);
                }
                MempoolAction::TransferOrExit {
                    salt, from: from.key, from_new_commitment: PLAIN, to: (!exit).then_some(to.key),
                    to_new_commitment: (!exit).then_some(PLAIN), to_new_vk: None, exit_recipient_hex: exit.then(|| hex::encode(address_of(&to.key))),
                    lamports: cash, asset: currency, token_amount: tokens, fee, auth_hex: auth, signer_pubkey_hex: Some(signers),
                }
            };
            w.try_append(|w| w.act(env, &action, Beside::default())).unwrap();
            fees += fee;
            let [a, b] = funds(from.key);
            assert_eq!(balance(w.batch.ledger().get(&from.key).unwrap(), asset), [a - i128::from(cash + fee), b - i128::from(tokens)]);
            if op != 4 {
                let recipient = if op == 3 { p.notes } else { to.key };
                let [a, b] = funds(recipient);
                assert_eq!(balance(w.batch.ledger().get(&recipient).unwrap(), asset), [a + i128::from(cash), b + i128::from(tokens)]);
            }
            touched.push(from.key);
        }

        let l = w.batch.ledger();
        for (k, a) in before.accounts() {
            if !touched.contains(k) {
                assert_eq!(l.get(k), Some(a), "unrelated account at step {step}");
            }
        }
        assert_eq!(w.batch.exits(), exits);
        assert_eq!(l.fees, fees);
        let out: i128 = exits.iter().filter(|x| !x.is_token()).map(|x| i128::from(x.n)).sum();
        let [lamports, local] = total(l, asset);
        assert_eq!(lamports + i128::from(fees) + out, opening[0] + incoming);
        assert_eq!(i128::from(l.vault) + out, incoming);
        assert_eq!(local, opening[1]);
        assert_eq!(vk_account(l, &p.notes).unwrap().commitment, wide(&w.state.notes.as_ref().unwrap().commitment()));
        roots.push(l.root());
    }
    roots
}

#[test]
fn conserved_after_every_action_and_replay() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([19; 32]), tickets: 0, max_seqs: 1, max_rounds: 1, ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let faucet = load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap();
    let env = RefCell::new(Env::new(&made.manifest, None, dir.path()).unwrap());
    let genesis = DeskState::genesis(&env.borrow(), &made.manifest).unwrap();
    check(0x424f_4f4b, 12, |words| {
        let mut env = env.borrow_mut();
        let first = history(&mut env, &genesis, &faucet, words);
        assert_eq!(first, history(&mut env, &genesis, &faucet, words));
    });
}

#[test]
fn custody_inbox_kinds_reach_the_prover_as_value_or_tokens() {
    use crate::l1::clean::{Kind, Record};
    use dsig_solana_wire::{bridge_vault as vault, keccak::HostKeccak256};
    use panzk_zkvm::solana_squared::step::closed::{Closed, custody::{Approval, Custody, opening}};
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions {
        drawn: Some([19; 32]), tickets: 0, max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap().manifest;
    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let pre = DeskState::genesis(&env, &m).unwrap();
    let vault = [0x5a; 32];
    let names = opening(&vault, [0x42; 50]);
    env.inst = names.instance();
    let mut records = vec![];
    let mut chain = [0; 32];
    let mut expected = Batch::new(env.inst, &pre.ledger);
    expected.tick();
    let mut entries = vec![];
    for kind in [Kind::Public, Kind::FlowOrder, Kind::EpochEnvelope, Kind::Deposit] {
        for token in [false, true] {
            let seq = entries.len() as u64;
            let r = Record {
                seq, posted_slot: 17, mint: if token { [7; 32] } else { [0; 32] }, decimals: if token { 6 } else { 0 },
                amount: if seq == 0 { 0 } else { 9 }, refund: [3; 32], recipient: [4; 32], kind, chain, payload: vec![1, 2, 3],
            };
            let (to, back) = (key_of(&r.recipient), key_of(&r.refund));
            if token {
                expected.tokens_back(to, r.amount, back, key_of(&r.mint), r.decimals).unwrap();
            } else {
                expected.deposit_back(to, r.amount, back).unwrap();
            }
            let hash = vault::inbox_payload_hash_v3(&HostKeccak256, &r.payload);
            chain = vault::inbox_chain_link_v3(&HostKeccak256, &chain, seq, 17, &r.mint, r.amount, &r.refund,
                &r.recipient, kind as u32, r.decimals, &hash);
            let wire = Record { chain, ..r }.wire();
            records.push(wire.custody_record().unwrap());
            let entry = wire.to_entry().unwrap();
            if !token && kind == Kind::EpochEnvelope {
                assert!(entry.epoch_digest().is_some());
            }
            entries.push(entry);
        }
    }
    let draft = Draft::new(&mut env, &pre, &entries).unwrap();
    assert_eq!(draft.w.batch.ledger().inbox, pre.ledger.inbox + 8);
    assert_eq!(draft.w.batch.proving_tape(), expected.proving_tape());

    // A node draft ticks, so it settles with the committee's word.
    let closed = Closed::of(draft.w.batch, names, &[]).unwrap();
    let batch = Custody::new(closed, vault, records, [0; 32], 17).unwrap();
    let seat = Keys::new([23; 32]);
    let data = [71; 32];
    let word = batch.signs([0; 32], &data, 0);
    let approval = Approval { threshold: 1, members: vec![(seat.vk(), Some(seat.sign(0, &word).unwrap()))], nonce: 0 };
    let signed = batch.approved([0; 32], data, approval).unwrap();
    let s = signed.statement();
    assert_eq!((s.consumed_to, s.consumed_inbox_chain, s.exits_count), (8, chain, 4));
    signed.run().unwrap();
}
