// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a stranger seals into a batch is read when the batch is locked. Whatever it holds, the batch is made, the members make the same one, and it can be proved and settled.
use super::*;

/// A network with a pool, an account of one key that has lamports, and the number that a second account of that key has.
struct Sealed {
    t: Two,
    key: SigningKey,
    proved_key: Keys,
    other: u64,
    _dir: tempfile::TempDir,
}

impl Sealed {
    fn new(execution: Option<L1ExecutionKind>, other: u64) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
        let options = KeygenOptions { execution: execution.unwrap_or_else(|| options.execution.clone()), ..options };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut s = Sealed {
            t: Two::new(sequencer, member, state),
            key: SigningKey::from_bytes(&[0x31; 32]),
            proved_key: Keys::new([0x32; 32]),
            other,
            _dir: dir,
        };
        let (vk, numbers) = (vk_of(&VkDesc::Signer(s.pk())), [0, other]);
        let mut create: Vec<MempoolAction> = numbers
            .into_iter()
            .map(|number| MempoolAction::CreateAccount { vk, commitment: PLAIN, number, signer_pubkey_hex: Some(hex::encode(s.pk())) })
            .collect();
        create.push(MempoolAction::CreateAccount { vk: s.proved_key.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None });
        let mut deposits: Vec<([u8; 32], u64)> = m
            .genesis_pool
            .as_ref()
            .unwrap()
            .deposits()
            .unwrap()
            .into_iter()
            .map(|(k, n)| (k[..32].try_into().unwrap(), n))
            .collect();
        deposits.extend([
            (address_of(&s.account(0)), 20 * SOL),
            (address_of(&s.account(other)), 20 * SOL),
            (address_of(&s.proved_account()), 20 * SOL),
        ]);
        s.t.batch(&deposits, create, &[]);
        s
    }

    fn pk(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    fn pool(&self) -> PoolEnv {
        self.t.member.pool.clone().unwrap()
    }

    fn account(&self, number: u64) -> Root {
        home_of(&vk_of(&VkDesc::Signer(self.pk())), None, &PLAIN, number)
    }

    fn proved_account(&self) -> Root {
        home_of(&self.proved_key.vk(), None, &PLAIN, 0)
    }

    /// An Ed25519-signed order of the legacy pool by `owner` (refused on proof-settled networks).
    fn buys(&self, owner: Root) -> MempoolAction {
        let (pool, until) = (self.pool(), self.t.state.ledger.slot + 1);
        let order = Order { pool: wide(&pool.pool), asset: pool.amm.asset, ask: Ask { sell: false, amount: 2 * SOL, least: 1 }, fee: 500, until };
        MempoolAction::FissionOrder {
            owner_key: owner, signer_pubkey_hex: hex::encode(self.pk()), sell: false, amount: 2 * SOL, least: 1, fee: 500, until,
            signature_hex: hex::encode(self.key.sign(&order.signed_digest(&self.t.member.inst, &owner, 0)).to_bytes()),
        }
    }

    /// A one-time-key order of the proved pool by [`Self::proved_account`].
    fn proved_buys(&self) -> MempoolAction {
        let (p, until, owner) = (self.pool().proved.unwrap(), self.t.state.ledger.slot + 1, self.proved_account());
        let nonce = self.t.state.ledger.get(&owner).unwrap().as_vk().unwrap().nonce;
        let order = orders::Order { market: p.at, asset: p.key.asset, sell: false, amount: 2 * SOL, least: 1, fee: 500, last: until };
        let sig = self.proved_key.sign(nonce, &order.said(&self.t.member.inst, &owner, nonce)).unwrap();
        MempoolAction::FissionOrder {
            owner_key: owner, signer_pubkey_hex: String::new(), sell: false, amount: 2 * SOL, least: 1, fee: 500, until,
            signature_hex: hex::encode(sig.to_bytes()),
        }
    }

    /// `holds` as the committee opened it, with its fee paid by the first account.
    fn sealed(&self, holds: Option<&MempoolAction>) -> Unsealed {
        let (ciphertext, bits, payer) = (vec![0xAB; 320], trace_bits(4, 0), self.pk());
        let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, ciphertext.len(), bits, 0).unwrap();
        let fee = blind_fee_message(&self.t.member.inst, self.account(0), &payer, &PLAIN, 0, self.t.state.ledger.slot + 1, &ciphertext, lamports);
        let order = SealedOrder { ticket: 0, payer, ciphertext, bits, tip: 0, fee_signature: self.key.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] };
        Unsealed { order, holds: holds.and_then(|a| Payload::from_bytes(&blind_payload(a))), void: false }
    }

    fn public(&self, items: Vec<MempoolAction>) -> PublicPart {
        let s = &self.t.state;
        PublicPart { slot: s.tip.slot + 1, inbox: s.ledger.inbox, items: items.into_iter().map(Into::into).collect(), prices: [1, 1, 1_000], ..PublicPart::default() }
    }

    /// The batch as whoever proposed it makes it once it is locked. The members make the same, and it can be proved.
    fn locked(&mut self, public: &PublicPart, blind: &[Unsealed]) -> Assembled {
        let t = &mut self.t;
        let a = assemble(&mut t.sequencer, &t.state, public, blind, true).unwrap_or_else(|e| panic!("a locked batch that nobody can make: {e}"));
        let b = assemble(&mut t.member, &t.state, public, blind, false).unwrap();
        assert_eq!(a.header, b.header, "the members make another batch of what was locked");
        assert_eq!(again(&mut t.member, &t.state, &a.script, &a.header).unwrap().made, a.after.made);
        a.provable(&mut t.sequencer, public).unwrap();
        a
    }
}

/// Where L1 checks proofs it cannot be shown the legs of an account's own trade with the pool, so a batch with one never settles, nor any after it. One that comes sealed is refused as one in the open is.
#[test]
fn a_sealed_trade_that_l1_cannot_be_shown_is_void() {
    let mut s = Sealed::new(Some(L1ExecutionKind::in_room(crate::cli::ROOM)), 1);
    let trade = s.buys(s.account(1));
    let shown = |s: &Sealed, a: &Assembled| crate::l1_shown::Shown::of(&s.t.member, a.batch.claims(), &a.proofs).map(drop);
    let (public, blind) = (s.public(vec![]), s.sealed(Some(&trade)));
    let a = s.locked(&public, &[blind]);
    assert_eq!(shown(&s, &a), Ok(()), "under slot encryption");
    assert_eq!((a.ran, a.batch.claims().len()), (vec![false], 1), "it pays its fee and does nothing");
    let ticketed = PublicPart { open_tickets: vec![0], opened_ggm_hex: vec![serde_json::to_vec(&trade).unwrap().into()], ..public };
    let a = s.locked(&ticketed, &[]);
    assert_eq!(shown(&s, &a), Ok(()), "under a ticket");
    assert!(a.batch.claims().is_empty());
}

/// The trades of a batch are in it when everything else is. Where one proof has no room for them the pool does not trade, for a batch that no proof takes would never settle.
#[test]
fn sealed_trades_do_not_outgrow_the_proof() {
    let mut s = Sealed::new(None, 1);
    let (public, nothing) = (s.public(vec![]), s.sealed(None));
    let without = s.locked(&public, &[nothing]);
    let blind = s.sealed(Some(&s.proved_buys()));
    // Without a room cap, the sealed one-time-key trade fills against the proved pool.
    assert!(s.locked(&public, &[blind.clone()]).after.proved_pool.unwrap().lamports > s.t.state.proved_pool.unwrap().lamports);
    let room = || Some(SemTileCounts::of(&without.tape.run().unwrap()));
    (s.t.sequencer.room, s.t.member.room) = (room(), room());
    let a = s.locked(&public, &[blind]);
    assert!(SemTileCounts::of(&a.tape.run().unwrap()).fits(s.t.member.room.as_ref().unwrap()));
    assert_eq!(a.after.proved_pool, s.t.state.proved_pool);
}

/// Who lacks a certificate that the others have cannot say whether a treasury's payment is good. It learns of a sealed one when the lock opens it, and makes no batch then: without the payment it would be another
/// than the members sign.
#[test]
fn a_sealed_payment_that_a_node_cannot_judge_makes_no_other_batch() {
    let mut s = Sealed::new(None, 1);
    let pays = MempoolAction::TreasuryPay { address_hex: hex::encode([5; 32]), payouts: vec![(hex::encode([6; 32]), 1)], vault_proof_wire_hex: "00".into(), wires: vec![] };
    let opened = |a: &MempoolAction| {
        let envelope = SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: 0, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes();
        let item = MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(envelope), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None };
        PublicPart { open_tickets: vec![0], opened_ggm_hex: vec![serde_json::to_vec(a).unwrap().into()], ..s.public(vec![item]) }
    };
    let (pays, other) = (opened(&pays), opened(&s.proved_buys()));
    // Nobody lacks anything: it pays nobody, for every node alike.
    assert!(s.locked(&pays, &[]).results[0].is_err());
    s.t.state.admitted.insert(([3; 50], [4; 50]));
    let why = assemble(&mut s.t.sequencer, &s.t.state, &pays, &[], true).err().expect("a batch without the payment");
    assert!(why.contains("whose certificate this node lacks"), "{why}");
    // What asks nothing of a certificate goes on.
    assert!(assemble(&mut s.t.sequencer, &s.t.state, &other, &[], true).unwrap().results[0].is_ok());
}

/// A node remembers a brain that the ledger let go of, and a circuit of a draft that came to nothing. Another that began later knows neither, and both make the same batch.
#[test]
fn a_batch_is_of_the_state_and_not_of_what_a_node_remembers() {
    let mut s = Sealed::new(None, 1);
    let idle = Arc::new(Brain::load(Brain::letters().parts().0.to_vec(), vec![]).unwrap());
    let terms = agent::Terms { least: 5_000, reserve: 1, epoch_cap: 1, epoch_slots: 100, bounty: 5_000, room: 2, words: 16, lapse: 3_600, delay: 1_800, asset_caps: vec![], soon_vks: vec![], asks: None };
    let makes = |brain: Option<BrainWire>| MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(Mind::Vk(idle.digest()).to_bytes()), number: 0, brain };
    let (slbc, slrn) = idle.parts();
    let brings = BrainWire { slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) };
    s.t.sequencer.world.agents.brains.insert(idle.digest(), idle.clone());
    let (without, with) = (s.public(vec![makes(None)]), s.public(vec![makes(Some(brings))]));
    let a = s.locked(&without, &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains("a brain that the network does not have"), "{:?}", a.results);
    let b = s.locked(&with, &[]);
    assert!(b.results[0].as_ref().unwrap_err().contains("a key L1 does not read"), "{:?}", b.results);
    assert!(s.t.sequencer.world.agents.brains.is_empty() && s.t.member.world.agents.brains.is_empty());

    let slcl = include_bytes!("../../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.slcl");
    let circuit = Arc::new(load_evm_circuit(slcl).unwrap());
    let pin = *circuit.digest50();
    let terms = evm_vk_account::Terms { circuit: Some(pin), ..evm_vk_account::Terms::weth9(1, [7; 20], [0x10; 20], NATIVE, 1) };
    let create = MempoolAction::EvmAccountCreate { terms_hex: hex::encode(terms.to_bytes()), initial_supply_hex: None, initial_root_hex: None, circuit_slcl_hex: Some(hex::encode(slcl)), number: 0 };
    let mut d = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
    assert!(
        d.offer(&mut s.t.sequencer, create.into())
            .unwrap_err()
            .contains("a registered EVM account requires a circuit and a recursive program proof")
    );
    drop(d);
    s.t.sequencer.world.evm_circuits.insert(pin, circuit);
    let nothing = s.public(vec![]);
    s.locked(&nothing, &[]);
    assert!(s.t.sequencer.world.evm_circuits.is_empty() && s.t.member.world.evm_circuits.is_empty());
}

/// A blind order pays for the trace bits of what it holds, a payload of its own kind as an action.
#[test]
fn a_blind_name_pays_for_its_trace() {
    use oblivious_naming::job::Job;
    use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
    let mut s = Sealed::new(None, 1);
    let job = Job {
        secret: [1; 32], random: [2; 32], scope: s.t.state.names.dir.directory_scope(), guardians: [0; 32], replaces: None, account: [1; 32], solana: [1; 32], payment: payment(1), name: "alice".into(),
    };
    let tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(dsig_slab::micro_voleith::MicroVoleithProfile::Qrom128)).unwrap();
    let claim = SealedPayload::ObliviousHandleClaim { handle_commitment: [0; 32], owner_root: [0; 32], lease_epochs: 1, claim_witness: tx.to_bytes() };
    let public = s.public(vec![]);
    for (bits, runs) in [(0, false), (transfer_bits(1, 0) - 1, false), (transfer_bits(1, 0), true)] {
        let (ciphertext, payer) = (vec![0xAB; 320], s.pk());
        let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, ciphertext.len(), bits, 0).unwrap();
        let fee = blind_fee_message(&s.t.member.inst, s.account(0), &payer, &PLAIN, 0, s.t.state.ledger.slot + 1, &ciphertext, lamports);
        let order = SealedOrder { ticket: 0, payer, ciphertext, bits, tip: 0, fee_signature: s.key.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] };
        let holds = Some(Payload { message: claim.to_bytes(), signatures: vec![] });
        assert_eq!(s.locked(&public, &[Unsealed { order, holds, void: false }]).ran, [runs], "{bits} bits");
    }
}

/// A public ticket opens before the pool clears. A refused public item has
/// a receipt but no slot in the draft, so the two positions differ here.
#[test]
fn turn_sys_runs_a_public_ticket_trade_before_clearing() {
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmTicketMaster, Setup, TicketLease, open_single_use_ticket, seal_single_use_ticket, verify_all_ticket_columns,
    };
    let mut s = Sealed::new(None, 1);
    let message = serde_json::to_vec(&s.proved_buys()).unwrap();
    let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 2, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
    let columns: Vec<_> = trees.iter().map(|tr| tr.open_column(5).unwrap()).collect();
    let keys = verify_all_ticket_columns(&setup, 1, 2, 5, 8, &roots, &columns).unwrap();
    let (bare, _) = seal_single_use_ticket(&setup, 1, 2, 5, 3, &keys, None, &message, &[0x77; 32]).unwrap();
    let (owner, vault) = (s.pk(), s.t.member.instance);
    let word = bare.name(vault).lease_word(&owner);
    let signatures = (0..3).map(|i| (i, SigningKey::from_bytes(&[i as u8 + 1; 32]).sign(&word).to_bytes())).collect();
    let envelope = bare.owned_by(vault, TicketLease { owner, signatures }, |w| s.key.sign(w).to_bytes());
    let releases: Vec<_> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 2, 5).unwrap().into_release()).collect();
    let (_, opened) = open_single_use_ticket(&setup, 3, &keys, &envelope, &releases).unwrap();
    assert_eq!(opened, message);

    let duplicate = MempoolAction::CreateAccount {
        vk: vk_of(&VkDesc::Signer(owner)), commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner)),
    };
    let item = MempoolAction::SealedGgEnvelope {
        envelope_wire_hex: hex::encode(envelope.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
    };
    let mut public = s.public(vec![duplicate, item]);
    public.open_tickets.push(tickets::number((2, 5)));
    public.opened_ggm_hex.push(opened.into());
    let public = PublicPart::from_bytes(&public.to_bytes()).unwrap();
    let a = s.locked(&public, &[]);
    let [Err(_), Ok(receipt)] = a.results.as_slice() else { panic!("{:?}", a.results) };
    assert_eq!(receipt, &json!({ "opened": true, "ticket_j": 5 }));
    assert!(a.after.proved_pool.unwrap().lamports > s.t.state.proved_pool.unwrap().lamports);
}

/// The same one-time signatures as on /submit, forced without any help
/// from /submit. The exit's two parts survive a batch and a cold restart.
#[test]
fn turn_sys_runs_finalized_one_time_trade_and_exit() {
    use forced_action::detached;
    use panzk_zkvm::solana_squared::slot_encrypt::partial_decrypt_l1_inbox_entry;
    let mut s = Sealed::new(Some(L1ExecutionKind::in_room(crate::cli::ROOM)), 1);
    assert!(s.t.member.proved && s.t.member.claimless);
    let key = s.proved_account();
    let vault = s.t.member.instance;
    let recipient = [0x77; 32];
    let (pk, mut seats) = L1EpochPublicKey::deal(1, 2, &[1, 1, 1], &[9; 32]).unwrap();
    let entry = |brings: Vec<u8>| {
        let hash = HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]);
        let of = Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what: dsig_solana_wire::claim_run::dg(&hash) };
        Entry { of, brings }
    };
    let balance = |state: &DeskState| {
        let account = vk_account(&state.ledger, &key).unwrap();
        (account.nonce, net(&account.port, NATIVE))
    };
    for nonce in 0..2 {
        let fee = 500;
        let action = if nonce == 0 {
            s.proved_buys()
        } else {
            let salt = [1, 2, 3, 4];
            let slot = s.t.state.ledger.slot + 5;
            let tx = tx_of(&salt, &[Crossing::value(key_of(&recipient), SOL)], [key].into_iter());
            let claim = Claim::Leg { tx, key, commitment: PLAIN, moves: Moves::lamports(-((SOL + fee) as i64)),
                before: PLAIN, vk: s.proved_key.vk(), nonce, slot };
            let signature = s.proved_key.sign(nonce, &claim.digest(&s.t.member.inst).unwrap()).unwrap();
            MempoolAction::TransferOrExit {
                salt, from: key, from_new_commitment: PLAIN, to: None, to_new_commitment: None, to_new_vk: None,
                exit_recipient_hex: Some(hex::encode(recipient)), lamports: SOL, asset: NATIVE, token_amount: 0,
                fee, auth_hex: hex::encode(signature.to_bytes_until(slot)), signer_pubkey_hex: None,
            }
        };
        let bytes = forced_action::encode(&action).unwrap();
        assert_eq!(bytes.len(), if nonce == 0 { 4507 } else { 4610 });
        let [a, b, last] = detached::seal(&pk, &vault, &bytes, &[77 + nonce as u8; 32]).unwrap();
        assert_eq!([a.len(), b.len(), last.len()], [2328, 2328, 2089]);
        let envelope = L1EpochEnvelope::from_bytes(&last).unwrap();
        let mut entries = vec![entry(a), entry(b)];
        let first = s.t.state.ledger.inbox;
        let seq = first + 2;
        let before = balance(&s.t.state);
        if nonce == 1 {
            let partial = s.t.take(std::mem::take(&mut entries), vec![], &[]);
            assert_eq!(partial.script.epoch_openings, [None, None]);
            s.t.state = DeskState::from_bytes(&s.t.member, &partial.after.to_bytes()).unwrap();
            assert_eq!(balance(&s.t.state), before);
        }
        let final_entry = entry(last);
        entries.push(final_entry.clone());
        let mut public = s.public(vec![]);
        public.deposits = entries.iter().map(|e| e.to_bytes().into()).collect();
        assert!(assemble(&mut s.t.member, &s.t.state, &public, &[], false).is_err());
        let shares: Vec<_> = seats.iter_mut().map(|seat| {
            seat.record_finalized(&vault, seq, &envelope.envelope_hash()).unwrap();
            partial_decrypt_l1_inbox_entry(seat, &vault, seq, &envelope).unwrap()
        }).collect();
        for env in [&mut s.t.sequencer, &mut s.t.member] {
            env.open_finalized_epoch_entry(seq, &final_entry, &pk.key_hash(), &pk, &shares).unwrap();
        }
        if nonce == 0 {
            let mut damaged = entries[0].brings.clone();
            damaged[100] ^= 1;
            let mut bad = public.clone();
            bad.deposits[0] = entry(damaged).to_bytes().into();
            let void = s.locked(&bad, &[]);
            assert_eq!(balance(&void.after), before);
            assert_eq!(void.after.proved_pool, s.t.state.proved_pool);
        }
        let run = s.locked(&public, &[]);
        let capsule = run.script.epoch_openings.last().unwrap().as_deref().unwrap();
        assert_eq!(capsule.len(), 97);
        assert_eq!(run.after.forced_parts.action(&vault, seq, capsule), Some(action.clone()));
        assert!(!detached::is_capsule(&[1; 96]));
        assert!(!detached::is_capsule(&[1; 98]));
        assert_eq!(run.after.forced_parts.action(&vault, first + 2049, capsule), None);
        if nonce == 0 {
            let mut parts = forced_action::Parts::default();
            assert_eq!(parts.action(&vault, first, capsule), None);
            parts.remember(first, &entries[1].brings);
            parts.remember(first + 1, &entries[1].brings);
            assert_eq!(parts.action(&vault, seq, capsule), None);
            parts.remember(seq, &entries[0].brings);
            assert_eq!(parts.action(&vault, seq + 1, capsule), Some(action));
            parts.prune(first + 2050);
            assert_eq!(parts.action(&vault, first + 2050, capsule), None);
        }
        assert_eq!(run.after.forced_parts.action(&vault, first + 1, capsule), None);
        assert_eq!(run.after.forced_parts.action(&[0xAA; 32], seq, capsule), None);
        let mut changed = capsule.to_vec();
        changed[1] ^= 1;
        assert_eq!(run.after.forced_parts.action(&vault, seq, &changed), None);
        assert_eq!(run.after.ledger.inbox, seq + 1);
        assert_eq!(balance(&run.after), (nonce + 1, before.1 - i128::from((2 - nonce) * SOL + fee)));
        if nonce == 0 {
            let pool = run.after.proved_pool.unwrap();
            let paid = s.t.state.proved_pool.unwrap().tokens - pool.tokens;
            assert!(paid > 0 && pool.lamports > s.t.state.proved_pool.unwrap().lamports);
            assert_eq!(net(&vk_account(&run.after.ledger, &key).unwrap().port, s.pool().proved.unwrap().key.asset), i128::from(paid));
            assert!(run.proofs.iter().any(|p| matches!(p, Proof::Ordered(_))));
        } else {
            assert!(run.exits.contains(&Exit::pay(recipient, SOL)));
        }
        s.t.member.forget_settled_openings(seq + 1);
        let script = Script::from_bytes(&run.script.to_bytes()).unwrap();
        let replay = again(&mut s.t.member, &s.t.state, &script, &run.header).unwrap();
        assert_eq!(replay.to_bytes(), run.after.to_bytes());
        s.t.state = replay;
        if nonce == 1 {
            // A second finalized posting, still before its signed deadline,
            // resolves the same bytes but the ledger has spent this nonce.
            let next = seq + 1;
            let shares: Vec<_> = seats.iter_mut().map(|seat| {
                seat.record_finalized(&vault, next, &envelope.envelope_hash()).unwrap();
                partial_decrypt_l1_inbox_entry(seat, &vault, next, &envelope).unwrap()
            }).collect();
            for env in [&mut s.t.sequencer, &mut s.t.member] {
                env.open_finalized_epoch_entry(next, &final_entry, &pk.key_hash(), &pk, &shares).unwrap();
            }
            let mut duplicate = s.public(vec![]);
            duplicate.deposits = vec![final_entry.to_bytes().into()];
            let twice = s.locked(&duplicate, &[]);
            assert_eq!(balance(&twice.after), balance(&s.t.state));
            assert!(!twice.exits.contains(&Exit::pay(recipient, SOL)));
        }
    }
}

/// Same complete wire vectors as wallet-ext/tests/custody.test.mjs.
/// The synthetic authentication bytes exercise framing only.
#[test]
fn turn_sys_one_time_action_matches_wallet_words() {
    let sig = Signature { nonce: 3, salt: 4, shown: vec![key_of(&[17; 32]); 128], path: vec![key_of(&[19; 32]); 10] };
    let order = MempoolAction::FissionOrder {
        owner_key: [u64::MAX; 4], signer_pubkey_hex: String::new(), sell: false,
        amount: (1 << 57) + 5, least: 1, fee: 5000, until: 39, signature_hex: hex::encode(sig.to_bytes()),
    };
    let exit = |signature| MempoolAction::TransferOrExit {
        salt: key_of(&[1; 32]), from: key_of(&[2; 32]), from_new_commitment: key_of(&[3; 32]),
        to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode([4; 32])),
        lamports: 9, asset: 0, token_amount: 0, fee: 11, auth_hex: hex::encode(signature), signer_pubkey_hex: None,
    };
    for (action, hash) in [
        (order, "325f762a8f3c345fafae04bfae40ebcd4c845081a42419dd174ef6a9afa36f56"),
        (exit(sig.to_bytes()), "277d97ff215bb560b48eccf99e84abfde1a2842aab5c493aa5a5b24bf52bd84a"),
        (exit(sig.to_bytes_until((1 << 55) + 1)), "70e5a1f31b45d5bb2b0628344a8884245be0a1d79ce9866892f7d50f65dac898"),
    ] {
        let bytes = forced_action::encode(&action).unwrap();
        assert_eq!(hex::encode(HostKeccak256.keccak256_slices(&[&bytes])), hash);
    }
}

/// Exercise the wire boundary in addition to the pure TurnSys regression.
/// The emitted V3 program receives the exact three payloads made by the
/// wallet ABI. Consume its actual inbox records. No settlement receipt is
/// injected, and this test stops at proof admission before L1 settlement.
#[cfg(feature = "litesvm-backend")]
#[test]
fn turn_sys_forces_a_wallet_order_through_the_litesvm_vault() {
    use crate::l1::clean::{EpochKeyDescriptor, Kind, encode_epoch_public_key};
    use forced_action::detached::{CAPSULE_BYTES, PART_BYTES};
    use panzk_zkvm::solana_squared::slot_encrypt::partial_decrypt_l1_inbox_entry;

    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        pool: true, custody: true, seal_window_log2: 0, max_seqs: 8,
        max_rounds: 1, ticket_bits: 0, tickets: 0, relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let (pk, mut seats) = L1EpochPublicKey::deal(0, 2, &[1, 1, 1], &[33; 32]).unwrap();
    // As in the other ingress tests the vault needs distinct circuit names.
    let pins = made.manifest.custody.as_mut().unwrap();
    (pins.batch_circuit, pins.escape_circuit, pins.epoch_key_hash) = ([0x77; 32], [0xe3; 32], pk.key_hash());
    let m = &made.manifest;
    let so = crate::vault_program::of(m, None).unwrap();
    assert_eq!(&*so, crate::vault_program::LEAN);
    let checker = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let l1 = crate::cli::bootstrap_l1_with_verifier(m, &so, &made.keys_dir, Some(&checker)).unwrap();
    let vault = l1.vault_address;
    l1.verify_and_record_epoch_descriptor(&EpochKeyDescriptor::from_epoch_key(vault, &pk)).unwrap();
    let mut t = Two::proof(m, dir.path());
    assert!(t.member.claimless && t.member.proved);
    assert_eq!(t.member.instance, vault);
    let owner = solana2_wallet::engine::step::Keys::new([71; 32]);
    let key = home_of(&owner.vk(), None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk: owner.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let at = |i| l1.inbox_record(i).unwrap().wire().to_entry().unwrap();
    let mut setup: Vec<_> = (0..l1.head().unwrap().total).map(at).collect();
    l1.enqueue(Kind::Deposit, address_of(&key), 5 * SOL, None, &[], None).unwrap();
    setup.push(at(setup.len() as u64));
    let start = t.take(setup, vec![create], &[]);
    assert!(start.results[0].is_ok(), "{:?}", start.results);
    let first = t.state.ledger.inbox;
    assert_eq!(l1.head().unwrap().total, first);
    let pool = t.member.pool.as_ref().unwrap().proved.unwrap();
    let order = orders::Order {
        market: pool.at, asset: pool.key.asset, sell: false, amount: SOL,
        least: 1, fee: 5_000, last: t.state.ledger.slot + 5,
    };
    let sig = owner.sign(0, &order.said(&t.member.inst, &key, 0)).unwrap();
    let action = MempoolAction::FissionOrder {
        owner_key: key, signer_pubkey_hex: String::new(), sell: order.sell, amount: order.amount,
        least: order.least, fee: order.fee, until: order.last, signature_hex: hex::encode(sig.to_bytes()),
    };
    let raw = l1.account(&vault.into()).unwrap().unwrap().data;
    let request = json!({"sealL1": {
        "pins": {"bridge": hex::encode(l1.program_id), "vault": hex::encode(vault)},
        "key": hex::encode(encode_epoch_public_key(&pk)), "random": hex::encode([57; 32]),
        "plaintext": hex::encode(forced_action::encode(&action).unwrap())
    }});
    let sealed = solana2_wallet::call(request.to_string().as_bytes(), &raw).unwrap();
    let bundle = hex::decode(serde_json::from_str::<String>(&sealed.to_string()).unwrap()).unwrap();
    let (body, envelope) = bundle.split_at(2 * PART_BYTES);
    assert_eq!(envelope.len(), L1EpochEnvelope::OVERHEAD + CAPSULE_BYTES);
    for part in body.chunks_exact(PART_BYTES).chain([envelope]) {
        l1.enqueue(Kind::EpochEnvelope, [8; 32], 0, None, part, None).unwrap();
    }
    assert_eq!(l1.head().unwrap().total, first + 3);
    let seq = first + 2;
    let entry = at(seq);
    let parts = t.take(vec![at(first), at(first + 1)], vec![], &[]);
    assert_eq!(parts.script.epoch_openings, [None, None]);
    t.state = DeskState::from_bytes(&t.member, &parts.after.to_bytes()).unwrap();
    let shares: Vec<_> = seats.iter_mut().map(|seat| {
        let sealed = l1.record_finalized_epoch(seq, seat).unwrap();
        partial_decrypt_l1_inbox_entry(seat, &vault, seq, &sealed).unwrap()
    }).collect();
    for env in [&mut t.member, &mut t.sequencer] {
        env.open_finalized_epoch_entry(seq, &entry, &pk.key_hash(), &pk, &shares).unwrap();
    }
    let tokens = t.state.proved_pool.unwrap().tokens;
    let traded = t.take(vec![entry], vec![], &[]);
    let after = vk_account(&traded.after.ledger, &key).unwrap();
    let paid = tokens - traded.after.proved_pool.unwrap().tokens;
    assert_eq!((traded.after.ledger.inbox, after.nonce), (seq + 1, 1));
    assert!(paid > 0);
    assert_eq!(net(&after.port, pool.key.asset), i128::from(paid));
    assert_eq!(net(&after.port, NATIVE), i128::from(4 * SOL - order.fee));
    assert!(traded.proofs.iter().any(|proof| matches!(proof, Proof::Ordered(_))));
    let public = PublicPart::from_bytes(&traded.script.public).unwrap();
    traded.provable(&mut t.sequencer, &public).unwrap();
}
