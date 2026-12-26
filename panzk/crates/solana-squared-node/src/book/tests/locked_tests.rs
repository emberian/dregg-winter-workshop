// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a stranger seals into a batch is read when the batch is locked. Whatever it holds, the batch is made, the members make the same one, and it can be proved and settled.
use super::*;

/// A network with a pool, an account of one key that has lamports, and the number that a second account of that key has.
struct Sealed {
    t: Two,
    key: SigningKey,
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
        let mut s = Sealed { t: Two::new(sequencer, member, state), key: SigningKey::from_bytes(&[0x31; 32]), other, _dir: dir };
        let (vk, numbers) = (vk_of(&VkDesc::Signer(s.pk())), [0, other]);
        let create = numbers.map(|number| MempoolAction::CreateAccount { vk, commitment: PLAIN, number, signer_pubkey_hex: Some(hex::encode(s.pk())) });
        let pool = (address_of(&s.pool().pool), m.genesis_pool.as_ref().unwrap().pool_lamports);
        let deposits = [pool, (address_of(&s.account(0)), 20 * SOL), (address_of(&s.account(other)), 20 * SOL)];
        s.t.batch(&deposits, create.to_vec(), &[]);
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

    /// An order of the pool by the account `owner`, which has made no update.
    fn buys(&self, owner: Root) -> MempoolAction {
        let (pool, until) = (self.pool(), self.t.state.ledger.slot + 1);
        let order = Order { pool: wide(&pool.pool), asset: pool.amm.asset, ask: Ask { sell: false, amount: 2 * SOL, least: 1 }, fee: 500, until };
        MempoolAction::FissionOrder {
            owner_key: owner, signer_pubkey_hex: hex::encode(self.pk()), sell: false, amount: 2 * SOL, least: 1, fee: 500, until,
            signature_hex: hex::encode(self.key.sign(&order.signed_digest(&self.t.member.inst, &owner, 0)).to_bytes()),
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
    let ticketed = PublicPart { open_tickets: vec![0], opened_ggm_hex: vec![hex::encode(serde_json::to_vec(&trade).unwrap())], ..public };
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
    let room = || Some(SemTileCounts::of(&without.tape.run().unwrap()));
    (s.t.sequencer.room, s.t.member.room) = (room(), room());
    let blind = s.sealed(Some(&s.buys(s.account(1))));
    let a = s.locked(&public, &[blind]);
    assert!(SemTileCounts::of(&a.tape.run().unwrap()).fits(s.t.member.room.as_ref().unwrap()));
    assert_eq!(a.after.pool, s.t.state.pool);
}

/// A public ticket opens before the pool clears. A refused public item has
/// a receipt but no slot in the draft, so the two positions differ here.
#[test]
fn turn_sys_runs_a_public_ticket_trade_before_clearing() {
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmTicketMaster, Setup, TicketLease, open_single_use_ticket, seal_single_use_ticket, verify_all_ticket_columns,
    };
    let mut s = Sealed::new(None, 1);
    let message = serde_json::to_vec(&s.buys(s.account(1))).unwrap();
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
    public.opened_ggm_hex.push(hex::encode(opened));
    let public = PublicPart::from_bytes(&public.to_bytes()).unwrap();
    let a = s.locked(&public, &[]);
    let [Err(_), Ok(receipt)] = a.results.as_slice() else { panic!("{:?}", a.results) };
    assert_eq!(receipt, &json!({ "opened": true, "ticket_j": 5 }));
    assert!(a.after.pool.unwrap().lamports > s.t.state.pool.unwrap().lamports);
}
