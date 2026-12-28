// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct an AcrossInstances leg for a registered, context-bound notes account.
//! Proving runs with the caller, before submission. Admission rechecks the call
//! in the actual batch. The built-in pool instead has a ShieldedKey and shows
//! its banked proof directly to the vault.

use crate::core::{installed, sem_vm_dir};
use crate::wire::{AcrossLeg, AcrossProof};
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::{
    global_nullifiers::GlobalSpend,
    shielded_amm::{ShieldedKey, View},
    step::{
        Moves, Root, StepError,
        closing::{
            Place, ProgramCall, ProvenLeg,
            masp::{MaspLegCandidate, MaspSpendOp, MaspTerms, masp_leg_program_from_bytes},
            payword::{PayWordAccount, PayWordLegCandidate, PayWordLegOp, PoolPayWordTerms, payword_leg_program_from_bytes},
        },
        last_wire::LastOpening,
        span::recursive::mosaic::portfolio_kv::{RvCfgWrapper, WrappedRegistration},
    },
};
use std::sync::Mutex;

#[path = "shield_funding.rs"]
pub mod funding;

fn load(
    book: &'static Mutex<Option<&'static SemVmProgram>>,
    name: &str,
    parse: fn(&[u8]) -> Result<SemVmProgram, StepError>,
) -> Result<&'static SemVmProgram, String> {
    let mut cached = book.lock().map_err(super::why)?;
    if let Some(p) = *cached { return Ok(p); }
    let raw = std::fs::read(sem_vm_dir()?.join(name)).map_err(super::why)?;
    Ok(*cached.insert(Box::leak(Box::new(parse(&raw).map_err(super::why)?))))
}

fn across(account: Root, after: View, moves: Moves, leg: ProvenLeg) -> Result<(View, AcrossLeg), String> {
    let bytes = leg.node_bytes().map_err(super::why)?;
    // Enforce the same bounded program framing as /submit before returning it.
    ProgramCall::from_node_bytes(&bytes)?;
    let shown = AcrossProof::Proven(hex::encode(bytes));
    let next = AcrossLeg {
        account, commitment: after.commitment(), lamports: moves.lamports,
        asset: moves.asset, amount: moves.amount, shown,
    };
    Ok((after, next))
}

/// The program that checks one bound proof. The accounts of MASP and of PayWord pin it over different legs.
fn wrap_book() -> Result<&'static SemVmProgram, String> {
    static WRAP: Mutex<Option<&'static SemVmProgram>> = Mutex::new(None);
    load(&WRAP, "masp_wrap.semstate", |bytes| Ok(SemVmProgram::from_lean_state_book_bytes(bytes)?))
}

fn payword_account(terms: &PoolPayWordTerms) -> Result<PayWordAccount, String> {
    PayWordAccount::new(terms, wrap_book()?, &installed("payword_leg")?, installed("payword_wrap")?).map_err(super::why)
}

/// The key that an account which keeps channels has from its creation.
pub fn payword_vk(key: &ShieldedKey) -> Result<Root, String> {
    let terms = PoolPayWordTerms::new(key, &installed("pool5")?, &installed("payword")?).map_err(super::why)?;
    Ok(payword_account(&terms)?.vk())
}

/// Pass the resulting leg to AcrossInstances with op.salt() and zero fee.
/// Keep the returned view only after observing its commitment in the ledger.
pub fn payword(
    before: &View, key: &ShieldedKey, place: Place, op: &PayWordLegOp, runs: &[GlobalSpend], entropy: [u8; 32],
) -> Result<(View, AcrossLeg), String> {
    static BOOK: Mutex<Option<&'static SemVmProgram>> = Mutex::new(None);
    let c = PayWordLegCandidate::prepare(before, key, place, op, runs, &installed("pool5")?, &installed("payword")?).map_err(super::why)?;
    let book = load(&BOOK, "pool5_payword_leg.semstate", payword_leg_program_from_bytes)?;
    let leg = payword_account(&c.terms)?.leg(&c, book, entropy).map_err(super::why)?;
    across(c.place.key, c.after, c.moves, leg)
}

// The MASP proof itself is too large to share a closing with a batch. Pin
// both installed shapes and the original MASP terms in one marked bound key.
fn masp_registration(terms: &MaspTerms) -> Result<WrappedRegistration, String> {
    let wrapper = RvCfgWrapper::bound(wrap_book()?, installed("masp_leg")?, terms.commitment(), 0).map_err(super::why)?;
    Ok(wrapper.register(installed("masp_wrap")?, MaspLegCandidate::wrap_room(), LastOpening::ROOM))
}

/// The VK a D12 notes account must already carry. Never turn a legacy
/// account into a MASP as a side effect of submitting a transfer.
pub fn masp_vk(key: &ShieldedKey) -> Result<Root, String> {
    let terms = MaspTerms::small(key, &installed("pool5")?).map_err(super::why)?;
    Ok(masp_registration(&terms)?.vk())
}

/// Prove a private transfer on a bound MASP account. Both notes stay
/// inside the same pool. No public asset port is touched by Renew.
pub fn masp_renew(
    before: &View, key: &ShieldedKey, place: Place, salt: Root, spend: &panzk_zkvm::solana_squared::shielded_amm::Spend,
    runs: &[GlobalSpend], entropy: [u8; 32],
) -> Result<(View, AcrossLeg), String> {
    static BOOK: Mutex<Option<&'static SemVmProgram>> = Mutex::new(None);
    let c = MaspLegCandidate::prepare_small(before, key, place, MaspSpendOp::Renew { salt }, spend, runs, &installed("pool5")?).map_err(super::why)?;
    let book = load(&BOOK, "masp_leg.semstate", masp_leg_program_from_bytes)?;
    let registration = masp_registration(&c.terms)?;
    let inner = c.prove(book, entropy).map_err(super::why)?;
    let seed = blake3::derive_key("solana-squared.masp-wrap/v1", &entropy);
    let leg = registration.wrap_leg(registration.vk(), &inner, seed).map_err(super::why)?;
    across(c.place.key, c.after, c.moves, leg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
    use panzk_zkvm::solana_squared::{
        Account, evidence::Proof,
        shielded_amm::{Opening, Shielded},
        shielded_note::{Owned, Spending, note_asset, owner_of, renew_binding},
        step::{
            Auth, Batch, Ledger, StepLeg, Transaction, account, claims::Claim,
            closing::{Companion, ProgramPlan, ProgramRefusal}, fold, tx_of, wide,
        },
    };

    use panzk_zkvm::solana_squared::{shielded_amm::{Spend, spend_circuit}, shielded_note::words};

    fn local_spend(key: ShieldedKey) -> (Root, Root, Root, Shielded, Spend) {
        let (inst, acct, salt) = ([21; 4], [22; 4], [23; 4]);
        let (sk, guard) = ([1; 32], [2; 32]);
        let owner = owner_of(&sk, &guard);
        let asset = note_asset(7);
        let note = |amount, salt| DrgPool5Note::standard(asset, amount, owner, [salt; 24]);
        let owned = Owned { key: sk, guard, note: note(900, 1) };
        let other = DrgPool5Note::standard(note_asset(8), 900, owner, [5; 24]);
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert(other.commitment()).unwrap();
        let (at, _) = tree.insert(owned.note.commitment()).unwrap();
        let pool = Shielded::new(key, inst, acct, 0)
            .shield(vec![other, owned.note], 0, Opening { exits: vec![], keys: vec![acct] }, 1).unwrap().after;
        let paid = DrgPool5Note::standard(asset, 650, owner_of(&[3; 32], &[4; 32]), [2; 24]);
        let scope = pool.scope();
        let spend = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, [paid, note(250, 3), note(0, 4)], 0)
            .unwrap().prove_machine([31; 32]).unwrap();
        (inst, acct, salt, pool, spend)
    }

    /// Public output of wallet-wasm/tests/cycle_renew.rs. The prover job
    /// and the two wallets' secrets never cross this boundary.
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct WalletRenewal {
        version: u32,
        instance: String,
        account: String,
        leaves: [String; 2],
        records: [crate::wire::ShieldedRecordWire; 4],
        spend: String,
        after_root: String,
        start: Vec<u64>,
        state: Vec<u64>,
        public: Root,
        digest: Root,
        circuit: String,
    }

    impl WalletRenewal {
        fn restore(&self, key: ShieldedKey) -> (Root, Root, Root, Shielded, Spend) {
            assert_eq!(self.version, 1);
            // Match the independently chosen network and account in the wallet test.
            assert_eq!(self.instance, hex::encode([10; 32]));
            assert_eq!(self.account, hex::encode([0xc5; 32]));
            assert_eq!(self.circuit, hex::encode(spend_circuit().digest50()));
            let (inst, acct) = (words(&[10; 32]), words(&[0xc5; 32]));
            let leaves = self.leaves.each_ref().map(|s| crate::config::decode_hex_exact::<32>("leaf", s).unwrap());
            let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
            for leaf in leaves {
                tree.insert(leaf).unwrap();
            }
            let mut anchors = Shielded::new(key, inst, acct, 0).anchors().to_vec();
            anchors.push(tree.root());
            let pool = Shielded::restore(key, inst, acct, 0, &leaves, anchors, &[], 0).unwrap();
            let spend = Spend::from_bytes(&hex::decode(&self.spend).unwrap()).unwrap();
            assert_eq!(hex::encode(spend.to_bytes()), self.spend);
            assert_eq!(pool.note_root(), spend.anchor);
            let scope = pool.scope();
            let binding = renew_binding(&scope);
            spend.check_machine(&scope, (&[0; 32], 0), &binding).unwrap();
            let mut expected = spend.words(&scope, 0, &binding);
            expected.extend(words(&binding));
            assert_eq!(self.start, expected);
            expected[37..].fill(0);
            assert_eq!(self.state, expected);
            assert_eq!(self.public, words(&binding));

            // Independently replay the two digest domains in Sheetpan's
            // transition/prefix/work.rs over the checked words.
            let chain = |initial: Root, message: &[u64], domain: u64| {
                message.chunks(16).fold(initial, |previous, chunk| {
                    let mut block = [0; 25];
                    block[..4].copy_from_slice(&previous);
                    block[4..4 + chunk.len()].copy_from_slice(chunk);
                    block[4 + chunk.len()] ^= domain;
                    block[20] ^= 1 << 63;
                    dsig_field::keccak::keccak_p12(&mut block);
                    block[..4].try_into().unwrap()
                })
            };
            let leaf = chain([0; 4], &self.start, 0x1d);
            let message = [self.public.as_slice(), &self.state].concat();
            assert_eq!(self.digest, chain(leaf, &message, 0x1f));
            for (i, (record, cm)) in self.records.iter().zip(leaves.iter().chain(&spend.made)).enumerate() {
                assert_eq!(record.leaf_index, i as u64);
                assert!(record.sized());
                crate::book::recorded(Some(record), cm).unwrap();
            }
            for cm in spend.made {
                tree.insert(cm).unwrap();
            }
            assert_eq!(hex::encode(tree.root()), self.after_root);
            (inst, acct, [1, crate::book::RENEW_SALT, 0, 0], pool, spend)
        }
    }

    #[test]
    fn masp_renewal_binds_place_and_archive() {
        let key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
        let wallet = std::env::var_os("SSQ_RENEW_INPUT").map(|path| {
            serde_json::from_slice::<WalletRenewal>(&std::fs::read(path).unwrap()).unwrap()
        });
        let (inst, acct, salt, pool, spend) = match &wallet {
            Some(w) => w.restore(key),
            None => local_spend(key),
        };
        let place = Place { tx: tx_of(&salt, &[], std::iter::once(acct)), nonce: 1, slot: 2, key: acct, inst };
        let archived = pool.renewed(spend.clone(), salt, place.slot).unwrap();
        if let Some(w) = &wallet {
            assert_eq!(hex::encode(archived.after.note_root()), w.after_root);
            assert_eq!(archived.after.archived_note_count(), 5);
            assert_eq!(archived.after.archived_nullifier_count(), 2);
        }
        let (view, leg) = masp_renew(pool.view(), &key, place, salt, &spend, &archived.leg.routed, [32; 32]).unwrap();
        assert_eq!(view.commitment(), archived.after.commitment());
        let proof = leg.proof().unwrap();
        let Proof::Proven(call) = &proof else { panic!("expected a bound program") };
        let bytes = call.node_bytes();
        assert!(bytes.len() <= ProgramCall::MAX_BYTES && !call.requires_first());
        assert!(matches!(&leg.shown, AcrossProof::Proven(hex) if hex == &hex::encode(&bytes)));
        assert!(ProgramCall::from_node_bytes(&bytes[..bytes.len()-1]).is_err());
        let vk = masp_vk(&key).unwrap();
        let claim = |slot| Claim::Leg {
            tx: place.tx, key: acct, commitment: leg.commitment, moves: Moves::lamports(0),
            before: pool.commitment(), vk, nonce: place.nonce, slot,
        };
        call.check_node(&inst, &claim(place.slot)).unwrap();
        assert!(call.check_node(&inst, &claim(place.slot + 1)).is_err());
        let mut wrong_key = claim(place.slot);
        if let Claim::Leg { vk, .. } = &mut wrong_key { vk[0] ^= 1; }
        assert!(call.check_node(&inst, &wrong_key).is_err());
        assert!(call.check_node(&[24; 4], &claim(place.slot)).is_err());
        let terms = MaspTerms::small(&key, &installed("pool5").unwrap()).unwrap();
        let inner = installed("masp_leg").unwrap().digest();
        let registration = masp_registration(&terms).unwrap();
        let keys = crate::core::tree_keys().unwrap();
        for room in fold::ROOMS {
            let plan = ProgramPlan::new(&keys, room, 0).unwrap();
            let raw = plan.program(call, Companion::Raw).unwrap();
            assert_eq!(raw.program.arena_words, registration.shape().block_words());
            assert_eq!((raw.wire.min, raw.wire.max), (bytes.len(), bytes.len()));
            let reserved = ProgramPlan::new(&keys, room, 1).unwrap();
            assert!(matches!(reserved.program(call, Companion::Raw), Err(ProgramRefusal::Placement { .. })));
            assert_eq!(reserved.program(call, Companion::Closing).unwrap().program, raw.program);
        }
        let mut changed_terms = terms;
        changed_terms.pool5_desc[0] ^= 1;
        let mut swapped = registration.key().clone();
        swapped.shapes[0] = inner;
        let mut altered = registration.key().clone();
        altered.terms = terms.commitment();
        for bad in [terms.proven_key(inner).bound_vk(), swapped.bound_vk(), altered.bound_vk(), masp_registration(&changed_terms).unwrap().vk()] {
            let mut wrong = claim(place.slot);
            if let Claim::Leg { vk, .. } = &mut wrong { *vk = bad; }
            assert!(call.check_node(&inst, &wrong).is_err());
        }
        for i in 0..6 {
            let mut wrong = claim(place.slot);
            let Claim::Leg { before, commitment, key, nonce, tx, moves, .. } = &mut wrong else { unreachable!() };
            match i {
                0 => before[0] ^= 1,
                1 => commitment[0] ^= 1,
                2 => key[0] ^= 1,
                3 => *nonce += 1,
                4 => tx[0] ^= 1,
                _ => moves.lamports = 1,
            }
            assert!(call.check_node(&inst, &wrong).is_err());
        }
        assert!(archived.after.renewed(spend, salt, 3).is_err());

        // Let the ledger derive the claim. The span prover must consume it
        // through the ordinary transmitted-program path in lane 18.
        let mut notes = account(&vk, &pool.commitment());
        let Account::Vk(v) = &mut notes else { unreachable!() };
        v.nonce = place.nonce;
        let mut ledger = Ledger::genesis(vec![(acct, notes)], &[]).unwrap();
        ledger.slot = place.slot;
        let mut batch = Batch::new(inst, &ledger);
        let moves = Moves { lamports: leg.lamports, asset: leg.asset, amount: leg.amount };
        let update = StepLeg { key: leg.account, commitment: leg.commitment, moves, auth: Auth::Claimed };
        batch.transaction(&Transaction { salt, legs: vec![update], ..Transaction::default() }).unwrap();
        let tape = batch.proving_tape();
        assert_eq!(tape.claims, [claim(place.slot)]);
        let updated = batch.ledger().get(&acct).unwrap().as_vk().unwrap();
        assert_eq!((updated.commitment, updated.nonce), (wide(&view.commitment()), place.nonce + 1));
        let span = crate::core::prove_span(&tape, crate::core::SPAN_ROOM, &[(0, &proof)], false).unwrap();
        span.holds().unwrap();
        assert_eq!((span.statement().pre_root, span.statement().settled_root), (ledger.root(), batch.ledger().root()));
        assert!(span.claims.is_empty());
        assert_eq!(span.statement().outs[1..5], [0; 4]);
        if let Some(w) = wallet {
            eprintln!("wallet renewal closed: notes={} ledger={:?} cycle step digest={:?}",
                w.after_root, span.statement().settled_root, w.digest);
        }
    }
}
