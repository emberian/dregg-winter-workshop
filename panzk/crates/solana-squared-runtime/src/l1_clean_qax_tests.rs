// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real stake pool, a QAx quorum outside Solana and a checked receipt on LiteSVM.
use super::*;
use crate::anchor::{AnchorVote, SeatQAxSigner, batch_seal, qax_anchor_payload};
use crate::book::{DeskState, Env, PublicPart, assemble};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use crate::wal::{ReplayState, Wal};
use dsig_agg::qax;
use dsig_binfield::{BinTarget, Destination};
use dsig_solana_wire::{field::Ext3, ssqbdec1::Circuit};
use panzk_zkvm::solana_squared::slot_encrypt::{L1WindowKeys, l1_window_key_hash};
use sha2::{Digest as _, Sha256};

// Two batches per epoch, one leaf per batch. Keep the full q128 chains.
const PARAMS: Params = Params { height: 1, keys_per_slot: 1, epoch_slots: 2, ..qax::q128(qax::Hash::Keccak256) };
const KINDS: Kinds = Kinds { zero_bit: 0 };

fn keys(n: usize, seed: u8) -> Vec<SeatQAxSigner> {
    (0..n).map(|i| SeatQAxSigner::from_seed(PARAMS, KINDS, i as u32, &[seed; 32])).collect()
}

/// The first `count` seats sign, each once and through its own log.
fn votes(dir: &Path, signers: &[SeatQAxSigner], seal: &finality::AnchorSeal, count: usize) -> Vec<AnchorVote> {
    signers
        .iter()
        .take(count)
        .enumerate()
        .map(|(i, signer)| {
            let (mut wal, records) = Wal::open(dir.join(format!("seat-{i}.wal"))).unwrap();
            signer.sign_once(&mut wal, &mut ReplayState::from_records(&records), i as u16, seal).unwrap()
        })
        .collect()
}

fn certify(roster: &AnchorRoster, seal: &finality::AnchorSeal, votes: &[AnchorVote]) -> SealWire {
    let cert = WitnessSeal::assemble_auto(seal, roster, Some((PARAMS, KINDS)), votes).unwrap();
    assert!(finality::quorum(cert.signed_stake(), cert.active_stake()));
    let wire = SealWire::of(&cert).unwrap();
    assert!(wire.is_qax() && wire.l1_anchor_signers().unwrap().is_none());
    wire
}

/// A certificate that the proof system accepts for at least two thirds, whatever the node's own strict rule says of it.
fn certificate_of(roster: &AnchorRoster, seal: &finality::AnchorSeal, votes: &[AnchorVote]) -> SealWire {
    let table = roster.qax_roster().unwrap();
    let raw: Vec<_> = votes
        .iter()
        .map(|v| match v {
            AnchorVote::QAx { seat, sig } => (usize::from(*seat), sig.clone()),
            _ => unreachable!("a QAx seat"),
        })
        .collect();
    let (stmt, sigs) = qax::collect(PARAMS, KINDS, &table, seal.log_seq, QAX_ANCHOR_KIND, &qax_anchor_payload(seal), &raw, 2, 3).unwrap();
    let proof = qax::prove_certificate(&stmt, &table, &sigs, BinTarget::Common128, Destination::Chain).unwrap();
    let signed_stake = u64::try_from(table.tally(&stmt.bits).0).unwrap();
    SealWire::of(&WitnessSeal::QAx { stmt, proof, signed_stake, active_stake: roster.active_stake() }).unwrap()
}

// Test registration for the three successive inbox prefixes. The QAx proof
// is checked by the node. The external circuit checks the handover schedule
// and all four words of the rotation, not the full ledger transition.
pub(crate) fn handover_circuit(update: Address) -> Circuit {
    let mut m = [[Ext3::ZERO; 256]; 4];
    let public = |i: usize| 4 * (2 * i + 1);
    // w is a bit. In characteristic two (to + 1)(to + 3) = 3w forces
    // 0, 1, 0 on the three prefixes 1, 2, 3.
    for row in &mut m[..3] {
        row[0] = Ext3::ONE;
    }
    m[0][public(30) + 1] = Ext3::ONE;
    m[1][public(30) + 1] = Ext3::ONE;
    m[2][public(30) + 1] = Ext3([2, 0, 0]);
    m[2][1] = Ext3([3, 0, 0]);
    m[3][1] = Ext3([3, 0, 0]);
    // Pack two public base-field words per extension-field equality.
    for j in 0..2 {
        m[2][public(12 + 2 * j) + 2 + j] = Ext3::ONE;
        m[2][public(13 + 2 * j) + 2 + j] = Ext3([0, 1, 0]);
        m[2][2 + j] = Ext3([u64_at(&update, 16 * j).unwrap(), u64_at(&update, 16 * j + 8).unwrap(), 0]);
    }
    Circuit(m)
}

/// The vault's own program refuses at check `check`, and nothing of the vault moves.
pub(super) fn refused(l: &InMemoryLiteSvmL1, ix: Instruction, check: u32) {
    let before = l.vault_data().unwrap();
    let err = l.send(&[ix], &[l.payer().unwrap()], HEAVY_UNITS).unwrap_err();
    // Stm.refusal returns check + 1.
    assert!(err.contains(&format!("Custom({})", check + 1)), "{err}");
    assert_eq!(l.vault_data().unwrap(), before);
}

#[test]
fn qax_128_unequal_stake_clean_settle_atomic_rotation() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x38; 32]),
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room("open"),
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let mut m = made.manifest;
    let voters: Vec<_> = std::iter::once(load_solana_keypair(made.keys_dir.join("operator.key")).unwrap())
        .chain((1..128).map(|i| Keypair::new_from_array([i; 32])))
        .collect();
    // 1 + 32 * 6 + 95 = 288. Seats 1..=32 hold 192, exactly two thirds, and seat 0 one more.
    let weights: Vec<u64> = (0..128).map(|i| if (1..=32).contains(&i) { 6 } else { 1 }).collect();
    let bond = m.min_bond;
    let signers = [keys(128, 7), keys(128, 8)];
    let [old, new] =
        [0, 1].map(|e| AnchorRoster::from_qax_stakes((0..128).map(|i| (voters[i].pubkey().to_bytes(), weights[i] * bond, signers[e][i].pubkey.clone()))));
    // The committee of epoch 1 is held by the vault as its table's own commitment.
    let next = QAxCommittee::direct(new, PARAMS, KINDS).unwrap();
    let epoch_key = |e| l1_window_key_hash(&L1WindowKeys {
        seed: [0x55; 32],
        epoch: e,
        threshold: 86,
        tickets_log2: 4,
        slabs_log2: 1,
        first_slab: 0,
        roots: (0..128u8).map(|i| [i.wrapping_add(1); 32]).collect(),
    });
    let rotation = Rotation { committee: next.root(), epoch_key_hash: epoch_key(1) };
    let update = HostKeccak256.keccak256_slices(&[b"SSQROT01", &next.root(), &rotation.epoch_key_hash]);
    assert_eq!(rotation.commitment(), update);
    let circuit = handover_circuit(update);
    let p = m.custody.as_mut().unwrap();
    p.batch_circuit = circuit.key_id(|b| Sha256::digest(b).into());
    p.escape_circuit = [0x63; 32];
    p.epoch_key_hash = epoch_key(0);
    let initial_key = p.epoch_key_hash;
    m.forced_windows = None;
    assert_ne!(initial_key, rotation.epoch_key_hash);

    // The committee of epoch 0 is held as the head of the stake pool's SSQROSTR chain. Genesis pins that
    // head. The first bond is made by bootstrap. The other 127 voters sign their registrations on stake.so.
    m.operator_vrf_hex = hex::encode(&signers[0][0].pubkey);
    let pool_root = old.seats.iter().fold([0; 32], |root, s| {
        vault::stake_roster_link_v3(&HostKeccak256, &root, &s.voter_ed25519, s.qax_key.as_deref().unwrap().try_into().unwrap(), s.stake)
    });
    assert_ne!(pool_root, old.roster_or_qax_root());
    m.qax_roster_root_hex = hex::encode(pool_root);
    assert_eq!(vault_program::has().collect::<Vec<_>>(), [1, 2, 3, 4, 5, 6, 7]);
    let verifier = vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    // No committee can be read from a pool that the table has not been bonded into.
    assert!(l.staked_qax_committee(old.clone(), PARAMS, KINDS).is_err());
    l.rpc.give_dregg(&m, &m.operator_pubkey().unwrap(), old.active_stake()).unwrap();
    for (s, voter) in old.seats.iter().zip(&voters).skip(1) {
        l.bond_for(s.stake, &dsig_solana_wire::claim_run::dg(s.qax_key.as_deref().unwrap()), voter).unwrap();
    }

    // The pool's head is tied to a table only when the table is exactly the bonds.
    let refuses = |table: AnchorRoster, why: &str| {
        let err = l.staked_qax_committee(table, PARAMS, KINDS).err().expect("a table that the bonds refuse");
        assert!(err.contains(why), "{err}");
    };
    let mut other_key = old.clone();
    other_key.seats[1].qax_key = Some(signers[1][1].pubkey.clone());
    refuses(other_key, "differs from the voter's bond");
    let mut reweighted = old.clone();
    reweighted.seats[1].stake += 1;
    reweighted.seats[2].stake -= 1;
    refuses(reweighted, "differs from the voter's bond");
    let mut stranger = old.clone();
    stranger.seats[127].voter_ed25519 = [0xee; 32];
    refuses(stranger, "unbonded QAx voter");
    // A table without one bonded voter has a smaller denominator, and would count 192 of 287 as a quorum.
    let mut left_out = old.clone();
    left_out.seats.pop();
    refuses(left_out, "leaves out bonded stake");
    let current = l.staked_qax_committee(old.clone(), PARAMS, KINDS).unwrap();
    assert_eq!(current.root(), pool_root);
    // The same table under its own commitment is another committee: the vault does not hold that root.
    let as_table = QAxCommittee::direct(old, PARAMS, KINDS).unwrap();
    assert_ne!(as_table.root(), pool_root);

    let mut env = Env::new(&m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let checked = |f: &Frame| {
        let mut witness = [Ext3::ZERO; 32];
        witness[0] = if f.rotation.is_some() { Ext3::ONE } else { Ext3::ZERO };
        let proof = l.prove_decider_settlement(f, &circuit, &witness).unwrap();
        let at = l.verify_external(&proof, vault::VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        let receipt = l.account(&at.into()).unwrap().unwrap();
        assert_eq!(receipt.data[136..392], f.bytes());
        at
    };
    let mut earlier: Option<(SealWire, Certified)> = None;
    for seq in 0..3 {
        let epoch = usize::from(seq == 2);
        let committee = if epoch == 0 { &current } else { &next };
        let before = l.head().unwrap();
        assert_eq!((before.batch, before.epoch, before.committee), (seq, epoch as u64, committee.root()));
        l.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
        if seq == 0 {
            l.warp_slots(before.force + 1).unwrap();
            assert!(l.head().unwrap().can_self_propose());
        }
        let entry = l.inbox_record(seq).unwrap().wire().to_entry().unwrap();
        let public = PublicPart {
            slot: seq + 1,
            inbox: seq,
            deposits: vec![entry.to_bytes().into()],
            prices: [1, 1, 1000],
            rotation: (seq == 1).then_some(rotation),
            ..PublicPart::default()
        };
        if seq == 0 {
            // A successor is named in the last batch of an epoch and nowhere else: no seat seals it, and no batch is made of it.
            let early = PublicPart { rotation: Some(rotation), ..public.clone() };
            assert!(crate::inputs::Inputs::read(&env, None, seq, &early.inputs()).err().unwrap().contains("epoch-closing"));
            assert!(assemble(&mut env, &state, &early, &[], false).err().unwrap().contains("epoch-closing"));
        }
        let batch = assemble(&mut env, &state, &public, &[], false).unwrap();
        // The batch takes the entry: a ledger that refused it would make a batch without it.
        assert_eq!((batch.inbox, batch.deposits.len(), batch.header.inbox), (seq, 1, seq + 1));
        batch.provable(&mut env, &public).unwrap();
        let seal = batch_seal(&l.vault_address, seq, &public.inputs()).unwrap();
        let signed = votes(dir.path(), &signers[epoch], &seal, 33);
        if seq == 0 {
            // Exactly two thirds is no quorum: not when the votes are counted, and not when a certificate
            // that the proof system accepts for two thirds is checked.
            assert_eq!(
                WitnessSeal::assemble_auto(&seal, committee.roster(), Some((PARAMS, KINDS)), &signed[1..]).unwrap_err(),
                crate::anchor::AnchorError::InsufficientStake { signed_stake: 192 * bond, active_stake: 288 * bond }
            );
            let exact = certificate_of(committee.roster(), &seal, &signed[1..]);
            assert!(matches!(exact, SealWire::QAx { signed_stake, active_stake, .. } if (signed_stake, active_stake) == (192 * bond, 288 * bond)));
            assert!(committee.verify(&exact, &seal).unwrap_err().contains("insufficient raw unmasked stake"));
            assert!(batch.certified(committee, &exact).is_err());
            // One more seat, and the same construction is a quorum.
            committee.verify(&certificate_of(committee.roster(), &seal, &signed), &seal).unwrap();
        }
        let wire = certify(committee.roster(), &seal, &signed);
        assert!(matches!(wire, SealWire::QAx { signed_stake, active_stake, .. }
            if signed_stake == 193 * bond && active_stake == 288 * bond));

        // No statement names the committee's successor without the committee's certificate on these inputs.
        if seq == 1 {
            assert!(batch.root_public_frame(&l, None).unwrap_err().contains("needs the certificate"));
            let unsigned = PublicPart { rotation: None, ..public.clone() };
            let other = batch_seal(&l.vault_address, seq, &unsigned.inputs()).unwrap();
            assert!(committee.verify(&wire, &other).is_err());
            assert!(committee.certify(&wire, &l.vault_address, seq, &unsigned.inputs()).is_err());
        }
        if let Some((wire_before, certified_before)) = &earlier {
            if epoch == 0 {
                // The certificate of batch 0 is of the same committee, and of other inputs.
                assert!(batch.certified(committee, wire_before).is_err());
                assert!(batch.root_public_frame(&l, Some(certified_before)).unwrap_err().contains("other inputs"));
            }
        }
        let mut claimed = wire.clone();
        if let SealWire::QAx { signed_stake, .. } = &mut claimed {
            *signed_stake += 1;
        }
        assert!(batch.certified(committee, &claimed).is_err());
        let mut cut = wire.clone();
        if let SealWire::QAx { qax_cert_hex, .. } = &mut cut {
            *qax_cert_hex = qax_cert_hex[..qax_cert_hex.len() - 1].into();
        }
        assert!(batch.certified(committee, &cut).is_err());
        if seq == 0 {
            // The certificate is good for the table. The vault holds the pool's head, not the table's commitment.
            let by_table = batch.certified(&as_table, &wire).unwrap();
            assert!(batch.root_public_frame(&l, Some(&by_table)).unwrap_err().contains("another committee"));
        }

        let certified = batch.certified(committee, &wire).unwrap();
        assert_eq!((certified.root(), certified.rotation()), (before.committee, public.rotation));
        let frame = batch.root_public_frame(&l, Some(&certified)).unwrap();
        // Past the force window a batch without a certificate names no committee. A certified one does.
        if seq == 0 {
            assert_eq!(batch.root_public_frame(&l, None).unwrap().statement.proved_committee_root, [0; 32]);
        }
        assert_eq!(frame.statement.proved_committee_root, before.committee);
        assert_eq!(frame.statement.next_committee_or_enc_update, if seq == 1 { update } else { [0; 32] });
        assert_eq!(frame.rotation, public.rotation);
        let at = checked(&frame);
        let ix = l.settlement_ix(at, &frame).unwrap();
        if seq == 1 {
            // One instruction of 65 bytes carries both successors, and the vault opens the receipt's commitment with them.
            assert_eq!(ix.data, [&[3][..], &next.root(), &rotation.epoch_key_hash].concat());
            assert_eq!(ix.data.len(), 65);
            for offset in [1, 33] {
                let mut bad = ix.clone();
                bad.data[offset] ^= 1;
                refused(&l, bad, 331);
            }
            // Neither does the receipt settle without them.
            let mut bare = ix.clone();
            bare.data.truncate(1);
            refused(&l, bare, 328);
        } else {
            assert_eq!(ix.data, [3]);
        }
        if seq == 2 {
            // The committee of epoch 0 has handed over. Its certificate makes no statement,
            let stale = Certified { root: pool_root, vault: l.vault_address, seal, rotation: None };
            assert!(batch.root_public_frame(&l, Some(&stale)).unwrap_err().contains("another committee"));
            // and a checked receipt that names it is refused by the vault. State, inbox, proof slot and all other words are the same.
            let mut stale = frame;
            stale.statement.proved_committee_root = pool_root;
            let old_receipt = checked(&stale);
            assert!(l.settle_receipt(old_receipt, &stale).is_err());
            let mut bad = ix.clone();
            bad.accounts[2].pubkey = old_receipt.into();
            refused(&l, bad, 319);
            l.close_receipt(old_receipt).unwrap();
        }
        if seq == 1 {
            l.settle_certified(&batch, committee, &wire).unwrap();
        } else {
            l.settle_receipt(at, &frame).unwrap();
        }
        // The settlement has one signature, of its payer, and no Ed25519 instruction beside it;
        // it atomically bundles OP_CLOSE_CONSUMED_INBOX ([5]) for the consumed inbox record beside OP_SETTLE and ComputeBudget.
        let tx = l.rpc.naming(&l.vault(), 1).unwrap().pop().unwrap();
        assert_eq!(tx.signatures.len(), 1);
        assert!(!tx.message.static_account_keys().contains(&ED25519));
        assert_eq!(tx.message.instructions().len(), 3);
        assert_eq!(tx.message.instructions()[0].data, ix.data);
        assert_eq!(tx.message.instructions()[1].data, [dsig_solana_wire::bridge_vault::OP_CLOSE_CONSUMED_INBOX]);
        assert!(l.account(&l.record(INBOX, seq)).unwrap().is_none());
        l.close_receipt(at).unwrap();
        let after = l.head().unwrap();
        assert_eq!((after.batch, after.consumed, after.state), (seq + 1, seq + 1, frame.statement.post_root));
        assert_eq!(
            (after.epoch, after.committee, after.epoch_key_hash),
            if seq == 0 { (0, pool_root, initial_key) } else { (1, next.root(), rotation.epoch_key_hash) }
        );
        earlier = Some((wire, certified));
        state = batch.after;
    }
}

#[test]
fn qax_1024_seats_use_the_full_stake_denominator() {
    let dir = tempfile::tempdir().unwrap();
    let signers = keys(1024, 9);
    let roster = AnchorRoster::from_qax_stakes(signers.iter().enumerate().map(|(i, s)| {
        let mut voter = [0; 32];
        voter[..8].copy_from_slice(&(i as u64 + 1).to_le_bytes());
        (voter, if i < 28 { 72 } else { 1 }, s.pubkey.clone())
    }));
    // 28 * 72 + 996 = 3012. The 28 heavy seats hold 2016, more than two thirds, and 27 of them 1944, less.
    let seal = batch_seal(&[4; 32], 0, &PublicPart { slot: 1, prices: [1, 1, 1000], ..PublicPart::default() }.inputs()).unwrap();
    let signed = votes(dir.path(), &signers, &seal, 28);
    assert!(WitnessSeal::assemble_auto(&seal, &roster, Some((PARAMS, KINDS)), &signed[..27]).is_err());
    let wire = certify(&roster, &seal, &signed);
    assert!(matches!(wire, SealWire::QAx { signed_stake: 2016, active_stake: 3012, .. }));
    // A voter or a key twice, a seat out of its place and a seat without stake are no committee.
    let broken = |f: &dyn Fn(&mut AnchorRoster)| {
        let mut r = roster.clone();
        f(&mut r);
        QAxCommittee::direct(r, PARAMS, KINDS).is_err()
    };
    assert!(broken(&|r| r.seats[5].voter_ed25519 = r.seats[4].voter_ed25519));
    assert!(broken(&|r| r.seats[5].qax_key = r.seats[4].qax_key.clone()));
    assert!(broken(&|r| r.seats[5].seat = 4));
    assert!(broken(&|r| r.seats[1000].stake = 0));
    assert!(broken(&|r| r.seats[5].qax_key = None));
    assert!(broken(&|r| r.seats[0].stake = u64::MAX));
    assert!(broken(&|r| r.others = 1));
    assert!(broken(&|r| r.seats.truncate(27)));
    let committee = QAxCommittee::direct(roster, PARAMS, KINDS).unwrap();
    assert_eq!(committee.root(), committee.roster().roster_or_qax_root());
    committee.verify(&wire, &seal).unwrap();
    // The certificate is of this committee alone: a table with one stake moved has another commitment.
    let mut moved = committee.roster().clone();
    moved.seats[0].stake -= 1;
    moved.seats[1000].stake += 1;
    assert!(QAxCommittee::direct(moved, PARAMS, KINDS).unwrap().verify(&wire, &seal).is_err());
}
