// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private note leaves a frozen vault (Lean `PanZk.Zkvm.ShieldedFrozenExit`): its owner's proof is checked by the slab verifier's program, the vault reads the settled state in a run, and pays.
//!
//! All of it is under the payer's key, which need not be the owner's: the proof says who is paid. An attempt that stopped is made again with the same proof or another: a run is begun anew, and what the
//! verifier has of a proof is gone on with.

use dsig_solana_wire::note_out;
use panzk_zkvm::solana_squared::frozen_escape::{EscapeItem, Item};
use panzk_zkvm::solana_squared::shielded_amm::{Leaving, Shielded};

use super::*;
use crate::l1_shown::SlabCheck;

/// Bytes of a run's item that a transaction has room for.
const INLINE: usize = 3_000;

/// A note that leaves, and what shows the vault that it may.
pub struct NoteOut<'a> {
    pub leaving: &'a Leaving,
    /// The verifier's program, which the account's key names.
    pub verifier: Address,
    /// The account's key ([`panzk_zkvm::solana_squared::shielded_amm::Shielded::key_shown`]), its record in the settled state, and its address.
    pub key: &'a [u8],
    pub record: &'a [u8],
    pub account: &'a Address,
    /// That neither nullifier is among the spent ones.
    pub unspent: &'a [Vec<u8>],
}

impl NetworkManifest {
    /// What the vault is shown of the ledger name (ledger_name::instance).
    /// The browser saves these same bytes before the network goes away.
    pub(crate) fn note_ledger_name(&self) -> Result<Vec<u8>, String> {
        let keys = self.execution.keys()?;
        let keys = [&[keys.len() as u8][..], keys.as_flattened()].concat();
        let of = self.step_chain()?;
        // As in let_cross, the step chain names the Solana chain by digest.
        // Its program commitments are part of the name checked by OPEN.
        let mut world = panzk_zkvm::solana_squared::evidence::World::default();
        if let Some(chain) = self.solana_chain()? {
            world.chains.insert(chain.digest(), chain);
        }
        let parts = of.shown(&world).ok_or("a ledger of programs that are not here")?;
        Ok([keys, parts].concat())
    }
}

/// Only the public statement, proof and paths travel to the verifier and vault.
struct Withdrawal<'a> {
    op: u8,
    opening: Vec<u8>,
    account: Address,
    marks: [Address; 2],
    to: Address,
    check: SlabCheck,
    items: &'a [Vec<u8>],
}

/// Re-read the opening with the vault reader before paying for a proof
/// check. A server can omit a receipt, but cannot pick the frozen root.
#[allow(clippy::too_many_arguments)]
fn leg_withdrawal<'a>(
    payer: &Address, vault: &Address, state: &[u8], inbox: u64, inst: &Root,
    notes: &Shielded, record: &[u8], x: EscapeItem, items: &'a [Vec<u8>],
) -> Result<Withdrawal<'a>, String> {
    let Item::Leg { escrow, clear } = x.item else { return Err("expected a waiting escrow".into()) };
    let opening = [&x.to[..], &x.amount.to_le_bytes(), &escrow, &clear.to_bytes(), &notes.key_shown(), record].concat();
    let mut run = note_out::NoteOut::open_leg(&HostKeccak256, payer, vault, state, inbox, inst, &opening)
        .map_err(|e| format!("not an opening of the frozen account: {e:?}"))?;
    for item in items {
        run.items(item).map_err(|e| format!("not a waiting escrow in this account: {e:?}"))?;
    }
    if !run.whole() || x.proof.batch_count != 1 || run.statement != x.proof.statements_root || run.vk != x.proof.vk_digest || run.tier > u64::from(x.proof.security_tier) {
        return Err("the proof is not for this frozen order".into());
    }
    Ok(Withdrawal {
        op: note_out::OPEN_LEG, opening, account: run.account, marks: run.nfs, to: run.to,
        check: SlabCheck { verifier: run.verifier, proof: x.proof }, items,
    })
}

impl<R: L1Rpc> VaultClient<R> {
    /// A waiting order leaves a vault that reads the account itself.
    pub(crate) fn pay_flow_leg(&self, m: &NetworkManifest, vault: &L1VaultSnapshot, notes: &Shielded, record: &[u8], item: EscapeItem) -> Result<u64, String> {
        if !vault.frozen || m.custody.is_some() {
            return Err("expected a frozen vault that checks the account itself".into());
        }
        let pieces = notes.escape_items(&item)?;
        let leg = leg_withdrawal(
            self.payer()?.pubkey().as_array(), &self.vault_address, &vault.state, vault.inbox, &m.step_chain()?.instance(), notes, record, item, &pieces,
        )?;
        self.pay_note_or_leg(m, leg)
    }

    /// Have the frozen vault pay a note.
    pub fn pay_note(&self, m: &NetworkManifest, n: &NoteOut<'_>) -> Result<u64, String> {
        let x = n.leaving;
        self.pay_note_or_leg(m, Withdrawal {
            op: note_out::OPEN, opening: [&x.shown()[..], n.key, n.record].concat(), account: *n.account, marks: x.nullifiers, to: x.to,
            check: SlabCheck { verifier: n.verifier, proof: x.proof.clone() }, items: n.unspent,
        })
    }

    /// Both kinds of claim use the same port, mark accounts and atomic OUT.
    fn pay_note_or_leg(&self, m: &NetworkManifest, n: Withdrawal<'_>) -> Result<u64, String> {
        let payer = self.payer()?;
        let mut units = 0;
        let marks = n.marks.map(|nf| self.pda(&[note_out::MARK_SEED, &self.vault_address, &n.account, &nf]));
        if self.rpc.heads(&marks, 0)?.iter().any(Option::is_some) {
            return Err("this item has left the vault already".into());
        }
        let stage = self.check_proof(&n.check)?;

        let salt: [u8; 8] = n.marks[0][..8].try_into().expect("8 bytes");
        let run = self.pda(&[note_out::RUN_SEED, &self.vault_address, payer.pubkey().as_ref(), &salt]);
        let close = || self.send(&[self.ix(vec![signer(payer), rw(run)], vec![note_out::CLOSE])], &[payer], CALL_UNITS);
        if self.rpc.heads(&[run], 0)?.iter().any(Option::is_some) {
            units += close()?;
        }
        let begun = [&[n.op][..], &salt, &m.note_ledger_name()?, &n.opening].concat();
        units += self.send(&[self.ix(vec![signer(payer), ro(self.vault()), rw(run), ro(SYSTEM)], begun)], &[payer], HEAVY_UNITS).map_err(|e| format!("the vault does not begin with this note: {e}"))?;
        for (i, item) in n.items.iter().enumerate() {
            let own = vec![signer(payer), rw(run)];
            let read = if item.len() <= INLINE {
                self.send(&[self.ix(own, [&[note_out::ITEMS, 0][..], item].concat())], &[payer], HEAVY_UNITS)
            } else {
                self.with_written(item, |held| self.send(&[self.ix([own, vec![ro(held)]].concat(), [&[note_out::ITEMS][..], &brought_from(0, item.len())].concat())], &[payer], HEAVY_UNITS))
            };
            units += read.map_err(|e| format!("the vault does not take part {i} of the settled state of the notes: {e}"))?;
        }
        let accounts = vec![
            signer(payer), rw(self.vault()), ro(run), rw(self.pda(&[vault::WENT_SEED, &self.vault_address, &n.account])), rw(Pubkey::new_from_array(n.to)), rw(marks[0]), rw(marks[1]), ro(SYSTEM),
            ro(Pubkey::new_from_array(n.check.verifier)), rw(stage),
        ];
        units += self.send(&[self.ix(accounts, vec![note_out::OUT])], &[payer], CALL_UNITS).map_err(|e| format!("the vault does not pay this note: {e}"))?;
        // It is paid. What is left is the rent of the run.
        Ok(units + close().unwrap_or(0))
    }
}

/// Exercise the client's OPEN_LEG bytes with the per-leg key and an actual
/// owner proof. Start at the frozen root, independently of how it cleared.
#[test]
fn frozen_flow_opening_is_bound_to_the_account_owner_and_recipient() {
    use dsig_solana_wire::ledger_run::bytes;
    use dsig_solana_wire::prover::verify_solana_slab_host;
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSide},
        flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap},
        frozen_escape::leg_key,
        shielded_note::{ShieldedKey, WayOut, note_asset, owner_of},
        step::{self, Batch, Ledger, short},
    };
    let (inst, pool, account) = ([1; 4], [4; 4], [5, 6, 7, 8]);
    let key = ShieldedKey {
        asset: 7, pool: wide(&pool), slack: [4096; 2], floor: 1_000, epoch_slots: 2,
        out: Some(WayOut::by([81; 32], 1).for_legs()),
    };
    let owner = |n| owner_of(&[n; 32], &[n ^ 0xff; 32]);
    let mut notes = Shielded::new(key, inst, account, 0);
    let ladder = FlowLadder { base: 1_000, step: 100, size: 4_096 };
    let spec = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 2, limit_tick: 50 };
    let collateral_per_lot = ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let cap = KeeperFillCap {
        venue_id: bytes(&pool), spec, collateral_per_lot, amount: 2 * collateral_per_lot + 5,
        owner: owner(12), salt: [10; 24],
        to: FlowPayee { money_owner: owner(10), goods_owner: owner(11), salt: [72; 24] },
    };
    let escrow = cap.escrow(&note_asset(NATIVE), &note_asset(7)).commitment();
    let clear = FlowClear::new(&ladder, 60, 100, GRAINS).unwrap();
    notes.restore_pending([(escrow, clear), ([22; 32], clear)].into());
    let a = step::account(&short(&key.digest()), &notes.commitment());
    let genesis = Ledger::genesis(vec![(account, a)], &[]).unwrap();
    let mut batch = Batch::new(inst, &genesis);
    batch.deposit(account, 9_000_000).unwrap();
    let last = batch.ledger();
    let record = last.escape(&account, 0).unwrap();
    let state = wide(&last.root());
    let to = [14; 32];
    assert!(notes.escape_leg(&cap, (&[11; 32], &[245; 32]), &to, 1, [7; 32]).is_err());
    let x = notes.escape_leg(&cap, (&[10; 32], &[245; 32]), &to, 1, [8; 32]).unwrap();
    assert_eq!(x.amount, 512 * 7_000);
    let pieces = notes.escape_items(&x).unwrap();
    let open = |x, state: &[u8], count| {
        leg_withdrawal(&[1; 32], &[2; 32], state, last.inbox, &inst, &notes, &record[1..], x, &pieces[..count])
    };
    let out = open(x.clone(), &state, 2).unwrap();
    assert_eq!((out.op, out.account, out.to), (note_out::OPEN_LEG, bytes(&account), to));
    assert_eq!(out.marks, note_out::leg_ids(&HostKeccak256, &escrow));
    assert_eq!(out.check.verifier, [81; 32]);
    assert_eq!(out.check.proof.vk_digest, leg_key().1);
    verify_solana_slab_host(&leg_key().0, &out.check.proof).unwrap();
    assert_eq!(out.opening.len(), note_out::LEG + note_out::KEY + record.len() - 1);
    assert_eq!(&out.opening[40..72], &escrow);
    assert_eq!(&out.opening[72..note_out::LEG], &clear.to_bytes());
    assert!(open(x.clone(), &state, 1).is_err());
    assert!(open(x.clone(), &[0; 50], 2).is_err());
    assert!(open(EscapeItem { to: [15; 32], ..x.clone() }, &state, 2).is_err());
    let wrong = Item::Leg { escrow, clear: FlowClear { price: clear.price + 1, ..clear } };
    assert!(open(EscapeItem { item: wrong, ..x }, &state, 2).is_err());
}

/// Read the bytes a browser saves with the vault's own OPEN reader.
#[test]
fn direct_note_ledger_name_includes_the_configured_programs() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::ProgramEntry;
    use dsig_solana_wire::{claim_run::Reader, ledger_name};
    use panzk_zkvm::solana_squared::evidence::World;

    let dir = tempfile::tempdir().unwrap();
    let elf = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"))
        .expect("scripts/emit-all panzk/crossing-counter-sbf");
    for programs in [vec![], vec![ProgramEntry { address_hex: hex::encode([0xc0; 32]), elf_hex: hex::encode(elf) }]] {
        let has_program = !programs.is_empty();
        let mut m = generate_cluster_configs(&KeygenOptions {
            execution: L1ExecutionKind::in_room("open"),
            program_id: Some([97; 32]),
            programs,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join(if has_program { "counter" } else { "plain" }))
        }).unwrap().manifest;
        let of = m.step_chain().unwrap();
        assert_eq!(of.solana.is_some(), has_program);
        let escape = &m.cipherclerk_network_json().unwrap()["escape"];
        assert_eq!(escape["direct"], true);
        let named = hex::decode(escape["named"].as_str().unwrap()).unwrap();
        let vault = m.vault_address().unwrap();
        let execution = execution_name(&m).unwrap();
        let namespace = m.namespace().unwrap();
        let mut reader = Reader(&named);
        assert_eq!(ledger_name::instance(&HostKeccak256, &vault, &execution, &namespace, &mut reader).unwrap(), of.instance());
        assert!(reader.0.is_empty());
        if has_program {
            assert!(of.shown(&World::default()).is_none());
            m.programs.clear();
            assert!(m.note_ledger_name().is_err());
            assert!(m.as_named().unwrap()["escape"].is_null());
        } else {
            let keys = m.execution.keys().unwrap();
            assert_eq!(named, [&[keys.len() as u8][..], keys.as_flattened(), &of.shown(&World::default()).unwrap()].concat());
        }
    }
}
