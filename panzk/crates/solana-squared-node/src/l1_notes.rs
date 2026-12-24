// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private note leaves a frozen vault (Lean `PanZk.Zkvm.ShieldedFrozenExit`): its owner's proof is checked by the slab verifier's program, the vault reads the settled state in a run, and pays.
//!
//! All of it is under the payer's key, which need not be the owner's: the proof says who is paid. An attempt that stopped is made again with the same proof or another: a run is begun anew, and what the
//! verifier has of a proof is gone on with.

use dsig_solana_wire::note_out;
use panzk_zkvm::solana_squared::shielded_amm::Leaving;

use super::*;
use crate::l1_shown::SlabCheck;

/// Bytes of a run's item that a transaction has room for.
const INLINE: usize = 3_000;

/// A note that leaves, and what shows the vault that it may.
pub struct NoteOut<'a> {
    pub leaving: &'a Leaving,
    /// The verifier's program, which the account's key names.
    pub verifier: Address,
    /// The account's key ([`panzk_zkvm::solana_squared::shielded_amm::Shielded::key_shown`]), its record in the settled state, and its place there.
    pub key: &'a [u8],
    pub record: &'a [u8],
    pub place: u32,
    /// That neither nullifier is among the spent ones.
    pub unspent: &'a [Vec<u8>],
}

/// What the vault of `m` is shown of its ledger's name (`dsig_solana_wire::ledger_name::instance`).
fn named(m: &NetworkManifest) -> Result<Vec<u8>, String> {
    let keys = match &m.execution {
        crate::config::L1ExecutionKind::L1ZkProof { room } => {
            let digest = room.split_once(':').ok_or("a manifest that does not name its sealed key")?.1;
            [&[1][..], &crate::config::decode_hex_exact::<32>("execution.room key digest", digest)?].concat()
        }
        _ => vec![0],
    };
    let parts = m.step_chain()?.shown(&panzk_zkvm::solana_squared::evidence::World::default()).ok_or("a ledger of programs that are not here")?;
    Ok([keys, parts].concat())
}

impl<R: L1Rpc> VaultClient<R> {
    /// Have the frozen vault pay a note: the compute units it took.
    pub fn pay_note(&self, m: &NetworkManifest, n: &NoteOut<'_>) -> Result<u64, String> {
        let (payer, x) = (self.payer()?, n.leaving);
        let mut units = 0;
        let place = n.place.to_le_bytes();
        let marks = x.nullifiers.map(|nf| self.pda(&[note_out::MARK_SEED, &self.vault_address, &place, &nf]));
        if self.rpc.heads(&marks, 0)?.iter().any(Option::is_some) {
            return Err("this note has left the vault already".into());
        }
        let stage = self.check_proof(&SlabCheck { verifier: n.verifier, proof: x.proof.clone() })?;

        let salt: [u8; 8] = x.nullifiers[0][..8].try_into().expect("8 bytes");
        let run = self.pda(&[note_out::RUN_SEED, &self.vault_address, payer.pubkey().as_ref(), &salt]);
        let close = || self.send(&[self.ix(vec![signer(payer), rw(run)], vec![note_out::CLOSE])], &[payer], CALL_UNITS);
        if self.rpc.heads(&[run], 0)?.iter().any(Option::is_some) {
            units += close()?;
        }
        let begun = [&[note_out::OPEN][..], &salt, &named(m)?, &x.shown(), n.key, n.record].concat();
        units += self.send(&[self.ix(vec![signer(payer), ro(self.vault()), rw(run), ro(SYSTEM)], begun)], &[payer], HEAVY_UNITS).map_err(|e| format!("the vault does not begin with this note: {e}"))?;
        for (i, item) in n.unspent.iter().enumerate() {
            let own = vec![signer(payer), rw(run)];
            let read = if item.len() <= INLINE {
                self.send(&[self.ix(own, [&[note_out::ITEMS, 0][..], item].concat())], &[payer], HEAVY_UNITS)
            } else {
                self.with_written(item, |held| self.send(&[self.ix([own, vec![ro(held)]].concat(), [&[note_out::ITEMS][..], &brought_from(0, item.len())].concat())], &[payer], HEAVY_UNITS))
            };
            units += read.map_err(|e| format!("the vault does not take part {i} of the settled state of the notes: {e}"))?;
        }
        let accounts = vec![
            signer(payer), rw(self.vault()), ro(run), rw(self.pda(&[vault::WENT_SEED, &self.vault_address, &place])), rw(Pubkey::new_from_array(x.to)), rw(marks[0]), rw(marks[1]), ro(SYSTEM),
            ro(Pubkey::new_from_array(n.verifier)), rw(stage),
        ];
        units += self.send(&[self.ix(accounts, vec![note_out::OUT])], &[payer], CALL_UNITS).map_err(|e| format!("the vault does not pay this note: {e}"))?;
        // It is paid. What is left is the rent of the run.
        Ok(units + close().unwrap_or(0))
    }
}
