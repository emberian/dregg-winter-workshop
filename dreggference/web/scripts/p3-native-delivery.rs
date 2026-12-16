// Only included in the isolated DirectP3Lab wallet. The SDK codec and
// custody routines are shared with the host implementation.
impl WasmPool5Vault {
    pub fn discover_evm_notes(
        &self,
        scope: &[u8; 32],
        memo: &[u8],
    ) -> Result<Vec<(usize, dreggference_wire::pool5_joinsplit_evm::EvmNote)>, String> {
        use dreggference_wire::pool5_joinsplit_evm::{EVM_NOTE_TAG, EvmNote};
        let records = crate::uniform_memo::open_uniform_memo(&self.custody, memo)
            .map_err(|_| "Invalid EVM memo")?;
        let mut notes = Vec::new();
        for record in records {
            let raw = Zeroizing::new(record.preimage);
            if record.pool_scope != *scope || &raw[..7] != EVM_NOTE_TAG {
                continue;
            }
            let note = EvmNote {
                asset: raw[7..39].try_into().unwrap(),
                amount: u128::from_be_bytes(raw[39..55].try_into().unwrap()),
                owner_root: raw[55..87].try_into().unwrap(),
                app_tag: raw[87..119].try_into().unwrap(),
                salt: raw[119..].try_into().unwrap(),
            };
            if note.amount > 0 && note.is_standard() && note.owner_root == self.owner_root() {
                notes.push((record.slot, note));
            }
        }
        Ok(notes)
    }
}

impl WasmPool5Vault {
    // Applied locally to an already discovered note. The caller supplies
    // the whole public spent set, never a wallet-specific RPC query.
    pub fn evm_note_spent(
        &self,
        scope: &[u8; 32],
        commitment: &[u8; 32],
        index: u64,
        spent: &[u8],
    ) -> Result<bool, String> {
        if index >= 1u64 << 32 || spent.len() % 32 != 0 {
            return Err("Invalid EVM spend history".into());
        }
        let nf = Zeroizing::new(pool5_nullifier(
            self.custody.sk_spend(),
            commitment,
            index,
            scope,
        ));
        Ok(spent
            .chunks_exact(32)
            .fold(false, |found, word| found | (word == nf.as_slice())))
    }
}
