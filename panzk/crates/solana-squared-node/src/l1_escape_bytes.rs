// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rent a temporary account in the program that reads a frozen opening.
use super::*;
use dsig_solana_wire::escape_item as item;

impl<R: L1Rpc> VaultClient<R> {
    /// Pass the buffer and its slice descriptor to the instruction that reads the opening.
    /// Rent goes back even on a rejected opening. A retry with the same salt rewrites every piece.
    pub fn with_escape_bytes(&self, program: Pubkey, salt: u64, bytes: &[u8], call: impl FnOnce(Pubkey, Vec<u8>) -> Result<u64, String>) -> Result<u64, String> {
        if bytes.is_empty() || bytes.len() > item::MAX_OPENING {
            return Err(format!("a frozen opening has {} bytes, the buffer takes 1 to {}", bytes.len(), item::MAX_OPENING));
        }
        let payer = self.payer()?;
        let buffer = Pubkey::find_program_address(&[item::BUFFER_SEED, payer.pubkey().as_ref(), &salt.to_le_bytes()], &program).0;
        let send = |size, off, data: &[u8]| {
            let accounts = vec![signer(payer), rw(buffer), ro(SYSTEM)];
            self.send(&[Instruction { program_id: program, accounts, data: item::buffer_data(salt, size, off, data) }], &[payer], CALL_UNITS)
        };
        let size = bytes.len() as u32;
        let result = (|| {
            let mut units = 0;
            for (i, part) in bytes.chunks(900).enumerate() {
                units += send(size, (900 * i) as u32, part)?;
            }
            Ok(units + call(buffer, item::buffered(size))?)
        })();
        let closed = send(0, 0, &[]);
        match (result, closed) {
            (Err(e), _) => Err(e),
            (Ok(n), Ok(m)) => Ok(n + m),
            (Ok(n), Err(e)) => {
                eprintln!("opening accepted, but rent remains in {buffer} (salt {salt}) after the close failed: {e}");
                Ok(n)
            }
        }
    }
}
