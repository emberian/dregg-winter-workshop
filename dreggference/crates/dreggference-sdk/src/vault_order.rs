// SPDX-License-Identifier: AGPL-3.0-or-later
//! An order from an EVM chain, filled by a deposit in a SolanaSquared vault: the instructions, and the read of its record.
//!
//! The program looks at the destination half only ([`dsig_solana_wire::vault_order`]). Who spends SOL first checks on its own node of the
//! other chain that the order's escrow is funded and final ([`crate::payment_intent::solver`]).
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use dsig_solana_wire::{
    bridge_vault::{DEPOSIT_SEED, VAULT_SEED, VAULT_SPACE, V_DEPOSITS, V_FROZEN},
    keccak::HostKeccak256,
    vault_order::{scope, Order, EXPIRE, FILL, MAGIC},
};
pub use dsig_solana_wire::vault_order::{Invoice, Outcome, EXPIRED, FILLED, INVOICE};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// A vault, by the program that keeps it and the cluster it is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderVault {
    pub program: Address,
    pub genesis: [u8; 32],
    pub vault: Address,
}

impl OrderVault {
    /// The vault's name in an order's terms.
    pub fn scope(&self) -> [u8; 32] {
        scope(
            &HostKeccak256,
            self.program.as_array(),
            &self.genesis,
            self.vault.as_array(),
        )
    }

    /// Whether the program reads these terms as an order for this vault.
    pub fn takes(&self, terms: &Terms) -> bool {
        Order::parse(&HostKeccak256, &terms.encode(), &self.scope()).is_some()
    }

    /// The one account of an order, whichever way it ends.
    pub fn outcome(&self, terms: &Terms) -> Address {
        Address::find_program_address(&[MAGIC, &terms.intent_id()], &self.program).0
    }

    /// The record of the vault's deposit number `index`.
    pub fn deposit_record(&self, index: u64) -> Address {
        Address::find_program_address(
            &[DEPOSIT_SEED, self.vault.as_ref(), &index.to_le_bytes()],
            &self.program,
        )
        .0
    }

    /// The number of the vault's next deposit, from its account in an authenticated bank. None for another account, and for a frozen
    /// vault, which takes no deposit.
    pub fn next_deposit(&self, owner: Address, data: &[u8]) -> Option<u64> {
        (owner == self.program
            && data.len() == VAULT_SPACE
            && data.starts_with(VAULT_SEED)
            && data[V_FROZEN] == 0)
            .then(|| u64::from_le_bytes(data[V_DEPOSITS..V_DEPOSITS + 8].try_into().unwrap()))
    }

    /// Fill the order. `payer` signs, and pays the deposit and the rent of two records; that of the deposit's comes back when a batch
    /// has taken it in. Another deposit may take the number `index` first: then look for the order's record, and build this again.
    /// The invoice becomes public.
    pub fn fill_order(
        &self,
        payer: Address,
        index: u64,
        terms: &Terms,
        invoice: &[u8; INVOICE],
        payee: [u8; 20],
    ) -> Option<Instruction> {
        let bytes = terms.encode();
        Order::parse(&HostKeccak256, &bytes, &self.scope())?.deposit(&HostKeccak256, invoice)?;
        (payee != [0; 20]).then(|| Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(self.vault, false),
                AccountMeta::new(self.deposit_record(index), false),
                AccountMeta::new_readonly(system_program::ID, false),
                AccountMeta::new(self.outcome(terms), false),
            ],
            data: [&[FILL], &self.genesis[..], &bytes, invoice, &payee].concat(),
        })
    }

    /// Have the program record, strictly after the order's time, that nobody filled it. Anybody may, at a frozen vault too, and
    /// without the invoice.
    pub fn expire_order(&self, payer: Address, terms: &Terms) -> Option<Instruction> {
        self.takes(terms).then(|| Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(payer, true),
                AccountMeta::new_readonly(self.vault, false),
                AccountMeta::new_readonly(system_program::ID, false),
                AccountMeta::new(self.outcome(terms), false),
            ],
            data: [&[EXPIRE], &self.genesis[..], &terms.encode()].concat(),
        })
    }

    /// The order's record, from an authenticated bank. That none was read says nothing about the order.
    pub fn read_outcome(
        &self,
        terms: &Terms,
        mut read: impl FnMut(Address) -> Option<(Address, Vec<u8>)>,
    ) -> Option<Outcome> {
        let bytes = terms.encode();
        let order = Order::parse(&HostKeccak256, &bytes, &self.scope())?;
        let (owner, data) = read(self.outcome(terms))?;
        (owner == self.program)
            .then(|| Outcome::decode(&order, &data))
            .flatten()
    }
}
