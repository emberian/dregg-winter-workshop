//! EVM → Solana exact-value JSP2 orders. Callers must independently
//! authenticate the origin escrow, its scope, terms and open state before
//! spending SOL. The program enforces the destination half of the order.
use super::{
    profile, system_program, zk_ix, AccountMeta, Address, HostKeccak256, Instruction, RowVault,
};
use dreggference_wire::interchain::CrossChainCoReceiptTerms;
use dsig_solana_wire::row_order::{Order, EXPIRE, FILL, MAGIC};
pub use dsig_solana_wire::row_order::{Outcome, EXPIRED, FILLED};

impl RowVault {
    /// One immutable account for both mutually exclusive terminal states.
    pub fn outcome(&self, terms: &CrossChainCoReceiptTerms) -> Address {
        Address::find_program_address(&[MAGIC, &terms.intent_id()], &self.verifier).0
    }

    /// Sign with the solver funding the entire deposit and its rent. A
    /// concurrent append can change `first`, in which case refresh history
    /// and check for a competing outcome before rebuilding this packet.
    /// The recovery invoice becomes public, including the owner and salt.
    pub fn fill_order(
        &self,
        payer: Address,
        first: u64,
        terms: &CrossChainCoReceiptTerms,
        invoice: &[u8],
        payee: [u8; 20],
    ) -> Option<Instruction> {
        if payee == [0; 20] {
            return None;
        }
        let terms_bytes = terms.encode();
        let order = Order::parse(&HostKeccak256, &terms_bytes, &self.scope())?;
        order.deposit(
            &HostKeccak256,
            &self.genesis,
            profile(self.schedule),
            invoice,
        )?;
        let mut accounts = vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(self.address(), false),
            AccountMeta::new(self.record(first), false),
        ];
        let mut data = self.order_data(FILL, &terms_bytes);
        data.extend_from_slice(invoice);
        data.extend_from_slice(&payee);
        self.order_accounts(&mut accounts, terms);
        Some(zk_ix(&self.verifier, accounts, data))
    }

    /// Seal the absence of a fill strictly after expiry. This never needs
    /// the recipient's invoice or even a previously initialized vault.
    pub fn expire_order(
        &self,
        payer: Address,
        terms: &CrossChainCoReceiptTerms,
    ) -> Option<Instruction> {
        let terms_bytes = terms.encode();
        Order::parse(&HostKeccak256, &terms_bytes, &self.scope())?;
        let mut accounts = vec![AccountMeta::new(payer, true)];
        self.order_accounts(&mut accounts, terms);
        Some(zk_ix(
            &self.verifier,
            accounts,
            self.order_data(EXPIRE, &terms_bytes),
        ))
    }

    fn order_data(&self, op: u8, terms: &[u8]) -> Vec<u8> {
        let mut data = vec![op];
        data.extend_from_slice(&self.genesis);
        data.push(profile(self.schedule));
        data.extend_from_slice(terms);
        data
    }

    fn order_accounts(&self, accounts: &mut Vec<AccountMeta>, terms: &CrossChainCoReceiptTerms) {
        accounts.push(AccountMeta::new_readonly(system_program::ID, false));
        accounts.push(AccountMeta::new(self.outcome(terms), false));
    }

    /// Read from an independently authenticated bank. Failure to read a
    /// canonical terminal record is never evidence of a refundable order.
    pub fn read_outcome(
        &self,
        terms: &CrossChainCoReceiptTerms,
        mut read: impl FnMut(Address) -> Option<(Address, Vec<u8>)>,
    ) -> Option<Outcome> {
        let terms_bytes = terms.encode();
        let order = Order::parse(&HostKeccak256, &terms_bytes, &self.scope())?;
        let (owner, data) = read(self.outcome(terms))?;
        if owner != self.verifier {
            return None;
        }
        Outcome::decode(&order, &data)
    }
}
