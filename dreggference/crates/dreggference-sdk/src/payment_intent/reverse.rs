//! Restart a funded ETH → JSP2 payment without the invoice decryption key,
//! billing agent, directory or solver. The wallet still needs its private
//! payment book and a trustworthy reader of the selected chains.
use super::*;

/// One coherent read at an authenticated origin block for the saved intent.
/// The caller authenticates the chain, code, block and finality. Read
/// crossChainEscrows and refundDeadlines at the vault and pin at the adapter.
#[derive(Clone, Copy)]
pub struct ReverseObservation<'a> {
    pub intent: Word,
    pub origin: ChainDomain,
    pub adapter: [u8; 20],
    pub timestamp: u64,
    pub escrow: &'a [u8],
    pub deadline: u64,
    pub pin: Word,
}

/// Never authorizes funding. Use the returned payment's exact terms throughout.
#[derive(Debug, PartialEq, Eq)]
pub enum ReverseAction {
    /// Check the canonical outcome PDA first. An existing outcome needs
    /// relay, not another deposit. The original quote may have disappeared.
    /// The deposit invoice is public on fill; keep it private before then.
    CheckDestination {
        invoice: [u8; 169],
    },
    /// Inclusive deadline. A successful challenge can still change the result.
    WaitThrough(u64),
    /// Permissionless, zero-value call. Reobserve before reporting repayment.
    Collect {
        adapter: [u8; 20],
        calldata: Vec<u8>,
    },
    Paid,
    Refunded,
}

impl PaymentBook {
    pub fn resume_reverse(
        &self,
        invoice: Word,
        vault: RowVault,
        read: ReverseObservation<'_>,
    ) -> Result<(AuthorizedPayment, ReverseAction), Error> {
        let payment = self.lookup(invoice)?.ok_or(Error::Unknown)?;
        let t = payment.terms();
        if read.intent != t.intent_id()
            || !matches!(read.origin, ChainDomain::Evm { .. })
            || read.origin.pool_scope() != t.origin_chain_scope
            || read.adapter != payment.wrapper
        {
            return Err(Error::WrongOrigin);
        }
        if vault.scope() != t.target_chain_scope {
            return Err(Error::WrongInvoice);
        }
        let collect = || ReverseAction::Collect {
            adapter: payment.wrapper,
            calldata: collect_calldata(t),
        };
        let action = match self.observe_escrow(invoice, read.escrow, read.deadline, read.pin) {
            Err(Error::AwaitingCollection) => collect(),
            Err(e) => return Err(e),
            Ok(view) => match view.escrows[&t.intent_id()].1 {
                EscrowLifecycle::Open => ReverseAction::CheckDestination {
                    invoice: *self.restore_invoice(vault, &payment)?.row_invoice(),
                },
                EscrowLifecycle::RefundRequested {
                    requested_at,
                    challenge_deadline,
                } => {
                    if read.timestamp < requested_at {
                        return Err(Error::WrongEscrow);
                    } else if read.timestamp <= challenge_deadline {
                        ReverseAction::WaitThrough(challenge_deadline)
                    } else {
                        collect()
                    }
                }
                EscrowLifecycle::SettledToSolver => ReverseAction::Paid,
                EscrowLifecycle::RefundedToMaker => ReverseAction::Refunded,
                EscrowLifecycle::SettledOpenSolana { .. } => return Err(Error::WrongEscrow),
            },
        };
        let current = self.lookup(invoice)?.ok_or(Error::Unknown)?;
        if current.terminal().is_some()
            && !matches!(action, ReverseAction::Paid | ReverseAction::Refunded)
        {
            return Err(Error::Conflict);
        }
        Ok((current, action))
    }
}

// ReverseOrigin.collect takes a static ABI tuple. Integers are left-padded,
// the trailing bytes16 of the bus commitment is right-padded.
fn collect_calldata(t: &Terms) -> Vec<u8> {
    fn integer<const N: usize>(bytes: [u8; N]) -> Word {
        let mut word = [0; 32];
        word[32 - N..].copy_from_slice(&bytes);
        word
    }
    let signature = b"collect((bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32))";
    let selector = HostKeccak256.keccak256_slices(&[signature]);
    let mut out = selector[..4].to_vec();
    for word in [
        t.origin_chain_scope,
        t.target_chain_scope,
        t.origin_nullifier,
        t.sell_asset,
        integer(t.sell_amount.to_be_bytes()),
        t.buy_asset,
        integer(t.min_buy_amount.to_be_bytes()),
        t.receive_precommit,
        t.owner_root,
        t.target_proceeds_cm,
        integer(t.expiry_timestamp.to_be_bytes()),
    ] {
        out.extend_from_slice(&word);
    }
    out.extend_from_slice(&t.drglink_bus_commit48);
    out.extend_from_slice(&[0; 16]);
    out.extend_from_slice(&t.nonce);
    out
}
