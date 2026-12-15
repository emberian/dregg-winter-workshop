//! Local funded settlement shared by the proof and game demonstrations.
//!
//! A trusted sponsor checks the application evidence and controls the escrow
//! key. The System Program atomically transfers the quote and assigns the
//! remaining rent floor to a receipt commitment. Even a fresh transfer signed
//! by the old key cannot debit that account again. No RPC or persistent state.
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_system_interface::instruction as system;
use solana_transaction::Transaction;

struct Award {
    escrow: Keypair,
    obligation: [u8; 32],
    amount: u64,
    paid: Option<([u8; 32], Address)>,
}

enum Source<'a> {
    Sponsor,
    Escrow,
    Recipient(&'a Keypair),
}

pub struct ArtifactBounty {
    svm: LiteSVM,
    sponsor: Keypair,
    awards: Vec<Award>,
    active: usize,
    floor: u64,
    fees: u64,
    cu: u64,
    peak: u64,
    packets: Vec<u64>,
}

impl ArtifactBounty {
    pub fn fund(obligation: [u8; 32], amount: u64) -> Result<Self, String> {
        Self::fund_batch(&[(obligation, amount)])
    }

    /// Reserve each distinct obligation in its own escrow on a single ledger.
    /// Only the sponsor gets genesis funds. The first award is active.
    pub fn fund_batch(quotes: &[([u8; 32], u64)]) -> Result<Self, String> {
        // The legacy message indexes every escrow, sponsor and system program with u8.
        if quotes.is_empty() || quotes.len() > 254 {
            return Err("invalid quote count".into());
        }
        let mut svm = LiteSVM::new();
        let floor = svm.minimum_balance_for_rent_exemption(0);
        let sponsor = Keypair::new();
        let mut budget = 2_000_000u64;
        let mut instructions = vec![];
        let mut awards: Vec<Award> = vec![];
        for &(obligation, amount) in quotes {
            if awards.iter().any(|a| a.obligation == obligation) {
                return Err("duplicate funded obligation".into());
            }
            if amount < floor {
                return Err("quote cannot fund a fresh recipient account".into());
            }
            let escrow = Keypair::new();
            let capital = amount.checked_add(floor).ok_or("quote overflow")?;
            budget = budget.checked_add(capital).ok_or("budget overflow")?;
            instructions.push(system::transfer(
                &sponsor.pubkey(),
                &escrow.pubkey(),
                capital,
            ));
            awards.push(Award {
                escrow,
                obligation,
                amount,
                paid: None,
            });
        }
        svm.airdrop(&sponsor.pubkey(), budget)
            .map_err(|e| format!("fund sponsor: {e:?}"))?;
        let mut b = Self {
            svm,
            sponsor,
            awards,
            active: 0,
            floor,
            fees: 0,
            cu: 0,
            peak: 0,
            packets: Vec::new(),
        };
        b.send(&instructions, Source::Sponsor)?;
        Ok(b)
    }

    /// Select a previously funded quote. Switching never resets its receipt.
    pub fn select(&mut self, obligation: [u8; 32]) -> Result<(), String> {
        self.active = self
            .awards
            .iter()
            .position(|a| a.obligation == obligation)
            .ok_or("unknown bounty obligation")?;
        Ok(())
    }

    fn send(&mut self, instructions: &[Instruction], source: Source<'_>) -> Result<(), String> {
        let mut signers = vec![&self.sponsor];
        match source {
            Source::Sponsor => (),
            Source::Escrow => signers.push(&self.awards[self.active].escrow),
            Source::Recipient(winner) => signers.push(winner),
        }
        let tx = Transaction::new_signed_with_payer(
            instructions,
            Some(&self.sponsor.pubkey()),
            &signers,
            self.svm.latest_blockhash(),
        );
        let bytes = bincode::serialized_size(&tx).map_err(|e| e.to_string())?;
        if bytes > 1232 {
            return Err("funding exceeds one legacy Solana packet".into());
        }
        let meta = self
            .svm
            .send_transaction(tx)
            .map_err(|e| format!("bounty transaction: {e:?}"))?;
        self.packets.push(bytes);
        self.fees += meta.fee;
        self.cu += meta.compute_units_consumed;
        self.peak = self.peak.max(meta.compute_units_consumed);
        Ok(())
    }

    /// Caller supplies a verified request, never an identity derived solely
    /// from courier metadata. The receipt identifies the winning realization.
    pub fn pay(
        &mut self,
        verified_obligation: [u8; 32],
        receipt: [u8; 32],
        winner: Address,
    ) -> Result<(), String> {
        let award = &self.awards[self.active];
        if award.obligation != verified_obligation {
            return Err("wrong bounty obligation".into());
        }
        if award.paid.is_some() {
            return Err("bounty already paid".into());
        }
        let from = award.escrow.pubkey();
        if self.awards.iter().any(|a| winner == a.escrow.pubkey())
            || winner == self.sponsor.pubkey()
            || winner == Address::default()
        {
            return Err("invalid recipient".into());
        }
        let amount = award.amount;
        let record = Address::from(<[u8; 32]>::from(
            Sha256::new()
                .chain_update(b"Dregg/artifact-award/v1")
                .chain_update(from.as_ref())
                .chain_update(award.obligation)
                .chain_update(receipt)
                .chain_update(winner.as_ref())
                .chain_update(amount.to_le_bytes())
                .finalize(),
        ));
        let before = self.balance(winner);
        let after = before.checked_add(amount).ok_or("recipient overflow")?;
        self.send(
            &[
                system::transfer(&from, &winner, amount),
                system::assign(&from, &record),
            ],
            Source::Escrow,
        )?;
        self.awards[self.active].paid = Some((receipt, winner));
        if self.svm.get_account(&from).map(|a| (a.owner, a.lamports)) != Some((record, self.floor))
            || self.balance(winner) != after
        {
            return Err("award/account mismatch".into());
        }
        Ok(())
    }

    /// An independent recipient signature moves exactly the award, with the
    /// sponsor paying the network fee. The destination starts with no funds.
    pub fn respend(&mut self, winner: &Keypair, destination: Address) -> Result<(), String> {
        let from = winner.pubkey();
        let amount = self.awards[self.active].amount;
        if self.paid().map(|(_, key)| key) != Some(from) || self.balance(destination) != 0 {
            return Err("wrong winner or nonempty destination".into());
        }
        let after = self
            .balance(from)
            .checked_sub(amount)
            .ok_or("award spent")?;
        self.send(
            &[system::transfer(&from, &destination, amount)],
            Source::Recipient(winner),
        )?;
        if self.balance(from) != after || self.balance(destination) != amount {
            return Err("recipient transfer mismatch".into());
        }
        Ok(())
    }

    pub fn balance(&self, who: Address) -> u64 {
        self.svm.get_balance(&who).unwrap_or(0)
    }
    pub fn remaining(&self) -> u64 {
        self.balance(self.awards[self.active].escrow.pubkey())
            .saturating_sub(self.floor)
    }
    pub fn paid(&self) -> Option<([u8; 32], Address)> {
        self.awards[self.active].paid
    }
    pub fn fees(&self) -> u64 {
        self.fees
    }
    pub fn cu(&self) -> u64 {
        self.cu
    }
    pub fn peak_cu(&self) -> u64 {
        self.peak
    }
    /// Successful signed legacy transactions, excluding genesis funding.
    pub fn packet_bytes(&self) -> &[u64] {
        &self.packets
    }
    pub fn retained_rent(&self) -> u64 {
        self.floor * self.awards.len() as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_obligation_cannot_receive_two_escrows() {
        let quote = ([4; 32], 1_000_000);
        assert!(ArtifactBounty::fund_batch(&[quote, quote]).is_err());
    }

    #[test]
    fn funded_bounty_assigns_escrow_and_winner_can_spend() {
        let mut b = ArtifactBounty::fund([4; 32], 1_000_000).unwrap();
        let winner = Keypair::new();
        let other = Keypair::new();
        assert!(b.pay([5; 32], [1; 32], winner.pubkey()).is_err());
        assert_eq!(b.remaining(), 1_000_000);
        b.pay([4; 32], [1; 32], winner.pubkey()).unwrap();
        assert_eq!(b.remaining(), 0);
        assert!(b.pay([4; 32], [2; 32], other.pubkey()).is_err());
        assert!(b.respend(&other, winner.pubkey()).is_err());
        b.respend(&winner, other.pubkey()).unwrap();
        assert_eq!(b.balance(other.pubkey()), 1_000_000);
        // The chain assignment, independently of the process-local cache,
        // prevents even the old escrow signer from paying again after refill.
        let from = b.awards[0].escrow.pubkey();
        b.send(
            &[system::transfer(&b.sponsor.pubkey(), &from, 1_000_000)],
            Source::Sponsor,
        )
        .unwrap();
        let fresh = system::transfer(&from, &other.pubkey(), 1_000_000);
        assert!(b.send(&[fresh], Source::Escrow).is_err());
        assert_eq!(b.balance(other.pubkey()), 1_000_000);
        assert_eq!(b.balance(from), b.floor + 1_000_000);
    }
}
