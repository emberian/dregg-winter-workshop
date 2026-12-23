//! Signed v1 packet and compute accounting for staged proofs and frozen keys.
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use litesvm::LiteSVM;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[derive(Debug, Default, Clone, Copy)]
pub struct Cost {
    pub packets: usize,
    pub bytes: usize,
    pub max_bytes: usize,
    pub cu: u64,
    pub peak: u64,
    pub fees: u64,
}

impl Cost {
    pub fn send(&mut self, svm: &mut LiteSVM, writer: &Keypair, ixs: &[Instruction]) -> u64 {
        self.send_meta(svm, writer, ixs).compute_units_consumed
    }

    pub fn send_meta(
        &mut self,
        svm: &mut LiteSVM,
        writer: &Keypair,
        ixs: &[Instruction],
    ) -> litesvm::types::TransactionMetadata {
        svm.expire_blockhash();
        let tx = build_zk_tx_v1(
            ixs,
            &writer.pubkey(),
            &[writer],
            svm.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap();
        let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
        assert!(bytes <= 4096);
        let meta = svm
            .send_transaction(tx)
            .unwrap_or_else(|e| panic!("packet {} failed: {e:?}", self.packets));
        // With a verifier built with `--features meter-log`, each sub-step's price beside its cost (`meter::METER`).
        if std::env::var_os("SVM_LOGS").is_some() {
            meta.logs.iter().for_each(|l| println!("{l}"));
        }
        let cu = meta.compute_units_consumed;
        self.fees += meta.fee;
        self.packets += 1;
        self.bytes += bytes;
        self.max_bytes = self.max_bytes.max(bytes);
        self.cu += cu;
        self.peak = self.peak.max(cu);
        meta
    }
}

impl std::ops::AddAssign for Cost {
    fn add_assign(&mut self, rhs: Self) {
        self.packets += rhs.packets;
        self.bytes += rhs.bytes;
        self.cu += rhs.cu;
        self.fees += rhs.fees;
        self.max_bytes = self.max_bytes.max(rhs.max_bytes);
        self.peak = self.peak.max(rhs.peak);
    }
}
