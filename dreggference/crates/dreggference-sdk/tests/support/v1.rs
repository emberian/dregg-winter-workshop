//! Signed v1 packet and compute accounting for staged proofs and frozen keys.
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use litesvm::LiteSVM;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[derive(Debug, Default)]
pub struct Cost {
    pub packets: usize,
    pub bytes: usize,
    pub max_bytes: usize,
    pub cu: u64,
    pub peak: u64,
}

impl Cost {
    pub fn send(&mut self, svm: &mut LiteSVM, writer: &Keypair, ixs: &[Instruction]) -> u64 {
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
        let cu = svm
            .send_transaction(tx)
            .unwrap_or_else(|e| panic!("packet {} failed: {e:?}", self.packets))
            .compute_units_consumed;
        self.packets += 1;
        self.bytes += bytes;
        self.max_bytes = self.max_bytes.max(bytes);
        self.cu += cu;
        self.peak = self.peak.max(cu);
        cu
    }
}
