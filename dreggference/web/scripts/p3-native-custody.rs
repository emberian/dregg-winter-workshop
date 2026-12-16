// This method is compiled inside the custody module in an isolated browser
// build. It has no callback, trace export, entropy fallback or legacy prover.
impl WasmPool5Vault {
    pub fn prove_evm_direct(
        &self,
        mut witness: dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmWitness,
        entropy: &[u8; 32],
    ) -> Result<Vec<u8>, String> {
        self.fill_evm_credentials(&mut witness);
        let (statement, _, trace) = witness
            .build_quarter_trace()
            .map_err(|e| format!("{e:?}"))?;
        if trace.len() != 6176 {
            return Err("Unexpected Pool5 witness length".into());
        }
        let public: [u8; 352] = statement.fields().concat().try_into().unwrap();
        for (&word, expected) in trace.iter().zip(statement.public_words()) {
            if word != expected {
                return Err("Unexpected public word".into());
            }
        }
        let proof = crate::p3_native::prove(&trace, &public, entropy)
            .map_err(|error| {
                if error.starts_with("mask rank check refused this packet:") {
                    "Local disclosure check declined this proof"
                } else {
                    "Direct Plonky3 generation failed"
                }
            })?;
        if proof.is_empty() {
            return Err("Empty direct proof".into());
        }
        let mut packet = Vec::with_capacity(404 + proof.len());
        let digest = statement.vault_spend_digest();
        packet.extend_from_slice(&352u32.to_le_bytes());
        packet.extend_from_slice(&public);
        packet.extend_from_slice(&32u32.to_le_bytes());
        packet.extend_from_slice(&digest);
        packet.extend_from_slice(&((proof.len() + 8) as u32).to_le_bytes());
        packet.extend_from_slice(crate::p3_native::ENVELOPE);
        packet.extend_from_slice(&proof);
        Ok(packet)
    }
}
