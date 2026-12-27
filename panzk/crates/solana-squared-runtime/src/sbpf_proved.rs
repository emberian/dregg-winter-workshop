// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deployed programs and signed execution witnesses for a Solana² ledger.
//! The chain name covers the relocated text, version, entry and entire read-only image.
//! The witness supplies inputs. Execution and account changes are checked independently.

pub(crate) use panzk_zkvm::sbpf_zk_exec::elf::{load, load_image};

mod checksum;
mod svmrun;
pub use svmrun::Run;
mod execwit;
#[cfg(test)]
mod tests_runtime;
#[cfg(all(test, feature = "litesvm-backend", feature = "last-proof"))]
mod tests_settle;
pub use execwit::{Block, ExecutedTx, PostedExecution};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_spl_and_invalid_images() {
        let token = include_bytes!("../../../../solana-lift/programs/spl_token.so");
        let program = load(token).expect("load the deployed legacy token program");
        assert_eq!(program.text_vaddr(), 0x1_0000_0120);
        assert_eq!(&token[48..52], &[0; 4]);
        let mut bad = token.to_vec();
        bad[48..52].copy_from_slice(&4u32.to_le_bytes());
        assert!(load(&bad).is_err());
        assert!(load(&token[..60]).is_err());
        assert!(load(&[]).is_err());
        assert!(std::sync::Arc::ptr_eq(program.sparse_image(), program.sparse_image()));
    }

    #[test]
    fn v3_program_keeps_its_chain_digest() {
        use dsig_binfield::BinZkProfile;
        use panzk_zkvm::{
            sbpf_zk_exec::cpi::{Program, Programs, RENT, Reserved},
            solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID as SPL,
            solana_squared::evidence::Chain,
        };
        let elf = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"
        ))
        .expect("emit panzk/crossing-counter-sbf");
        let old = Program::from_elf(&elf).expect("legacy strict_elf loader");
        let new = load(&elf).expect("runtime ELF loader");
        assert_eq!(old.text_vaddr(), 0x1_0000_0000);
        assert_eq!(new.text_vaddr(), 0x1_0000_0000);
        let chain = |prog| Chain {
            id: [0x42; 50],
            assets: Default::default(),
            bridged: Default::default(),
            programs: Programs { deployed: vec![([0xc0; 32], prog)], token: SPL, reserved: Reserved::runtime(), rent: RENT },
            profile: BinZkProfile::Everyday80,
        };
        assert_eq!(chain(new).digest(), chain(old).digest(), "v3 program must keep its chain digest");
    }
}
