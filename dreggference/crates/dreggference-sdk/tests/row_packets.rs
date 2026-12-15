// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Transport only. A signed stage write does not imply the verifier accepts the proof format.
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, ix_zk_freeze_stage, ix_zk_init_stage_with_tier, ixs_zk_grow_stage_packed,
    ixs_zk_write_stage, zk_stage_pda, SOLANA_V1_TX_MAX_BYTES,
};
use dreggference_wire::anon_pool::{
    ZK_MAX_CHUNK_V1, ZK_RECEIPT_TIER_STANDARD128, ZK_STAGE_PAYLOAD_OFF_S128,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_message::{Hash, VersionedMessage};
use solana_signer::Signer;

#[test]
fn row_stage_packets() {
    let writer = Keypair::new();
    let payer = writer.pubkey();
    let [program, vk] = [1, 2].map(|x| Address::new_from_array([x; 32]));
    let packet_size = |ixs: &[_]| {
        let tx = build_zk_tx_v1(ixs, &payer, &[&writer], Hash::default(), Some(1_400_000)).unwrap();
        assert!(matches!(tx.message, VersionedMessage::V1(_)));
        assert_eq!(tx.signatures.len(), 1);
        let bytes = tx.message.serialize().len() + tx.signatures[0].as_ref().len();
        assert!(bytes <= SOLANA_V1_TX_MAX_BYTES);
        bytes
    };
    // Rust depth-16 fixture seed 25, then its EVM-only expansion.
    for (size, count) in [(94_376, 25), (87_008, 23), (87_008 + 2_240 + 16_448, 28)] {
        let salt = [count as u8; 32];
        let stage = zk_stage_pda(&program, &payer, &salt);
        let mut setup = vec![ix_zk_init_stage_with_tier(
            &program,
            &payer,
            &vk,
            &salt,
            &[7; 32],
            ZK_RECEIPT_TIER_STANDARD128,
            size as u32,
        )];
        // Model a stage with no extra scratch tail. Both init and the first
        // write contribute one resize step before the first payload copy.
        let steps = (ZK_STAGE_PAYLOAD_OFF_S128 + ZK_MAX_CHUNK_V1).div_ceil(10_240) - 2;
        let mut batches = ixs_zk_grow_stage_packed(&program, &payer, &stage, steps);
        assert_eq!(batches.len(), 1);
        setup.extend(batches.pop().unwrap());

        assert!((1 + steps + count) * 10_240 >= ZK_STAGE_PAYLOAD_OFF_S128 + size);
        let mut writes = ixs_zk_write_stage(&program, &payer, &stage, &vec![0; size]);
        assert_eq!(writes.len(), count);
        // Move the slack to the front to carry init + grow in the first
        // packet. Keep payload order and regenerate contiguous offsets.
        let sizes: Vec<_> = writes.iter().map(|ix| ix.data.len() - 5).rev().collect();
        let proof: Vec<_> = (0..size).map(|i| i as u8).collect();
        let mut start = 0;
        for (write, len) in writes.iter_mut().zip(sizes) {
            write.data.truncate(1);
            write.data.extend_from_slice(&(start as u32).to_le_bytes());
            write.data.extend_from_slice(&proof[start..start + len]);
            start += len;
        }
        let mut first = 0;
        let mut offset = 0;
        let mut peak = 0;
        let mut last = 0;
        for (i, write) in writes.drain(..).enumerate() {
            assert_eq!(
                u32::from_le_bytes(write.data[1..5].try_into().unwrap()) as usize,
                offset
            );
            let end = offset + write.data.len() - 5;
            assert_eq!(&write.data[5..], &proof[offset..end]);
            offset = end;
            let mut ixs = std::mem::take(&mut setup);
            ixs.push(write);
            // Only legal if the account has reached full size, including scratch tail.
            if i + 1 == count {
                ixs.push(ix_zk_freeze_stage(&program, &payer, &vk, &stage));
            }
            last = packet_size(&ixs);
            if i == 0 {
                first = last;
            }
            peak = peak.max(last);
        }
        assert_eq!(offset, size);
        println!("payload={size} first_with_setup={first} writes={count} peak={peak} last_with_freeze={last}");
    }
}
