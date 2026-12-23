// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transport only. A signed stage write does not imply the verifier accepts the proof format.
use dreggference_sdk::pool_tab::{build_zk_tx_v1, zk_stage_packets_v1, SOLANA_V1_TX_MAX_BYTES};
use dreggference_wire::anon_pool::{
    ZK_MAX_CHUNK_V1, ZK_OP_FREEZE_STAGE, ZK_OP_INIT_STAGE, ZK_OP_VERIFY_CRANK, ZK_OP_WRITE_STAGE,
    ZK_RECEIPT_TIER, ZK_RECEIPT_TIER_STANDARD128,
};
use dsig_solana_wire::wire::{
    compact_head, stage_payload_off_for_tier, COMPACT_SHARED, COMPACT_SHARED_ROOMY, MAX_RESIZE_STEP,
    STAGE_COMPACT_HEAD,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_message::{Hash, VersionedMessage};
use solana_signer::Signer;

fn check(tier: u8, size: usize, tail: usize, crank: bool) -> Option<usize> {
    check_layout(tier, size, tail, crank, 0)
}

fn check_layout(tier: u8, size: usize, tail: usize, crank: bool, layout: u8) -> Option<usize> {
    use dreggference_sdk::pool_tab::compact::CompactPlan;
    let writer = Keypair::new();
    let payer = writer.pubkey();
    let [program, vk] = [1, 2].map(|x| Address::new_from_array([x; 32]));
    let proof: Vec<_> = (0..size).map(|i| i as u8).collect();
    let off = stage_payload_off_for_tier(tier)?;
    let (packets, full, prefix) = if layout == 0 {
        let packets = zk_stage_packets_v1(
            &program, &payer, &vk, &[3; 32], &[7; 32], tier, &proof, tail, u8::from(crank),
        )?;
        (packets, off + size + tail, size)
    } else {
        assert!(crank && tier == ZK_RECEIPT_TIER);
        let plan = CompactPlan::new(program, payer, vk, [3; 32], [7; 32], &proof, tail, layout)?;
        let full = off + size.max(compact_head(layout)? + tail);
        assert_eq!(plan.account_bytes(), full);
        (plan.prelude()?, full, STAGE_COMPACT_HEAD)
    };
    let mut allocated = 0;
    let mut offset = 0;
    let mut frozen = false;
    let mut cranked = false;
    let mut peak = 0;
    let mut first = 0;
    let mut last = 0;
    for (i, ixs) in packets.iter().enumerate() {
        let tx = build_zk_tx_v1(ixs, &payer, &[&writer], Hash::default(), Some(1_400_000)).unwrap();
        assert!(matches!(tx.message, VersionedMessage::V1(_)));
        assert_eq!(tx.signatures.len(), 1);
        last = tx.message.serialize().len() + tx.signatures[0].as_ref().len();
        assert!(last <= SOLANA_V1_TX_MAX_BYTES);
        if i == 0 {
            first = last;
        }
        peak = peak.max(last);
        for ix in ixs {
            match ix.data[0] {
                ZK_OP_INIT_STAGE => {
                    assert_eq!(allocated, 0);
                    assert_eq!(&ix.data[68..72], &(size as u32).to_le_bytes());
                    assert_eq!(ix.data.get(72).copied(), (layout != 0).then_some(layout));
                    allocated = MAX_RESIZE_STEP;
                }
                ZK_OP_WRITE_STAGE => {
                    assert!(!frozen && allocated != 0);
                    allocated = (allocated + MAX_RESIZE_STEP).min(full);
                    if ix.data.len() > 5 {
                        assert!(ix.data.len() - 5 <= ZK_MAX_CHUNK_V1);
                        assert_eq!(
                            u32::from_le_bytes(ix.data[1..5].try_into().unwrap()) as usize,
                            offset
                        );
                        let end = offset + ix.data.len() - 5;
                        assert!(allocated >= off + end);
                        assert_eq!(&ix.data[5..], &proof[offset..end]);
                        offset = end;
                    }
                }
                ZK_OP_FREEZE_STAGE => {
                    assert_eq!(allocated, full);
                    assert_eq!(offset, prefix);
                    assert!(!frozen);
                    frozen = true;
                }
                ZK_OP_VERIFY_CRANK => {
                    assert!(frozen && !cranked);
                    cranked = true;
                }
                _ => panic!("unexpected instruction"),
            }
        }
    }
    assert!(frozen);
    assert_eq!(cranked, crank);
    println!(
        "payload={size} tail={tail} crank={crank} first={first} packets={} peak={peak} last={last}",
        packets.len()
    );
    Some(packets.len())
}

#[test]
fn compact_prelude_grows_the_full_stage_before_freezing_only_the_prefix() {
    for layout in [COMPACT_SHARED, COMPACT_SHARED_ROOMY] {
        for tail in [85_680, 1_372_160] {
            check_layout(ZK_RECEIPT_TIER, 268_890, tail, true, layout).unwrap();
        }
    }
}

#[test]
fn packets_of_three_proof_sizes() {
    // Bytes of a proof, and the packets that carry it.
    for (size, count) in [(94_376, 25), (87_008, 23), (87_008 + 2_240 + 16_448, 28)] {
        for crank in [false, true] {
            assert_eq!(
                check(ZK_RECEIPT_TIER_STANDARD128, size, 0, crank),
                Some(count)
            );
        }
    }
}

#[test]
fn stage_boundaries_and_growth() {
    for tier in [ZK_RECEIPT_TIER, ZK_RECEIPT_TIER_STANDARD128] {
        for size in [64, 856, 857, 3_200, 3_799, 3_800, 3_801, 7_600, 87_400] {
            for tail in [0, 233_472, 1_372_160] {
                check(tier, size, tail, true).unwrap();
            }
        }
        assert_eq!(check(tier, 3_800, 0, false), Some(2));
        assert_eq!(check(tier, 3_801, 0, true), Some(2));
        assert_eq!(check(tier, 87_008, 1_372_160, true), Some(23));
        assert_eq!(check(tier, 63, 0, false), None);
        assert_eq!(check(tier, 64, usize::MAX, false), None);
    }
    assert_eq!(check(255, 64, 0, false), None);
}

#[test]
fn extra_write_uses_packet_slack() {
    assert_eq!(check(ZK_RECEIPT_TIER, 103_860, 0, true), Some(27));
    assert_eq!(
        check(ZK_RECEIPT_TIER_STANDARD128, 269_088, 0, true),
        Some(70)
    );
    let off = stage_payload_off_for_tier(ZK_RECEIPT_TIER_STANDARD128).unwrap();
    assert_eq!(
        check(
            ZK_RECEIPT_TIER_STANDARD128,
            64,
            10 * 1024 * 1024 - off - 64,
            true
        ),
        Some(61)
    );
}

#[test]
fn verifying_key_packets() {
    use dreggference_sdk::pool_tab::zk_vk_packets_v1;
    use dreggference_wire::anon_pool::{ZK_OP_FREEZE_VK, ZK_OP_INIT_VK, ZK_OP_WRITE_VK};
    let writer = Keypair::new();
    let payer = writer.pubkey();
    let program = Address::new_from_array([1; 32]);
    for (len, count) in [(102, 1), (3_800, 2), (6_672, 2), (103_860, 27)] {
        let vk: Vec<_> = (0..len).map(|i| i as u8).collect();
        let packets = zk_vk_packets_v1(&program, &payer, &[3; 32], &vk).unwrap();
        assert_eq!(packets.len(), count);
        let mut offset = 0;
        for ixs in &packets {
            let tx =
                build_zk_tx_v1(ixs, &payer, &[&writer], Hash::default(), Some(1_400_000)).unwrap();
            assert!(tx.message.serialize().len() + 64 <= SOLANA_V1_TX_MAX_BYTES);
        }
        let mut ixs = packets.iter().flatten();
        assert_eq!(ixs.next().unwrap().data[0], ZK_OP_INIT_VK);
        assert_eq!(ixs.next_back().unwrap().data[0], ZK_OP_FREEZE_VK);
        for ix in ixs {
            assert_eq!(ix.data[0], ZK_OP_WRITE_VK);
            assert_eq!(
                u32::from_le_bytes(ix.data[1..5].try_into().unwrap()) as usize,
                offset
            );
            let end = offset + ix.data.len() - 5;
            assert_eq!(&vk[offset..end], &ix.data[5..]);
            offset = end;
        }
        assert_eq!(offset, vk.len());
    }
}
