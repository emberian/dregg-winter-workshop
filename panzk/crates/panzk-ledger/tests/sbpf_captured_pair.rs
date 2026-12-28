// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the same signed transaction across two execution layouts.
//!
//! Emberdancer 1c26ee3, Linux x86-64, slot 101, original block-101.execwit.
//! EMBERDANCER_VM_MODE=interp test_zk_execwit --counter crossing_counter.so \
//!   --pair 86a0a84f2d1ddb85a3e0cc870fec870ba15e9cd93b0179876500000000000000 --log-path ""
//! The text preserves the entire file as decimal byte offsets and hex.
//! Zero runs are implicit. ELF denotes the tracked 20,624-byte deployment.
//! Check the file digest before parsing, including loader and block records.

#[path = "sbpf_captured_pair/physical.rs"]
mod physical;

use dsig_binfield::BinZkProfile;
use dsig_slab::sbpf_cfg::execwit::{AccountState, ExecwitBlock};
use dsig_solana_wire::claim_run::TOKEN;
use panzk_ledger::{
    sbpf_instructions::SignedMessage,
    sbpf_zk_exec::cpi::{Program, Programs, RENT, Reserved},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{Aside, Chain, Marks},
        step::sbpf_evidence_book::PostedRun,
    },
};
use sha2::{Digest, Sha256};

const ELF: &[u8] = include_bytes!("../../../../solana-lift/programs/crossing_counter.elf");
const ELF_HASH: &str = "52a0e774bfaec79cdd50f534be78a778d1a1f38f5e31f428ff35a0a9b812983d";
const CAPTURE_HASH: &str = "252421ace1bbbbd2bc11cd2a59db94a4f9e55d331c55de5e576756cae675a0a2";
const WIRE_HASH: &str = "25f165a6fc6c3e6444152b831091f432820333e9748e781d09400e35b3d6a968";

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn capture(elf: &[u8]) -> Result<Vec<u8>, &'static str> {
    if digest(elf) != ELF_HASH {
        return Err("wrong counter ELF");
    }
    let mut file = Vec::new();
    for line in include_str!("sbpf_captured_pair.txt").lines() {
        let (offset, text) = line.split_once(' ').unwrap();
        let start = offset.parse().unwrap();
        assert!(file.len() <= start && start < 381832);
        file.resize(start, 0);
        if text == "ELF" {
            file.extend_from_slice(elf);
        } else {
            assert_eq!(text.len() % 2, 0);
            for i in (0..text.len()).step_by(2) {
                file.push(u8::from_str_radix(&text[i..i + 2], 16).unwrap());
            }
        }
    }
    if file.len() != 381832 || digest(&file) != CAPTURE_HASH {
        return Err("wrong EXECWIT1 bytes");
    }
    Ok(file)
}

fn image(pubkey: [u8; 32], state: AccountState<'_>) -> Image {
    Image {
        pubkey,
        owner: state.owner,
        executable: state.executable,
        lamports: state.lamports,
        data: state.data.to_vec(),
    }
}

#[test]
fn captured_legacy_pair_matches_endpoints() {
    assert!(capture(&ELF[1..]).is_err());
    let file = capture(ELF).unwrap();
    let block = ExecwitBlock::read(&file).unwrap();
    block.check_post_chain().unwrap();
    assert_eq!(block.len(), 1);
    let tx = block.transaction(0).unwrap();
    assert_eq!((tx.slot, tx.status, tx.features, tx.resolved), (101, 0, 7, 3));
    assert_eq!(u64::from_le_bytes(file[88..96].try_into().unwrap()), 1); // CPI recording enabled
    assert!(tx.cpis.is_empty());
    assert_eq!((tx.fee, tx.units), (5000, 458));

    // Pin the independent SVMWIRE1 stream. Keep the original signature,
    // lifetime, message-wide flags and duplicate account index.
    assert_eq!(tx.wire.len(), 211);
    let wire = [&b"SVMWIRE1"[..], &211u16.to_le_bytes(), tx.wire].concat();
    assert_eq!(digest(&wire), WIRE_HASH);
    let (&count, rest) = tx.wire.split_first().unwrap();
    assert_eq!(count, 1);
    let (signature, message) = rest.split_first_chunk::<64>().unwrap();
    assert_eq!(&message[..4], &[1, 0, 1, 3]);
    assert_eq!(&message[132..], &[2, 2, 2, 1, 0, 1, 0, 2, 3, 1, 0, 1, 1, 7]);

    let rows = tx.changes().unwrap();
    let [payer, counter, program, data] = rows.as_slice() else { panic!("unexpected account rows") };
    assert_eq!([payer.flags, counter.flags, program.flags, data.flags], [3, 2, 0, 8]);
    for (row, key) in rows[..3].iter().zip(message[4..100].chunks_exact(32)) {
        assert_eq!(row.key.as_slice(), key);
    }
    assert_eq!(program.before, program.after);
    assert_eq!(data.before, data.after);
    assert!(program.before.executable && !data.before.executable);
    assert_eq!(program.before.owner, data.before.owner);
    assert_eq!(program.before.data, [&2u32.to_le_bytes()[..], &data.key].concat());
    let (header, elf) = data.before.data.split_at(45);
    assert_eq!(&header[..4], &3u32.to_le_bytes());
    assert_eq!(&header[4..12], &99u64.to_le_bytes());
    assert_eq!(digest(elf), ELF_HASH);

    let chain = Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(program.key, Program::from_elf(elf).unwrap())],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    };
    let before = [image(payer.key, payer.before), image(counter.key, counter.before)];
    let after = [image(payer.key, payer.after), image(counter.key, counter.after)];
    let aside = Aside::from(Marks::from([(counter.key, 1)])); // instance metadata
    // Native capture features 7 are outside the posted reader's ABI.
    // The direct sparse proofs below use the ledger's contiguous layout.
    assert!(matches!(
        PostedRun::replay(&chain, message, &before, &aside, tx.features),
        Err(s) if s == "EXECWIT1 is not the legacy contiguous ABI"
    ));
    let signed = SignedMessage { chain: &chain, message, signature, before: &before, aside: &aside };
    let proofs = signed.prove([0x51; 32]).unwrap();
    let checked = signed.verify(&proofs).unwrap();
    assert_eq!(proofs.len(), 2);
    let used = [proofs[0].proof.public_io.cu_used, proofs[1].proof.public_io.cu_used];
    assert_eq!(used, [328, 130]); // ED interpreter observation, block stores the total
    assert_eq!(checked.units(), tx.units);
    assert_eq!(checked.transaction().fee, tx.fee);
    assert_eq!(checked.after(), after);

    // Compare the actual openings above, including writes that disappear
    // before either ledger image is committed.
    physical::check(&tx, &signed, &proofs);

    // The add depends on the initial zero counter as well as the holder.
    let mut changed = before.clone();
    changed[1].data[32] ^= 1;
    assert!(SignedMessage { before: &changed, ..signed }.verify(&proofs).is_err());
    eprintln!("slot {} features {} wire {} fee {} units {:?} total {} endpoints match",
        tx.slot, tx.features, tx.wire.len(), tx.fee, used, tx.units);
}
