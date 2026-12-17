//! Run10 browser profile. Only the long-signature BLS primitive is
//! imported. Ranking, the vote message, both footer openings, SlotHashes,
//! the complete deltas and the funded routes are checked in Rust.
use super::*;
use serde_json::json;
use sha3::Keccak256;

const PINS: &str = include_str!("../../research/deployment/pins.json");

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "desk")]
unsafe extern "C" {
    fn verify_votor(key: *const u8, message: *const u8, length: u32, signature: *const u8) -> u32;
}

fn verify_vote(vote: &FastVote) -> Check<()> {
    // The pinned rank has the entire nonzero denominator. checked_headers
    // already requires exactly that one rank in the Base2 bitmap.
    check(vote.stake > 0, "empty voter")?;
    // Agave 4.5 get_vote_payload for FinalizeFast: Notarize(slot, BlockId).
    let mut msg = [0; 43];
    msg[0] = 1;
    msg[1..9].copy_from_slice(&vote.target.to_le_bytes());
    msg[9..41].copy_from_slice(&vote.block);
    msg[41..].copy_from_slice(&vote.version.to_le_bytes());
    #[cfg(target_arch = "wasm32")]
    {
        // SAFETY: 48, 43 and 96 initialized bytes live for this synchronous
        // call. The host must validate compressed points (subgroup, nonzero),
        // use the same POP domain below and never retain or mutate the buffers.
        let valid = unsafe {
            verify_votor(
                vote.key.as_ptr(),
                msg.as_ptr(),
                msg.len() as u32,
                vote.signature.as_ptr(),
            )
        };
        check(valid == 1, "fast certificate")
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        use blst::{
            min_pk::{PublicKey, Signature},
            BLST_ERROR,
        };
        let key = PublicKey::key_validate(&vote.key).map_err(|_| "voter key")?;
        let sig = Signature::sig_validate(&vote.signature, true).map_err(|_| "vote signature")?;
        check(
            sig.verify(
                true,
                &msg,
                b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_",
                &[],
                &key,
                true,
            ) == BLST_ERROR::BLST_SUCCESS,
            "fast certificate",
        )
    }
}

// Derive the record exclusively from checked account images and the
// receiver's chosen terms. Archived EVM fields are comparison data only.
fn compare(name: &str, request: &Value, evm: &Value, bank: Key, record: &Record) -> Check<Value> {
    let terms = fixed::<376>(&request["terms"])?;
    let filled = name == "credit";
    let wei = u64::try_from(u128::from_be_bytes(terms[128..144].try_into().unwrap()))
        .map_err(|_| "unsupported principal")?;
    let lamports = u64::try_from(u128::from_be_bytes(terms[176..192].try_into().unwrap()))
        .map_err(|_| "unsupported SOL amount")?;
    let root = hex::encode(
        Keccak256::new()
            .chain_update(b"JSP2REV1/ACCOUNT/v1")
            .chain_update(record)
            .finalize(),
    );
    let intent = hex::encode(&record[104..136]);
    let payee = hex::encode(&record[177..]);
    let checkpoint = hex::encode(record);
    check(
        evm["checkpoint"] == checkpoint
            && evm["terms"] == request["terms"]
            && evm["intent"] == intent
            && evm["payee"] == payee
            && evm["root"] == root
            && evm["index"] == 0
            && evm["siblings"] == json!([])
            && evm["chain_id"] == 31337
            && evm["terminal_pin"] == "00".repeat(32)
            && evm["wei"] == wei
            && evm["outcome"] == (if filled { "paid" } else { "refunded" })
            && evm["solver_delta"] == if filled { wei } else { 0 }
            && evm["maker_delta"] == if filled { 0 } else { wei },
        "recorded EVM result mismatch",
    )?;
    Ok(json!({
        "name":name, "slot":slot(request)?, "bank":hex::encode(bank),
        "outcome":request["outcome"], "record":checkpoint, "intent":intent,
        "marker":hex::encode(&record[64..96]), "payer":hex::encode(&record[145..177]),
        "payee":payee, "maker":hex::encode(&terms[236..256]),
        "timestamp":u64::from_be_bytes(record[137..145].try_into().unwrap()),
        "expiry":u64::from_be_bytes(terms[288..296].try_into().unwrap()),
        "lamports":lamports, "wei":wei.to_string(), "root":root
    }))
}

/// Verify a complete gzip Run10 capture under the compiled local epoch-zero
/// enrollment. The EVM comparison checks archived outputs, without
/// establishing EVM consensus or executing a transfer.
pub fn browser(evidence: &[u8]) -> Check<Value> {
    let pins: Value = serde_json::from_str(PINS).map_err(|_| "enrollment JSON")?;
    let anchor = &pins["anchor"];
    let policy = &pins["policy"];
    let mut archive = crate::deployment::decode(evidence)?;
    check(archive["anchor"] == *anchor, "wrong Run10 enrollment")?;
    // Reject contradictory copies of the shared bank. Only route-specific
    // fields may differ between the two expiry envelopes.
    let mut second = archive["second"].take();
    for name in ["credit", "expire", "second"] {
        let edge = if name == "second" {
            &second
        } else {
            &archive[name]
        };
        for field in [
            "pin",
            "terms",
            "tier",
            "genesis",
            "payer",
            "payee",
            "slot",
            "reobserved",
        ] {
            check(
                edge[field] == policy[name][field]
                    && archive["policy"][name][field] == policy[name][field],
                "wrong funded request",
            )?;
        }
        let result = if name == "credit" { "fill" } else { name };
        check(
            edge["record"] == archive["results"][result]["checkpoint"],
            "wrong recorded input",
        )?;
    }
    let other = second.as_object_mut().ok_or("second expiry")?;
    for field in ["terms", "pin", "record"] {
        other.insert(field.to_owned(), archive["expire"][field].clone());
    }
    check(second == archive["expire"], "different expiry banks")?;
    drop(second);
    let results = archive["results"].take();
    let object = archive.as_object_mut().ok_or("archive")?;
    object.retain(|name, _| matches!(name.as_str(), "credit" | "expire" | "blobs"));
    let packet = crate::deployment::restore_decoded(archive, &pins, None)?;

    let mut banks = Vec::new();
    let mut records = Vec::new();
    let mut previous = None;
    for (group, names) in [
        ("credit", &["credit"][..]),
        ("expire", &["expire", "second"][..]),
    ] {
        let edge = &packet[group];
        let (bank, last, nanos) = checked_headers(anchor, edge, verify_vote)?;
        let target = slot(edge)?;
        let opened = delta::open_bank(edge, bank, last, Some(nanos))?;
        if let Some((prior, hash)) = previous {
            let history = opened.live(&slot_hashes()).ok_or("missing SlotHashes")?;
            check(
                lookup(history, target, prior)? == hash,
                "different earlier bank",
            )?;
        }
        previous = Some((target, bank));
        let requests: Vec<_> = names.iter().map(|&name| &policy[name]).collect();
        let projected = credits(anchor, &requests, target, &opened)?;
        for (&name, record) in names.iter().zip(projected) {
            let result = if name == "credit" { "fill" } else { name };
            records.push(compare(
                name,
                &policy[name],
                &results[result],
                bank,
                &record,
            )?);
        }
        // deployment() in credits has already authenticated the 45-byte
        // ProgramData header, loader, pointer and the complete ELF body.
        let code = opened.live(&program_data()?).ok_or("missing ProgramData")?;
        banks.push(json!({
            "slot":target,"block":edge["block"],"bank":hex::encode(bank),"last":hex::encode(last),
            "nanos":nanos.to_string(),"clock":opened.now,"changes":opened.rows.len(),
            "elfBytes":code.data.len()-45
        }));
    }
    Ok(json!({
        "profile":"local-agave-4.5-run10", "genesis":anchor["genesis"],
        "program":anchor["program"],"elf":anchor["elf"],"version":anchor["version"],
        "key":anchor["key"],"stake":anchor["stake"].to_string(),
        "banks":banks,"records":records,"evmMatch":true
    }))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::deployment::{decode, encode};

    const EVIDENCE: &[u8] = include_bytes!("../../agave/code-opening.json.gz");

    #[test]
    fn signed_banks_recover_three_local_orders() {
        let report = browser(EVIDENCE).unwrap();
        assert_eq!(report["banks"][0]["slot"], 10);
        assert_eq!(report["banks"][1]["slot"], 12);
        assert_eq!(report["banks"][1]["elfBytes"], 2_382_344);
        assert_eq!(report["evmMatch"], true);
        let records = report["records"].as_array().unwrap();
        assert_eq!(records.len(), 3);
        for (i, root) in [
            "674925089a01f2d22241ba0ba8cf3019888e7391c87b451e05f69b234ed758dc",
            "0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918",
            "86ad098f50823a595902135a96730f75ed175aa69017e0224821b1c6d5077295",
        ]
        .iter()
        .enumerate()
        {
            let r = &records[i];
            assert_eq!(r["root"], *root);
            assert_eq!(r["record"].as_str().unwrap().len(), 394);
            assert_eq!(r["name"], ["credit", "expire", "second"][i]);
            assert_eq!(r["outcome"], if i == 0 { "fill" } else { "expiry" });
            assert_eq!(r["bank"], report["banks"][usize::from(i != 0)]["bank"]);
            assert_eq!(r["lamports"], 13_000_000);
            assert_eq!(r["wei"], "1000000000000000");
        }
    }

    #[test]
    fn the_second_refund_needs_its_own_evm_comparison() {
        let mut wrong = decode(EVIDENCE).unwrap();
        wrong["results"]["second"]["root"] = wrong["results"]["expire"]["root"].clone();
        assert_eq!(
            browser(&encode(&wrong).unwrap()).unwrap_err(),
            "recorded EVM result mismatch"
        );
    }

    #[test]
    fn agave_vote_abi_binds_block_slot_and_version() {
        let pins: Value = serde_json::from_str(PINS).unwrap();
        let a = &pins["anchor"];
        let archive = decode(EVIDENCE).unwrap();
        for group in ["credit", "expire"] {
            let edge = &archive[group];
            checked_headers(a, edge, |v| {
                verify_vote(v)?;
                let mut other_block = v.block;
                other_block[0] ^= 1;
                for changed in [
                    FastVote {
                        block: other_block,
                        ..*v
                    },
                    FastVote {
                        target: v.target + 1,
                        ..*v
                    },
                    FastVote {
                        version: v.version ^ 1,
                        ..*v
                    },
                ] {
                    assert!(verify_vote(&changed).is_err());
                }
                Ok(())
            })
            .unwrap();
            let mut empty = edge.clone();
            empty["bitmap"] = json!("00010000");
            assert_eq!(
                checked_headers(a, &empty, verify_vote).unwrap_err(),
                "fast certificate"
            );
        }
    }
}
