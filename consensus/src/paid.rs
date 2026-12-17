//! Replay the private signed index-zero settlement. The receiver fixes its
//! beacon bootstrap, lane, order and opening VM observation. Fulu authenticates
//! the execution hash, the Osaka proof authenticates the fill, and the wire
//! state machine predicts the paid account. The captured VM balances and
//! account identities are observations, without a Solana bank proof.

use crate::ethereum::{self, Anchor, Network};
use dreggference_wire::solana_fill::{
    evidence::{self, Checkpoint, ETH_FINAL, ETH_HEAD_BYTES},
    origin::Reservation,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

const HEADS: usize = 2 * ETH_HEAD_BYTES;
const TRACE: usize = 2326;
const PIN: &[u8; 92] = include_bytes!(
    "../../dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence/pin.bin"
);
const RECEIPT_BYTES: usize = 3432;
#[cfg(all(test, not(target_arch = "wasm32")))]
const RECEIPTS: &[u8; RECEIPT_BYTES] = include_bytes!(
    "../../dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence/fill.bin"
);
const ORDER: &[u8; 852] =
    include_bytes!("../../dreggference/crates/dreggference-sdk/tests/fixtures/solana-fill.bin");

// Replay.privateAnchor. The observation horizon ends in this committee's
// period, so the scalar rule cannot admit a handoff to the next committee.
const BEACON: &str = "185218a1c0e5eb7fd68abf31f2d84b22e665da1ccd358f7de26dd1d4762946c3";
const SPINE: [u8; 32] = [4; 32];
// Origin-side fixture controls. Neither maker nor adapter is chosen by
// Ethereum. Pin the initial account so changing both snapshots cannot relabel it.
const OPEN_SHA256: &str = "ac44da53a6cafbd308d4232687885e57f79f3f3606142c5850c0292e45961aa0";
const RENT: u64 = 3_378_200;

type Check<T> = Result<T, &'static str>;

fn anchor() -> Anchor {
    let mut beacon = [0; 32];
    hex::decode_to_slice(BEACON, &mut beacon).expect("private anchor constant");
    Anchor {
        beacon,
        slot: 15_867_904,
        observed: 15_868_416,
        network: Network {
            genesis: [0x53; 32],
            ..Network::MAINNET
        },
    }
}

fn prior(pin: Anchor) -> [u8; ETH_HEAD_BYTES] {
    let mut head = [0; ETH_HEAD_BYTES];
    head[..8].copy_from_slice(b"DRGXIN02");
    head[8..40].copy_from_slice(&SPINE);
    // Pending head has no block hash. Only the lane is pinned here.
    head[72..132].copy_from_slice(&PIN[32..]);
    head[132..164].copy_from_slice(&pin.beacon);
    head[164..172].copy_from_slice(&pin.slot.to_be_bytes());
    head[172..204].copy_from_slice(&pin.network.genesis);
    head[204..].copy_from_slice(&pin.observed.to_be_bytes());
    head
}

/// The downloaded artifact is paid.head (424 bytes), paid.bin (2326 bytes),
/// paid.update (Fulu JSON) and the full 3432-byte Osaka proof. The receiver
/// pins its network, checkpoint, order and code independently of these bytes.
pub fn browser(evidence: &[u8]) -> Result<Value, String> {
    let end = evidence
        .len()
        .checked_sub(RECEIPT_BYTES)
        .ok_or("missing receipt")?;
    let (frame, receipt) = evidence.split_at(end);
    replay(frame, receipt).map_err(String::from)
}

fn replay(bytes: &[u8], receipt: &[u8]) -> Check<Value> {
    if !(HEADS + TRACE + 1..=HEADS + TRACE + ethereum::UPDATE_LIMIT).contains(&bytes.len()) {
        return Err("paid evidence length");
    }
    let (heads, rest) = bytes.split_at(HEADS);
    let (trace, update) = rest.split_at(TRACE);
    let pin = anchor();
    let mut expected = prior(pin);
    if heads[..ETH_HEAD_BYTES] != expected {
        return Err("paid bootstrap");
    }
    let next = ethereum::finalized(pin, update)?;
    expected[..8].copy_from_slice(ETH_FINAL);
    expected[40..72].copy_from_slice(&next.block);
    expected[132..164].copy_from_slice(&next.beacon);
    expected[164..172].copy_from_slice(&next.slot.to_be_bytes());
    if heads[ETH_HEAD_BYTES..] != expected || trace[..ETH_HEAD_BYTES] != expected {
        return Err("paid finalized checkpoint");
    }
    let checkpoint = Checkpoint::decode(&expected[40..132]).ok_or("paid lane")?;
    if &expected[40..132] != PIN {
        return Err("paid execution block");
    }
    let verified = evidence::verify(&checkpoint, receipt)?;
    let log = &verified.legacy;
    let fill = &verified.fill;
    let intent = fill.claim.intent_id;
    let solver = fill.payout_account;
    let timestamp = fill.claim.fill_timestamp;
    if log != ORDER
        || trace[212..1064] != log[..]
        || trace[1064..1096] != intent
        || fill.claim.spine_scope != SPINE
        || verified.index != 0
    {
        return Err("paid fill or order");
    }
    if trace[1136..1140] != 537u32.to_be_bytes()
        || trace[1677..1681] != 537u32.to_be_bytes()
        || trace[2218..2222] != 104u32.to_be_bytes()
    {
        return Err("paid account lengths");
    }
    let open = &trace[1140..1677];
    let paid = &trace[1681..2218];
    let record = &trace[2222..];
    if verified.record().as_deref() != Some(record) {
        return Err("paid Spine record");
    }
    if hex::encode(Sha256::digest(open)) != OPEN_SHA256 {
        return Err("paid opening account");
    }
    // Reassemble the reserve instruction from the authenticated order and
    // enrolled adapter. The fixture reserves one second before the event.
    let maker = open[384..416].try_into().unwrap();
    if maker == [0; 32] || maker == solver {
        return Err("paid maker");
    }
    let body = [
        &log[220..596],  // terms
        &log[188..220],  // salt
        &log[32..188],   // genesis, pools, EVM lane and Spine
        &open[416..448], // adapter
        &[0; 8],         // ProvenEmpty
    ]
    .concat();
    let mut reservation = Reservation::reserve(
        log[..32].try_into().unwrap(),
        maker,
        &body,
        timestamp.checked_sub(1).ok_or("paid time")?,
    )
    .ok_or("paid reserve")?;
    let mut account = [0; Reservation::FIRST_LEN];
    reservation.pack(&mut account).ok_or("paid open encoding")?;
    if open != account {
        return Err("paid reserve image");
    }
    let mut proof = [0; 16]; // singleton outbox, position zero
    proof[..8].copy_from_slice(&timestamp.to_be_bytes());
    reservation
        .claim(solver, &proof, record)
        .ok_or("paid claim")?;
    reservation
        .pack(&mut account)
        .ok_or("paid claim encoding")?;
    if paid != account || reservation.delivered != verified.note.amount {
        return Err("paid terminal account");
    }
    let amount = u64::try_from(reservation.terms.sell_amount).map_err(|_| "paid amount")?;
    let balance = |i: usize| u64::from_be_bytes(trace[i..i + 8].try_into().unwrap());
    let (before, after) = (balance(1104), balance(1112));
    let (solver_before, solver_after) = (balance(1120), balance(1128));
    if balance(1096) != amount
        || after != RENT
        || before.checked_sub(after) != Some(amount)
        || solver_before != 0
        || solver_after.checked_sub(solver_before) != Some(amount)
    {
        return Err("paid balances");
    }
    let id = |b: [u8; 32]| format!("0x{}", hex::encode(b));
    let id_vault = hex::encode(checkpoint.vault);
    Ok(json!({
        "chain_id": checkpoint.chain_id,
        "prior_slot": pin.slot, "prior_beacon": id(pin.beacon),
        "finalized_slot": next.slot, "finalized_beacon": id(next.beacon),
        "participants": next.participants, "block_hash": id(next.block),
        "intent": id(intent), "solver": id(solver),
        "timestamp": timestamp, "expiry": reservation.terms.expiry_timestamp,
        "delivered_wei": reservation.delivered, "minimum_wei": reservation.terms.min_buy_amount,
        "order_lamports": amount, "paid_lamports": solver_after,
        "escrow_before": before, "escrow_after": after, "rent_lamports": after,
        "vault": id_vault, "code_hash": id(checkpoint.code_hash), "opening_hash": OPEN_SHA256,
        "record": hex::encode(record), "vm_state_trusted": true
    }))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    #[test]
    fn framing_and_anchor_precede_cryptography() {
        let mut frame = vec![0; HEADS + TRACE];
        assert_eq!(replay(&frame, RECEIPTS), Err("paid evidence length"));
        frame.push(0);
        assert_eq!(replay(&frame, RECEIPTS), Err("paid bootstrap"));
        frame[..ETH_HEAD_BYTES].copy_from_slice(&prior(anchor()));
        frame[132] ^= 1;
        assert_eq!(replay(&frame, RECEIPTS), Err("paid bootstrap"));
    }

    #[test]
    fn linked_payment() {
        let mut bytes = if let Some(dir) = std::env::var_os("PAID_TRACE_DIR") {
            let dir = std::path::PathBuf::from(dir);
            ["paid.head", "paid.bin", "paid.update"]
                .map(|name| std::fs::read(dir.join(name)).unwrap())
                .concat()
        } else {
            include_bytes!("../research/eth/paid.bin").to_vec()
        };
        let facts = browser(&[bytes.as_slice(), RECEIPTS].concat()).unwrap();
        assert_eq!(facts["finalized_slot"], 15_867_936);
        assert_eq!(facts["participants"], 512);
        assert_eq!(facts["paid_lamports"], 5_000_000_000u64);
        assert_eq!(facts["delivered_wei"], 100);
        assert_eq!(facts["minimum_wei"], 90);
        assert_eq!(facts["timestamp"], 1_797_335_901);
        assert_eq!(facts["vm_state_trusted"], true);
        // Remove one signer, preserving quorum and a well-formed signature.
        let mut update: Value = serde_json::from_slice(&bytes[HEADS + TRACE..]).unwrap();
        update["finality"]["data"]["sync_aggregate"]["sync_committee_bits"] =
            json!(format!("0xfe{}", "ff".repeat(63)));
        let mut changed = bytes[..HEADS + TRACE].to_vec();
        serde_json::to_writer(&mut changed, &update).unwrap();
        assert_eq!(replay(&changed, RECEIPTS), Err("aggregate"));
        for (offset, error) in [
            (40, "paid finalized checkpoint"),
            (212 + 724, "paid fill or order"),
            (1064, "paid fill or order"),
            (1135, "paid balances"),
            (1139, "paid account lengths"),
            (1681 + 489, "paid terminal account"),
            (2325, "paid Spine record"),
        ] {
            bytes[HEADS + offset] ^= 1;
            assert_eq!(
                replay(&bytes, RECEIPTS),
                Err(error),
                "paid.bin byte {offset}"
            );
            bytes[HEADS + offset] ^= 1;
        }
        // Preserve the transfer amount, but shift both escrow observations.
        let mut changed = bytes.clone();
        for start in [1104, 1112] {
            changed[HEADS + start + 7] ^= 1;
        }
        assert_eq!(replay(&changed, RECEIPTS), Err("paid balances"));
        // Keep the two images mutually consistent while substituting a maker.
        for start in [1140, 1681] {
            bytes[HEADS + start + 384] ^= 1;
        }
        assert_eq!(replay(&bytes, RECEIPTS), Err("paid opening account"));
    }
}
