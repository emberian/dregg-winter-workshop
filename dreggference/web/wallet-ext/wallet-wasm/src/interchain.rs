// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public order and inbox operations shared with the on-demand wallet prover.
//! No key or signing job crosses this interface. The signer retains ShieldReturn.

use crate::json::{self, Hex, Json, Value};

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/return_sweep.rs"]
mod return_sweep;

#[path = "clearing.rs"]
pub mod clearing;

crate::record! {
    /// Both payments use ledger addresses. Recovery is a separate L1
    /// destination should the key account be unable to hold the tokens.
    /// Only settlement can establish whether that credit was accepted.
    pub struct ReturnDeposits {
        pub mint: Hex<32>,
        pub decimals: u8,
        pub proceeds: (Hex<32>, json::Num),
        pub change: Option<(Hex<32>, json::Num)>,
        pub recovery: Hex<32>,
    }
}

crate::choice! {
    enum Call {
        VerifyClearing { of: clearing::Cleared },
        /// Check contiguous record bytes against pinned chain heads and a settled call.
        ReadReturnSweep { from: Hex<32>, call_hash: Hex<32>, paid: json::Num, call: json::Bytes, first: json::Num, before: Hex<32>, after: Hex<32> },
        /// Bind the return terms before computing the exit digest.
        BindReturnSweep { out_mint: Hex<32>, min_out: json::Num, stealth_out_recipient: Hex<32>, stealth_refund_recipient: Hex<32>, recovery: Hex<32> },
        /// Unsigned forward order. The blob is the 376-byte terms and route
        /// through the adapter. A zero timer chooses authenticated absence.
        ReserveIntent { program: Hex<32>, maker: Hex<32>, now: json::Num, timer: json::Num, max_clock_skew: json::Num, max_relay_delay: json::Num },
    }
}

fn out(v: impl Json) -> Result<Value, String> {
    Ok(v.write())
}

pub fn call(request: &[u8], blob: &[u8]) -> Result<Value, String> {
    let v = Value::parse(request).ok_or("InvalidInterchainRequest")?;
    match Call::read(&v)? {
        Call::VerifyClearing { of } => out(of.check()?),
        Call::ReadReturnSweep { from, call_hash, paid, call, first, before, after } => {
            let r = return_sweep::Returned::read(&from.0, &call_hash.0, paid.0, &call.0, first.0, before.0, after.0, blob)
                .ok_or("InvalidReturnRecords")?;
            out(ReturnDeposits {
                mint: Hex(r.proceeds.mint), decimals: r.proceeds.decimals,
                proceeds: (Hex(r.proceeds.l2_recipient), json::Num(r.proceeds.amount)),
                change: r.change.map(|c| (Hex(c.l2_recipient), json::Num(c.amount))),
                recovery: Hex(r.proceeds.refund_to),
            })
        }
        Call::BindReturnSweep { out_mint, min_out, stealth_out_recipient, stealth_refund_recipient, recovery } => {
            let sweep = dsig_solana_wire::bridge_vault::ReturnSweep {
                out_mint: out_mint.0, min_out: min_out.0, stealth_out_recipient: stealth_out_recipient.0,
                stealth_refund_recipient: stealth_refund_recipient.0, recovery: recovery.0,
            };
            out(json::Bytes(sweep.bind(blob).ok_or("InvalidReturnSweep")?))
        }
        Call::ReserveIntent { program, maker, now, timer, max_clock_skew, max_relay_delay } => {
            use dreggference_wire::solana_fill::origin::{RefundRule, RelayBounds};
            let bounds = RelayBounds { max_clock_skew: max_clock_skew.0, max_relay_delay: max_relay_delay.0 };
            let ix = bounds.reserve_instruction(program.0, maker.0, blob, RefundRule::decode(timer.0), now.0)
                .map_err(|e| format!("{e:?}"))?;
            out(json::Bytes(ix.to_vec()))
        }
    }
}

/// The dispatch tag is followed by a little-endian JSON length, that JSON,
/// and its binary input. An error is returned through the worker's error channel.
pub const TAG: &[u8; 8] = b"SSQXC001";

pub fn answer(body: &[u8]) -> Result<Vec<u8>, String> {
    let (size, data) = body.split_first_chunk::<4>().ok_or("InvalidInterchainRequest")?;
    let (request, blob) = data.split_at_checked(u32::from_le_bytes(*size) as usize).ok_or("InvalidInterchainRequest")?;
    Ok(call(request, blob)?.to_string().into_bytes())
}
