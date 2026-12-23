// SPDX-License-Identifier: AGPL-3.0-or-later
//! The receipts of the withdrawal gate (`src/views/gate.tsx`), one call per check, with the code a SolanaSquared ledger
//! judges them by (`solana_squared::qwen_gate`): one of the 24-layer language model for one withdrawal, and one of a
//! network of `MXFP4` experts for a window of them, which this module also makes.
//!
//! The page writes an input at `reserve(len)`, calls a check and reads `out_len()` bytes at `out_ptr()`: `name=value`
//! lines, or the receipt that [`prove_window`] made. A check returns 1 when its evidence was accepted and 0 when
//! it was refused; the `refused` line is then the verifier's own reason.

use dreggference_moe_verify::receipt::Groups;
use dreggference_moe_verify::screen::{MoeScreen, Weights, demonstration_screen};
use dreggference_qwen_verify::{
    WeightModelRoot24L, canonical_full_24l_soundness_summary,
    claim::{InferenceClaim, Ruling, Screen, Withdrawal, evm_address, uint},
};
use std::cell::RefCell;
use std::fmt::{Display, Write};

const MODEL_ROOT: usize = 170;
/// `chain id(8) || gate(20) || action id(32) || recipient(20) || amount(16) || free balance(16) ||
/// new recipient(1)`, integers big-endian.
pub const WITHDRAWAL: usize = 113;

#[derive(Default)]
struct State {
    input: Vec<u8>,
    out: Vec<u8>,
    screen: Option<Screen>,
    /// The network of experts, with what its prover keeps.
    experts: Option<(MoeScreen, Groups, Weights)>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::default();
}

/// The lines a check answers with.
#[derive(Default)]
pub struct Lines(String);

impl Lines {
    pub fn put(&mut self, name: &str, value: impl Display) {
        writeln!(self.0, "{name}={value}").unwrap();
    }

    fn bytes(&mut self, name: &str, value: &[u8]) {
        self.put(name, hex(value));
    }
}

pub fn hex(b: &[u8]) -> String {
    b.iter().fold("0x".into(), |mut s, x| {
        write!(s, "{x:02x}").unwrap();
        s
    })
}

fn word(r: Ruling) -> &'static str {
    if r == Ruling::Clean {
        "CLEAN"
    } else {
        "SUSPICIOUS"
    }
}

fn withdrawal(b: &[u8; WITHDRAWAL]) -> Withdrawal {
    fn at<const N: usize>(b: &[u8], i: usize) -> [u8; N] {
        b[i..i + N].try_into().unwrap()
    }
    Withdrawal {
        chain: uint(u64::from_be_bytes(at(b, 0)).into()),
        gate: evm_address(&at(b, 8)),
        id: at(b, 28),
        recipient: evm_address(&at(b, 60)),
        amount: u128::from_be_bytes(at(b, 80)),
        free_balance: u128::from_be_bytes(at(b, 96)),
        new_recipient: b[112] != 0,
    }
}

fn put_claim(out: &mut Lines, c: &InferenceClaim) {
    out.bytes("model", &c.model);
    out.bytes("input", &c.input);
    out.bytes("output", &c.output);
    out.bytes("policy", &c.policy);
    out.bytes("context", &c.context);
    out.bytes("digest", &c.digest());
}

/// Input: the pinned model root. Builds the tables every later check of a receipt reads.
fn load(input: &[u8], out: &mut Lines) -> Result<Screen, String> {
    if input.len() != MODEL_ROOT {
        return Err(format!("a model root is {MODEL_ROOT} bytes"));
    }
    let screen = Screen::new(WeightModelRoot24L::from_bytes(input)?);
    let s = canonical_full_24l_soundness_summary();
    out.bytes("model", &screen.model_commitment());
    out.bytes("policy", &screen.policy_commitment());
    out.put("qrom_millibits", s.qrom_work_bits);
    out.put("classical_millibits", s.classical_work_bits);
    out.put("rounds", s.total_interactive_rounds);
    Ok(screen)
}

/// Input: `withdrawal || claim digest(32) || evidence`. The digest is the one the gate built from its
/// own storage; the claim is rebuilt here from the withdrawal and what the receipt proves.
fn screen(s: &Screen, input: &[u8], out: &mut Lines) -> Result<(), String> {
    let (w, rest) = input
        .split_first_chunk::<WITHDRAWAL>()
        .ok_or("input too short")?;
    let (digest, evidence) = rest.split_first_chunk::<32>().ok_or("input too short")?;
    let w = withdrawal(w);
    let prompt: Vec<String> = w.prompt().iter().map(u32::to_string).collect();
    out.put("prompt", prompt.join(" "));
    let ruling = s.rule(&w, evidence)?;
    out.put("ruling", word(ruling));
    let claim = s.claim(&w, ruling);
    put_claim(out, &claim);
    if claim.digest() == *digest {
        Ok(())
    } else {
        Err("the receipt proves another claim than the gate built".into())
    }
}

/// The withdrawals of `count(4, big-endian) || withdrawal* || rest`, and the rest.
fn window(input: &[u8]) -> Result<(Vec<Withdrawal>, &[u8]), String> {
    let (n, rest) = input.split_first_chunk::<4>().ok_or("input too short")?;
    let (all, rest) = rest
        .split_at_checked(u32::from_be_bytes(*n) as usize * WITHDRAWAL)
        .ok_or("input too short")?;
    Ok((all.as_chunks().0.iter().map(withdrawal).collect(), rest))
}

fn rulings(out: &mut Lines, s: &MoeScreen, window: &[Withdrawal], of: &[Ruling]) {
    out.bytes("model", &s.model_commitment());
    out.put(
        "rulings",
        of.iter().map(|r| word(*r)).collect::<Vec<_>>().join(" "),
    );
    out.put(
        "digests",
        window
            .iter()
            .zip(of)
            .map(|(w, r)| hex(&s.claim(w, *r).digest()))
            .collect::<Vec<_>>()
            .join(" "),
    );
}

fn run(check: impl FnOnce(&mut State, &[u8], &mut Lines) -> Result<(), String>) -> u32 {
    STATE.with_borrow_mut(|state| {
        let input = std::mem::take(&mut state.input);
        let mut out = Lines::default();
        let verdict = check(state, &input, &mut out);
        if let Err(reason) = &verdict {
            out.put("refused", reason);
        }
        state.out = out.0.into_bytes();
        verdict.is_ok() as u32
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn reserve(len: usize) -> *mut u8 {
    STATE.with_borrow_mut(|s| {
        s.input = vec![0; len];
        s.input.as_mut_ptr()
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn out_ptr() -> *const u8 {
    STATE.with_borrow(|s| s.out.as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn out_len() -> usize {
    STATE.with_borrow(|s| s.out.len())
}

#[unsafe(no_mangle)]
pub extern "C" fn load_model() -> u32 {
    run(|state, input, out| {
        state.screen = Some(load(input, out)?);
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn check_receipt() -> u32 {
    run(|state, input, out| screen(state.screen.as_ref().ok_or("no model loaded")?, input, out))
}

/// The network of experts, made once.
fn experts(state: &mut State) -> Result<&(MoeScreen, Groups, Weights), String> {
    if state.experts.is_none() {
        state.experts = Some(demonstration_screen()?);
    }
    state.experts.as_ref().ok_or_else(|| "no network".into())
}

/// Input: a [`window`] of withdrawals. The output is a receipt for all of them, or the reason there is none.
#[unsafe(no_mangle)]
pub extern "C" fn prove_window() -> u32 {
    STATE.with_borrow_mut(|state| {
        let input = std::mem::take(&mut state.input);
        let made = window(&input).and_then(|(w, _)| {
            let (screen, groups, weights) = experts(state)?;
            Ok(screen.prove(groups, weights, &w)?.1)
        });
        let ok = made.is_ok();
        state.out = made.unwrap_or_else(|e| format!("refused={e}\n").into_bytes());
        ok as u32
    })
}

/// Input: a [`window`] of withdrawals and then a receipt. The rulings are what the receipt proves.
#[unsafe(no_mangle)]
pub extern "C" fn check_window() -> u32 {
    run(|state, input, out| {
        let (w, receipt) = window(input)?;
        let (screen, ..) = experts(state)?;
        let of = screen.rule(&w, receipt)?;
        rulings(out, screen, &w, &of);
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(f: extern "C" fn() -> u32, input: &[u8]) -> (bool, Vec<u8>) {
        reserve(input.len());
        STATE.with_borrow_mut(|s| s.input.copy_from_slice(input));
        (f() == 1, STATE.with_borrow(|s| s.out.clone()))
    }

    fn input(all: &[(u128, u8)]) -> Vec<u8> {
        let mut b = (all.len() as u32).to_be_bytes().to_vec();
        for (i, (amount, new)) in all.iter().enumerate() {
            b.extend(
                [
                    &7u64.to_be_bytes()[..],
                    &[0x5e; 20],
                    &[i as u8; 32],
                    &[0xa1; 20],
                    &amount.to_be_bytes(),
                    &1_000u128.to_be_bytes(),
                    &[*new],
                ]
                .concat(),
            );
        }
        b
    }

    #[test]
    fn a_window_is_proved_and_no_other_is_shown_by_its_receipt() {
        // New recipients are flagged from a tenth of the free balance, old ones from half.
        let w = input(&[(99, 1), (100, 1), (499, 0), (500, 0)]);
        let (ok, receipt) = call(prove_window, &w);
        assert!(ok, "{}", String::from_utf8_lossy(&receipt));
        let (ok, says) = call(check_window, &[&w[..], &receipt].concat());
        assert!(
            ok && String::from_utf8(says)
                .unwrap()
                .contains("rulings=CLEAN SUSPICIOUS CLEAN SUSPICIOUS\n")
        );
        // Another amount with the same ruling is another window.
        for other in [
            input(&[(98, 1), (100, 1), (499, 0), (500, 0)]),
            input(&[(100, 1), (99, 1), (499, 0), (500, 0)]),
            input(&[(99, 1), (100, 1), (499, 0)]),
        ] {
            assert!(!call(check_window, &[&other[..], &receipt].concat()).0);
        }
        let mut bent = receipt.clone();
        bent[receipt.len() / 2] ^= 1;
        assert!(!call(check_window, &[&w[..], &bent].concat()).0);
    }
}
