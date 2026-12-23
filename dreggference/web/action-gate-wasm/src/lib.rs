// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verifiers behind the action gate page (`src/pages/gate.ts`), one call per check.
//!
//! The page writes an input at `reserve(len)`, calls a check and reads `out_len()` bytes of
//! `name=value` lines at `out_ptr()`. A check returns 1 when its evidence was accepted and 0 when
//! it was refused; the `refused` line is then the verifier's own reason.

use dreggference_qwen_verify::{
    WeightModelRoot24L, canonical_full_24l_soundness_summary,
    claim::{InferenceClaim, Ruling, Screen, Withdrawal, evm_address, uint},
    vagent::verify_public_redacted_vagent01_bytes,
};
use std::cell::RefCell;
use std::fmt::{Display, Write};

pub mod hop;

const MODEL_ROOT: usize = 170;
/// `chain id(8) || gate(20) || action id(32) || recipient(20) || amount(16) || free balance(16) ||
/// new recipient(1)`, integers big-endian.
pub const WITHDRAWAL: usize = 113;

#[derive(Default)]
struct State {
    input: Vec<u8>,
    out: String,
    screen: Option<Screen>,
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
    out.put(
        "ruling",
        if ruling == Ruling::Clean {
            "CLEAN"
        } else {
            "SUSPICIOUS"
        },
    );
    let claim = s.claim(&w, ruling);
    put_claim(out, &claim);
    if claim.digest() == *digest {
        Ok(())
    } else {
        Err("the receipt proves another claim than the gate built".into())
    }
}

/// Input: `weight root(32) || binding(32) || public bundle`.
fn agent(input: &[u8], out: &mut Lines) -> Result<(), String> {
    let (root, rest) = input.split_first_chunk::<32>().ok_or("input too short")?;
    let (binding, bundle) = rest.split_first_chunk::<32>().ok_or("input too short")?;
    let stmt = verify_public_redacted_vagent01_bytes(bundle, Some(root), Some(binding))?;
    out.put("value", &stmt.claimed_ast);
    out.put("raw_length", stmt.raw_length);
    out.put("clean_length", stmt.clean_length);
    Ok(())
}

fn run(check: impl FnOnce(&mut State, &[u8], &mut Lines) -> Result<(), String>) -> u32 {
    STATE.with_borrow_mut(|state| {
        let input = std::mem::take(&mut state.input);
        let mut out = Lines::default();
        let verdict = check(state, &input, &mut out);
        if let Err(reason) = &verdict {
            out.put("refused", reason);
        }
        state.out = out.0;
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

#[unsafe(no_mangle)]
pub extern "C" fn check_agent() -> u32 {
    run(|_, input, out| agent(input, out))
}

#[unsafe(no_mangle)]
pub extern "C" fn check_hop() -> u32 {
    run(|_, input, out| hop::judge(input, out))
}
