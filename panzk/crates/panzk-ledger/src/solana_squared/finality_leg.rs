// SPDX-License-Identifier: AGPL-3.0-or-later
//! A lane-18 RV64IMC account for the canonical Base ETH/USD market at one
//! height. The initial account address commits to the Ethereum checkpoint,
//! requested Base block, density curve centre and settlement window. Only
//! the registered guest can advance it. No call supplies a state root as
//! authority, a price or a payout vector.
//!
//! `Open` is the initial commitment. Each follow adds one authenticated head
//! to that commitment. The Orbit head is independent of the Base reading.
//! An early observation waits for the opening slot. Closing the market is
//! terminal. This account reports a partition and has no custody flows.

use super::*;

pub const STATES: usize = 44;
pub type State = [u64; STATES];
pub const MAX_WORDS: usize = 8192;
pub(super) const ETH: u64 = 1;
pub(super) const OP: u64 = 2;
pub(super) const ORBIT: u64 = 4;
pub(super) const SHOWN: u64 = 8;
pub(super) const PAID: u64 = 16;
pub(super) const UNWIND: u64 = 32;
pub(super) const SETTLE: u64 = SHOWN | PAID;
const FLAGS: usize = 8;
const PARENT: usize = 9;
const BASE_HEAD: usize = 14;
const HOOD_HEAD: usize = 23;
const PRICE: usize = 32;
const POOL: Address = hex("d0b53d9277642d899df5c87a3966a349a798f224");
const HUNDRED: u64 = 100_000_000;

fn put(s: &mut State, i: usize, digest: Word) {
    for (w, b) in s[i..i + 4].iter_mut().zip(digest.chunks_exact(8)) {
        *w = u64::from_le_bytes(b.try_into().unwrap());
    }
}

fn get(s: &State, i: usize) -> Word {
    core::array::from_fn(|j| s[i + j / 8].to_le_bytes()[j % 8])
}

pub fn checkpoint(s: &State) -> Word { get(s, 0) }

pub fn open(checkpoint: Word, height: u64, now: u64, opens: u64, deadline: u64) -> Result<State, String> {
    let centre = now.checked_add(HUNDRED / 2).ok_or("centre overflow")? / HUNDRED * HUNDRED;
    if height == 0 || height == u64::MAX || opens >= deadline || !(8 * HUNDRED..=i64::MAX as u64 - 8 * HUNDRED).contains(&centre) {
        return Err("invalid Base market".into());
    }
    let mut s = [0; STATES];
    put(&mut s, 0, checkpoint);
    s[4..8].copy_from_slice(&[height, centre, opens, deadline]);
    Ok(s)
}

/// The single-sample mean of ETH_FIRST. Bits 128..159 cause saturation
/// before squaring. Keep the carry from the low word of the 192-bit product.
pub(super) fn price(word: Word) -> u64 {
    let x = if word[12..16] == [0; 4] { u64::from_be_bytes(word[16..24].try_into().unwrap()) } else { u64::MAX };
    let square = u128::from(x).pow(2);
    let unit = 1_000_000_000_000_000_000u128;
    let hi = (square >> 64) * unit + ((u128::from(square as u64) * unit) >> 64);
    hi.try_into().unwrap_or(u64::MAX)
}

/// Specialization of Basis::Knots for the canonical cubic density. A span
/// is 25 USD, so the knots are small even for a high centre. The Q62
/// normalization assigns the residual to leg zero before prefix rounding.
fn pays(centre: u64, value: u64) -> [u64; 11] {
    const K: [u64; 15] = [0,0,0,0,20,28,32,32,32,36,44,64,64,64,64];
    const ONE: u128 = 1 << 62;
    let x = (value.saturating_sub(centre - 8 * HUNDRED) / (HUNDRED / 4)).min(64);
    let mut b = [0u128; 14];
    let span = (3..11).find(|&j| x < K[j + 1]).unwrap_or(10);
    b[span] = ONE;
    for p in 1..=3 {
        for i in 0..14-p {
            let term = |w: u128, n: u64, d: u64| if d == 0 { 0 } else { w * u128::from(n) / u128::from(d) };
            b[i] = term(b[i], x.saturating_sub(K[i]), K[i+p] - K[i])
                + term(b[i+1], K[i+p+1].saturating_sub(x), K[i+p+1] - K[i+1]);
        }
    }
    let sum: u128 = b[..11].iter().sum();
    let mut tail = ONE;
    for w in &mut b[1..11] {
        *w = *w * ONE / sum;
        tail -= *w;
    }
    b[0] = tail;
    let (mut prefix, mut paid) = (0, 0);
    core::array::from_fn(|i| {
        prefix += b[i];
        let end = (prefix >> (62 - 27)) as u64;
        end - core::mem::replace(&mut paid, end)
    })
}

struct Input<'a>(&'a [u64]);

impl Input<'_> {
    fn word(&mut self) -> Result<u64, String> {
        let (&w, rest) = self.0.split_first().ok_or("short finality input")?;
        self.0 = rest;
        Ok(w)
    }

    fn bytes(&mut self, length: usize) -> Result<Vec<u8>, String> {
        let (words, tail) = self.0.split_at_checked(length.div_ceil(8)).ok_or("short proof field")?;
        self.0 = tail;
        let mut b: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        if b[length..].iter().any(|x| *x != 0) {
            return Err("nonzero field padding".into());
        }
        b.truncate(length);
        Ok(b)
    }

    fn digest(&mut self) -> Result<Word, String> {
        Ok(self.bytes(32)?.try_into().unwrap())
    }

    fn blob(&mut self) -> Result<Vec<u8>, String> {
        let n = self.word()?;
        if n > 4096 { return Err("oversize proof field".into()); }
        self.bytes(n as usize)
    }

    fn path(&mut self) -> Result<Nodes, String> {
        let n = self.word()?;
        if n > 65 { return Err("oversize trie path".into()); }
        (0..n).map(|_| self.blob()).collect()
    }

    fn op(&mut self) -> Result<Anchor, String> {
        let mut p = OpStackAnchorProof {
            account: self.path()?, logic: vec![self.path()?], anchor: self.path()?,
            validity: core::array::from_fn(|_| Vec::new()), parent_header: self.blob()?,
            game: self.path()?, code: self.blob()?, state_root: self.digest()?,
            message_passer_root: self.digest()?, block_hash: self.digest()?, header: self.blob()?,
        };
        for v in &mut p.validity { *v = self.path()?; }
        Ok(Anchor::OpStack(p))
    }

    fn orbit(&mut self) -> Result<Anchor, String> {
        Ok(Anchor::Orbit(ArbitrumOrbitConfirmProof {
            account: self.path()?, logic: vec![self.path()?, self.path()?], confirmed: self.path()?,
            parent_assertion: self.digest()?, block_hash: self.digest()?, send_root: self.digest()?,
            inbox_position: self.word()?, position_in_message: self.word()?,
            end_history_root: self.digest()?, inbox_acc: self.digest()?, header: self.blob()?,
        }))
    }
}

/// The RVCFG port book supplies [state, Place, arguments] and requires a
/// successful halt with [state', 0, 0]. The opening fixes the first state.
pub fn execute(input: &[u64]) -> Result<State, String> {
    if !(STATES + 15..=MAX_WORDS).contains(&input.len()) { return Err("finality input size".into()); }
    let mut s: State = input[..STATES].try_into().unwrap();
    let (nonce, slot) = (input[STATES + 4], input[STATES + 5]);
    let mut r = Input(&input[STATES+14..]);
    let act = r.word()?;
    let flags = s[FLAGS];
    if flags >= PAID || act & flags != 0 || nonce != u64::from(flags.count_ones()) || (slot >= s[7]) != (act == UNWIND) {
        return Err("stale or duplicate observation".into());
    }
    if flags == 0 && open(get(&s, 0), s[4], s[5], s[6], s[7])? != s {
        return Err("invalid initial state".into());
    }
    match act {
        ETH => {
            let h = header(&r.blob()?, &get(&s, 0))?;
            s[PARENT] = h.number;
            put(&mut s, PARENT+1, h.state);
        }
        OP | ORBIT if flags & ETH != 0 => {
            let parent = BlockAnchor { hash: get(&s, 0), state_root: get(&s, PARENT+1) };
            let (at, rollup, proof) = if act == OP { (BASE_HEAD, BASE, r.op()?) } else { (HOOD_HEAD, ROBINHOOD, r.orbit()?) };
            let (hash, h) = rollup.anchor_at(&parent, &proof)?;
            if act == OP && h.number != s[4] { return Err("unexpected Base height".into()); }
            s[at] = h.number;
            put(&mut s, at+1, hash);
            put(&mut s, at+5, h.state);
        }
        SHOWN | SETTLE if flags & OP != 0 && (act != SETTLE || slot >= s[6]) => {
            let word = storage_word(&get(&s, BASE_HEAD+5), &POOL, &[0;32], &r.path()?, &r.path()?)?;
            s[PRICE] = price(word);
            if act == SETTLE {
                let vector = pays(s[5], s[PRICE]);
                s[PRICE+1..].copy_from_slice(&vector);
            }
        }
        PAID if flags & SHOWN != 0 && slot >= s[6] => {
            let vector = pays(s[5], s[PRICE]);
            s[PRICE+1..].copy_from_slice(&vector);
        }
        UNWIND => {
            // PartitionKey::even(11, SET), including its prefix rounding.
            let at = |i: usize| (1u64 << 27) * i as u64 / 11;
            for i in 0..11 {
                s[PRICE+1+i] = at(i+1) - at(i);
            }
        }
        _ => return Err("unexpected finality transition".into()),
    }
    if !r.0.is_empty() { return Err("trailing finality input".into()); }
    s[FLAGS] |= act;
    Ok(s)
}
