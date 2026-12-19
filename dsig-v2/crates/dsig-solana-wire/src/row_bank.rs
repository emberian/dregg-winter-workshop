//! Each hidden message is a public send plus a mask slot. Pulling all
//! folded zero checks back to the sends gives both the bank coefficients
//! and the multipliers for the public wire values. Apply these just once.
//! The caller must replay the prefix first, then bind this bank and check
//! the opening. No residual by itself establishes acceptance.
mod batch;
mod keccak;
mod pointer;
mod word;
use crate::field::{Ext5 as F, SlabExt};
use crate::row_tree::suffix::{tower_element, wire_word};
const SLOTS: usize = 578;
const OUT: usize = 40 * (1 + SLOTS);
const CURSOR: usize = OUT;
const WORK: usize = CURSOR + 8;
pub const SCRATCH: usize = WORK + word::SCRATCH + keccak::SCRATCH + pointer::SCRATCH;
fn get(b: &[u8], i: usize) -> F {
    F::read_le(b, 40 * i)
}
fn add(b: &mut [u8], i: usize, x: F) {
    (get(b, i) ^ x).write_le(b, 40 * i)
}
fn lift(b: &[u8], offset: usize) -> F {
    tower_element(b[offset..offset + 40].try_into().unwrap())
}
fn draw(f: &[u8], i: usize) -> F {
    lift(f, 64 * i)
}
fn wire(v: F) -> F {
    F(v.0.map(wire_word))
}

// A hidden multiplication uses three slots: product, alpha and cross.
// The chi gates have a first factor of 1 + t1.
#[inline(never)]
fn products(frames: &[u8], proof: &[u8], out: &mut [u8], powers: &[u8]) -> F {
    let mut constant = F::ZERO;
    let e_keccak = draw(frames, 241);
    for i in 0..7 {
        let (slot, left, e, z, q) = if i == 0 {
            (96, 54, draw(frames, 50), lift(proof, 3968), 2)
        } else {
            let l = i - 1;
            (
                520 + 3 * l,
                143 + 52 * l + 50,
                e_keccak,
                lift(proof, 21432 + 40 * l),
                14 + 2 * l,
            )
        };
        let (opens, ties) = (get(powers, q), get(powers, q + 1));
        add(out, left, opens * e);
        add(out, slot + 1, opens);
        constant ^= opens * (if i == 0 { z } else { z ^ e });
        add(out, left + 1, ties * z);
        add(out, slot, ties * e);
        add(out, slot + 2, ties);
    }
    constant
}
fn segment(out: &mut [u8], base: usize, selector: [F; 2], scale: F) {
    let x = scale * selector[0];
    let y = scale * selector[1];
    let xy = x * selector[1];
    for (i, v) in [scale ^ x ^ y ^ xy, x ^ xy, y ^ xy, xy].into_iter().enumerate() {
        add(out, base + i, v);
    }
}
#[inline(never)]
fn previous(out: &mut [u8], f: &[u8], layer: usize, scale: F) {
    if layer == 0 {
        let start = 78 * 64 + 17 * 40;
        segment(out, 139, [lift(f, start), lift(f, start + 40)], scale);
    } else {
        let beta = draw(f, 109 + 20 * (layer - 1));
        let first = 143 + 52 * (layer - 1) + 49;
        add(out, first, scale);
        let next = scale * beta;
        add(out, first + 1, next);
        add(out, first + 2, next * beta);
    }
}
/// Position rounds have coefficient x on the previous claim, so
/// accumulate backwards. Pack rounds have unit coefficient instead.
#[inline(never)]
fn layer(out: &mut [u8], frames: &[u8], factors: &[u8], l: usize, weight: F) -> F {
    let base = 143 + 52 * l;
    let rhs = weight * get(factors, 6 + l);
    add(out, base + 49, rhs);
    add(out, 520 + 3 * l, rhs);
    let mut scale = weight;
    for i in (0..11).rev() {
        let x = draw(frames, 98 + 20 * l + i);
        let sx = scale * x;
        let sx2 = sx * x;
        add(out, base + 16 + 3 * i, scale);
        add(out, base + 17 + 3 * i, sx ^ sx2);
        add(out, base + 18 + 3 * i, sx ^ sx2 * x);
        scale = sx;
    }
    for i in 0..8 {
        let r = if l == 0 {
            lift(frames, 78 * 64 + (11 + i) * 40)
        } else {
            draw(frames, 90 + 20 * (l - 1) + i)
        };
        let x = draw(frames, 90 + 20 * l + i);
        add(out, base + 2 * i, scale * (r ^ x));
        add(out, base + 2 * i + 1, scale * (r ^ x.square()));
    }
    previous(out, frames, l, scale);
    scale * get(factors, l)
}
#[inline(never)]
fn bottom(out: &mut [u8], f: &[u8], factors: &[u8], weight: F) {
    let mut scale = weight;
    for i in (0..11).rev() {
        let x = draw(f, 210 + i);
        let sx = scale * x;
        add(out, 455 + 2 * i, scale);
        add(out, 456 + 2 * i, sx ^ sx * x);
        scale = sx;
    }
    previous(out, f, 6, scale);
    segment(
        out,
        477,
        [draw(f, 196), draw(f, 197)],
        weight * get(factors, 12),
    );
}
// The product alpha slots have no associated public send.
fn send(i: usize) -> Option<usize> {
    Some(match i {
        0..57 => 32 + 40 * i,
        57..96 => 2320 + 40 * (i - 57),
        96 => 3888,
        97 => return None,
        98 => 3928,
        99..139 => 4032 + 40 * (i - 99),
        139..481 => 5672 + 40 * (i - 139),
        481..520 => 19384 + 40 * (i - 481),
        520..538 => match (i - 520) % 3 {
            0 => 20952 + 40 * ((i - 520) / 3),
            1 => return None,
            _ => 21192 + 40 * ((i - 520) / 3),
        },
        _ => 21744 + 40 * (i - 538),
    })
}
#[inline(never)]
fn residual(proof: &[u8], buf: &mut [u8], from: usize, to: usize) {
    let mut value = get(buf, 0);
    for i in from..to {
        let c = get(buf, i + 1);
        if let Some(at) = send(i) {
            value ^= c * lift(proof, at);
        }
    }
    if to == SLOTS {
        value = wire(value);
    }
    value.write_le(buf, 0);
}
/// Query order is fixed by Recorder::zero, seal_verifier, then the batch.
#[inline(never)]
fn reduce(phase: u8, frames: &[u8], proof: &[u8], scratch: &mut [u8]) -> Option<()> {
    let (output, work) = scratch.split_at_mut(WORK);
    let (word_s, rest) = work.split_at_mut(word::SCRATCH);
    let (k, p) = rest.split_at(keccak::SCRATCH);
    // Only the first five WordAnd results remain live after phase 0.
    // Reuse the dead table for the powers of the single bank challenge.
    let (word_s, powers) = word_s.split_at_mut(5 * 40);
    let out = &mut output[40..OUT];
    let constant = match phase {
        3 => {
            let lambda = draw(frames, 263).pre_mul();
            let mut pow = F::ONE;
            pow.write_le(powers, 0);
            for i in 1..27 {
                pow = F::pre_mul_apply(&lambda, pow);
                pow.write_le(powers, i * 40);
            }
            let ws = word::hidden(
                frames,
                word_s,
                out,
                [F::ONE, get(powers, 1), get(powers, 4), get(powers, 5)],
            )?;
            let prods = products(frames, proof, out, powers);
            ws ^ prods
                ^ layer(out, frames, k, 0, get(powers, 6))
                ^ layer(out, frames, k, 1, get(powers, 7))
        }
        4 => {
            let mut acc = F::ZERO;
            for l in 2..6 {
                acc ^= layer(out, frames, k, l, get(powers, 6 + l));
            }
            bottom(out, frames, k, get(powers, 12));
            acc ^ pointer::hidden(frames, p, out, get(powers, 13))?
        }
        5 => batch::hidden(frames, proof, out, get(powers, 26))?,
        _ => return None,
    };
    add(output, 0, constant);
    Some(())
}

/// Supply verifier-owned, initially zeroed scratch. On completion, the
/// wire residual is followed by 578 native tower coefficients.
#[inline(never)]
pub fn step(statement: &[u8], proof: &[u8], frames: &[u8], scratch: &mut [u8]) -> Option<bool> {
    if statement.len() != crate::row_stage::STATEMENT || proof.len() < 23384 || frames.len() != 264 * 64 {
        return None;
    }
    let s = scratch.get_mut(..SCRATCH)?;
    let phase = s[CURSOR];
    let done = match phase {
        0 => word::step(statement, frames, &mut s[WORK..WORK + word::SCRATCH])?,
        1 => {
            let (k, p) = s[WORK + word::SCRATCH..].split_at_mut(keccak::SCRATCH);
            let done = keccak::step(frames, k)?;
            // The last linear map leaves room for the shared address table.
            if done { pointer::step(frames, p)?; }
            done
        }
        2 => pointer::step(frames, &mut s[WORK + word::SCRATCH + keccak::SCRATCH..])?,
        3..=5 => {
            reduce(phase, frames, proof, s)?;
            // Layer 2 still updates 244..246 and the pointer updates
            // 139..142. The batch adds
            // to 95, 138, 519 and 538..578. Contract only sealed ranges.
            match phase {
                3 => {
                    residual(proof, s, 0, 95);
                    residual(proof, s, 96, 138);
                    residual(proof, s, 143, 244);
                }
                4 => {
                    residual(proof, s, 139, 143);
                    residual(proof, s, 244, 461);
                }
                _ => {
                    residual(proof, s, 95, 96);
                    residual(proof, s, 138, 139);
                    residual(proof, s, 461, SLOTS);
                }
            }
            true
        }
        _ => return None,
    };
    if done {
        s[CURSOR] += 1;
    }
    Some(phase == 5)
}

/// Compare the incremental retirement schedule against one dense contraction
/// after ALL contributors have finished. In particular, no unfinished weight
/// may be multiplied into the wire residual and then updated later.
#[test]
fn staged_bank_matches_dense_contraction() {
    extern crate std;
    let data = |n: usize| -> std::vec::Vec<u8> {
        let mut x = 71u64;
        (0..n).map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x as u8
        }).collect()
    };
    let (statement, proof, frames) = (data(crate::row_stage::STATEMENT), data(23384), data(264 * 64));
    let mut bank = std::vec![0; SCRATCH];
    for _ in 0..128 {
        if bank[CURSOR] == 3 { break; }
        assert_eq!(step(&statement, &proof, &frames, &mut bank), Some(false));
    }
    assert_eq!(bank[CURSOR], 3);
    let mut dense = bank.clone();
    for phase in 3..=5 {
        reduce(phase, &frames, &proof, &mut dense).unwrap();
        assert_eq!(step(&statement, &proof, &frames, &mut bank), Some(phase == 5));
        assert_eq!(&bank[40..OUT], &dense[40..OUT]);
    }
    let mut expected = get(&dense, 0);
    for i in 0..SLOTS {
        if let Some(at) = send(i) {
            expected ^= get(&dense, i + 1) * lift(&proof, at);
        }
    }
    assert_eq!(get(&bank, 0), wire(expected));
    assert_eq!(step(&statement, &proof, &frames, &mut bank), None);
}

/// Differential against the native bank before expanding each coefficient
/// into five consecutive powers of the tower generator. The export is only
/// read after deriving the bank from the statement and raw proof.
#[test]
#[ignore = "set ROW_EVERYDAY_FIXTURES or ROW_FIXTURES to browser export directories"]
fn reconstructed_bank_matches_native() {
    extern crate std;
    use crate::keccak::HostKeccak256;
    use crate::row_prefix::{FRAMES_BYTES, SCRATCH_BYTES, replay};
    use crate::row_tree::suffix::Schedule;
    let mut checked = 0;
    for (key, schedule) in [
        ("ROW_EVERYDAY_FIXTURES", Schedule::Everyday80),
        ("ROW_FIXTURES", Schedule::Standard128),
    ] {
        let Some(dir) = std::env::var_os(key) else {
            continue;
        };
        let read = |name| std::fs::read(std::path::Path::new(&dir).join(name)).unwrap();
        let statement = read("row-statement.bin");
        let proof = read("row-proof.bin");
        let mut pre = std::vec![0; SCRATCH_BYTES];
        replay(&HostKeccak256, schedule, &statement, &proof, &mut pre).unwrap();
        let frames = &pre[..FRAMES_BYTES];
        let mut bank = std::vec![0; SCRATCH];
        let mut steps = 0;
        while !step(&statement, &proof, frames, &mut bank).unwrap() {
            steps += 1;
            assert!(steps < 128);
        }
        assert_eq!(step(&statement, &proof, frames, &mut bank), None);
        let expected = read("row-bind.bin");
        assert_eq!(&bank[..40], &expected[984..1024]);
        for i in 0..SLOTS {
            let first = 1040 + i * 5 * 48;
            assert_eq!(
                &wire(get(&bank, i + 1)).to_bytes(),
                &expected[first..first + 40],
                "slot {i}"
            );
        }
        checked += 1;
    }
    assert!(checked > 0);
}
