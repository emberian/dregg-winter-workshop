//! Meter the salted Exit2 trees on the staged decision. Draws and expected
//! values are supplied separately. Neither the statement nor WHIR is proved.
use crate::{
    fold::{base, evaluate, ext, fold, point, word},
    merkle,
};
use dsig_solana_wire::field::{Ext3, PreMulExt3};
use pinocchio::{ProgramResult, error::ProgramError};
const BAD: ProgramError = ProgramError::InvalidInstructionData;

struct Tree {
    depth: u32,
    count: usize,
    width: usize,
    vars: usize,
    draw: usize,
    root: usize,
}

#[inline(never)]
fn check<const PAIRS: usize, const COINS: usize, const N: usize>(
    tree: &Tree,
    frame: &merkle::Frame<'_>,
    oracle: &[u8],
    answers: &[u8],
    poly: &[u8],
) -> ProgramResult {
    let mut bases = [Ext3::ZERO; 27];
    if COINS == 0 {
        if PAIRS == 8 {
            base::<16>(frame.rows, oracle, tree.draw, &mut bases);
        } else {
            base::<32>(frame.rows, oracle, tree.draw, &mut bases);
        }
    }
    let coins: [_; COINS] =
        core::array::from_fn(|i| PreMulExt3::new(ext(oracle, 24 * (tree.draw + i))));
    let coeffs: [Ext3; N] = core::array::from_fn(|i| ext(poly, 24 * i));
    for (i, row) in frame.rows.chunks_exact(tree.width).enumerate() {
        let idx =
            u32::from_be_bytes(frame.draws[i * 4..i * 4 + 4].try_into().map_err(|_| BAD)?) as usize;
        let value = if COINS == 0 {
            bases[i]
        } else {
            fold::<PAIRS>(row, &coins)
        };
        let at = i * (24 + 8 * tree.vars);
        if value != ext(answers, at) {
            return Err(ProgramError::Custom(1));
        }
        for j in 0..tree.vars {
            if point(idx >> (tree.vars - 1 - j)) != word(answers, at + 24 + 8 * j) {
                return Err(ProgramError::Custom(2));
            }
        }
        if N != 0 && evaluate(&coeffs, idx)? != value {
            return Err(ProgramError::Custom(3));
        }
    }
    Ok(())
}

#[inline(never)]
pub fn run(args: &[u8], wire: &[u8], total: usize, oracle: &[u8]) -> ProgramResult {
    let &[trees, start, end, a, b, c, d] = args else {
        return Err(BAD);
    };
    if start >= end || end > trees || (end == trees && wire.len() != total) {
        return Err(BAD);
    }
    // Depth, query count, row bytes, remaining variables, first coin, root offset.
    const THREE: [Tree; 3] = [
        Tree {
            depth: 19,
            count: 27,
            width: 128,
            vars: 11,
            draw: 11,
            root: 168,
        },
        Tree {
            depth: 18,
            count: 22,
            width: 192,
            vars: 8,
            draw: 17,
            root: 4520,
        },
        Tree {
            depth: 17,
            count: 18,
            width: 192,
            vars: 5,
            draw: 22,
            root: 4720,
        },
    ];
    const TWO: [Tree; 2] = [
        Tree {
            depth: 18,
            count: 27,
            width: 256,
            vars: 10,
            draw: 11,
            root: 168,
        },
        Tree {
            depth: 18,
            count: 18,
            width: 384,
            vars: 6,
            draw: 18,
            root: 4568,
        },
    ];
    let (layout, mut row, poly, mut q) = match trees {
        3 => (&THREE[..], 9552, 4920, 30 * 24),
        2 if [c, d] == [0; 2] => (&TWO[..], 10264, 4816, 28 * 24),
        _ => return Err(BAD),
    };
    let mut salt = row;
    let mut answer = q;
    let mut size = q;
    for t in layout {
        salt += t.count * t.width;
        answer += 4 * t.count;
        size += (4 + 24 + 8 * t.vars) * t.count;
    }
    let mut path = salt + 16 * (answer - q);
    if oracle.len() != size || wire.len() < path {
        return Err(BAD);
    }
    for (i, t) in layout.iter().take(end as usize).enumerate() {
        let next = if i + 1 == layout.len() {
            wire.len()
        } else {
            path + 32 * u16::from_le_bytes([[a, b], [c, d]][i]) as usize
        };
        if next > wire.len() {
            return Err(BAD);
        }
        if (start..end).contains(&(i as u8)) {
            let frame = merkle::Frame {
                root: &wire[t.root..t.root + 32],
                rows: &wire[row..row + t.count * t.width],
                draws: &oracle[q..q + 4 * t.count],
                tape: &wire[path..next],
            };
            merkle::verify_shape(
                (t.depth, t.count, t.width),
                &frame,
                Some(&wire[salt..salt + 64 * t.count]),
            )?;
            let answers = &oracle[answer..];
            let poly = &wire[poly..];
            match (trees, i) {
                (3, 0) => check::<8, 0, 0>(t, &frame, oracle, answers, poly)?,
                (3, 1) => check::<4, 3, 0>(t, &frame, oracle, answers, poly)?,
                (3, 2) => check::<4, 3, 32>(t, &frame, oracle, answers, poly)?,
                (2, 0) => check::<16, 0, 0>(t, &frame, oracle, answers, poly)?,
                (2, 1) => check::<8, 4, 64>(t, &frame, oracle, answers, poly)?,
                _ => return Err(BAD),
            }
        }
        row += t.count * t.width;
        salt += t.count * 64;
        q += 4 * t.count;
        answer += t.count * (24 + 8 * t.vars);
        path = next;
    }
    Ok(())
}
