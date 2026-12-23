//! Price two parts of the binary WHIR verifier on real public openings.
//! Separate transport scratch. No authority. Roots, draws and reference outputs come from
//! a fixture. This entry point never verifies a product proof or a spend.
#![no_std]

use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();
pinocchio::program_entrypoint!(process, 2);

#[cfg(feature = "rate8")]
mod exit;
mod basis;
mod fold;
mod merkle;

#[cfg(feature = "rate8")]
const SHAPE: [(u32, usize, usize); 3] = [(21, 27, 128), (19, 22, 384), (18, 17, 384)];
#[cfg(not(feature = "rate8"))]
const SHAPE: [(u32, usize, usize); 3] = [(18, 43, 128), (16, 31, 384), (15, 22, 384)];
const N0: usize = SHAPE[0].1;
const N1: usize = SHAPE[1].1;
const N2: usize = SHAPE[2].1;
const DRAWS: usize = 768 + 4 * (N0 + N1 + N2);
const ROW_BYTES: usize = N0 * 128 + (N1 + N2) * 384;

fn process(program: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    // Stage [writer, cursor, payload] with signed, contiguous writes.
    // The two isolated read-only kernels below use separate input frames.
    if let [2, a, b, c, d, bytes @ ..] = ix {
        let [writer, scratch] = accounts else {
            return Err(ProgramError::NotEnoughAccountKeys);
        };
        if !scratch.owned_by(program)
            || !writer.is_signer()
            || !scratch.is_writable()
            || bytes.is_empty()
        {
            return Err(ProgramError::InvalidArgument);
        }
        let initial = scratch.is_signer();
        let mut dst = scratch.try_borrow_mut()?;
        let off = u32::from_le_bytes([*a, *b, *c, *d]) as usize;
        if off == 0 && initial && dst.len() >= 36 && dst[..32] == [0; 32] {
            dst[..32].copy_from_slice(writer.address().as_ref());
        }
        if dst.len() < 36
            || &dst[..32] != writer.address().as_ref()
            || dst[32..36] != ix[1..5]
            || off + bytes.len() > dst.len() - 36
        {
            return Err(ProgramError::InvalidAccountData);
        }
        dst[36 + off..36 + off + bytes.len()].copy_from_slice(bytes);
        dst[32..36].copy_from_slice(&((off + bytes.len()) as u32).to_le_bytes());
        return Ok(());
    }
    if let [3, words, start, end, a, b, c, d] = ix {
        let [scratch, reference] = accounts else {
            return Err(ProgramError::NotEnoughAccountKeys);
        };
        let bad = ProgramError::InvalidInstructionData;
        if !scratch.owned_by(program) || *words > 1 || start >= end || *end > 3 {
            return Err(bad);
        }
        let data = scratch.try_borrow()?;
        let oracle = reference.try_borrow()?;
        let rows = if *words == 1 { 3084 } else { 4620 };
        let first = rows + ROW_BYTES;
        if data.len() < 36 + first || oracle.len() < DRAWS {
            return Err(bad);
        }
        let wire = &data[36..];
        if data[32..36] != (wire.len() as u32).to_le_bytes() {
            return Err(bad);
        }
        let second = first + 32 * u16::from_le_bytes([*a, *b]) as usize;
        let third = second + 32 * u16::from_le_bytes([*c, *d]) as usize;
        if third > wire.len() {
            return Err(bad);
        }
        for tree in *start..*end {
            let i = tree as usize;
            let root = [36, rows - 1504, rows - 1256][i];
            let r = [rows, rows + N0 * 128, rows + N0 * 128 + N1 * 384, first];
            let q = [768, 768 + N0 * 4, 768 + (N0 + N1) * 4, DRAWS];
            let path = [first, second, third, wire.len()];
            let frame = merkle::Frame {
                root: &wire[root..root + 32],
                rows: &wire[r[i]..r[i + 1]],
                draws: &oracle[q[i]..q[i + 1]],
                tape: &wire[path[i]..path[i + 1]],
            };
            merkle::verify(tree, &frame)?;
            fold::run(
                &[tree, 0, SHAPE[i].1 as u8],
                &oracle,
                Some((frame.rows, &wire[rows - 1008..rows - 240])),
            )?;
        }
        return Ok(());
    }
    #[cfg(feature = "rate8")]
    if let [5, args @ ..] = ix {
        let [scratch, reference] = accounts else {
            return Err(ProgramError::NotEnoughAccountKeys);
        };
        let data = scratch.try_borrow()?;
        if !scratch.owned_by(program) || data.len() < 36 {
            return Err(ProgramError::InvalidAccountData);
        }
        // Only expose the contiguous bytes already uploaded. A non-final
        // tree can be metered as soon as its last sibling is available.
        let cursor = u32::from_le_bytes(data[32..36].try_into().unwrap()) as usize;
        let uploaded = data[36..]
            .get(..cursor)
            .ok_or(ProgramError::InvalidAccountData)?;
        return exit::run(args, uploaded, data.len() - 36, &reference.try_borrow()?);
    }
    if ix == [4] {
        let [payer, scratch] = accounts else {
            return Err(ProgramError::NotEnoughAccountKeys);
        };
        if !scratch.owned_by(program)
            || !payer.is_signer()
            || scratch.try_borrow()?.get(..32) != Some(payer.address().as_ref())
        {
            return Err(ProgramError::InvalidAccountData);
        }
        payer.set_lamports(
            payer
                .lamports()
                .checked_add(scratch.lamports())
                .ok_or(ProgramError::ArithmeticOverflow)?,
        );
        scratch.set_lamports(0);
        return scratch.close();
    }
    let [input] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let data = input.try_borrow()?;
    match ix {
        [0, tree] => merkle::run(core::slice::from_ref(tree), &data),
        [1, args @ ..] if args.len() == 3 => fold::run(args, &data, None),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
