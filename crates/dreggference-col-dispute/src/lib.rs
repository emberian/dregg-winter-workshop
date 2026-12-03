// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Objective verdict for one registered PTQ1_0 column and one committed Q5 ciphertext row,
//! backed directly by `#![no_std]` zero-alloc `hfhss-wire::col_dispute`.
//!
//! Input width `K` is `5120` in `198 B` `PTJ1` cases, or one of [`WIDTHS`] (`6144`, `10240`,
//! `17408`) recorded in `u32` LE at `[198..202]` in `202 B` wide `PTJ1` cases. `PTC1` column
//! caches use the `45 + (K / 128) * 29` layout for every width (`1205`, `1437`, `2365`, `3989` B).
#![no_std]

use hfhss_wire::col_dispute::{
    authenticate_ptc1_next, col_dispute_cache_size, resolve_ptj1_with, COL_DISPUTE_CACHE_TAG,
    COL_DISPUTE_JOB_SIZE, COL_DISPUTE_JOB_SIZE_EXT, COL_DISPUTE_JOB_TAG, COL_DISPUTE_MAX_N,
    COL_DISPUTE_NODE_DOMAIN, COL_DISPUTE_OUTPUT_DOMAIN, COL_DISPUTE_ROW_DOMAIN,
    COL_DISPUTE_SBF_K, COL_DISPUTE_WIDTHS, TILE,
};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use solana_sha256_hasher::hashv;

pinocchio::program_entrypoint!(process, 3);
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();

pub const K: usize = COL_DISPUTE_SBF_K;
/// Supported Bonsai-27B inner widths `K`.
pub const WIDTHS: [usize; 4] = COL_DISPUTE_WIDTHS;
pub const Q5: i64 = hfhss_wire::fp61::Q5 as i64;
const GROUP: usize = TILE;
pub const CACHE_SIZE: usize = cache_size(K);
pub const JOB_SIZE: usize = COL_DISPUTE_JOB_SIZE;
/// Wide `PTJ1` case recording `k: u32 LE` at `[198..202]`.
pub const WIDE_JOB_SIZE: usize = COL_DISPUTE_JOB_SIZE_EXT;

pub const ROW_DOMAIN: &[u8] = COL_DISPUTE_ROW_DOMAIN;
pub const OUTPUT_DOMAIN: &[u8] = COL_DISPUTE_OUTPUT_DOMAIN;
pub const NODE_DOMAIN: &[u8] = COL_DISPUTE_NODE_DOMAIN;
const CACHE: &[u8] = &COL_DISPUTE_CACHE_TAG;
const JOB: &[u8] = &COL_DISPUTE_JOB_TAG;
const BAD: ProgramError = ProgramError::InvalidInstructionData;

pub const fn cache_size(k: usize) -> usize {
    col_dispute_cache_size(k)
}

fn cache_width(cache: &[u8]) -> Result<usize, ProgramError> {
    WIDTHS
        .iter()
        .copied()
        .find(|&k| cache.len() == cache_size(k))
        .ok_or(ProgramError::InvalidAccountData)
}

fn u32le(b: &[u8]) -> u32 {
    u32::from_le_bytes(b.try_into().unwrap())
}

// model = canonical Ptq1WeightTree root || n || j.
fn dimensions(model: &[u8]) -> Result<(usize, usize), ProgramError> {
    let n = u32le(&model[32..36]) as usize;
    let j = u32le(&model[36..40]) as usize;
    if n == 0 || n % GROUP != 0 || n > COL_DISPUTE_MAX_N || j >= n {
        return Err(BAD);
    }
    Ok((n, j))
}

fn initialize(dst: &mut [u8], tag: &[u8], size: usize, statement: &[u8]) -> ProgramResult {
    if dst.len() != size || dst[..4] != [0; 4] {
        return Err(ProgramError::InvalidAccountData);
    }
    dst[..4].copy_from_slice(tag);
    dst[4..4 + statement.len()].copy_from_slice(statement);
    Ok(())
}

fn map_wire_err(code: u32) -> ProgramError {
    match code {
        0 => ProgramError::InvalidAccountData,
        other => ProgramError::Custom(other),
    }
}

fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (tag, args) = data.split_first().ok_or(BAD)?;
    let (state, rest) = accounts
        .split_first_mut()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !state.owned_by(id) || !state.is_writable() {
        return Err(ProgramError::InvalidAccountOwner);
    }
    // Initialization requires the state keypair. Its signature also authorizes rent recovery.
    if *tag == 5 {
        let (recipient, source_accounts) = rest.split_first_mut().ok_or(BAD)?;
        {
            let data = state.try_borrow()?;
            if matches!(data.len(), JOB_SIZE | WIDE_JOB_SIZE)
                && &data[..4] == JOB
                && data[166..198] != [0; 32]
            {
                let [source] = source_accounts else {
                    return Err(BAD);
                };
                if source.address().as_ref() != &data[166..198] {
                    return Err(BAD);
                }
                let job = source.try_borrow()?;
                // The case key precedes the opener, deadline and slash mask.
                if !job.is_empty()
                    && (!matches!(job.get(..8), Some(b"DRGJOB02" | b"DRGJOB03"))
                        || job.len() < 1741
                        || &job[1669..1701] == state.address().as_ref())
                {
                    return Err(BAD);
                }
            } else if !source_accounts.is_empty() {
                return Err(BAD);
            }
        }
        if !args.is_empty()
            || !state.is_signer()
            || !recipient.is_writable()
            || recipient.address() == state.address()
        {
            return Err(BAD);
        }
        let balance = recipient
            .lamports()
            .checked_add(state.lamports())
            .ok_or(BAD)?;
        recipient.set_lamports(balance);
        return state.close();
    }
    let signer = state.is_signer();
    let mut dst = state.try_borrow_mut()?;
    match (tag, rest) {
        // Freeze model root, N, M, input-row tree and claimant before signing any output.
        (0, []) if matches!(args.len(), 136 | 140) && signer => {
            let n = u32le(&args[32..36]) as usize;
            if n == 0 || n % GROUP != 0 || n > COL_DISPUTE_MAX_N || u32le(&args[36..40]) == 0 {
                return Err(BAD);
            }
            let size = if args.len() == 136 {
                JOB_SIZE
            } else {
                let k = u32le(&args[136..140]) as usize;
                if k == K || !WIDTHS.contains(&k) {
                    return Err(BAD);
                }
                WIDE_JOB_SIZE
            };
            initialize(&mut dst, JOB, size, &args[..104])?;
            dst[166..198].copy_from_slice(&args[104..136]);
            if size == WIDE_JOB_SIZE {
                dst[198..202].copy_from_slice(&args[136..140]);
            }
            Ok(())
        }
        // The escrow job PDA authenticates the response already attested on chain.
        (6, [job]) if matches!(args.len(), 136 | 140) && signer && job.is_signer() => {
            let n = u32le(&args[32..36]) as usize;
            if n == 0 || n % GROUP != 0 || n > COL_DISPUTE_MAX_N || u32le(&args[36..40]) == 0 {
                return Err(BAD);
            }
            let size = if args.len() == 136 {
                JOB_SIZE
            } else {
                let k = u32le(&args[136..140]) as usize;
                if k == K || !WIDTHS.contains(&k) {
                    return Err(BAD);
                }
                WIDE_JOB_SIZE
            };
            initialize(&mut dst, JOB, size, &args[..104])?;
            if size == WIDE_JOB_SIZE {
                dst[198..202].copy_from_slice(&args[136..140]);
            }
            dst[108..140].copy_from_slice(&args[104..136]);
            dst[140] = 1;
            dst[166..198].copy_from_slice(job.address().as_ref());
            Ok(())
        }
        (1, [claimant]) if args.len() == 32 => {
            if !matches!(dst.len(), JOB_SIZE | WIDE_JOB_SIZE) || &dst[..4] != JOB || dst[140] != 0 {
                return Err(ProgramError::InvalidAccountData);
            }
            if !claimant.is_signer() || claimant.address().as_ref() != &dst[76..108] {
                return Err(ProgramError::MissingRequiredSignature);
            }
            dst[108..140].copy_from_slice(args);
            dst[140] = 1;
            Ok(())
        }
        (2, []) if args.len() == 40 && signer => {
            dimensions(args)?;
            let size = cache_size(cache_width(&dst)?);
            initialize(&mut dst, CACHE, size, args)
        }
        (3, [witness]) if args.len() == 4 => {
            let _ = cache_width(&dst)?;
            authenticate_ptc1_next(&mut dst, &witness.try_borrow()?, u32le(args) as usize)
                .map_err(map_wire_err)
        }
        (4, [cache, witness]) if args.len() == 8 && cache.owned_by(id) => {
            let cache_bytes = cache.try_borrow()?;
            let _ = cache_width(&cache_bytes)?;
            let bytes = witness.try_borrow()?;
            let witness = bytes.get(u32le(&args[..4]) as usize..).ok_or(BAD)?;
            resolve_ptj1_with(
                &mut dst,
                &cache_bytes,
                witness,
                u32le(&args[4..]),
                |t, row| hashv(&[ROW_DOMAIN, &t.to_le_bytes(), row]).to_bytes(),
                |t, j, claimed| {
                    hashv(&[OUTPUT_DOMAIN, &t.to_le_bytes(), &j.to_le_bytes(), claimed]).to_bytes()
                },
                |l, r| hashv(&[NODE_DOMAIN, l, r]).to_bytes(),
            )
            .map_err(map_wire_err)
        }
        _ => Err(BAD),
    }
}
