// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Objective verdict for one registered PTQ1_0 column and one committed Q5 ciphertext row.
//!
//! The input width `K` is 5120 unless an attested case records one of the
//! other [`WIDTHS`]. The width a verdict is about is the case's: a column
//! cache of another width cannot resolve it.
#![no_std]

use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    TurboShake256, TurboShake256Core,
};
use solana_sha256_hasher::hashv;

pinocchio::program_entrypoint!(process, 3);
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();

pub const K: usize = 5120;
/// Input widths the court judges.
pub const WIDTHS: [usize; 4] = [5120, 6144, 10240, 17408];
pub const Q5: i64 = 771_400_770_593;
const GROUP: usize = 128;
const BLOCK: usize = 28;
const TILE_BYTES: usize = GROUP * (BLOCK + 1);
pub const CACHE_SIZE: usize = cache_size(K);
pub const JOB_SIZE: usize = 198;
/// An attested case that records its width at `[198..202]`.
pub const WIDE_JOB_SIZE: usize = 202;

pub const fn cache_size(k: usize) -> usize {
    45 + k / GROUP * (BLOCK + 1)
}

fn cache_groups(cache: &[u8]) -> Result<usize, ProgramError> {
    WIDTHS
        .iter()
        .find(|&&k| cache.len() == cache_size(k))
        .map(|&k| k / GROUP)
        .ok_or(ProgramError::InvalidAccountData)
}

fn job_width(job: &[u8]) -> Result<usize, ProgramError> {
    match job.len() {
        JOB_SIZE => Ok(K),
        WIDE_JOB_SIZE => {
            let k = u32le(&job[198..202]) as usize;
            if k != K && WIDTHS.contains(&k) {
                Ok(k)
            } else {
                Err(ProgramError::InvalidAccountData)
            }
        }
        _ => Err(ProgramError::InvalidAccountData),
    }
}
pub const ROW_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
const CACHE: &[u8] = b"PTC1";
const JOB: &[u8] = b"PTJ1";
pub const OUTPUT_DOMAIN: &[u8] = b"dreggference/Yq5/v1";
pub const NODE_DOMAIN: &[u8] = b"dreggference/matrix-node/v1";
const BAD: ProgramError = ProgramError::InvalidInstructionData;

fn u32le(b: &[u8]) -> u32 {
    u32::from_le_bytes(b.try_into().unwrap())
}

fn digest(domain: u8, parts: &[&[u8]]) -> [u8; 32] {
    let mut sponge = TurboShake256::from_core(TurboShake256Core::new(domain));
    for part in parts {
        sponge.update(part);
    }
    let mut result = [0; 32];
    sponge.finalize_xof().read(&mut result);
    result
}

// model = canonical Ptq1WeightTree root || n || j.
fn dimensions(model: &[u8]) -> Result<(usize, usize), ProgramError> {
    let n = u32le(&model[32..36]) as usize;
    let j = u32le(&model[36..40]) as usize;
    if n == 0 || n % GROUP != 0 || j >= n {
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

fn authenticate_next(cache: &mut [u8], witness: &[u8], offset: usize) -> ProgramResult {
    let groups = cache_groups(cache)?;
    if &cache[..4] != CACHE || cache[44] as usize >= groups {
        return Err(ProgramError::InvalidAccountData);
    }
    let (n, j) = dimensions(&cache[4..44])?;
    let bl = cache[44] as usize;
    let bj = j / GROUP;
    let tile_cols = n / GROUP;
    let mut idx = bl * tile_cols + bj;
    let depth = (groups * tile_cols)
        .checked_next_power_of_two()
        .ok_or(BAD)?
        .trailing_zeros() as usize;
    let end = offset.checked_add(TILE_BYTES + 32 * depth).ok_or(BAD)?;
    let proof = witness.get(offset..end).ok_or(BAD)?;
    let (tile, path) = proof.split_at(TILE_BYTES);
    let mut h = digest(
        0x10,
        &[
            b"P",
            &(bl as u32).to_le_bytes(),
            &(bj as u32).to_le_bytes(),
            tile,
        ],
    );
    for sibling in path.chunks_exact(32) {
        h = if idx & 1 == 0 {
            digest(0x11, &[&h, sibling])
        } else {
            digest(0x11, &[sibling, &h])
        };
        idx >>= 1;
    }
    if h != cache[4..36] {
        return Err(ProgramError::Custom(1));
    }
    let col = j % GROUP;
    let at = 45 + bl * (BLOCK + 1);
    cache[at..at + BLOCK].copy_from_slice(&tile[col * BLOCK..(col + 1) * BLOCK]);
    cache[at + BLOCK] = tile[GROUP * BLOCK + col];
    cache[44] += 1;
    Ok(())
}

#[inline(always)]
fn signed_i40(b: &[u8]) -> i64 {
    (b[0] as i64)
        | ((b[1] as i64) << 8)
        | ((b[2] as i64) << 16)
        | ((b[3] as i64) << 24)
        | ((b[4] as i8 as i64) << 32)
}

// PTQ1 stores strips of interleaved base-three digits. Traversing one digit plane
// at a time reads consecutive i40 values and uses a constant multiplier for the strip.
#[inline(always)]
fn strip_dot<const WIDTH: usize>(rows: &[u8], packed: &[u8]) -> i64 {
    let mut sum = 0i64;
    for (values, power) in rows.chunks_exact(5 * WIDTH).zip([1u8, 3, 9, 27, 81]) {
        for (b, word) in packed.iter().zip(values.chunks_exact(5)) {
            let digit = b.wrapping_mul(power);
            let trit = ((u16::from(digit) * 3) >> 8) as i64 - 1;
            sum = sum.wrapping_add(trit * signed_i40(word));
        }
    }
    sum
}

fn dot(row: &[u8], column: &[u8]) -> u64 {
    // Even arbitrary i40 values and signed i8 scales give |sum| <= 17408 * 2^46 < 2^63.
    let mut total = 0i64;
    for (r, block) in row
        .chunks_exact(5 * GROUP)
        .zip(column.chunks_exact(BLOCK + 1))
    {
        let acc = strip_dot::<16>(&r[..400], &block[..16])
            + strip_dot::<8>(&r[400..600], &block[16..24])
            + strip_dot::<2>(&r[600..], &block[24..26]);
        total += acc * i64::from(block[BLOCK] as i8);
    }
    total.rem_euclid(Q5) as u64
}

fn tree_depth(count: u64) -> usize {
    (u64::BITS - (count - 1).leading_zeros()) as usize
}

fn matrix_root(mut leaf: [u8; 32], mut index: u64, path: &[u8]) -> [u8; 32] {
    for sibling in path.chunks_exact(32) {
        leaf = if index & 1 == 0 {
            hashv(&[NODE_DOMAIN, &leaf, sibling]).to_bytes()
        } else {
            hashv(&[NODE_DOMAIN, sibling, &leaf]).to_bytes()
        };
        index >>= 1;
    }
    leaf
}

fn resolve(job: &mut [u8], cache: &[u8], witness: &[u8], t: u32) -> ProgramResult {
    let k = job_width(job)?;
    if &job[..4] != JOB
        || job[140] != 1
        || cache.len() != cache_size(k)
        || &cache[..4] != CACHE
        || cache[44] as usize != k / GROUP
        || cache[4..40] != job[4..40]
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let n = u64::from(u32le(&job[36..40]));
    let m = u32le(&job[40..44]);
    let j = u32le(&cache[40..44]);
    if t >= m {
        return Err(BAD);
    }
    let row_depth = tree_depth(u64::from(m));
    let output_depth = tree_depth(u64::from(m) * n);
    let proof = witness
        .get(..5 * k + 8 + 32 * (row_depth + output_depth))
        .ok_or(BAD)?;
    let (row, tail) = proof.split_at(5 * k);
    let (claimed, paths) = tail.split_at(8);
    let (row_path, output_path) = paths.split_at(32 * row_depth);
    let row_leaf = hashv(&[ROW_DOMAIN, &t.to_le_bytes(), row]).to_bytes();
    if matrix_root(row_leaf, u64::from(t), row_path) != job[44..76] {
        return Err(ProgramError::Custom(2));
    }
    let output_leaf =
        hashv(&[OUTPUT_DOMAIN, &t.to_le_bytes(), &j.to_le_bytes(), claimed]).to_bytes();
    if matrix_root(output_leaf, u64::from(t) * n + u64::from(j), output_path) != job[108..140] {
        return Err(ProgramError::Custom(3));
    }
    let actual = dot(row, &cache[45..]).to_le_bytes();
    // An honest opening leaves the matrix challengeable at every other coordinate.
    if actual == claimed {
        job[141] = 2;
    } else {
        job[140] = 2;
        job[141] = 3;
    }
    job[142..146].copy_from_slice(&t.to_le_bytes());
    job[146..150].copy_from_slice(&j.to_le_bytes());
    job[150..158].copy_from_slice(claimed);
    job[158..166].copy_from_slice(&actual);
    Ok(())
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
        (0, []) if args.len() == 136 && signer => {
            let n = u32le(&args[32..36]);
            if n == 0 || n % GROUP as u32 != 0 || u32le(&args[36..40]) == 0 {
                return Err(BAD);
            }
            initialize(&mut dst, JOB, JOB_SIZE, &args[..104])?;
            dst[166..198].copy_from_slice(&args[104..]);
            Ok(())
        }
        // The escrow job PDA authenticates the response already attested on chain.
        // Consumers must match the source job address as well as both roots.
        (6, [job]) if matches!(args.len(), 136 | 140) && signer && job.is_signer() => {
            if u32le(&args[32..36]) == 0
                || u32le(&args[32..36]) % 128 != 0
                || u32le(&args[36..40]) == 0
            {
                return Err(BAD);
            }
            let size = if args.len() == 136 {
                JOB_SIZE
            } else {
                let k = u32le(&args[136..]) as usize;
                if k == K || !WIDTHS.contains(&k) {
                    return Err(BAD);
                }
                WIDE_JOB_SIZE
            };
            initialize(&mut dst, JOB, size, &args[..104])?;
            if size == WIDE_JOB_SIZE {
                dst[198..202].copy_from_slice(&args[136..]);
            }
            dst[108..140].copy_from_slice(&args[104..136]);
            dst[140] = 1;
            dst[166..198].copy_from_slice(job.address().as_ref());
            Ok(())
        }
        (1, [claimant]) if args.len() == 32 => {
            if dst.len() != JOB_SIZE || &dst[..4] != JOB || dst[140] != 0 {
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
            let size = cache_size(cache_groups(&dst)? * GROUP);
            initialize(&mut dst, CACHE, size, args)
        }
        (3, [witness]) if args.len() == 4 => {
            authenticate_next(&mut dst, &witness.try_borrow()?, u32le(args) as usize)
        }
        (4, [cache, witness]) if args.len() == 8 && cache.owned_by(id) => {
            let bytes = witness.try_borrow()?;
            let witness = bytes.get(u32le(&args[..4]) as usize..).ok_or(BAD)?;
            resolve(&mut dst, &cache.try_borrow()?, witness, u32le(&args[4..]))
        }
        _ => Err(BAD),
    }
}
