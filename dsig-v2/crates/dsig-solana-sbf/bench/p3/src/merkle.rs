//! P3 binary WHIR MMCS, one isolated tree per call. Authenticating the
//! supplied set does not establish the transcript's roots or draw order.
#[cfg(not(target_os = "solana"))]
use dsig_solana_wire::keccak::HostKeccak256 as Hash;
use dsig_solana_wire::keccak::Keccak256Oracle;
#[cfg(target_os = "solana")]
use dsig_solana_wire::keccak::SolKeccak256 as Hash;
use pinocchio::{ProgramResult, error::ProgramError};

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const MAX: usize = 43;

/// Frame = root || original rows || BE32 draws || PrunedMerklePaths.
#[inline(never)]
pub fn run(ix: &[u8], account: &[u8]) -> ProgramResult {
    let (_, count, width) = *crate::SHAPE
        .get((*ix.first().ok_or(BAD)?) as usize)
        .ok_or(BAD)?;
    let (root, body) = account.split_first_chunk::<32>().ok_or(BAD)?;
    let (rows, rest) = body.split_at_checked(count * width).ok_or(BAD)?;
    let (draws, tape) = rest.split_at_checked(count * 4).ok_or(BAD)?;
    verify(
        ix[0],
        &Frame {
            root,
            rows,
            draws,
            tape,
        },
    )
}

pub struct Frame<'a> {
    pub root: &'a [u8],
    pub rows: &'a [u8],
    pub draws: &'a [u8],
    pub tape: &'a [u8],
}

#[inline(never)]
pub fn verify(tree: u8, input: &Frame<'_>) -> ProgramResult {
    verify_shape(*crate::SHAPE.get(tree as usize).ok_or(BAD)?, input, None)
}

#[inline(never)]
pub(super) fn verify_shape(
    (depth, count, width): (u32, usize, usize),
    input: &Frame<'_>,
    salts: Option<&[u8]>,
) -> ProgramResult {
    if count > MAX || salts.is_some_and(|s| s.len() != count * 64) {
        return Err(BAD);
    }
    let Frame {
        root,
        rows,
        draws,
        mut tape,
    } = *input;
    if rows.len() != count * width || draws.len() != count * 4 {
        return Err(BAD);
    }
    // Sort only the short keys. Six low bits retain the original row
    // number, avoiding digest moves and keeping WHIR's draw order intact.
    let mut keys = [0u32; MAX];
    for (i, bytes) in draws.chunks_exact(4).enumerate() {
        let index = u32::from_be_bytes(bytes.try_into().map_err(|_| BAD)?);
        if index >= 1 << depth {
            return Err(BAD);
        }
        let key = (index << 6) | i as u32;
        let mut at = i;
        while at > 0 && keys[at - 1] > key {
            keys[at] = keys[at - 1];
            at -= 1;
        }
        keys[at] = key;
    }

    let mut hashes = [[0u8; 32]; MAX];
    let mut n = 0;
    for i in 0..count {
        let key = keys[i];
        let pos = key >> 6;
        let start = (key & 63) as usize * width;
        let row = &rows[start..start + width];
        let leaf = if let Some(s) = salts {
            let off = (key & 63) as usize * 64;
            Hash.keccak256_slices(&[b"DWWP3S03\0", row, &s[off..off + 64]])
        } else {
            Hash.keccak256(row)
        };
        if n > 0 && keys[n - 1] == pos {
            if hashes[n - 1] != leaf {
                return Err(BAD);
            }
        } else {
            keys[n] = pos;
            hashes[n] = leaf;
            n += 1;
        }
    }

    // Replace the sorted frontier in place. Each parent consumes either
    // two adjacent children or one child and the next tape digest.
    for _ in 0..depth {
        let mut read = 0;
        let mut write = 0;
        while read < n {
            let index = keys[read];
            let node = hashes[read];
            read += 1;
            let other = if read < n && keys[read] == (index ^ 1) {
                read += 1;
                hashes[read - 1]
            } else {
                let (digest, rest) = tape.split_first_chunk::<32>().ok_or(BAD)?;
                tape = rest;
                *digest
            };
            let pair = if index & 1 == 0 {
                [node, other]
            } else {
                [other, node]
            };
            hashes[write] = if salts.is_some() {
                Hash.keccak256_slices(&[b"DWWP3S03\x01", pair.as_flattened()])
            } else {
                Hash.keccak256(pair.as_flattened())
            };
            keys[write] = index >> 1;
            write += 1;
        }
        n = write;
    }
    if !tape.is_empty() || n != 1 || &hashes[0] != root {
        return Err(BAD);
    }
    Ok(())
}
