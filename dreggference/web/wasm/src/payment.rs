//! The native inference-tab deposit and confirmed opening, over the same
//! Pool5State and registered D12 PayWord terms. The host authenticates the
//! deployment, vault balance and nullifier PDA against a single RPC bank.
use super::{Fields, decode_quad_path, pack, request, respond, with_vault};
use dreggference_wire::{
    pool_spend::{QuadStep, quad_path_root},
    pool5::{POOL5_QUAD_DEPTH, POOL5_QUAD_ZERO_HASHES, Pool5State, pool5_nullifier, pool5_off},
    pool5_payword::Pool5PayWordChannelTerms as Terms,
    protocol::NATIVE_SOL_MINT,
};
use panzk_passkey_wasm::pool5::encode_quad_path;
use zeroize::Zeroizing;

// The frontier before an append (or immediately after that same append)
// contains its left siblings. All right siblings were empty at insertion.
fn frontier(pool: &Pool5State<&[u8]>, index: u32) -> [QuadStep; POOL5_QUAD_DEPTH] {
    std::array::from_fn(|level| {
        let position = ((index >> (2 * level)) & 3) as u8;
        let siblings = std::array::from_fn(|i| {
            if i < usize::from(position) {
                let at = pool5_off::FRONTIER + level * 96 + i * 32;
                pool.as_bytes()[at..at + 32]
                    .try_into()
                    .expect("validated Pool5 length")
            } else {
                POOL5_QUAD_ZERO_HASHES[level]
            }
        });
        QuadStep { position, siblings }
    })
}

fn opening(
    pool: &Pool5State<&[u8]>,
    leaf: &[u8; 32],
    prior: &[u8],
) -> Result<(u32, Vec<u8>), String> {
    let next = pool.next_leaf_index();
    if prior.is_empty() {
        if pool.capacity() - next < 3 {
            return Err("Pool lacks room for the deposit and both settlement notes".into());
        }
        return Ok((next, encode_quad_path(&frontier(pool, next))));
    }
    let path = decode_quad_path(prior, POOL5_QUAD_DEPTH)?;
    // Derive the exact nullifier index from the authenticated path, with
    // no independent high bits and no silently truncated child positions.
    let index = path.iter().enumerate().fold(0u32, |n, (level, step)| {
        n | (u32::from(step.position) << (2 * level))
    });
    if index < next && pool.is_known_root(&quad_path_root(leaf, &path)) {
        return Ok((index, prior.to_vec()));
    }
    // One or more other deposits may have preceded ours. Repair only
    // when our exact commitment authenticates as the last insertion.
    if let Some(last) = next.checked_sub(1) {
        let path = frontier(pool, last);
        if quad_path_root(leaf, &path) == pool.current_root() {
            return Ok((last, encode_quad_path(&path)));
        }
    }
    Err("No retained root authenticates this deposit. Keep the original order and do not redeposit.".into())
}

/// Empty path before signing, retained candidate path after confirmation.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_payword_lease(ptr: *const u8, len: usize) -> i32 {
    let req = unsafe { request(ptr, len) };
    respond(req, |req| {
        let mut f = Fields(req);
        let pool = Pool5State::load(f.next()?).ok_or("Invalid PayWord pool")?;
        let program = f.array("Program")?;
        let worker = f.array("Worker")?;
        let buyer = f.array("Refund owner")?;
        let ticks = f.u64("Ticks")?;
        let expiry = f.u64("Expiry")?;
        let seed = Zeroizing::new(f.array("PayWord seed")?);
        let secret = Zeroizing::new(f.array("Channel secret")?);
        let salt = f.array("Channel salt")?;
        let prior = f.next()?;
        f.finish()?;
        with_vault(|vault| {
            if usize::from(pool.depth()) != POOL5_QUAD_DEPTH
                || buyer != vault.owner_root()
                || buyer == worker
                || worker == [0; 32]
                || !matches!(ticks, 4 | 8 | 12 | 16)
                || *seed == [0; 32]
                || *secret == [0; 32]
                || *seed == *secret
            {
                return Err("Invalid D12 lease or refund wallet".into());
            }
            let terms = Terms::open_registered(&seed, ticks, 1, expiry, worker, buyer)
                .map_err(|_| "Invalid registered lease terms")?;
            let amount = terms
                .registered_amount()
                .map_err(|_| "Invalid lease amount")?;
            let note = terms.channel_note(NATIVE_SOL_MINT, amount, &secret, salt);
            let leaf = note.commitment();
            let scope = pool.pool_scope(&program);
            let (index, path) = opening(&pool, &leaf, prior)?;
            let channel_key = Zeroizing::new(terms.channel_key(&secret));
            let nf = pool5_nullifier(&channel_key, &leaf, u64::from(index), &scope);
            Ok(pack(&[
                &note.preimage(),
                &leaf,
                &terms.pay_root,
                &scope,
                &index.to_le_bytes(),
                &path,
                &nf,
            ]))
        })
    })
}
