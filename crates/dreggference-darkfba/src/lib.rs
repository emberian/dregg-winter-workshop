// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Settlement of a frozen, salted batch of bounded single-good limit orders.
#![no_std]

use pinocchio::sysvars::{clock::Clock, Sysvar};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use solana_sha256_hasher::hashv;
const OBSERVATION_SLOTS: u64 = 1500;

pinocchio::program_entrypoint!(process, 8);
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();

const REGISTRY_DISC: &[u8] = b"DRGREG02";
const OPERATOR_DISC: &[u8] = b"DRGOPBD3";
const FBA_RECORD_DISC: &[u8] = b"DRGFBA01";
const FBA_RECORD_MIN_LEN: usize = 266;
const FBA_RECORD_OFF_STATUS: usize = 226;
const SHIELDED_FBA_RECORD_DISC: &[u8] = b"DRGFBA02";
const SHIELDED_FBA_RECORD_MIN_LEN: usize = 938;
const SHIELDED_FBA_RECORD_OFF_STATUS: usize = 188;
const MAX_ACTIVE_OPERATORS: usize = 64;
const REGISTRY_MIN_LEN: usize = 8 + 4 + 1 + 48 * MAX_ACTIVE_OPERATORS;
const OPERATOR_BOND_LEN: usize = 180;
const UNAUTHORIZED_OPERATOR: ProgramError = ProgramError::Custom(7);
const INVALID_SNARK: ProgramError = ProgramError::Custom(8);

pub const STATE_SIZE: usize = 77;
pub const BONDED_STATE_SIZE: usize = 142;
const OFF_REQUIRE_BONDED: usize = 77;
const OFF_BOND_PROGRAM: usize = 78;
const OFF_SOURCE_RECORD: usize = 110;
pub const MAX_ORDERS: usize = 2000;
pub const BOOK_DOMAIN: &[u8] = b"dreggference/fba/book/v1";
pub const FILL_DOMAIN: &[u8] = b"dreggference/fba/fills/v1";
const EMPTY: u8 = 64;
const MAGIC: &[u8] = b"FBA1";
const BAD: ProgramError = ProgramError::InvalidInstructionData;
const PRICE: ProgramError = ProgramError::Custom(2);
const BALANCE: ProgramError = ProgramError::Custom(3);
const LIMIT: ProgramError = ProgramError::Custom(4);
const SLACK: ProgramError = ProgramError::Custom(5);

// --- Shielded Post-Committee Dark FBA (`FBA2` + `FBVK` + Agave 4.3.2 BLS12-381 `LegoGroth16`) ---
pub const SHIELDED_MAGIC: &[u8] = b"FBA2";
pub const SHIELDED_VK_MAGIC: &[u8] = b"FBVK";
pub const SHIELDED_BATCH_TAG_DOMAIN: &[u8] = b"dreggference/fba/shielded/v1";
pub const SHIELDED_NUM_PUBLIC_INPUTS: usize = 6;
/// On-chain `FBVK` verification key account byte length:
/// `magic(4) + num_pub(4) + alpha_beta_gt(576) + neg_gamma(192) + neg_eta(192) + neg_delta(192) + 7*IC(672)`.
pub const SHIELDED_VK_SIZE: usize = 4 + 4 + 576 + 192 * 3 + 96 * (SHIELDED_NUM_PUBLIC_INPUTS + 1);
/// Unbonded shielded `FBA2` batch account (`0 B` plaintext orders on Solana!):
/// `magic(4) + num_orders(2) + c_book_g1(48) + admission_root(32) + vk(32) + settled(1) + price(1) + dual(1) + volume(4) + b_at_dual(4) + a_at_dual(4)`.
pub const SHIELDED_STATE_SIZE: usize = 133;
/// `$DREGG`-bonded shielded `FBA2` batch account (`133 + 1 + 32 + 32 = 198 B`).
pub const SHIELDED_BONDED_STATE_SIZE: usize = 198;
const S_OFF_NUM_ORDERS: usize = 4;
const S_OFF_C_BOOK: usize = 6;
const S_OFF_ADMISSION_ROOT: usize = 54;
const S_OFF_VK: usize = 86;
const S_OFF_SETTLED: usize = 118;
const S_OFF_PRICE: usize = 119;
const S_OFF_DUAL: usize = 120;
const S_OFF_VOLUME: usize = 121;
const S_OFF_B_AT_DUAL: usize = 125;
const S_OFF_A_AT_DUAL: usize = 129;
const S_OFF_REQUIRE_BONDED: usize = 133;
const S_OFF_BOND_PROGRAM: usize = 134;
const S_OFF_SOURCE_RECORD: usize = 166;
const VK_OFF_ALPHA_BETA_GT: usize = 8;
const VK_OFF_NEG_GAMMA: usize = 584;
const VK_OFF_NEG_DELTA: usize = 968;
const VK_OFF_GAMMA_ABC: usize = 1160;
const SHIELDED_PROOF_LEN: usize = 48 + 96 + 48;
/// Opcode 7 payload after opcode byte: `price(1) + dual(1) + vol(4) + b_dual(4) + a_dual(4) + proof(192)`.
const SHIELDED_SETTLE_ARGS_LEN: usize = 1 + 1 + 4 + 4 + 4 + SHIELDED_PROOF_LEN;

// Agave 4.3.2 SIMD-0388 BLS12-381 curve IDs & group op constants (`solana_define_syscall::curve_constants`).
const BLS12_381_BE: u64 = 4 | 0x80;
const BLS12_381_G1_BE: u64 = 5 | 0x80;
const BLS12_381_G2_BE: u64 = 6 | 0x80;
const GROUP_OP_ADD: u64 = 0;
const GROUP_OP_MUL: u64 = 2;

#[cfg(target_os = "solana")]
extern "C" {
    fn sol_curve_validate_point(curve_id: u64, point_addr: *const u8, result: *mut u8) -> u64;
    fn sol_curve_decompress(curve_id: u64, point: *const u8, result: *mut u8) -> u64;
    fn sol_curve_group_op(
        curve_id: u64,
        group_op: u64,
        left_input_addr: *const u8,
        right_input_addr: *const u8,
        result_point_addr: *mut u8,
    ) -> u64;
    fn sol_curve_pairing_map(
        curve_id: u64,
        num_pairs: u64,
        g1_points: *const u8,
        g2_points: *const u8,
        result: *mut u8,
    ) -> u64;
}

#[inline(always)]
fn bls_validate_point(curve_id: u64, point: &[u8]) -> ProgramResult {
    #[cfg(target_os = "solana")]
    {
        let rc = unsafe { sol_curve_validate_point(curve_id, point.as_ptr(), core::ptr::null_mut()) };
        if rc == 0 { Ok(()) } else { Err(INVALID_SNARK) }
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (curve_id, point);
        Err(INVALID_SNARK)
    }
}

#[inline(always)]
fn bls_decompress(curve_id: u64, compressed: &[u8], out: &mut [u8]) -> ProgramResult {
    #[cfg(target_os = "solana")]
    {
        let rc = unsafe { sol_curve_decompress(curve_id, compressed.as_ptr(), out.as_mut_ptr()) };
        if rc == 0 { Ok(()) } else { Err(INVALID_SNARK) }
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (curve_id, compressed, out);
        Err(INVALID_SNARK)
    }
}

#[inline(always)]
fn bls_g1_mul(scalar_be: &[u8; 32], point: &[u8; 96], out: &mut [u8; 96]) -> ProgramResult {
    #[cfg(target_os = "solana")]
    {
        let rc = unsafe {
            sol_curve_group_op(
                BLS12_381_G1_BE,
                GROUP_OP_MUL,
                scalar_be.as_ptr(),
                point.as_ptr(),
                out.as_mut_ptr(),
            )
        };
        if rc == 0 { Ok(()) } else { Err(INVALID_SNARK) }
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (scalar_be, point, out);
        Err(INVALID_SNARK)
    }
}

#[inline(always)]
fn bls_g1_add(left: &[u8; 96], right: &[u8; 96], out: &mut [u8; 96]) -> ProgramResult {
    #[cfg(target_os = "solana")]
    {
        let rc = unsafe {
            sol_curve_group_op(
                BLS12_381_G1_BE,
                GROUP_OP_ADD,
                left.as_ptr(),
                right.as_ptr(),
                out.as_mut_ptr(),
            )
        };
        if rc == 0 { Ok(()) } else { Err(INVALID_SNARK) }
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (left, right, out);
        Err(INVALID_SNARK)
    }
}

#[inline(always)]
fn bls_pairing_map(num_pairs: u64, g1s: &[u8], g2s: &[u8], gt_out: &mut [u8; 576]) -> ProgramResult {
    #[cfg(target_os = "solana")]
    {
        let rc = unsafe {
            sol_curve_pairing_map(
                BLS12_381_BE,
                num_pairs,
                g1s.as_ptr(),
                g2s.as_ptr(),
                gt_out.as_mut_ptr(),
            )
        };
        if rc == 0 { Ok(()) } else { Err(INVALID_SNARK) }
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (num_pairs, g1s, g2s, gt_out);
        Err(INVALID_SNARK)
    }
}

/// Compute `IC_pub = IC_0 + sum_{i=0..6} x_i * IC_{i+1}` in a bounded `< 400 B` SBF stack frame.
#[inline(never)]
fn compute_shielded_ic_pub(
    vk: &[u8],
    batch_tag_be: &[u8; 32],
    price: u8,
    dual: u8,
    volume: u32,
    b_at_dual: u32,
    a_at_dual: u32,
    out: &mut [u8; 96],
) -> ProgramResult {
    let mut acc = [0u8; 96];
    acc.copy_from_slice(&vk[VK_OFF_GAMMA_ABC..VK_OFF_GAMMA_ABC + 96]);
    let mut term = [0u8; 96];
    let mut next = [0u8; 96];
    let mut base = [0u8; 96];

    // x[0] = batch_tag (254-bit canonical BE scalar)
    if *batch_tag_be != [0u8; 32] {
        base.copy_from_slice(&vk[VK_OFF_GAMMA_ABC + 96..VK_OFF_GAMMA_ABC + 192]);
        bls_g1_mul(batch_tag_be, &base, &mut term)?;
        bls_g1_add(&acc, &term, &mut next)?;
        acc = next;
    }

    // x[1..=5] = [price*, dual*, volume*, B[dual*], A[dual*]] as 32-byte BE scalars.
    let small_vals: [u32; 5] = [u32::from(price), u32::from(dual), volume, b_at_dual, a_at_dual];
    let mut scalar = [0u8; 32];
    for (idx, &val) in small_vals.iter().enumerate() {
        if val == 0 {
            continue;
        }
        scalar[28..32].copy_from_slice(&val.to_be_bytes());
        let off = VK_OFF_GAMMA_ABC + (idx + 2) * 96;
        base.copy_from_slice(&vk[off..off + 96]);
        bls_g1_mul(&scalar, &base, &mut term)?;
        bls_g1_add(&acc, &term, &mut next)?;
        acc = next;
    }
    *out = acc;
    Ok(())
}

/// Verify the 4-pairing BLS12-381 `LegoGroth16` equation in a `< 2 KiB` SBF stack frame:
/// `e(A, B) * e(IC_pub, -gamma) * e(C_book, -eta) * e(C, -delta) == e(alpha, beta)`.
#[inline(never)]
fn verify_shielded_legogroth16_pairing(
    vk: &[u8],
    c_book_comp: &[u8; 48],
    ic_pub: &[u8; 96],
    proof_a_comp: &[u8; 48],
    proof_b_comp: &[u8; 96],
    proof_c_comp: &[u8; 48],
) -> ProgramResult {
    let mut g1s = [0u8; 4 * 96];
    let mut g2s = [0u8; 4 * 192];
    let mut gt_out = [0u8; 576];

    // Decompress & subgroup-validate A, C_book, C (G1) and B (G2) via Agave 4.3.2 syscalls.
    bls_decompress(BLS12_381_G1_BE, proof_a_comp, &mut g1s[0..96])?;
    g1s[96..192].copy_from_slice(ic_pub);
    bls_decompress(BLS12_381_G1_BE, c_book_comp, &mut g1s[192..288])?;
    bls_decompress(BLS12_381_G1_BE, proof_c_comp, &mut g1s[288..384])?;

    bls_decompress(BLS12_381_G2_BE, proof_b_comp, &mut g2s[0..192])?;
    g2s[192..768].copy_from_slice(&vk[VK_OFF_NEG_GAMMA..VK_OFF_NEG_DELTA + 192]);

    bls_pairing_map(4, &g1s, &g2s, &mut gt_out)?;
    if &gt_out[..] != &vk[VK_OFF_ALPHA_BETA_GT..VK_OFF_ALPHA_BETA_GT + 576] {
        return Err(INVALID_SNARK);
    }
    Ok(())
}

/// Settle a frozen `FBA2` shielded batch via 1-tx BLS12-381 `LegoGroth16` verification
/// (`0 B` plaintext orders on Solana; unfilled resting orders stay 100% hidden forever!).
#[inline(never)]
fn settle_shielded_legogroth16(
    program_id: &Address,
    state: &mut [u8],
    batch_addr: &Address,
    vk_account: &AccountView,
    args: &[u8],
) -> ProgramResult {
    if args.len() != SHIELDED_SETTLE_ARGS_LEN {
        return Err(BAD);
    }
    if &state[..4] != SHIELDED_MAGIC || state[S_OFF_SETTLED] != 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    if !vk_account.owned_by(program_id)
        || vk_account.address().as_ref() != &state[S_OFF_VK..S_OFF_VK + 32]
    {
        return Err(INVALID_SNARK);
    }
    let price = args[0];
    let dual = args[1];
    let volume = u32::from_le_bytes(args[2..6].try_into().unwrap());
    let b_at_dual = u32::from_le_bytes(args[6..10].try_into().unwrap());
    let a_at_dual = u32::from_le_bytes(args[10..14].try_into().unwrap());
    if price > EMPTY
        || dual >= EMPTY
        || (volume == 0 && price != EMPTY)
        || (volume != 0 && price != dual)
    {
        return Err(PRICE);
    }

    let vk = vk_account.try_borrow()?;
    if vk.len() != SHIELDED_VK_SIZE
        || &vk[..4] != SHIELDED_VK_MAGIC
        || u32::from_le_bytes(vk[4..8].try_into().unwrap()) as usize != SHIELDED_NUM_PUBLIC_INPUTS
    {
        return Err(INVALID_SNARK);
    }

    // Derive canonical 254-bit `< r` `batch_tag` binding `(batch_addr, num_orders, admission_root)`.
    let mut batch_tag_be: [u8; 32] = hashv(&[
        SHIELDED_BATCH_TAG_DOMAIN,
        batch_addr.as_ref(),
        &state[S_OFF_NUM_ORDERS..S_OFF_NUM_ORDERS + 2],
        &state[S_OFF_ADMISSION_ROOT..S_OFF_ADMISSION_ROOT + 32],
    ])
    .to_bytes();
    batch_tag_be[0] &= 0x3f;

    let mut ic_pub = [0u8; 96];
    compute_shielded_ic_pub(
        &vk,
        &batch_tag_be,
        price,
        dual,
        volume,
        b_at_dual,
        a_at_dual,
        &mut ic_pub,
    )?;

    let c_book_comp: &[u8; 48] = state[S_OFF_C_BOOK..S_OFF_C_BOOK + 48].try_into().unwrap();
    let proof_a: &[u8; 48] = args[14..62].try_into().unwrap();
    let proof_b: &[u8; 96] = args[62..158].try_into().unwrap();
    let proof_c: &[u8; 48] = args[158..206].try_into().unwrap();

    verify_shielded_legogroth16_pairing(&vk, c_book_comp, &ic_pub, proof_a, proof_b, proof_c)?;

    state[S_OFF_SETTLED] = 1;
    state[S_OFF_PRICE] = price;
    state[S_OFF_DUAL] = dual;
    state[S_OFF_VOLUME..S_OFF_VOLUME + 4].copy_from_slice(&volume.to_le_bytes());
    state[S_OFF_B_AT_DUAL..S_OFF_B_AT_DUAL + 4].copy_from_slice(&b_at_dual.to_le_bytes());
    state[S_OFF_A_AT_DUAL..S_OFF_A_AT_DUAL + 4].copy_from_slice(&a_at_dual.to_le_bytes());
    Ok(())
}

/// Opcode 9: Upload & seal a `1,832 B` `FBVK` BLS12-381 `LegoGroth16` verification key account.
/// Validates every `G1` and `G2` point on-curve & in-subgroup before sealing `magic = b"FBVK"`.
#[inline(never)]
fn init_shielded_vk(vk_account: &mut AccountView, args: &[u8]) -> ProgramResult {
    if !vk_account.is_signer() || args.len() < 3 {
        return Err(BAD);
    }
    let offset = u16::from_le_bytes([args[0], args[1]]) as usize;
    let finalize = args[2];
    let chunk = &args[3..];
    let mut vk = vk_account.try_borrow_mut()?;
    if vk.len() != SHIELDED_VK_SIZE || &vk[..4] != [0; 4] {
        return Err(ProgramError::InvalidAccountData);
    }
    let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
    if offset < 4 || end > SHIELDED_VK_SIZE {
        return Err(BAD);
    }
    vk[offset..end].copy_from_slice(chunk);
    if finalize == 1 {
        if u32::from_le_bytes(vk[4..8].try_into().unwrap()) as usize != SHIELDED_NUM_PUBLIC_INPUTS {
            return Err(INVALID_SNARK);
        }
        // Validate all 3 G2 points (`neg_gamma, neg_eta, neg_delta`) and all 7 G1 `gamma_abc` points!
        for i in 0..3 {
            let off = VK_OFF_NEG_GAMMA + i * 192;
            bls_validate_point(BLS12_381_G2_BE, &vk[off..off + 192])?;
        }
        for i in 0..=SHIELDED_NUM_PUBLIC_INPUTS {
            let off = VK_OFF_GAMMA_ABC + i * 96;
            bls_validate_point(BLS12_381_G1_BE, &vk[off..off + 96])?;
        }
        vk[..4].copy_from_slice(SHIELDED_VK_MAGIC);
    } else if finalize != 0 {
        return Err(BAD);
    }
    Ok(())
}

/// Nonempty batches pay the first tick where cumulative asks cover strictly better bids.
fn verify(orders: &[u8], fills: &[u8], price: u8, dual: u8) -> Result<u32, ProgramError> {
    if price > EMPTY || dual >= EMPTY {
        return Err(PRICE);
    }

    let mut bids = [0u32; 64];
    let mut asks = [0u32; 64];
    let mut demand = 0u32;
    let mut filled = [0u32; 2];
    let mut marginal_closed = [false; 2];
    for (order, lots) in orders.chunks_exact(3).zip(fills.chunks_exact(2)) {
        let quantity = u16::from_le_bytes([order[0], order[1]]);
        let flags = order[2];
        let tick = flags & 63;
        let side = (flags >> 6) as usize;
        let fill = u16::from_le_bytes([lots[0], lots[1]]);
        if side > 1 || (quantity == 0 && flags != 0) || fill > quantity {
            return Err(BAD);
        }
        let buy = side == 1;
        if buy {
            bids[tick as usize] += u32::from(quantity);
            demand += u32::from(quantity);
        } else {
            asks[tick as usize] += u32::from(quantity);
        }
        filled[side] += u32::from(fill);
        if fill != 0 && (price == EMPTY || (buy && tick < price) || (!buy && tick > price)) {
            return Err(LIMIT);
        }
        // For the surplus LP, positive reduced surplus forces fill = quantity,
        // negative forces zero, and zero permits a partial fill.
        if tick == dual {
            if marginal_closed[side] && fill != 0 {
                return Err(ProgramError::Custom(6));
            }
            marginal_closed[side] |= fill < quantity;
        } else if fill != if (tick > dual) == buy { quantity } else { 0 } {
            return Err(SLACK);
        }
    }
    if filled[0] != filled[1] {
        return Err(BALANCE);
    }

    let mut supply = 0u32;
    let mut best_volume = 0u32;
    let mut first_cross = EMPTY;
    for t in 0..64 {
        supply += asks[t];
        let vol = supply.min(demand);
        best_volume = best_volume.max(vol);
        demand -= bids[t];
        if first_cross == EMPTY && supply >= demand {
            first_cross = t as u8;
        }
    }
    let payment = if best_volume == 0 { EMPTY } else { dual };
    if payment != price || first_cross != dual || best_volume != filled[0] {
        return Err(PRICE);
    }
    Ok(best_volume)
}

fn settle(
    state: &mut [u8],
    address: &Address,
    book: &[u8],
    price: u8,
    dual: u8,
    fills: &[u8],
) -> ProgramResult {
    if hashv(&[BOOK_DOMAIN, address.as_ref(), &state[4..6], book]).as_ref() != &state[6..38] {
        return Err(ProgramError::Custom(1));
    }
    let volume = verify(&book[32..], fills, price, dual)?;
    state[38] = 1;
    state[39] = price;
    state[40] = dual;
    state[41..45].copy_from_slice(&volume.to_le_bytes());
    let root = hashv(&[
        FILL_DOMAIN,
        address.as_ref(),
        &state[6..38],
        &state[39..45],
        fills,
    ]);
    state[45..77].copy_from_slice(root.as_ref());
    Ok(())
}

fn settle_single_packet(
    state: &mut [u8],
    address: &Address,
    args: &[u8],
) -> ProgramResult {
    if &state[..4] != MAGIC || state[38] != 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    let n = u16::from_le_bytes([state[4], state[5]]) as usize;
    let book = &args[10..];
    if n > 256 || book.len() != 32 + 3 * n {
        return Err(BAD);
    }
    let mut fills = [0u8; 512];
    let fills = &mut fills[..2 * n];
    let dual = args[1];
    // At the dual, marginal lots on each side go to the earliest slots.
    // Thus two totals encode every partial or zero fill in a 256-order book.
    let mut remaining = [
        u32::from_le_bytes(args[2..6].try_into().unwrap()),
        u32::from_le_bytes(args[6..10].try_into().unwrap()),
    ];
    for (row, out) in book[32..].chunks_exact(3).zip(fills.chunks_exact_mut(2)) {
        let qty = u16::from_le_bytes([row[0], row[1]]);
        let tick = row[2] & 63;
        let buy = row[2] & 64 != 0;
        let fill = if tick == dual {
            let left = &mut remaining[buy as usize];
            let take = (*left).min(u32::from(qty));
            *left -= take;
            take as u16
        } else if (tick > dual) == buy {
            qty
        } else {
            0
        };
        out.copy_from_slice(&fill.to_le_bytes());
    }
    if remaining != [0, 0] {
        return Err(BALANCE);
    }
    settle(state, address, book, args[0], dual, fills)
}

/// Verify that `operator` is an active `$DREGG`-bonded custodian registered in
/// the pinned `expected_bond_program`'s `OperatorRegistry` (`DRGREG02`) and `OperatorBond` (`DRGOPBD3`) PDAs.
fn verify_active_bonded_operator(
    expected_bond_program: &[u8; 32],
    operator: &AccountView,
    operator_bond: &AccountView,
    registry: &AccountView,
    bond_program: &AccountView,
) -> ProgramResult {
    if *expected_bond_program == [0; 32]
        || bond_program.address().as_ref() != expected_bond_program
        || !operator.is_signer()
        || !bond_program.executable()
        || !operator_bond.owned_by(bond_program.address())
        || !registry.owned_by(bond_program.address())
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let op_bytes = operator.address().as_ref();
    let bond = operator_bond.try_borrow()?;
    if bond.len() < OPERATOR_BOND_LEN
        || &bond[..8] != OPERATOR_DISC
        || &bond[8..40] != op_bytes
        || bond[137] != 1
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let expected_bond = hashv(&[
        b"operator",
        op_bytes,
        &[bond[138]],
        bond_program.address().as_ref(),
        b"ProgramDerivedAddress",
    ]);
    if operator_bond.address().as_ref() != expected_bond.as_ref() {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let reg = registry.try_borrow()?;
    if reg.len() < REGISTRY_MIN_LEN || &reg[..8] != REGISTRY_DISC {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let expected_reg = hashv(&[
        b"registry",
        &[reg[12]],
        bond_program.address().as_ref(),
        b"ProgramDerivedAddress",
    ]);
    if registry.address().as_ref() != expected_reg.as_ref() {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let count = u32::from_le_bytes(reg[8..12].try_into().unwrap()) as usize;
    if count > MAX_ACTIVE_OPERATORS {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let in_registry = reg[13..13 + 32 * count]
        .chunks_exact(32)
        .any(|pk| pk == op_bytes);
    if !in_registry {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    Ok(())
}

/// Verify that a `$DREGG`-bonded `FBA1` or `FBA2` batch's linked record (`DRGFBA01` or `DRGFBA02`)
/// is no longer active/frozen before allowing a close ticket or account closure.
fn verify_bonded_batch_closable(state: &[u8], source_record: &AccountView) -> ProgramResult {
    let is_shielded = &state[..4] == SHIELDED_MAGIC;
    let (off_prog, off_rec) = if is_shielded {
        (S_OFF_BOND_PROGRAM, S_OFF_SOURCE_RECORD)
    } else {
        (OFF_BOND_PROGRAM, OFF_SOURCE_RECORD)
    };
    let bond_prog: [u8; 32] = state[off_prog..off_prog + 32].try_into().unwrap();
    let expected_rec: [u8; 32] = state[off_rec..off_rec + 32].try_into().unwrap();
    if bond_prog == [0; 32]
        || expected_rec == [0; 32]
        || source_record.address().as_ref() != &expected_rec
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    if source_record.lamports() == 0 {
        return Ok(());
    }
    if !source_record.owned_by(&Address::new_from_array(bond_prog)) {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let rec = source_record.try_borrow()?;
    if is_shielded {
        // `DRGFBA02`: status 0 = PendingConsent, 1 = Frozen (block close while <= 1).
        if rec.len() < SHIELDED_FBA_RECORD_MIN_LEN
            || &rec[..8] != SHIELDED_FBA_RECORD_DISC
            || rec[SHIELDED_FBA_RECORD_OFF_STATUS] <= 1
        {
            return Err(UNAUTHORIZED_OPERATOR);
        }
    } else if rec.len() < FBA_RECORD_MIN_LEN
        || &rec[..8] != FBA_RECORD_DISC
        || rec[FBA_RECORD_OFF_STATUS] == 0
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    Ok(())
}

fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (tag, args) = data.split_first().ok_or(BAD)?;
    let (batch, rest) = accounts
        .split_first_mut()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !batch.owned_by(id) || !batch.is_writable() {
        return Err(ProgramError::InvalidAccountOwner);
    }
    // Opcode 9: Upload and seal a `1,832 B` `FBVK` BLS12-381 `LegoGroth16` verification key.
    if *tag == 9 {
        if !rest.is_empty() {
            return Err(BAD);
        }
        return init_shielded_vk(batch, args);
    }
    // Keep the canonical batch intact while downstream observers consume it.
    // An independent 44-byte account records the batch address, state digest and request time.
    // Bonded batches (`FBA1` 142 B or `FBA2` 198 B, `require_bonded == 1`) additionally require
    // proving that the linked `DRGFBA01`/`DRGFBA02` record is no longer Frozen before closing.
    if *tag == 4 {
        let (ticket, source_opt) = match rest {
            [ticket] => (ticket, None),
            [ticket, source_record] => (ticket, Some(&*source_record)),
            _ => return Err(BAD),
        };
        if !args.is_empty()
            || !batch.is_signer()
            || !ticket.is_signer()
            || !ticket.is_writable()
            || !ticket.owned_by(id)
        {
            return Err(BAD);
        }
        let state = batch.try_borrow()?;
        let is_unbonded = (state.len() == STATE_SIZE && &state[..4] == MAGIC)
            || (state.len() == SHIELDED_STATE_SIZE && &state[..4] == SHIELDED_MAGIC);
        let is_bonded = (state.len() == BONDED_STATE_SIZE
            && &state[..4] == MAGIC
            && state[OFF_REQUIRE_BONDED] == 1)
            || (state.len() == SHIELDED_BONDED_STATE_SIZE
                && &state[..4] == SHIELDED_MAGIC
                && state[S_OFF_REQUIRE_BONDED] == 1);
        if !is_unbonded && !is_bonded {
            return Err(BAD);
        }
        if is_bonded {
            let source_record = source_opt.ok_or(UNAUTHORIZED_OPERATOR)?;
            verify_bonded_batch_closable(&state, source_record)?;
        } else if source_opt.is_some() {
            return Err(BAD);
        }
        let mut data = ticket.try_borrow_mut()?;
        if data.len() != 44 || &data[..4] != [0; 4] {
            return Err(BAD);
        }
        data[..4].copy_from_slice(b"FBC1");
        data[4..36].copy_from_slice(
            hashv(&[
                b"dreggference/fba/close/v1",
                batch.address().as_ref(),
                &state,
            ])
            .as_ref(),
        );
        data[36..44].copy_from_slice(&Clock::get()?.slot.to_le_bytes());
        return Ok(());
    }
    if *tag == 3 {
        let (recipient, extra) = rest.split_first_mut().ok_or(BAD)?;
        if !args.is_empty()
            || !batch.is_signer()
            || !recipient.is_writable()
            || recipient.address() == batch.address()
        {
            return Err(BAD);
        }
        let mut refund = batch.lamports();
        {
            let state = batch.try_borrow()?;
            let is_unbonded = (state.len() == STATE_SIZE && &state[..4] == MAGIC)
                || (state.len() == SHIELDED_STATE_SIZE && &state[..4] == SHIELDED_MAGIC);
            let is_bonded = (state.len() == BONDED_STATE_SIZE
                && &state[..4] == MAGIC
                && state[OFF_REQUIRE_BONDED] == 1)
                || (state.len() == SHIELDED_BONDED_STATE_SIZE
                    && &state[..4] == SHIELDED_MAGIC
                    && state[S_OFF_REQUIRE_BONDED] == 1);
            if is_unbonded || is_bonded {
                let (ticket, source_opt) = if is_bonded {
                    let [ticket, source_record] = extra else {
                        return Err(UNAUTHORIZED_OPERATOR);
                    };
                    (ticket, Some(&*source_record))
                } else {
                    let [ticket] = extra else { return Err(BAD) };
                    (ticket, None)
                };
                if let Some(source_record) = source_opt {
                    verify_bonded_batch_closable(&state, source_record)?;
                }
                if !ticket.owned_by(id)
                    || !ticket.is_writable()
                    || ticket.address() == recipient.address()
                {
                    return Err(BAD);
                }
                {
                    let data = ticket.try_borrow()?;
                    if data.len() != 44
                        || &data[..4] != b"FBC1"
                        || &data[4..36]
                            != hashv(&[
                                b"dreggference/fba/close/v1",
                                batch.address().as_ref(),
                                &state,
                            ])
                            .as_ref()
                        || Clock::get()?.slot
                            < u64::from_le_bytes(data[36..44].try_into().unwrap())
                                .saturating_add(OBSERVATION_SLOTS)
                    {
                        return Err(BAD);
                    }
                }
                refund = refund.checked_add(ticket.lamports()).ok_or(BAD)?;
                ticket.close()?;
            } else if !extra.is_empty()
                || !(state.len() == 44 && &state[..4] == b"FBC1"
                    || matches!(
                        state.len(),
                        STATE_SIZE
                            | BONDED_STATE_SIZE
                            | SHIELDED_STATE_SIZE
                            | SHIELDED_BONDED_STATE_SIZE
                            | SHIELDED_VK_SIZE
                    ) && state[..4] == [0; 4])
            {
                return Err(BAD);
            }
        }
        recipient.set_lamports(recipient.lamports().checked_add(refund).ok_or(BAD)?);
        return batch.close();
    }
    let signer = batch.is_signer();
    let address = batch.address().clone();
    let mut state = batch.try_borrow_mut()?;
    if !matches!(
        state.len(),
        STATE_SIZE | BONDED_STATE_SIZE | SHIELDED_STATE_SIZE | SHIELDED_BONDED_STATE_SIZE
    ) {
        return Err(ProgramError::InvalidAccountData);
    }
    match (tag, rest) {
        (0, []) if args.len() == 34 && signer && state.len() == STATE_SIZE => {
            let n = u16::from_le_bytes([args[0], args[1]]) as usize;
            if &state[..4] != [0; 4] || !(1..=MAX_ORDERS).contains(&n) {
                return Err(BAD);
            }
            state[..4].copy_from_slice(MAGIC);
            state[4..38].copy_from_slice(args);
            Ok(())
        }
        // Opcode 6: Freeze a `$DREGG`-bonded `FBA1` batch via PDA-signed CPI from `bond_program`,
        // pinning `require_bonded = 1`, `bond_program`, and `source_record` inside the batch state.
        (6, [source_record]) if args.len() == 66 && signer && state.len() == BONDED_STATE_SIZE => {
            let n = u16::from_le_bytes([args[0], args[1]]) as usize;
            let bond_prog: [u8; 32] = args[34..66].try_into().unwrap();
            if &state[..4] != [0; 4]
                || !(1..=MAX_ORDERS).contains(&n)
                || bond_prog == [0; 32]
                || !source_record.is_signer()
                || !source_record.owned_by(&Address::new_from_array(bond_prog))
            {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            state[..4].copy_from_slice(MAGIC);
            state[4..38].copy_from_slice(&args[..34]);
            state[OFF_REQUIRE_BONDED] = 1;
            state[OFF_BOND_PROGRAM..OFF_BOND_PROGRAM + 32].copy_from_slice(&bond_prog);
            state[OFF_SOURCE_RECORD..OFF_SOURCE_RECORD + 32]
                .copy_from_slice(source_record.address().as_ref());
            Ok(())
        }
        // Opcode 8 (unbonded): Freeze a shielded `FBA2` batch (`133 B`, `0 B` plaintext orders!).
        // Args: `num_orders: u16 || c_book: [u8; 48] || admission_root: [u8; 32]` (`82 B`).
        (8, [vk_account]) if args.len() == 82 && signer && state.len() == SHIELDED_STATE_SIZE => {
            let n = u16::from_le_bytes([args[0], args[1]]);
            if &state[..4] != [0; 4] || n == 0 || !vk_account.owned_by(id) {
                return Err(BAD);
            }
            {
                let vk = vk_account.try_borrow()?;
                if vk.len() != SHIELDED_VK_SIZE || &vk[..4] != SHIELDED_VK_MAGIC {
                    return Err(INVALID_SNARK);
                }
            }
            // Validate `c_book` is a valid BLS12-381 G1 point in the prime-order subgroup!
            let mut tmp_g1 = [0u8; 96];
            bls_decompress(BLS12_381_G1_BE, &args[2..50], &mut tmp_g1)?;
            state[..4].copy_from_slice(SHIELDED_MAGIC);
            state[S_OFF_NUM_ORDERS..S_OFF_NUM_ORDERS + 2].copy_from_slice(&args[0..2]);
            state[S_OFF_C_BOOK..S_OFF_C_BOOK + 48].copy_from_slice(&args[2..50]);
            state[S_OFF_ADMISSION_ROOT..S_OFF_ADMISSION_ROOT + 32].copy_from_slice(&args[50..82]);
            state[S_OFF_VK..S_OFF_VK + 32].copy_from_slice(vk_account.address().as_ref());
            Ok(())
        }
        // Opcode 8 (bonded CPI): Freeze a `$DREGG`-bonded shielded `FBA2` batch (`198 B`) via
        // PDA-signed CPI from `bond_program` (`DRGFBA02`).
        // Args: `num_orders: u16 || c_book: [u8; 48] || admission_root: [u8; 32] || bond_prog: [u8; 32]` (`114 B`).
        (8, [vk_account, source_record])
            if args.len() == 114 && signer && state.len() == SHIELDED_BONDED_STATE_SIZE =>
        {
            let n = u16::from_le_bytes([args[0], args[1]]);
            let bond_prog: [u8; 32] = args[82..114].try_into().unwrap();
            if &state[..4] != [0; 4]
                || n == 0
                || bond_prog == [0; 32]
                || !vk_account.owned_by(id)
                || !source_record.is_signer()
                || !source_record.owned_by(&Address::new_from_array(bond_prog))
            {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            {
                let vk = vk_account.try_borrow()?;
                if vk.len() != SHIELDED_VK_SIZE || &vk[..4] != SHIELDED_VK_MAGIC {
                    return Err(INVALID_SNARK);
                }
            }
            let mut tmp_g1 = [0u8; 96];
            bls_decompress(BLS12_381_G1_BE, &args[2..50], &mut tmp_g1)?;
            state[..4].copy_from_slice(SHIELDED_MAGIC);
            state[S_OFF_NUM_ORDERS..S_OFF_NUM_ORDERS + 2].copy_from_slice(&args[0..2]);
            state[S_OFF_C_BOOK..S_OFF_C_BOOK + 48].copy_from_slice(&args[2..50]);
            state[S_OFF_ADMISSION_ROOT..S_OFF_ADMISSION_ROOT + 32].copy_from_slice(&args[50..82]);
            state[S_OFF_VK..S_OFF_VK + 32].copy_from_slice(vk_account.address().as_ref());
            state[S_OFF_REQUIRE_BONDED] = 1;
            state[S_OFF_BOND_PROGRAM..S_OFF_BOND_PROGRAM + 32].copy_from_slice(&bond_prog);
            state[S_OFF_SOURCE_RECORD..S_OFF_SOURCE_RECORD + 32]
                .copy_from_slice(source_record.address().as_ref());
            Ok(())
        }
        // Opcode 7 (unbonded): 1-tx zero-leakage BLS12-381 `LegoGroth16` shielded FBA settlement!
        (7, [vk_account]) if state.len() == SHIELDED_STATE_SIZE => {
            settle_shielded_legogroth16(id, &mut state, &address, vk_account, args)
        }
        // Opcode 7 (bonded): 1-tx zero-leakage BLS12-381 `LegoGroth16` settlement gated on an
        // active `$DREGG`-bonded operator in the pinned `bond_program`'s `OperatorRegistry`.
        (7, [vk_account, operator, operator_bond, registry, bond_program])
            if state.len() == SHIELDED_BONDED_STATE_SIZE =>
        {
            if &state[..4] != SHIELDED_MAGIC || state[S_OFF_REQUIRE_BONDED] != 1 {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            let expected_bond_program: [u8; 32] =
                state[S_OFF_BOND_PROGRAM..S_OFF_BOND_PROGRAM + 32]
                    .try_into()
                    .unwrap();
            verify_active_bonded_operator(
                &expected_bond_program,
                operator,
                operator_bond,
                registry,
                bond_program,
            )?;
            settle_shielded_legogroth16(id, &mut state, &address, vk_account, args)
        }
        (1, [witness]) if args.len() >= 6 => {
            if state.len() != STATE_SIZE {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            if &state[..4] != MAGIC || state[38] != 0 {
                return Err(ProgramError::InvalidAccountData);
            }
            let n = u16::from_le_bytes([state[4], state[5]]) as usize;
            let offset = u32::from_le_bytes(args[..4].try_into().unwrap()) as usize;
            let data = witness.try_borrow()?;
            let book_end = offset.checked_add(32 + 3 * n).ok_or(BAD)?;
            let book = data.get(offset..book_end).ok_or(BAD)?;
            // Inline fills for small certificates, or staged directly after the opened book.
            let fills = if args.len() == 6 {
                data.get(book_end..book_end.checked_add(2 * n).ok_or(BAD)?)
                    .ok_or(BAD)?
            } else if args.len() == 6 + 2 * n {
                &args[6..]
            } else {
                return Err(BAD);
            };
            settle(&mut state, &address, book, args[4], args[5], fills)
        }
        (2, []) if args.len() >= 42 => {
            if state.len() != STATE_SIZE {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            settle_single_packet(&mut state, &address, args)
        }
        // Opcode 5: Single-packet Farkas settlement gated on an active `$DREGG`-bonded
        // operator verified directly against the pinned `bond_program`'s OperatorRegistry & Bond PDAs.
        (5, [operator, operator_bond, registry, bond_program]) if args.len() >= 42 => {
            if state.len() != BONDED_STATE_SIZE
                || &state[..4] != MAGIC
                || state[OFF_REQUIRE_BONDED] != 1
            {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            let expected_bond_program: [u8; 32] = state[OFF_BOND_PROGRAM..OFF_BOND_PROGRAM + 32]
                .try_into()
                .unwrap();
            verify_active_bonded_operator(
                &expected_bond_program,
                operator,
                operator_bond,
                registry,
                bond_program,
            )?;
            settle_single_packet(&mut state, &address, args)
        }
        _ => Err(BAD),
    }
}
