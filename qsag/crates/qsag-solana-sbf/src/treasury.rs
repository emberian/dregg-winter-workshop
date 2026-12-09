use crate::wire::*;
use pinocchio::{
    AccountView, Address, ProgramResult,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, instructions::{INSTRUCTIONS_ID, Instructions}, rent::Rent},
};
use pinocchio_system::instructions::CreateAccountAllowPrefund;
use qsag_core::{
    belt_latch::BeltLatchFixedState,
    jorts_keccak::{
        CAT1_N, CAT1_SIG_BYTES, EV80_N, EV80_SIG_BYTES, Keccak256Oracle, STD128_GUARD_SIG_BYTES,
        STD128_JORTS_SIG_BYTES, STD128_N, verify_guard_std128_wire, verify_jorts_cat1_wire,
        verify_jorts_ev80_wire, verify_jorts_std128_wire,
    },
};

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const STATE: ProgramError = ProgramError::InvalidAccountData;

/// Single-slice descriptor matching Agave `VmSlice<u8>` (`k = 1` contiguous buffer -> minimum CU).
#[repr(C)]
struct SolSlice {
    ptr: *const u8,
    len: u64,
}

#[derive(Clone, Copy)]
struct SolKeccak256;

impl Keccak256Oracle for SolKeccak256 {
    #[inline(always)]
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        let slice = SolSlice {
            ptr: data.as_ptr(),
            len: data.len() as u64,
        };
        let mut out = core::mem::MaybeUninit::<[u8; 32]>::uninit();
        unsafe {
            pinocchio::syscalls::sol_keccak256(
                (&slice as *const SolSlice).cast::<u8>(),
                1,
                out.as_mut_ptr().cast::<u8>(),
            );
            out.assume_init()
        }
    }

    #[inline(always)]
    fn keccak256_into(&self, data: &[u8], out: &mut [u8; 32]) {
        let slice = SolSlice {
            ptr: data.as_ptr(),
            len: data.len() as u64,
        };
        unsafe {
            pinocchio::syscalls::sol_keccak256(
                (&slice as *const SolSlice).cast::<u8>(),
                1,
                out.as_mut_ptr(),
            );
        }
    }

    #[inline(always)]
    fn keccak256_chain_steps<
        const BUF_LEN: usize,
        const NODE_OFF: usize,
        const NODE_LEN: usize,
    >(
        &self,
        buf0: &mut [u8; BUF_LEN],
        buf1: &mut [u8; BUF_LEN],
        start_step: usize,
        end_step: usize,
        ep_dst: &mut [u8; NODE_LEN],
    ) {
        const {
            assert!(NODE_OFF >= 16);
            assert!(NODE_LEN <= 32);
            assert!(NODE_OFF + 32 <= BUF_LEN);
        }
        let input_len = NODE_OFF + NODE_LEN;
        let s0 = SolSlice {
            ptr: buf0.as_ptr(),
            len: input_len as u64,
        };
        let s1 = SolSlice {
            ptr: buf1.as_ptr(),
            len: input_len as u64,
        };
        let s0_ptr = (&s0 as *const SolSlice).cast::<u8>();
        let s1_ptr = (&s1 as *const SolSlice).cast::<u8>();
        let mut step = start_step;
        unsafe {
            let b0_step = buf0.as_mut_ptr().add(12).cast::<u32>();
            let b1_step = buf1.as_mut_ptr().add(12).cast::<u32>();
            let out0 = buf0.as_mut_ptr().add(NODE_OFF);
            let out1 = buf1.as_mut_ptr().add(NODE_OFF);
            if NODE_LEN == 32 && step < end_step {
                while step.wrapping_add(2) < end_step {
                    core::ptr::write_unaligned(b0_step, step as u32);
                    pinocchio::syscalls::sol_keccak256(s0_ptr, 1, out1);
                    let step1 = step.wrapping_add(1);
                    core::ptr::write_unaligned(b1_step, step1 as u32);
                    pinocchio::syscalls::sol_keccak256(s1_ptr, 1, out0);
                    step = step.wrapping_add(2);
                }
                if step.wrapping_add(1) == end_step {
                    core::ptr::write_unaligned(b0_step, step as u32);
                    pinocchio::syscalls::sol_keccak256(s0_ptr, 1, ep_dst.as_mut_ptr());
                } else {
                    core::ptr::write_unaligned(b0_step, step as u32);
                    pinocchio::syscalls::sol_keccak256(s0_ptr, 1, out1);
                    let step1 = step.wrapping_add(1);
                    core::ptr::write_unaligned(b1_step, step1 as u32);
                    pinocchio::syscalls::sol_keccak256(s1_ptr, 1, ep_dst.as_mut_ptr());
                }
                return;
            }
            let mut in_buf1 = false;
            while step.wrapping_add(1) < end_step {
                core::ptr::write_unaligned(b0_step, step as u32);
                pinocchio::syscalls::sol_keccak256(s0_ptr, 1, out1);
                let step1 = step.wrapping_add(1);
                core::ptr::write_unaligned(b1_step, step1 as u32);
                pinocchio::syscalls::sol_keccak256(s1_ptr, 1, out0);
                step = step.wrapping_add(2);
            }
            if step < end_step {
                core::ptr::write_unaligned(b0_step, step as u32);
                pinocchio::syscalls::sol_keccak256(s0_ptr, 1, out1);
                in_buf1 = true;
            }
            let src = if in_buf1 { out1 } else { out0 };
            core::ptr::copy_nonoverlapping(src, ep_dst.as_mut_ptr(), NODE_LEN);
        }
    }
}

fn field<const N: usize>(data: &[u8], offset: usize) -> &[u8; N] {
    data[offset..offset + N].try_into().unwrap()
}

fn account(a: &AccountView, id: &Address, size: usize, magic: &[u8]) -> ProgramResult {
    if !a.owned_by(id) || a.data_len() != size || !a.try_borrow()?.starts_with(magic) {
        return Err(STATE);
    }
    Ok(())
}

fn create(
    id: &Address,
    payer: &AccountView,
    target: &AccountView,
    seeds: [&[u8]; 3],
    size: usize,
) -> ProgramResult {
    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let (address, bump) = Address::find_program_address(&seeds, id);
    if target.address() != &address
        || !target.owned_by(&pinocchio_system::ID)
        || target.data_len() != 0
    {
        return Err(ProgramError::InvalidSeeds);
    }
    let bump = [bump];
    let seeds = [
        Seed::from(seeds[0]),
        Seed::from(seeds[1]),
        Seed::from(seeds[2]),
        Seed::from(&bump),
    ];
    CreateAccountAllowPrefund::with_minimum_balance(payer, target, size as u64, id, None)?
        .invoke_signed(&[Signer::from(&seeds)])
}

fn save_latch(data: &mut [u8], latch: &BeltLatchFixedState) -> ProgramResult {
    let n = latch.encode_into(&mut data[LATCH..]).ok_or(STATE)?;
    data[LATCH_LEN..LATCH].copy_from_slice(&(n as u16).to_le_bytes());
    Ok(())
}

fn load_latch(data: &[u8]) -> Result<BeltLatchFixedState, ProgramError> {
    let n = usize::from(u16::from_le_bytes(*field(data, LATCH_LEN)));
    BeltLatchFixedState::decode_exact(data.get(LATCH..LATCH + n).ok_or(STATE)?).ok_or(STATE)
}

fn check_writer(id: &Address, stage: &AccountView, writer: &AccountView) -> ProgramResult {
    account(stage, id, STAGE_BYTES, STAGE_MAGIC)?;
    if !writer.is_signer()
        || &stage.try_borrow()?[STAGE_WRITER..STAGE_RECIPIENT] != writer.address().as_ref()
    {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

fn credit(to: &mut AccountView, amount: u64) -> ProgramResult {
    to.set_lamports(
        to.lamports()
            .checked_add(amount)
            .ok_or(ProgramError::ArithmeticOverflow)?,
    );
    Ok(())
}

fn close(stage: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    credit(refund, stage.lamports())?;
    stage.close()
}

/// A pool spend is only the funding half of an atomic deposit. The recipient's owner is the pool
/// program, and its canonical pool account commits to `pool_id`; the deposit payload commits to
/// `id_leaf`. Requiring that exact instruction next makes copying the spend alone a no-op.
fn require_matching_pool_deposit(
    id: &Address,
    vault: &AccountView,
    recipient: &AccountView,
    instructions_sysvar: &AccountView,
    binding: &[u8; POOL_BINDING_BYTES],
) -> ProgramResult {
    let bad = || ProgramError::Custom(ERR_POOL_DEPOSIT);
    let instructions = Instructions::try_from(instructions_sysvar).map_err(|_| bad())?;
    let current_index = instructions.load_current_index();
    let current = instructions
        .load_instruction_at(usize::from(current_index))
        .map_err(|_| bad())?;
    // CPI wrappers must not redirect the relative-instruction check to another top-level call.
    if current.get_program_id() != id {
        return Err(bad());
    }
    let next_index = current_index.checked_add(1).ok_or_else(|| bad())?;
    let next = instructions
        .load_instruction_at(usize::from(next_index))
        .map_err(|_| bad())?;
    let data = next.get_instruction_data();
    if !recipient.owned_by(next.get_program_id())
        || next.num_account_metas() != 5
        || data.len() != 34
        || data[0] != 18 // dreggference DEPOSIT_ANON_POOL_LEAF
        || data[1] != 1 // DEPOSIT_MODE_QSAG_ATOMIC_1TX
        || data[2..] != binding[32..]
    {
        return Err(bad());
    }
    let (pool, _) = Address::find_program_address(
        &[b"anonpool", &binding[..32]],
        next.get_program_id(),
    );
    let pool_acc = next.get_instruction_account_at(0).map_err(|_| bad())?;
    let vault_acc = next.get_instruction_account_at(1).map_err(|_| bad())?;
    let qsag_vault_acc = next.get_instruction_account_at(2).map_err(|_| bad())?;
    let qsag_program_acc = next.get_instruction_account_at(3).map_err(|_| bad())?;
    let sysvar_acc = next.get_instruction_account_at(4).map_err(|_| bad())?;
    // The vault is writable in the spend, so transaction-wide privilege union can mark it writable
    // here even when its deposit meta is readonly. Its identity and non-signer role still bind it.
    if !pool_acc.is_writable()
        || pool_acc.is_signer()
        || &pool_acc.key != &pool
        || !vault_acc.is_writable()
        || vault_acc.is_signer()
        || &vault_acc.key != recipient.address()
        || qsag_vault_acc.is_signer()
        || &qsag_vault_acc.key != vault.address()
        || qsag_program_acc.is_writable()
        || qsag_program_acc.is_signer()
        || &qsag_program_acc.key != id
        || sysvar_acc.is_writable()
        || sysvar_acc.is_signer()
        || &sysvar_acc.key != &INSTRUCTIONS_ID
    {
        return Err(bad());
    }
    Ok(())
}

pub fn process(id: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    let (&op, data) = ix.split_first().ok_or(BAD)?;
    match (op, accounts) {
        (INIT_PQ_TREASURY, [payer, vault, system])
            if data.len() > 33 && system.address() == &pinocchio_system::ID =>
        {
            let genesis = field::<32>(data, 0);
            let profile = data[32];
            let pk_len = vault_pk_bytes(profile).ok_or(BAD)?;
            if data.len() != 33 + pk_len {
                return Err(BAD);
            }
            let n = pk_len / 2;
            create(
                id,
                payer,
                vault,
                [VAULT_SEED, payer.address().as_ref(), genesis],
                VAULT_BYTES,
            )?;
            let domain = migration_domain_with(
                &SolKeccak256,
                genesis,
                id.as_array(),
                vault.address().as_array(),
            );
            let mut v = vault.try_borrow_mut()?;
            v[..VAULT_PROFILE].copy_from_slice(VAULT_MAGIC);
            v[VAULT_PROFILE] = profile;
            v[DOMAIN..COMMITTEE_SEED].copy_from_slice(&domain);
            v[COMMITTEE_SEED..COMMITTEE_SEED + n].copy_from_slice(&data[33..33 + n]);
            v[COMMITTEE_ROOT..COMMITTEE_ROOT + n].copy_from_slice(&data[33 + n..33 + pk_len]);
            save_latch(&mut v, &BeltLatchFixedState::new_empty())
        }
        (SPEND_ATOMIC_1TX, [vault, recipient]) => {
            spend_atomic_1tx(id, vault, recipient, data, None)
        }
        (SPEND_ATOMIC_1TX_POOL, [vault, recipient, instructions_sysvar])
            if data.len() > POOL_BINDING_BYTES =>
        {
            let (binding, spend) = data.split_at(POOL_BINDING_BYTES);
            let binding: &[u8; POOL_BINDING_BYTES] = field(binding, 0);
            // A zero pool id or leaf names no deposit.
            if binding[..32] == [0u8; 32] || binding[32..] == [0u8; 32] {
                return Err(BAD);
            }
            require_matching_pool_deposit(id, vault, recipient, instructions_sysvar, binding)?;
            spend_atomic_1tx(id, vault, recipient, spend, Some(binding))
        }
        (OPEN_PQ_STAGE, [writer, vault, stage, system])
            if data.len() == 32 && system.address() == &pinocchio_system::ID =>
        {
            account(vault, id, VAULT_BYTES, VAULT_MAGIC)?;
            if vault.try_borrow()?[VAULT_PROFILE] != VAULT_PROFILE_STD128 {
                return Err(BAD);
            }
            if data == vault.address().as_ref() || data == stage.address().as_ref() {
                return Err(BAD);
            }
            create(
                id,
                writer,
                stage,
                [
                    STAGE_SEED,
                    vault.address().as_ref(),
                    writer.address().as_ref(),
                ],
                STAGE_BYTES,
            )?;
            let mut s = stage.try_borrow_mut()?;
            s[..STAGE_VAULT].copy_from_slice(STAGE_MAGIC);
            s[STAGE_VAULT..STAGE_WRITER].copy_from_slice(vault.address().as_ref());
            s[STAGE_WRITER..STAGE_RECIPIENT].copy_from_slice(writer.address().as_ref());
            s[STAGE_RECIPIENT..STAGE_PHASE].copy_from_slice(data);
            s[STAGE_PHASE] = WRITING;
            Ok(())
        }
        (STAGE_PQ_PAYLOAD_CHUNK, [writer, stage])
            if data.len() > 2 && data.len() <= 2 + MAX_CHUNK =>
        {
            check_writer(id, stage, writer)?;
            let mut s = stage.try_borrow_mut()?;
            if s[STAGE_PHASE] != WRITING {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let offset = usize::from(u16::from_le_bytes(*field(data, 0)));
            let end = offset + data.len() - 2;
            if end > PAYLOAD_BYTES || field::<2>(&s, STAGE_WRITTEN) != &data[..2] {
                return Err(BAD);
            }
            s[STAGE_PAYLOAD + offset..STAGE_PAYLOAD + end].copy_from_slice(&data[2..]);
            s[STAGE_WRITTEN..STAGE_PAYLOAD].copy_from_slice(&(end as u16).to_le_bytes());
            if end == PAYLOAD_BYTES {
                s[STAGE_PHASE] = FROZEN;
            }
            Ok(())
        }
        (VERIFY_AND_SETTLE_STD128, [vault, stage, recipient, refund]) if data.is_empty() => {
            verify_and_settle_std128(id, vault, stage, recipient, refund)
        }
        (CLOSE_PQ_STAGE, [writer, stage]) if data.is_empty() => {
            check_writer(id, stage, writer)?;
            close(stage, writer)
        }
        _ => Err(BAD),
    }
}

/// `data` is `amount_le8 || sig`. With a `binding` the signature is checked over
/// [`pool_spend_digest_1tx_with`] of it, and over [`spend_digest_1tx_with`] otherwise.
#[inline(never)]
fn spend_atomic_1tx(
    id: &Address,
    vault: &mut AccountView,
    recipient: &mut AccountView,
    data: &[u8],
    binding: Option<&[u8; POOL_BINDING_BYTES]>,
) -> ProgramResult {
    if !vault.owned_by(id) || vault.data_len() != VAULT_BYTES {
        return Err(STATE);
    }
    if recipient.address() == vault.address() {
        return Err(BAD);
    }
    if data.len() < 12 {
        return Err(BAD);
    }
    let vault_addr = *vault.address().as_array();
    let recipient_addr = *recipient.address().as_array();
    let vault_lamports = vault.lamports();
    let mut v = vault.try_borrow_mut()?;
    if !v.starts_with(VAULT_MAGIC) {
        return Err(STATE);
    }
    let profile = v[VAULT_PROFILE];
    let sig_len = atomic_sig_bytes(profile).ok_or(BAD)?;
    if data.len() != 8 + sig_len {
        return Err(BAD);
    }

    let amount = u64::from_le_bytes(*field(data, 0));
    let remaining = vault_lamports
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    if remaining < Rent::get()?.try_minimum_balance(VAULT_BYTES)? {
        return Err(ProgramError::InsufficientFunds);
    }

    let sig = &data[8..];
    let leaf = u32::from_le_bytes(*field(sig, 0));
    if (leaf as usize) >= MAX_LEAVES {
        return Err(ProgramError::Custom(ERR_LEAF));
    }
    let mut latch = load_latch(&v)?;
    if u64::from(leaf) < latch.next_epoch {
        return Err(ProgramError::Custom(ERR_LEAF));
    }

    let domain = *field::<32>(&v, DOMAIN);
    let mut salt32 = [0u8; 32];
    let digest = match profile {
        VAULT_PROFILE_EV80_1TX => {
            let pk_seed = field::<EV80_N>(&v, COMMITTEE_SEED);
            let pk_root = field::<EV80_N>(&v, COMMITTEE_ROOT);
            let digest = atomic_digest(
                &domain,
                &vault_addr,
                profile,
                pk_seed,
                pk_root,
                binding,
                &recipient_addr,
                amount,
                leaf,
            );
            let sig_arr: &[u8; EV80_SIG_BYTES] = sig.try_into().map_err(|_| BAD)?;
            let verified = verify_jorts_ev80_wire(&SolKeccak256, pk_seed, pk_root, &digest, sig_arr)
                .ok_or(ProgramError::Custom(ERR_JORTS))?;
            if verified != leaf {
                return Err(ProgramError::Custom(ERR_JORTS));
            }
            salt32[..EV80_N].copy_from_slice(&sig[8..8 + EV80_N]);
            digest
        }
        VAULT_PROFILE_CAT1_1TX => {
            let pk_seed = field::<CAT1_N>(&v, COMMITTEE_SEED);
            let pk_root = field::<CAT1_N>(&v, COMMITTEE_ROOT);
            let digest = atomic_digest(
                &domain,
                &vault_addr,
                profile,
                pk_seed,
                pk_root,
                binding,
                &recipient_addr,
                amount,
                leaf,
            );
            let sig_arr: &[u8; CAT1_SIG_BYTES] = sig.try_into().map_err(|_| BAD)?;
            let verified = verify_jorts_cat1_wire(&SolKeccak256, pk_seed, pk_root, &digest, sig_arr)
                .ok_or(ProgramError::Custom(ERR_JORTS))?;
            if verified != leaf {
                return Err(ProgramError::Custom(ERR_JORTS));
            }
            salt32[..CAT1_N].copy_from_slice(&sig[8..8 + CAT1_N]);
            digest
        }
        _ => return Err(BAD),
    };

    latch
        .bind_consensus_slot(TREE_HEIGHT, leaf.into(), &digest, &salt32, &[])
        .map_err(|_| ProgramError::Custom(ERR_LEAF))?;
    save_latch(&mut v, &latch)?;
    drop(v);
    vault.set_lamports(remaining);
    credit(recipient, amount)
}

#[allow(clippy::too_many_arguments)]
fn atomic_digest(
    domain: &[u8; 32],
    vault: &[u8; 32],
    profile: u8,
    pk_seed: &[u8],
    pk_root: &[u8],
    binding: Option<&[u8; POOL_BINDING_BYTES]>,
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> [u8; 32] {
    match binding {
        Some(binding) => pool_spend_digest_1tx_with(
            &SolKeccak256,
            domain,
            vault,
            profile,
            pk_seed,
            pk_root,
            binding,
            recipient,
            amount,
            leaf,
        ),
        None => spend_digest_1tx_with(
            &SolKeccak256,
            domain,
            vault,
            profile,
            pk_seed,
            pk_root,
            recipient,
            amount,
            leaf,
        ),
    }
}

#[inline(never)]
fn verify_and_settle_std128(
    id: &Address,
    vault: &mut AccountView,
    stage: &mut AccountView,
    recipient: &mut AccountView,
    refund: &mut AccountView,
) -> ProgramResult {
    account(vault, id, VAULT_BYTES, VAULT_MAGIC)?;
    account(stage, id, STAGE_BYTES, STAGE_MAGIC)?;

    let s = stage.try_borrow()?;
    if &s[STAGE_VAULT..STAGE_WRITER] != vault.address().as_ref()
        || &s[STAGE_WRITER..STAGE_RECIPIENT] != refund.address().as_ref()
        || &s[STAGE_RECIPIENT..STAGE_PHASE] != recipient.address().as_ref()
    {
        return Err(STATE);
    }
    if s[STAGE_PHASE] != FROZEN {
        return Err(ProgramError::Custom(ERR_NOT_FROZEN));
    }

    let payload = &s[STAGE_PAYLOAD..];
    let amount = u64::from_le_bytes(*field(payload, STD128_AMOUNT));
    let remaining = vault
        .lamports()
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    if remaining < Rent::get()?.try_minimum_balance(VAULT_BYTES)? {
        return Err(ProgramError::InsufficientFunds);
    }

    let guard_seed = field::<STD128_N>(payload, STD128_GUARD_SEED);
    let guard_root = field::<STD128_N>(payload, STD128_GUARD_ROOT);
    let jorts_sig = field::<STD128_JORTS_SIG_BYTES>(payload, STD128_JORTS_OFF);
    let guard_sig = field::<STD128_GUARD_SIG_BYTES>(payload, STD128_GUARD_OFF);
    let leaf = u32::from_le_bytes(*field(jorts_sig, 0));
    if (leaf as usize) >= MAX_LEAVES {
        return Err(ProgramError::Custom(ERR_LEAF));
    }

    let vault_addr = *vault.address().as_array();
    let recipient_addr = *recipient.address().as_array();
    let mut v = vault.try_borrow_mut()?;
    if v[VAULT_PROFILE] != VAULT_PROFILE_STD128 {
        return Err(STATE);
    }
    let mut latch = load_latch(&v)?;
    if u64::from(leaf) < latch.next_epoch {
        return Err(ProgramError::Custom(ERR_LEAF));
    }

    let domain = field::<32>(&v, DOMAIN);
    let pk_seed = field::<STD128_N>(&v, COMMITTEE_SEED);
    let pk_root = field::<STD128_N>(&v, COMMITTEE_ROOT);
    let digest = spend_digest_std128_with(
        &SolKeccak256,
        domain,
        &vault_addr,
        pk_seed,
        pk_root,
        &recipient_addr,
        amount,
        leaf,
        guard_seed,
        guard_root,
    );

    let verified = verify_jorts_std128_wire(&SolKeccak256, pk_seed, pk_root, &digest, jorts_sig)
        .ok_or(ProgramError::Custom(ERR_JORTS))?;
    if verified != leaf {
        return Err(ProgramError::Custom(ERR_JORTS));
    }
    if !verify_guard_std128_wire(&SolKeccak256, guard_seed, guard_root, &digest, guard_sig) {
        return Err(ProgramError::Custom(ERR_GUARD));
    }

    let jorts_salt = field::<STD128_N>(jorts_sig, 8);
    latch
        .bind_consensus_slot(TREE_HEIGHT, leaf.into(), &digest, jorts_salt, &[])
        .map_err(|_| ProgramError::Custom(ERR_LEAF))?;
    save_latch(&mut v, &latch)?;
    drop(v);
    drop(s);

    vault.set_lamports(remaining);
    credit(recipient, amount)?;
    close(stage, refund)
}
