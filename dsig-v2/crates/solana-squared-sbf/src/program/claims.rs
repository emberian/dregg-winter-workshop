// SPDX-License-Identifier: AGPL-3.0-or-later
//! The claims a batch's proof leaves, established here ([`crate::claim_run`]).
//!
//! The account is made by its payer, of the size its transactions need, and given to this program. Each call shows one statement and
//! chains its digest; a Solana transaction takes as many calls as its bytecode needs.

use super::*;
use super::semvm::{digest_words, key};
use crate::bridge_vault::*;
use crate::claim_run::{self, Head, Prog, RECORD, RECORD_SEED, Refused, Tx, shielded};
use pinocchio::sysvars::instructions::INSTRUCTIONS_ID;

fn refused(e: Refused) -> ProgramError {
    ProgramError::Custom(e as u32)
}

/// The claims `payer`, who signed, opened, and the memory after their head.
fn opened<'a>(payer: &AccountView, owned: bool, d: &'a mut [u8]) -> Result<(&'a mut Head, &'a mut [u8]), ProgramError> {
    let (h, m) = claim_run::split(d).ok_or(STATE)?;
    if !owned || !payer.is_signer() || h.magic != claim_run::MAGIC || claim_run::bytes(&h.payer) != payer.address().as_array() {
        return Err(STATE);
    }
    Ok((h, m))
}

/// Whether the transaction's Ed25519 instruction at `index` has a key's signature of a message.
fn signed(sysvar: &AccountView, index: u8) -> impl Fn(&[u8; 32], &[u8]) -> bool + '_ {
    move |key, message| {
        let mut ok = false;
        super::bridge::signatures(sysvar, index, |k, m| {
            ok |= k == key && m == message;
            Ok(())
        })
        .is_ok()
            && ok
    }
}

#[inline(never)]
fn open(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    // Whose vault it is does not matter: who settles compares its address, and another program's vault may name this one for its claims.
    let [payer, vault, claims, records @ ..] = a else { return Err(BAD) };
    if !payer.is_signer() || !claims.owned_by(id) {
        return Err(STATE);
    }
    let mut d = claims.try_borrow_mut()?;
    let (h, m) = claim_run::split(&mut d).ok_or(STATE)?;
    let record_at = |i: usize| {
        let r: &AccountView = &records[i];
        if !r.owned_by(id) {
            return None;
        }
        claim_run::record(&r.try_borrow().ok()?)?.hashed()
    };
    claim_run::open(h, m, payer.address().as_array(), vault.address().as_array(), data, records.len(), record_at).map_err(refused)
}

/// Hash a sealed program for `budget` units. Accounts: payer (signer), the sealed program, its record, system program.
#[inline(never)]
fn program(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, sealed, record, system] = a else { return Err(BAD) };
    if data.len() != 4 || !sealed.owned_by(id) || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let v = sealed.try_borrow()?;
    let p = Prog::read(key(&v)?).ok_or(STATE)?;
    let digest: [u8; 32] = v[VK_DIGEST..VK_PHASE].try_into().expect("a digest");
    let seeds: [&[u8]; 2] = [RECORD_SEED, &digest];
    let new = !record.owned_by(id);
    if new {
        create_pda_funded(id, payer, record, &seeds, RECORD, RECORD)?;
    }
    let mut d = record.try_borrow_mut()?;
    // SAFETY of the cast is `record_mut`'s to check.
    let r = claim_run::record_mut(&mut d).ok_or(STATE)?;
    if new {
        r.begin(digest_words(&digest), &p);
    }
    if r.sealed != digest_words(&digest) {
        return Err(STATE);
    }
    r.hash(&p, rd_u32(data, 0) as u64).map_err(refused)?;
    Ok(())
}

/// Carry a transaction on. Data: the compute units to spend. Accounts: payer (signer), claims, and the sealed program its present
/// instruction runs, when it runs one.
#[inline(never)]
fn go(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, claims, sealed @ ..] = a else { return Err(BAD) };
    if data.len() != 4 || sealed.len() > 1 {
        return Err(BAD);
    }
    let owned = claims.owned_by(id);
    let mut d = claims.try_borrow_mut()?;
    let (h, m) = opened(payer, owned, &mut d)?;
    let v = match sealed {
        [s] if s.owned_by(id) => Some(s.try_borrow()?),
        [] => None,
        _ => return Err(STATE),
    };
    let mut tx = Tx::of(h, m, |seeds, program| {
        Address::create_program_address(seeds, &Address::new_from_array(*program)).ok().map(|a| *a.as_array())
    }, |k| Address::new_from_array(*k).is_on_curve());
    let prog = match &v {
        Some(v) if tx.knows(&digest_words(v[VK_DIGEST..VK_PHASE].try_into().expect("a digest"))) => Some(Prog::read(key(v)?).ok_or(STATE)?),
        Some(_) => return Err(STATE),
        None => None,
    };
    tx.go(prog.as_ref(), rd_u32(data, 0) as u64).map_err(refused)?;
    Ok(())
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match (op, a) {
        (CLAIMS_OPEN, a) => open(id, a, data),
        (CLAIMS_PROGRAM, a) => program(id, a, data),
        (CLAIMS_GO, a) => go(id, a, data),
        // Data: where in the memory, then bytes. Accounts: payer (signer), claims.
        (CLAIMS_WRITE, [payer, claims]) if data.len() > 4 => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            claim_run::write(h, m, rd_u32(data, 0) as usize, &data[4..]).map_err(refused)
        }
        // Data: what `claim_run::floor` reads. Accounts: payer (signer), claims.
        (CLAIMS_FLOOR, [payer, claims]) => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            claim_run::floor(opened(payer, owned, &mut d)?.0, data).map_err(refused)
        }
        // Data: what `claim_run::stuck::stuck` or `opened` reads. Accounts: payer (signer), claims.
        (CLAIMS_STUCK | CLAIMS_OPENED, [payer, claims]) => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            if op == CLAIMS_STUCK { claim_run::stuck::stuck(h, m, data) } else { claim_run::stuck::opened(h, m, data) }.map_err(refused)
        }
        // Data: the number. Accounts: payer (signer), claims.
        (CLAIMS_NUMBER, [payer, claims]) if data.len() == 8 => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            claim_run::number(opened(payer, owned, &mut d)?.0, rd_u64(data, 0)).map_err(refused)
        }
        // Data: what `claim_run::admitted` reads. Accounts: payer (signer), claims, the check of the certificate, whoever's it is.
        (CLAIMS_ADMITTED, [payer, claims, check]) => {
            if !check.owned_by(id) {
                return Err(STATE);
            }
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let c = check.try_borrow()?;
            claim_run::admitted(opened(payer, owned, &mut d)?.0, data, super::semvm::words(&c)?).map_err(refused)
        }
        // Data: what `claim_run::proven_leg` reads. Accounts: payer (signer), claims, the check of the leg's proof, whoever's it is.
        (CLAIMS_PROVED, [payer, claims, check]) => {
            if !check.owned_by(id) {
                return Err(STATE);
            }
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let c = check.try_borrow()?;
            claim_run::proven_leg(opened(payer, owned, &mut d)?.0, data, super::semvm::words(&c)?).map_err(refused)
        }
        // Data: what `claim_run::step_child` reads. Accounts: payer (signer), vault, claims, child_check, optional child_claims.
        (CLAIMS_STEP, [payer, vault, claims, child_check, child_claims @ ..]) if child_claims.len() <= 1 => {
            if !child_check.owned_by(id) || child_claims.iter().any(|c| !c.owned_by(id)) {
                return Err(STATE);
            }
            let v = super::bridge::vault_of(id, vault)?;
            let v_exec: &[u8; 32] = v[V_EXECUTION..V_EXECUTION + 32].try_into().expect("32 bytes");
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            if claim_run::bytes(&h.vault) != vault.address().as_array() {
                return Err(STATE);
            }
            let cc = child_check.try_borrow()?;
            let c_words = super::semvm::words(&cc)?;
            let c_borrow = child_claims.first().map(|a| a.try_borrow()).transpose()?;
            let c_head = match &c_borrow {
                Some(b) => Some(claim_run::head(b).ok_or(STATE)?),
                None => None,
            };
            claim_run::step_child(h, m, &crate::keccak::SolKeccak256, v_exec, data, c_words, c_head).map_err(refused)
        }
        // Data: what `claim_run::shielded::{begin, pool}` read, or the compute units to spend. Accounts: payer (signer), claims.
        (CLAIMS_NOTES | CLAIMS_NOTES_GO | CLAIMS_POOL, [payer, claims]) => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            match op {
                CLAIMS_NOTES => shielded::begin(h, m, data),
                CLAIMS_NOTES_GO if data.len() == 4 => shielded::go(h, m, rd_u32(data, 0) as u64).map(|_| ()),
                CLAIMS_POOL => shielded::pool(h, data),
                _ => Err(Refused::Shape),
            }
            .map_err(refused)
        }
        // Data: which of the leg's proofs. Accounts: payer (signer), claims, the stage in which the verifier's program checked it.
        (CLAIMS_SPENT, [payer, claims, stage]) if data.len() == 1 => {
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            let of = *stage.owner().as_array();
            shielded::spent(h, m, &crate::keccak::SolKeccak256, &of, &stage.try_borrow()?, data[0]).map_err(refused)
        }
        // Data: the index of the signatures' instruction, then what the call of `claim_run` reads. Accounts: payer (signer), claims,
        // instructions sysvar.
        (CLAIMS_LEG | CLAIMS_CONSENT | CLAIMS_BEGIN, [payer, claims, sysvar]) if !data.is_empty() => {
            if sysvar.address() != &INSTRUCTIONS_ID {
                return Err(BAD);
            }
            let owned = claims.owned_by(id);
            let mut d = claims.try_borrow_mut()?;
            let (h, m) = opened(payer, owned, &mut d)?;
            match op {
                CLAIMS_LEG => claim_run::leg(h, &data[1..], signed(sysvar, data[0])),
                CLAIMS_CONSENT => claim_run::consent(h, &data[1..], signed(sysvar, data[0])),
                // 255: nobody signed it here, for an entry of the queue ordered it.
                _ => claim_run::begin(h, m, &data[1..], (data[0] != 255).then(|| signed(sysvar, data[0]))),
            }
            .map_err(refused)
        }
        // Accounts: payer (signer), claims.
        (CLAIMS_CLOSE, [payer, claims]) if data.is_empty() => {
            let owned = claims.owned_by(id);
            opened(payer, owned, &mut claims.try_borrow_mut()?)?;
            wipe_close_and_refund(claims, payer)
        }
        _ => Err(BAD),
    }
}
