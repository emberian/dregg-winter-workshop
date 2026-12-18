//! One successful debit under Lean Bushel CoreCalculus.coreStepSrc.
//! The caller authenticates the order and recovered balance and consumes
//! the authority once. All inputs are public. There is no private heap.
//! pre_root binds the caller's context to this transcript as the revert
//! fallback only. It does not prove the origin of the auction proceeds.
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_zkvm::sem_vm::{SemOutcome, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};
use std::sync::OnceLock;

const BOOK: &[u8] = include_bytes!("reserve.sembook");
const FUEL: u64 = 2;

fn program() -> Result<&'static SemVmProgram, String> {
    static VM: OnceLock<Result<SemVmProgram, String>> = OnceLock::new();
    VM.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(BOOK).map_err(|e| format!("Bushel reserve book: {e:?}"))
    })
    .as_ref()
    .map_err(Clone::clone)
}

pub(super) fn book_id() -> Result<[u8; 32], String> {
    program()?;
    Ok(dreggference_wire::receipt::sha256(&[BOOK]))
}

fn profile() -> Result<BinZkProfile, String> {
    match super::super::tier() {
        SolanaSecurityTier::Everyday80 => Ok(BinZkProfile::Everyday80),
        SolanaSecurityTier::Standard128 => Ok(BinZkProfile::Standard128),
        _ => Err("unsupported Bushel debit proof profile".into()),
    }
}

// CoreCmd in CoreCalculus.lean: mode 1, u24 cap, u24 debit, zero padding.
// A zero debit is legal in the calculus but cannot buy a funded lease.
fn command(cap: u64, amount: u64) -> Result<u64, String> {
    if amount == 0 || cap >= 1 << 24 || amount >= 1 << 24 {
        return Err("expected nonzero debit and 24-bit Bushel cap and debit".into());
    }
    Ok(1 | cap << 8 | amount << 32)
}

fn fallback(context: [u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(context[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(super) fn prove(
    context: [u8; 32],
    recovered: u64,
    cap: u64,
    amount: u64,
) -> Result<Vec<u8>, String> {
    let vm = program()?;
    let exec = vm
        .execute(
            0,
            recovered,
            command(cap, amount)?,
            FUEL,
            fallback(context),
            Vec::new(),
        )
        .map_err(|e| format!("execute Bushel debit: {e:?}"))?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err("Bushel reserve debit refused".into());
    }
    vm.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile()?, dsig_binfield::Destination::Offchain), context))
        .map(|proof| proof.to_bytes())
        .map_err(|e| format!("prove Bushel debit: {e:?}"))
}

pub(super) fn verify(
    context: [u8; 32],
    recovered: u64,
    cap: u64,
    amount: u64,
    proof: &[u8],
) -> Result<u64, String> {
    // The verifier supplies the full expected success statement. A prover
    // cannot choose a different mode, a larger cap or a trap outcome.
    let remaining = recovered
        .checked_sub(amount)
        .ok_or("insufficient recovered balance")?;
    let expected = SemVmStatement {
        entry_region: 0,
        arg0: recovered,
        arg1: command(cap, amount)?,
        fuel_limit: FUEL,
        pre_root: fallback(context),
        ret0: remaining,
        fuel_out: 0,
        outcome: SemOutcome::Ok,
        settled_root: [remaining, 0, 0, 0],
        args: Vec::new(),
        outs: Vec::new(),
    };
    let parsed = SemVmZkProof::from_bytes(proof).ok_or("invalid Bushel debit proof encoding")?;
    program()?
        .verify(&expected, &parsed, &SemHidingPolicy::new(profile()?, dsig_binfield::Destination::Offchain))
        .map_err(|e| format!("verify Bushel debit: {e:?}"))?;
    Ok(expected.ret0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserve_binds_order_and_debit() {
        let order = [19; 32];
        let mut proof = prove(order, 140, 20, 9).unwrap();
        assert_eq!(verify(order, 140, 20, 9, &proof).unwrap(), 131);
        let mut changed = order;
        changed[31] ^= 1;
        assert!(verify(changed, 140, 20, 9, &proof).is_err());
        assert!(verify(order, 141, 20, 9, &proof).is_err());
        assert!(verify(order, 140, 21, 9, &proof).is_err());
        assert!(verify(order, 140, 20, 10, &proof).is_err());
        proof.push(0);
        assert!(verify(order, 140, 20, 9, &proof).is_err());
    }

    #[test]
    fn reserve_vm_rejects_both_overruns_without_truncation() {
        for (balance, cap) in [(140, 8), (8, 20)] {
            let exec = program()
                .unwrap()
                .execute(
                    0,
                    balance,
                    command(cap, 9).unwrap(),
                    FUEL,
                    [0; 4],
                    Vec::new(),
                )
                .unwrap();
            assert_eq!(exec.statement.outcome, SemOutcome::Trap);
        }
        assert!(command(20, 0).is_err());
        assert!(command(1 << 24, 1).is_err());
        assert!(command(20, 1 << 24).is_err());
        assert_eq!(command(0xffffff, 0xffffff).unwrap(), 0x00ff_ffff_ffff_ff01);
    }
}
