//! EVM note discovery ABI. No keys leave the custody module.
use super::{Fields, Pool5WalletDescriptor, Zeroizing, evm_note, request, respond, with_vault};

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_seal(ptr: *const u8, len: usize) -> i32 {
    use panzk_passkey_wasm::uniform_memo::{MemoKind, MemoRecipient, seal_evm_spend_memo};
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = f.array("pool scope")?;
        let asset = f.array("asset")?;
        let kind = match f.next()? {
            [1] => MemoKind::Transfer,
            [3] => MemoKind::Withdrawal,
            _ => return Err("Unknown EVM memo kind".into()),
        };
        let outputs = [
            evm_note(&mut f, asset)?,
            evm_note(&mut f, asset)?,
            evm_note(&mut f, asset)?,
        ];
        let recipients = [
            Pool5WalletDescriptor::decode(f.next()?)?,
            Pool5WalletDescriptor::decode(f.next()?)?,
            Pool5WalletDescriptor::decode(f.next()?)?,
        ];
        let seeds = Zeroizing::new([
            f.array("entropy")?,
            f.array("entropy")?,
            f.array("entropy")?,
        ]);
        f.finish()?;
        for (note, d) in outputs.iter().zip(&recipients) {
            if note.owner_root != d.owner_root || !note.is_standard() {
                return Err("Output does not match EVM delivery address".into());
            }
        }
        seal_evm_spend_memo(
            &scope,
            kind,
            &outputs,
            recipients.each_ref().map(|d| MemoRecipient {
                ek_1024: &d.ek_1024,
                dir_id: &d.dir_id,
            }),
            &seeds,
        )
        .map_err(|_| "Cannot seal EVM delivery".to_string())
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_discover(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = f.array("pool scope")?;
        let memo = f.next()?;
        f.finish()?;
        with_vault(|vault| {
            let mut out = Vec::new();
            for (i, n) in vault.discover_evm_notes(&scope, memo)? {
                out.push(i as u8);
                out.extend(n.asset);
                out.extend(n.amount.to_be_bytes());
                out.extend(n.owner_root);
                out.extend(n.salt);
                out.extend(n.commitment());
            }
            Ok(out)
        })
    })
}

/// # Safety
/// The caller supplies a readable packed field buffer of length len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_spent(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let scope = f.array("pool scope")?;
        let commitment = f.array("commitment")?;
        let index = f.u64("leaf index")?;
        let spent = f.next()?;
        f.finish()?;
        with_vault(|vault| {
            Ok(vec![u8::from(vault.evm_note_spent(
                &scope,
                &commitment,
                index,
                spent,
            )?)])
        })
    })
}
