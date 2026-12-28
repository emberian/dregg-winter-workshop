// SPDX-License-Identifier: AGPL-3.0-or-later
//! A program deployed after genesis is named in the ledger at its address.

use dsig_solana_wire::ledger_run::bytes;

use super::super::{Account, deployed};
use super::{Root, settle::Opening, wide};

mod batch;
pub use batch::{Programs, Witness, check, collect};

/// Check the file against the record at this particular address in the given state.
/// The caller supplies the expected root independently of the opening. The commitment
/// identifies the loaded program image, not a byte-for-byte hash of the ELF container.
/// A reserved account handed to the program can have a nonzero nonce and balances.
pub fn check_program(key: &Root, file: &[u8], account: &Account, opening: &Opening, pre: &Root) -> Result<deployed::Checked, String> {
    if deployed::is_reserved(&bytes(key)) {
        return Err("a reserved program address".into());
    }
    let v = account.as_vk().filter(|v| v.vk == wide(&deployed::vk()) && v.floor.is_none()).ok_or("not a deployed program account")?;
    if opening.root(key, account) != Some(*pre) {
        return Err("the program account does not open at this address under the requested root".into());
    }
    let checked = deployed::check(file)?;
    if v.commitment != wide(&checked.name) {
        return Err("the deployed program has a different name from the file".into());
    }
    Ok(checked)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::step::{Ledger, account};

    const ELF: &[u8] = include_bytes!("../../../../../../solana-lift/programs/spl_token.so");

    #[test]
    fn a_program_is_at_one_address_under_one_root() {
        let name = deployed::check(ELF).unwrap().name;
        let key = deployed::home(&name, 7);
        let mut a = account(&deployed::vk(), &name);
        let Account::Vk(v) = &mut a else { unreachable!() };
        v.nonce = 2;
        v.port = vec![(0, 17)];
        let mut ledger = Ledger::default();
        ledger.put(key, a.clone()).unwrap();
        let path = Opening::from_bytes(&ledger.open(&key).to_bytes()).unwrap();
        let pre = ledger.root();
        assert_eq!(check_program(&key, ELF, &a, &path, &pre).unwrap().name, name);
        assert!(check_program(&deployed::home(&name, 8), ELF, &a, &path, &pre).is_err());
        assert!(check_program(&key, b"bad ELF", &a, &path, &pre).is_err());
        let Account::Vk(v) = &mut a else { unreachable!() };
        v.port.clear();
        assert!(check_program(&key, ELF, &a, &path, &pre).is_err());
        ledger.slot += 1;
        assert!(check_program(&key, ELF, ledger.get(&key).unwrap(), &path, &ledger.root()).is_err());
    }

    #[test]
    fn membership_alone_does_not_identify_a_program() {
        let name = deployed::check(ELF).unwrap().name;
        let key = [7; 4];
        let mut floor = account(&deployed::vk(), &name);
        let Account::Vk(v) = &mut floor else { unreachable!() };
        v.floor = Some(wide(&[9; 4]));
        for (k, a) in [
            (key, account(&deployed::vk(), &[3; 4])),
            (key, account(&[4; 4], &name)),
            (key, floor),
            ([0; 4], account(&deployed::vk(), &name)),
        ] {
            let ledger = Ledger::genesis(vec![(k, a.clone())], &[]).unwrap();
            let path = ledger.open(&k);
            assert_eq!(path.root(&k, &a), Some(ledger.root()));
            assert!(check_program(&k, ELF, &a, &path, &ledger.root()).is_err());
        }
    }
}
