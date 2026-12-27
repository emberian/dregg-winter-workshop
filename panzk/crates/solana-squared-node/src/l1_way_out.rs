// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account leaves a frozen vault that settled by proofs. The vault pays an item once, on a receipt of the program that it pinned (`escape_item.so`, Lean `SolanaLift.Shown.EscapeItem`), so this is two or three
//! transactions: the program opens the settled state to the account, takes what its holder shows and writes the receipt; the vault pays it, and is frozen from then on if it was not; and the receipt's rent goes back.

use dsig_solana_wire::escape_item::{self as item, Account as Leaves};
use dsig_solana_wire::wind_out::{ONE_TIME, SELF, SIGNER, Unmade};
use panzk_zkvm::solana_squared::frozen_escape::Pins;

use super::*;

#[path = "l1_escape_bytes.rs"]
mod escape_bytes;

#[path = "l1_shares.rs"]
mod shares;

#[path = "l1_right.rs"]
mod right;

#[path = "l1_partition_escape.rs"]
mod partition;

/// The longest account of a program whose bytes go beside its opening in one transaction.
const GUEST_INLINE: usize = 1_536;

/// Who asks for the account.
pub enum Holder<'a> {
    /// The Solana key whose address it is. It signs the transaction.
    Itself(&'a Keypair),
    /// The Ed25519 key that the account is under, by its signature of [`wind_out::consent`].
    Signer([u8; 64], Address),
    /// The one-time keys that it is under: the last of them signs.
    OneTime(&'a Keys),
    /// Anybody, for the account of a Solana program that came down: the number that it left L1 under, whose it is, and its data. It goes to its own address, where its program fetches it.
    Guest { number: u64, owner: Address, data: &'a [u8] },
}

/// An account of the settled ledger, and where its lamports go.
pub struct WayOut<'a> {
    pub key: Root,
    pub to: Address,
    /// What opens its record (`Ledger::opening`).
    pub opening: &'a [u8],
    /// What its address is made of, where nobody made the account.
    pub unmade: Option<&'a Unmade>,
    pub holder: Holder<'a>,
}

/// What a vault of the network pins of the program of its way out. A network without private notes has no verifier of their proofs, and names none: no proof can be shown for one then.
pub fn escape_pins(m: &NetworkManifest) -> Result<Pins, String> {
    let instance = m.step_chain()?.instance();
    Ok(match &m.genesis_pool {
        Some(p) => Pins { instance, verifier: crate::config::decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)?, tier: p.exit_tier },
        None => Pins { instance, verifier: [0; 32], tier: 1 },
    })
}

/// The circuit and the program that a new network's vault pins for its way out, where its batches' circuit is `batch`. An operator who names a circuit has a program that writes both kinds of receipts. For one who names
/// none it is `escape_item.so`, at the address `id`, and the name is made of the network's own ledger: under another's a spent note has another nullifier, and would leave again.
pub fn pinned(m: &NetworkManifest, batch: Address, escape: Address, id: impl FnOnce() -> Result<Address, String>) -> Result<(Address, Option<Address>), String> {
    if batch == [0; 32] || escape != [0; 32] {
        return Ok((escape, None));
    }
    Ok((escape_pins(m)?.circuit_id(), Some(id()?)))
}

impl<R: L1Rpc> VaultClient<R> {
    /// The account of `w` leaves the frozen vault, or the vault that may be frozen now: the units of all that it took.
    pub fn way_out(&self, m: &NetworkManifest, w: &WayOut<'_>) -> Result<u64, String> {
        self.way_out_along(m, w, &[], &[])
    }

    pub fn way_out_along(&self, m: &NetworkManifest, w: &WayOut<'_>, path: &[Address], down: &[item::Down<'_>]) -> Result<u64, String> {
        if path.len() != down.len() || path.len() > item::MOST_BELOW || !path.is_empty() && matches!(&w.holder, Holder::Guest { .. }) {
            return Err("invalid path for this child account".into());
        }
        let scope = if path.is_empty() { self.vault_address } else { crossing::name_along(&self.vault_address, path) };
        let programs = &self.settings()?.programs;
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault still settles: leave by an exit".into());
        }
        let pins = escape_pins(m)?;
        if pins.circuit_id() != programs.escape_circuit {
            return Err("the vault pins another program for its way out than this one's circuits, or another ledger".into());
        }
        let payer = self.payer()?;
        let by = payer.pubkey();
        let program = Pubkey::new_from_array(programs.verifier(true));
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        // A run is told from the payer's others by when it began and what it is of.
        let salt = head.slot << 20 ^ w.key[0] & 0xf_ffff;
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let (receipt, name) = (at(&[item::ACCOUNT_SEED, by.as_ref(), &salt.to_le_bytes()]), pins.to_bytes());
        let submit = |kind, shows: &[u8], shown: Option<AccountMeta>, mut first: Vec<Instruction>, who: &[&Keypair]| {
            let a = Leaves { by: kind, vault: &self.vault_address, root: &head.state, inbox: head.consumed, pins: &name, to: &w.to, opening: w.opening, unmade: w.unmade };
            let mut accounts = vec![signer(payer), rw(receipt), ro(SYSTEM)];
            if path.is_empty() {
                accounts.extend(shown);
                first.push(ix(accounts, a.data(salt, shows)));
                return self.send(&first, who, HEAVY_UNITS);
            }
            let id = item::below_id(&HostKeccak256, &scope, &w.key);
            let all = a.below(down, shows);
            let send = |source, data| {
                accounts.push(ro(source));
                accounts.extend(shown);
                accounts.push(rw(at(&[item::SHARE_SEED, &self.vault_address, &head.state, &id])));
                for n in 1..=path.len() {
                    let name = crossing::name_along(&self.vault_address, &path[..n]);
                    accounts.push(rw(at(&[item::COUNT_SEED, &self.vault_address, &head.state, &name])));
                }
                first.push(ix(accounts, data));
                self.send(&first, who, HEAVY_UNITS)
            };
            let deep = path.len() as u8;
            if all.len() <= 3000 {
                send(SYSTEM, a.below_data(salt, deep, Ok(&all)))
            } else {
                self.with_escape_bytes(program, salt, &all, |at, _| send(at, a.below_data(salt, deep, Err((item::BUFFER_HEADER, all.len() as u32)))))
            }
        };
        let mut units = 0;
        let mut signed = None;
        units += match &w.holder {
            Holder::Itself(k) => {
                let who: Vec<&Keypair> = if k.pubkey() == by { vec![payer] } else { vec![payer, k] };
                submit(SELF, &[], Some(AccountMeta::new_readonly(k.pubkey(), true)), vec![], &who)?
            }
            Holder::Signer(signature, pk) => {
                let message = wide(&wind_out::consent(&scope, &w.key, &w.to)).to_vec();
                let first = ed25519_ix(&[(*pk, *signature, message)])?;
                submit(SIGNER, &[0], Some(ro(SYSVAR_INSTRUCTIONS)), vec![first], &[payer])?
            }
            Holder::OneTime(keys) => {
                let run = at(&[RUN_SEED, &scope, by.as_ref(), &salt.to_le_bytes()]);
                let s = keys.sign_last(&wind_out::consent(&scope, &w.key, &w.to));
                let le = |x: &[u64]| x.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
                let begun = item::consent_data(salt, &scope, &w.key, &keys.vk(), &w.to, s.salt, keys.generation());
                let mut n = self.send(&[ix(vec![signer(payer), rw(run), ro(SYSTEM)], begun)], &[payer], CALL_UNITS)?;
                signed = Some(run);
                let shown = s.shown.chunks(CONSENT_SHOWN).map(|some| [&[ledger_run::SHOWN, some.len() as u8][..], &le(some.as_flattened())].concat());
                for some in shown.chain([[&[ledger_run::KEY_PATH][..], &le(s.path.as_flattened())].concat()]) {
                    n += self.send(&[ix(vec![signer(payer), rw(run)], [&[item::CONSENT_ITEMS][..], &some].concat())], &[payer], HEAVY_UNITS)?;
                }
                n + submit(ONE_TIME, &[], Some(ro(run)), vec![], &[payer])?
            }
            Holder::Guest { number, owner, data } => {
                if data.len() > GUEST_INLINE {
                    return Err(format!("an account of {} bytes: this command brings up to {GUEST_INLINE} back", data.len()));
                }
                submit(item::GUEST, &[&number.to_le_bytes()[..], owner, &[0], data].concat(), None, vec![], &[payer])?
            }
        };
        units += match &w.holder {
            Holder::Guest { number, owner, data } => self.guest_home(receipt, &w.to, *number, owner, data)?,
            _ => self.escape_frozen(receipt.to_bytes(), None)?,
        };
        units += self.send(&[ix(vec![signer(payer), rw(receipt), rw(by)], vec![item::CLOSE])], &[payer], CALL_UNITS)?;
        if let Some(run) = signed {
            units += self.send(&[ix(vec![signer(payer), rw(run)], vec![item::CONSENT_CLOSE])], &[payer], CALL_UNITS)?;
        }
        Ok(units)
    }

    /// `crossing.so` has the vault pay the account that the receipt is of, and has it ready for its program, or takes note that the vault did.
    fn guest_home(&self, receipt: Pubkey, key: &Address, number: u64, owner: &Address, data: &[u8]) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let bridge = Pubkey::new_from_array(programs.crossing.ok_or("this network names no program that has the accounts of Solana's programs")?);
        let d = self.account(&receipt)?.ok_or("no receipt")?.data;
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &d[200..232]]);
        let lamports = self.pda(&[vault::INBOX_V3_SEED, &self.vault_address, &number.checked_sub(1).ok_or("an account that never left L1")?.to_le_bytes()]);
        let there = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &bridge).0;
        let (shell, mover) = (there(&[crossing::SHELL_SEED, key]), there(&[crossing::MOVER_SEED, &self.vault_address, owner]));
        let payer = self.payer()?;
        let accounts = vec![signer(payer), rw(self.vault()), ro(receipt), rw(used), rw(Pubkey::new_from_array(*key)), ro(SYSTEM), rw(shell), rw(lamports), ro(self.program()), ro(SYSTEM), ro(mover)];
        self.send(&[Instruction { program_id: bridge, accounts, data: [&[crossing::ESCAPE][..], owner, &[0], data].concat() }], &[payer], HEAVY_UNITS)
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_way_out_tests.rs"]
mod tests;

#[path = "l1_da.rs"]
mod recovered;
