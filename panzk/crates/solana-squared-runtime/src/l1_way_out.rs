// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account leaves a frozen vault that settled by proofs. The vault pays an item once, on a receipt of the program that it pinned (`escape_item.so`, Lean `SolanaLift.Shown.EscapeItem`), so this is two or three
//! transactions: the program opens the settled state to the account, takes what its holder shows and writes the receipt; the vault pays it, and is frozen from then on if it was not; and the receipt's rent goes back.
//!
//! A treasury and an account under a book's key leave by steps, one transaction each, into one receipt ([`Holder::Updates`], [`Holder::Legs`]): the vault pays an account once, so what the last step leaves in it stays in the vault for good. An
//! account of a ledger inside the network's leaves by the same ways ([`VaultClient::way_out_along`]), and what its holder signs names that ledger.

use dsig_solana_wire::escape_item::{self as item, Account as Leaves, below as inner};
use dsig_solana_wire::wind_out::{ONE_TIME, PROVED, SELF, SIGNER, TREASURY, Unmade};
use panzk_zkvm::solana_squared::frozen_escape::Pins;

use super::*;

/// Authenticate the entire path before a holder commits to an amount or uses a one-time key.
pub(crate) fn opened(state: &Address, consumed: u64, below: Option<&Below<'_>>, key: &Root, opening: &[u8]) -> Result<[Root; 6], String> {
    use dsig_solana_wire::claim_run::{Reader, child, dg};
    let (mut root, mut inbox) = (wide(&dg(state)), consumed);
    let read = |root: &[u8], inbox, data: &[u8]| {
        let mut r = Reader(data);
        let record = wind_out::account(root, inbox, &mut r).map_err(|_| "account opening does not match the frozen state")?;
        if !r.0.is_empty() { return Err("extra data after the account opening"); }
        Ok(record)
    };
    if let Some(b) = below {
        if b.keys.len() != b.way.len() || !(1..=item::MOST_BELOW).contains(&b.way.len()) {
            return Err("name one to three child ledgers in order".into());
        }
        for (address, d) in b.keys.iter().zip(&b.way) {
            let [k, vk, m, _, cm, _] = read(&root, inbox, d.opening)?;
            if k != dg(address) || !matches!(m[0], 5 | 6) || vk != child::vk(&d.program, &d.tree) {
                return Err("the child ledger does not match this path".into());
            }
            (root, inbox) = (wide(&cm), d.inbox);
        }
    }
    let rec = read(&root, inbox, opening)?;
    if rec[0] != *key { return Err("the opening is for another account".into()); }
    Ok(rec)
}

pub(crate) fn amount(rec: &[Root; 6]) -> Result<u64, String> {
    match rec[2][0] {
        1..=3 => Ok(rec[2][1]),
        5 | 6 if rec[5][0] != 0 => Ok(rec[5][1]),
        _ => Err("the account holds no lamports".into()),
    }
}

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
/// The most bytes that open an account of a ledger below in the transaction that asks for it, beside a signature: two openings.
const BELOW_INLINE: usize = 2_800;

/// One update of a treasury: the owner's signature of [`item::release`], whose key that is, what was signed, and what the program reads of the update (`l1_claims::LastUpdate::data`).
pub struct Update {
    pub signature: [u8; 64],
    pub by: Address,
    pub message: Vec<u8>,
    pub shows: Vec<u8>,
    pub lamports: u64,
}

/// One leg of an account under a book's key: the account in which the program of last proofs has the finished check, the commitment after it, the lamports that it releases, and Solana's slot that it is for.
pub struct Leg {
    pub checked: Address,
    pub after: Root,
    pub lamports: u64,
    pub slot: u64,
}

/// The ledgers that lead to an account from the network's own, by the address of each in the one before.
pub struct Below<'a> {
    pub keys: Vec<Address>,
    pub way: Vec<item::Down<'a>>,
}

/// Who asks for the account.
pub enum Holder<'a> {
    /// The Solana key whose address it is. It signs the transaction.
    Itself(&'a Keypair),
    /// The owner of a live SPL account, with its complete settled bytes.
    Token(&'a Keypair, &'a [u8; 165]),
    /// A guest that crossed into a child. The opening at each level is at the guest's address.
    Home { number: u64, owner: Address, data: &'a [u8], parent: &'a [u8], gone: &'a [[u8; 96]], openings: &'a [Vec<u8>] },
    /// The Ed25519 key that the account is under, by its signature of [`wind_out::consent`].
    Signer([u8; 64], Address),
    /// A program key's owner, with the settled program evidence.
    Program { kind: u8, signature: [u8; 64], pk: Address, shows: &'a [u8] },
    /// The one-time keys that it is under: the last of them signs.
    OneTime(&'a Keys),
    /// Anybody, for the account of a Solana program that came down: the number that it left L1 under, whose it is, and its data. It goes to its own address, where its program fetches it.
    Guest { number: u64, owner: Address, data: &'a [u8] },
    /// The owner of a treasury, by one update after another. The last is signed as the last.
    Updates(&'a [Update]),
    /// Whoever has the proofs of an account under a book's key, one leg after another. The last is proved as the last.
    Legs(&'a [Leg]),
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
        let route = (!path.is_empty()).then(|| Below { keys: path.to_vec(), way: down.to_vec() });
        let below = route.as_ref();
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
        let steps = matches!(w.holder, Holder::Updates(_) | Holder::Legs(_));
        let seed = if steps && below.is_some() { inner::STEPS_SEED } else { item::ACCOUNT_SEED };
        let (receipt, pinned, name) = (at(&[seed, by.as_ref(), &salt.to_le_bytes()]), pins.to_bytes(), scope);
        let rec = opened(&head.state, head.consumed, below, &w.key, w.opening)?;
        let balance = amount(&rec)?;
        let id = match &w.holder {
            Holder::Home { .. } => inner::home_id(&HostKeccak256, &name, &w.key, &rec[1]),
            Holder::Guest { .. } => *dsig_solana_wire::claim_run::bytes(&rec[1]),
            _ if below.is_some() => item::below_id(&HostKeccak256, &name, &w.key),
            _ => item::account_id(&HostKeccak256, &w.key),
        };
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &id]);
        if self.account(&used)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP")) {
            return Err(format!("already paid by this vault (record {used}). An account leaves once. No further payment is due."));
        }
        let expected = match &w.holder {
            Holder::Updates(all) => all.iter().try_fold(0u64, |n, u| n.checked_add(u.lamports)),
            Holder::Legs(all) => all.iter().try_fold(0u64, |n, l| n.checked_add(l.lamports)),
            _ => Some(balance),
        }.filter(|n| *n > 0 && *n <= balance).ok_or("withdrawal must be positive and fit the settled balance")?;
        let asked = |by: u8| Leaves { by, vault: &self.vault_address, root: &head.state, inbox: head.consumed, pins: &pinned, to: &w.to, opening: w.opening, unmade: w.unmade };
        // The records that count what leaves a ledger below: the share's own, and one of each ledger on the way.
        let counts: Vec<AccountMeta> = below.iter().flat_map(|b| {
            let share = at(&[item::SHARE_SEED, &self.vault_address, &head.state, &id]);
            let each = (1..=b.keys.len()).map(|n| at(&[item::COUNT_SEED, &self.vault_address, &head.state, &crossing::name_along(&self.vault_address, &b.keys[..n])]));
            [share].into_iter().chain(each).map(rw).collect::<Vec<_>>()
        }).collect();
        // Ask for the account as `by`, which shows `shows` and, in the fourth account, `shown`; `first` comes before it in the transaction.
        let begin = |first: Option<Instruction>, by: u8, shows: &[u8], shown: Option<AccountMeta>, who: &[&Keypair]| -> Result<u64, String> {
            let send = |accounts, data| self.send(&first.iter().cloned().chain([ix(accounts, data)]).collect::<Vec<_>>(), who, HEAVY_UNITS);
            let head = [signer(payer), rw(receipt), ro(SYSTEM)];
            let encode = |mut bytes: Vec<u8>| {
                if matches!(w.holder, Holder::Token(..)) { bytes[0] = item::TOKEN_LAMPORTS; }
                bytes
            };
            let Some(b) = below else { return send(head.into_iter().chain(shown).collect(), encode(asked(by).data(salt, shows))) };
            let (ask, deep) = (asked(by), b.way.len() as u8);
            let all = ask.below(&b.way, shows);
            let accounts = |from: Pubkey| {
                let whole = if steps { vec![] } else { [vec![shown.clone().unwrap_or(ro(SYSTEM))], counts.clone()].concat() };
                [&head[..], &[ro(from)], &whole].concat()
            };
            let data = |there| if steps { ask.below_steps_data(salt, deep, there) } else { encode(ask.below_data(salt, deep, there)) };
            if all.len() <= BELOW_INLINE {
                return send(accounts(SYSTEM), data(Ok(&all)));
            }
            self.with_escape_bytes(program, salt, &all, |from, _| send(accounts(from), data(Err((item::BUFFER_HEADER, all.len() as u32)))))
        };
        let mut units = 0;
        let mut signed = None;
        units += match &w.holder {
            Holder::Token(k, raw) => {
                let to = k.pubkey();
                let d = item::token_opening(raw);
                let hash = dsig_field::keccak::digest50_framed(b"solana-squared.account/v1", &[&d[..32], &[0], &d[32..]]);
                if raw[108] != 1 || raw[109..113] != [0; 4] || raw[32..64] != w.to || to.to_bytes() != w.to || rec[2][0] != 2
                    || rec[1] != dsig_solana_wire::claim_run::dg(&hash) || raw[64..72] != rec[2][3].to_le_bytes() {
                    return Err("the SPL owner, account bytes or token quantity differ from the settled account".into());
                }
                let who: Vec<&Keypair> = if to == by { vec![payer] } else { vec![payer, k] };
                begin(None, SELF, &d, Some(AccountMeta::new_readonly(to, true)), &who)?
            }
            Holder::Itself(k) => {
                let who: Vec<&Keypair> = if k.pubkey() == by { vec![payer] } else { vec![payer, k] };
                begin(None, SELF, &[], Some(AccountMeta::new_readonly(k.pubkey(), true)), &who)?
            }
            Holder::Program { kind, signature, pk, shows } => {
                if !matches!(*kind, wind_out::OWNER | wind_out::RUNS) { return Err("invalid program key kind".into()); }
                let message = wide(&wind_out::consent(&name, &w.key, &w.to)).to_vec();
                begin(Some(ed25519_ix(&[(*pk, *signature, message)])?), *kind, &[&[0][..], *shows].concat(), Some(ro(SYSVAR_INSTRUCTIONS)), &[payer])?
            }
            Holder::Signer(signature, pk) => {
                let message = wide(&wind_out::consent(&name, &w.key, &w.to)).to_vec();
                begin(Some(ed25519_ix(&[(*pk, *signature, message)])?), SIGNER, &[0], Some(ro(SYSVAR_INSTRUCTIONS)), &[payer])?
            }
            Holder::OneTime(keys) => {
                let run = at(&[RUN_SEED, &name, by.as_ref(), &salt.to_le_bytes()]);
                let s = keys.sign_last(&wind_out::consent(&name, &w.key, &w.to));
                let le = |x: &[u64]| x.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
                let begun = item::consent_data(salt, &name, &w.key, &keys.vk(), &w.to, s.salt, keys.generation());
                let mut n = self.send(&[ix(vec![signer(payer), rw(run), ro(SYSTEM)], begun)], &[payer], CALL_UNITS)?;
                signed = Some(run);
                let shown = s.shown.chunks(CONSENT_SHOWN).map(|some| [&[ledger_run::SHOWN, some.len() as u8][..], &le(some.as_flattened())].concat());
                for some in shown.chain([[&[ledger_run::KEY_PATH][..], &le(s.path.as_flattened())].concat()]) {
                    n += self.send(&[ix(vec![signer(payer), rw(run)], [&[item::CONSENT_ITEMS][..], &some].concat())], &[payer], HEAVY_UNITS)?;
                }
                n + begin(None, ONE_TIME, &[], Some(ro(run)), &[payer])?
            }
            Holder::Home { number, owner, data, parent, gone, openings } => {
                let b = below.ok_or("missing child ledger")?;
                let deep = b.way.len();
                if deep > inner::MOST_HOME || openings.len() != deep || gone.len() != deep || data.len() > GUEST_INLINE || *number == 0 {
                    return Err("a program returning from one or two child ledgers needs a departure for each, an L1 number and at most 1536 data bytes".into());
                }
                if w.key != dsig_solana_wire::claim_run::dg(&w.to) || rec[1] != crossing::marked(*number, owner, data) {
                    return Err("a program must return to its own address with its settled data".into());
                }
                let mut ask = asked(item::GUEST);
                ask.opening = parent;
                let way = b.way.iter().zip(*gone).zip(*openings).map(|((into, gone), opening)| inner::Went { gone, into: *into, opening }).collect::<Vec<_>>();
                let all = ask.home(*number, &way, owner, data);
                self.with_escape_bytes(program, salt, &all, |from, _| {
                    let accounts = [vec![signer(payer), rw(receipt), ro(SYSTEM), ro(from)], counts.clone()].concat();
                    self.send(&[ix(accounts, ask.home_data(salt, deep as u8, Err((item::BUFFER_HEADER, all.len() as u32))))], &[payer], HEAVY_UNITS)
                })?
            }
            Holder::Guest { number, owner, data } => {
                if data.len() > GUEST_INLINE {
                    return Err(format!("an account of {} bytes: this command brings up to {GUEST_INLINE} back", data.len()));
                }
                if below.is_some() {
                    return Err("use --home-below with the saved departure records".into());
                }
                begin(None, item::GUEST, &[&number.to_le_bytes()[..], owner, &[0], data].concat(), None, &[payer])?
            }
            Holder::Updates([]) | Holder::Legs([]) => return Err("no step to leave by".into()),
            Holder::Updates(_) | Holder::Legs(_) => {
                let by = if matches!(w.holder, Holder::Updates(_)) { TREASURY } else { PROVED };
                let n = begin(None, by, &[], None, &[payer])?;
                n + self.steps(&w.holder, below.is_some(), receipt, &counts, &ix).inspect_err(|_| {
                    // The vault knows nothing of a run that stopped, so whoever begins again begins from the settled state. Its rent goes back.
                    let _ = self.send(&[ix(vec![signer(payer), rw(receipt), rw(payer.pubkey())], vec![item::CLOSE])], &[payer], CALL_UNITS);
                })?
            }
        };
        let written = self.account(&receipt)?.ok_or("missing withdrawal receipt")?;
        let statement = item::statement(&self.vault_address, &head.state, id, &w.to, expected).to_bytes();
        if written.owner != program.to_bytes() || written.data.get(136..392) != Some(&statement[..]) {
            return Err(format!("receipt {receipt} does not match the requested vault, state, item, recipient and {expected} lamports"));
        }
        units += match &w.holder {
            Holder::Guest { number, owner, data } => self.guest_home(receipt, &w.to, *number, owner, data, None)?,
            Holder::Home { number, owner, data, .. } => self.guest_home(receipt, &w.to, *number, owner, data, Some(&name))?,
            _ => self.escape_frozen(receipt.to_bytes(), None)?,
        };
        // Payment already succeeded. A failure to recover rent must never suggest paying again.
        let closed = |run, result: Result<u64, String>| result.unwrap_or_else(|e| {
            eprintln!("paid {expected} lamports. Could not reclaim rent from {run}: {e}");
            0
        });
        units += closed(receipt, self.send(&[ix(vec![signer(payer), rw(receipt), rw(by)], vec![item::CLOSE])], &[payer], CALL_UNITS));
        if let Some(run) = signed {
            units += closed(run, self.send(&[ix(vec![signer(payer), rw(run)], vec![item::CONSENT_CLOSE])], &[payer], CALL_UNITS));
        }
        Ok(units)
    }

    /// The steps of the run at `run`, each its own transaction, and for an account of a ledger below the count of their sum.
    fn steps(&self, holder: &Holder<'_>, below: bool, run: Pubkey, counts: &[AccountMeta], ix: &dyn Fn(Vec<AccountMeta>, Vec<u8>) -> Instruction) -> Result<u64, String> {
        let payer = self.payer()?;
        let op = if below { inner::STEP } else { item::STEP };
        let one = |first: Option<Instruction>, more: &[AccountMeta], last: bool, shows: &[u8]| {
            let step = ix([&[signer(payer), rw(run)][..], more].concat(), [&[op, last as u8][..], shows].concat());
            self.send(&first.into_iter().chain([step]).collect::<Vec<_>>(), &[payer], HEAVY_UNITS)
        };
        let mut units = 0;
        match holder {
            Holder::Updates(all) => {
                for (i, u) in all.iter().enumerate() {
                    let first = ed25519_ix(&[(u.by, u.signature, u.message.clone())])?;
                    units += one(Some(first), &[ro(SYSVAR_INSTRUCTIONS)], i + 1 == all.len(), &[&[0][..], &u.shows].concat()).map_err(|e| format!("update {}: {e}", i + 1))?;
                }
            }
            Holder::Legs(all) => {
                for (i, l) in all.iter().enumerate() {
                    let shows = [ledger_run::bytes(&l.after).as_slice(), &l.lamports.to_le_bytes(), &l.slot.to_le_bytes()].concat();
                    units += one(None, &[ro(Pubkey::new_from_array(l.checked)), ro(self.vault())], i + 1 == all.len(), &shows).map_err(|e| format!("leg {}: {e}", i + 1))?;
                }
            }
            _ => return Err("an account that leaves whole has no steps".into()),
        }
        if below {
            units += self.send(&[ix([&[signer(payer), rw(run), ro(SYSTEM)][..], counts].concat(), vec![inner::CERTIFY])], &[payer], HEAVY_UNITS)?;
        }
        Ok(units)
    }

    /// `crossing.so` has the vault pay the account that the receipt is of, and has it ready for its program, or takes note that the vault did.
    fn guest_home(&self, receipt: Pubkey, key: &Address, number: u64, owner: &Address, data: &[u8], below: Option<&Address>) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let bridge = Pubkey::new_from_array(programs.crossing.ok_or("this network names no program that has the accounts of Solana's programs")?);
        let d = self.account(&receipt)?.ok_or("no receipt")?.data;
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &d[200..232]]);
        let lamports = self.pda(&[vault::INBOX_V3_SEED, &self.vault_address, &number.checked_sub(1).ok_or("an account that never left L1")?.to_le_bytes()]);
        let there = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &bridge).0;
        let (shell, mover) = (there(&[crossing::SHELL_SEED, key]), there(&[crossing::MOVER_SEED, &self.vault_address, owner]));
        let payer = self.payer()?;
        let accounts = vec![signer(payer), rw(self.vault()), ro(receipt), rw(used), rw(Pubkey::new_from_array(*key)), ro(SYSTEM), rw(shell), rw(lamports), ro(self.program()), ro(SYSTEM), ro(mover)];
        let op = if below.is_some() { crossing::ESCAPE_BELOW } else { crossing::ESCAPE };
        let data = [&[op][..], below.map_or(&[][..], |name| name.as_slice()), owner, &[0], data].concat();
        self.send(&[Instruction { program_id: bridge, accounts, data }], &[payer], HEAVY_UNITS)
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_way_out_tests.rs"]
mod tests;

#[path = "l1_da.rs"]
mod recovered;

#[path = "l1_program_escape.rs"]
pub mod program;
