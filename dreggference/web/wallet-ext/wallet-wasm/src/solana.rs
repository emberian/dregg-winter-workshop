// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana messages, legacy and version 0, read into effects. An instruction that is not read whole refuses its transaction.

use dsig_solana_wire::bridge_vault::{CLAIM, CLAIM_DATA, CLAIM_KIND, DEPOSIT, POST, message_signers};
use dsig_solana_wire::claim_run::BRIDGE;
use dsig_solana_wire::ledger_run::{BACK, VALUE};

use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Pins, danger, info, pays, warn};
use crate::json::hex;

type Address = [u8; 32];

pub fn base58(b: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    // Base 58 digits, the least first.
    let mut digits: Vec<u8> = Vec::new();
    for &x in b {
        let mut carry = x as u32;
        for d in &mut digits {
            carry += (*d as u32) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let zeros = b.iter().take_while(|x| **x == 0).count();
    std::iter::repeat_n(b'1', zeros).chain(digits.iter().rev().map(|d| ALPHABET[*d as usize])).map(char::from).collect()
}

const fn unbase58(s: &str) -> Address {
    let (s, mut out, mut i) = (s.as_bytes(), [0u8; 32], 0);
    while i < s.len() {
        let c = s[i];
        let mut carry = match c {
            b'1'..=b'9' => c - b'1',
            b'A'..=b'H' => c - b'A' + 9,
            b'J'..=b'N' => c - b'J' + 17,
            b'P'..=b'Z' => c - b'P' + 22,
            b'a'..=b'k' => c - b'a' + 33,
            b'm'..=b'z' => c - b'm' + 44,
            _ => panic!("not base 58"),
        } as u32;
        let mut k = 32;
        while k > 0 {
            k -= 1;
            carry += out[k] as u32 * 58;
            out[k] = carry as u8;
            carry >>= 8;
        }
        i += 1;
    }
    out
}

pub const SYSTEM: Address = [0; 32];
pub const BUDGET: Address = unbase58("ComputeBudget111111111111111111111111111111");
pub(crate) const TOKEN: Address = unbase58("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub(crate) const TOKEN_2022: Address = unbase58("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub(crate) const ASSOCIATED: Address = unbase58("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const ED25519: Address = unbase58("Ed25519SigVerify111111111111111111111111111");
const MEMO: Address = unbase58("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");

/// How an instruction begins by which a program sends its account to the other side of a bridge, or fetches it: `solana_crossing::{TAG, LEAVE, FETCH}`.
/// The bump of the program's signing address follows.
const LEAVE: &[u8] = b"SSQcross\0";
const FETCH: &[u8] = b"SSQcross\x01";
const FEE: &str = "Network fee";
/// What a transaction pays for each signature.
const SIGNATURE_FEE: u64 = 5_000;

struct Instruction {
    program: usize,
    accounts: Vec<usize>,
    data: Vec<u8>,
}

/// A message, whole.
pub struct Message {
    pub signers: usize,
    keys: Vec<Address>,
    /// The recent blockhash, or what a message of a SolanaSquared instance has in its place.
    lifetime: Address,
    instructions: Vec<Instruction>,
    legacy: bool,
    /// It has accounts from lookup tables.
    tables: bool,
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(a)
    }

    fn u8(&mut self) -> Option<usize> {
        self.take(1).map(|b| b[0] as usize)
    }

    fn address(&mut self) -> Option<Address> {
        self.take(32).map(|b| b.try_into().expect("32 bytes"))
    }

    /// Solana's compact u16, in its one shortest form.
    fn len(&mut self) -> Option<usize> {
        let mut v = 0;
        for i in 0..3 {
            let b = self.u8()?;
            v |= (b & 0x7f) << (7 * i);
            if b & 0x80 == 0 {
                return ((i == 0 || b != 0) && v <= 0xffff).then_some(v);
            }
        }
        None
    }
}

impl Message {
    pub fn parse(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let legacy = b.first()? & 0x80 == 0;
        if !legacy && r.u8()? != 0x80 {
            return None;
        }
        let (signers, ro_signed, ro_unsigned) = (r.u8()?, r.u8()?, r.u8()?);
        let keys = (0..r.len()?).map(|_| r.address()).collect::<Option<Vec<_>>>()?;
        if signers == 0 || ro_signed >= signers || signers + ro_unsigned > keys.len() {
            return None;
        }
        let lifetime = r.address()?;
        let instructions = (0..r.len()?)
            .map(|_| {
                let program = r.u8()?;
                let n = r.len()?;
                let accounts = r.take(n)?.iter().map(|i| *i as usize).collect();
                let n = r.len()?;
                Some(Instruction { program, accounts, data: r.take(n)?.to_vec() })
            })
            .collect::<Option<_>>()?;
        let mut tables = false;
        if !legacy {
            for _ in 0..r.len()? {
                tables = true;
                r.address()?;
                for _ in 0..2 {
                    let n = r.len()?;
                    r.take(n)?;
                }
            }
        }
        let twice = keys.iter().enumerate().any(|(i, k)| keys[..i].contains(k));
        (r.0.is_empty() && !twice).then_some(Message { signers, keys, lifetime, instructions, legacy, tables })
    }

    pub fn signer(&self, key: &Address) -> Option<usize> {
        self.keys[..self.signers].iter().position(|k| k == key)
    }

    fn key(&self, i: usize) -> Result<&Address, String> {
        self.keys.get(i).ok_or_else(|| "an instruction names an account that the message does not have".into())
    }

    /// Whether it is of the SolanaSquared instance with the configuration `chain`.
    pub fn is_of(&self, chain: &Digest) -> bool {
        self.legacy && self.lifetime[..24] == chain[..24]
    }

    /// The recent blockhash by which Solana takes it, unless it is a message of the pinned instance.
    pub fn blockhash(&self, pins: &Pins) -> Option<Address> {
        (!pins.messages().is_some_and(|c| self.is_of(&c))).then_some(self.lifetime)
    }

    /// What leaves the instance by it.
    pub fn exits(&self) -> Vec<(Address, u64)> {
        let exit = |ix: &Instruction| {
            let d = ix.data.strip_prefix(&[1])?;
            (self.keys.get(ix.program) == Some(&BRIDGE) && d.len() == 40).then(|| (d[8..].try_into().expect("32 bytes"), le(d)))
        };
        self.instructions.iter().filter_map(exit).collect()
    }

    fn freeze_pair(&self, pins: &Pins, me: &Address) -> bool {
        use dsig_solana_wire::bridge_vault as v;
        let (Some(bridge), Some(vault)) = (pins.bridge, pins.vault) else { return false };
        let [put, take] = self.instructions.as_slice() else { return false };
        let &[payer, at, record, system] = put.accounts.as_slice() else { return false };
        self.signers == 1 && payer == 0 && self.keys.first() == Some(me) && self.keys.get(at) == Some(&vault.0)
            && self.keys.get(record).is_some() && self.keys.get(system) == Some(&SYSTEM)
            && self.keys.get(put.program) == Some(&bridge.0) && take.program == put.program
            && put.data == v::encode_enqueue_v3_header(&SYSTEM, 0, me, me, v::INBOX_KIND_DEPOSIT, 0)
            && take.accounts == [at, record, payer] && take.data == v::encode_reclaim_unconsumed_inbox_v3()
    }

    /// Every instruction, in words. `Err` for one the wallet does not read.
    pub fn effects(&self, pins: &Pins, me: &Address) -> Result<Vec<Effect>, String> {
        let inside = pins.messages().is_some_and(|c| self.is_of(&c));
        if self.tables {
            return Err("accounts come from a lookup table, which the wallet cannot see".into());
        }
        let named = |k: &Address| if k == me { format!("{} (you)", base58(k)) } else { base58(k) };
        let mut out = vec![if inside {
            info("Runs in", "the pinned SolanaSquared instance")
        } else {
            info("Runs on", "Solana L1. The recent blockhash decides which cluster takes it")
        }];
        out.push(info("Fee payer", named(self.key(0)?)));
        let (mut price, mut limit) = (0u64, 200_000 * self.instructions.len() as u64);
        // The only zero deposit this wallet sends to latch the freeze is
        // immediately reclaimed by the same payer in the same transaction.
        let latch = !inside && pins.direct != Some(true) && pins.escape.is_some() && self.freeze_pair(pins, me);
        for (n, ix) in self.instructions.iter().enumerate() {
            let program = self.key(ix.program)?;
            let at = |i: usize| ix.accounts.get(i).ok_or("an instruction names too few accounts".to_string()).and_then(|k| self.key(*k));
            // An instruction with more accounts than its program needs may mean more than its data says.
            let exactly = |k: usize| if ix.accounts.len() == k { Ok(()) } else { Err(format!("instruction {} has {} accounts where it needs {k}", n + 1, ix.accounts.len())) };
            let unread = || format!("instruction {} calls {} with {} bytes that the wallet does not read", n + 1, base58(program), ix.data.len());
            match (*program, &ix.data[..]) {
                (SYSTEM, [2, 0, 0, 0, amount @ ..]) if amount.len() == 8 => {
                    exactly(2)?;
                    out.push(pays(at(0)? == me, "Transfer", format!("{} from {} to {}", sol(le(amount)), named(at(0)?), named(at(1)?))));
                }
                (BUDGET, [2, x @ ..]) if x.len() == 4 => limit = u32::from_le_bytes(x.try_into().expect("4 bytes")) as u64,
                (BUDGET, [3, x @ ..]) if x.len() == 8 => price = le(x),
                (BUDGET, [4, x @ ..]) if x.len() == 4 => {}
                (TOKEN | TOKEN_2022, d) => {
                    let amount = |d: &[u8]| le(d);
                    exactly(match d.first() {
                        Some(3 | 4 | 9) => 3,
                        Some(12 | 13) => 4,
                        Some(5 | 6) => 2,
                        _ => ix.accounts.len(),
                    })?;
                    if matches!(d, [4 | 13, x @ ..] if x.starts_with(&[0xff; 8])) {
                        return Err("an allowance without a limit".into());
                    }
                    match d {
                        [3, x @ ..] if x.len() == 8 => out.push(pays(at(2)? == me, "Token transfer", format!(
                            "{} base units from token account {} to token account {}. The transaction does not say of which mint", amount(x), named(at(0)?), named(at(1)?)))),
                        [12, x @ .., decimals] if x.len() == 8 => out.push(pays(at(3)? == me, "Token transfer", format!(
                            "{} of mint {} from token account {} to token account {}", units(amount(x), *decimals), named(at(1)?), named(at(0)?), named(at(2)?)))),
                        [4, x @ ..] if x.len() == 8 => out.push(danger("Lets another spend", format!(
                            "{} may take up to {} base units from token account {}, at any later time", named(at(1)?), amount(x), named(at(0)?)))),
                        [13, x @ .., decimals] if x.len() == 8 => out.push(danger("Lets another spend", format!(
                            "{} may take up to {} of mint {} from token account {}, at any later time", named(at(2)?), units(amount(x), *decimals), named(at(1)?), named(at(0)?)))),
                        [6, kind, to @ ..] if matches!(to.len(), 1 | 33) && to[0] == u8::from(to.len() == 33) => out.push(danger("Gives an authority away", format!(
                            "{} of {}: {}", ["to mint", "to freeze", "over all it holds", "to close it"].get(*kind as usize).ok_or_else(unread)?, named(at(0)?),
                            if to.len() == 1 { "to nobody, for good".into() } else { format!("to {}", named(to[1..].try_into().expect("32 bytes"))) }))),
                        [5] => out.push(info("Ends an approval", format!("on token account {}", named(at(0)?)))),
                        [9] => out.push(warn("Closes a token account", format!("{}. Its lamports go to {}", named(at(0)?), named(at(1)?)))),
                        [17] => out.push(info("Counts wrapped SOL", format!("of token account {}", named(at(0)?)))),
                        _ => return Err(unread()),
                    }
                }
                (ASSOCIATED, [] | [0] | [1]) => {
                    out.push(info("Makes a token account", format!("for {} of mint {}, its rent paid by {}", named(at(2)?), named(at(3)?), named(at(0)?))));
                }
                (MEMO, text) => out.push(info("Memo", plain(text).ok_or_else(unread)?)),
                (BRIDGE, [0, d @ ..]) if inside && d.len() == 58 => out.push(pays(at(0)? == me, "Deposit into an instance", format!(
                    "{} from {} into the instance at {}, for its account {}", sol(le(d)), named(at(0)?), named(at(1)?), account(&d[8..], me)))),
                (BRIDGE, [1, d @ ..]) if inside && d.len() == 40 => out.push(pays(at(0)? == me, "Exit", format!(
                    "{} from {} to the address above {}", sol(le(d)), named(at(0)?), named(d[8..].try_into().expect("32 bytes"))))),
                (BRIDGE, [4, d @ ..]) if inside && d.len() == 40 => out.push(info("Sends an account home", format!(
                    "{} leaves for Solana with its {}, as the program of the account has it when this runs", named(at(0)?), sol(le(d))))),
                // Only of a program that the user pinned with the network: any other could mean something else by the same bytes.
                (p, [d @ .., _]) if d == LEAVE && pins.runs(&p) => {
                    if (if inside { BRIDGE } else { pins.vault.ok_or_else(unread)?.0 }) != *at(4)?
                        || (if inside { BRIDGE } else { pins.bridge.ok_or_else(unread)?.0 }) != *at(8)?
                    {
                        return Err("an account that crosses to somewhere else than the pinned network".into());
                    }
                    out.push(warn(if inside { "Gives an account up to go home" } else { "Sends an account to SolanaSquared" }, format!(
                        "{} of program {}. Until it is back it cannot be used {}", named(at(0)?), named(&p), if inside { "here" } else { "on Solana" })));
                    if !inside {
                        out.push(pays(at(2)? == me, "Lends rent", format!("{} pays for what is kept of the account on Solana, and has that back when it is home", named(at(2)?))));
                    }
                }
                (p, [d @ .., _]) if d == FETCH && !inside && pins.runs(&p) => {
                    out.push(info("Fetches an account that came home", format!("{} of program {}", named(at(0)?), named(&p))));
                }
                _ if latch && n < 2 => {
                    if n == 0 {
                        out.push(danger("Permanently freeze the vault", format!("{} can never settle another batch. Enqueue zero SOL and reclaim it immediately. You pay the transaction fee.", named(at(1)?))));
                    }
                }
                (p, d) if !inside && pins.bridge.is_some_and(|b| b.0 == p) => {
                    let vault = |i: usize| match pins.vault {
                        Some(v) if at(i)? == &v.0 => Ok(()),
                        _ => Err("the bridge instruction is of another vault than the pinned one".to_string()),
                    };
                    match d {
                        [DEPOSIT, d @ ..] if matches!(d.len(), 58 | 90) => {
                            vault(1)?;
                            let back = if d.len() == 90 { &d[58..] } else { &d[8..40] };
                            out.push(pays(at(0)? == me, "Deposit into SolanaSquared", format!(
                                "{} from {} through the pinned vault, for account {}", sol(le(d)), named(at(0)?), account(&d[8..58], me))));
                            out.push(info("If the vault is wound out first", format!("the deposit goes back to {}", named(back.try_into().expect("32 bytes")))));
                        }
                        // Whoever signs this signs the message.
                        [POST, d @ ..] if d.len() > 40 => {
                            vault(1)?;
                            let (back, message) = (d[8..40].try_into().expect("32 bytes"), &d[40..]);
                            let m = Message::parse(message).ok_or_else(unread)?;
                            if !pins.messages().is_some_and(|c| m.is_of(&c)) {
                                return Err("the message it carries is not of the pinned network".into());
                            }
                            exactly(4 + message_signers(message).ok_or_else(unread)?.len())?;
                            out.push(pays(at(0)? == me, "Posts a message to SolanaSquared", format!("with {} from {}. What follows until the fee is what the message does there", sol(le(d)), named(at(0)?))));
                            out.push(info("If it is not run", format!("the lamports go back to {}", named(back))));
                            // Its fee is what was posted with it.
                            out.extend(m.effects(pins, me)?.into_iter().filter(|e| e.label != FEE));
                        }
                        [CLAIM, d @ ..] if d.len() == CLAIM_DATA && matches!(le(&d[CLAIM_KIND..]), VALUE | BACK) => {
                            vault(0)?;
                            let place = u32::from_le_bytes(d[8..12].try_into().expect("4 bytes"));
                            let what = if le(&d[CLAIM_KIND..]) == BACK { "Take back a deposit" } else { "Claim an exit" };
                            out.push(info(what, format!("{} to {}: exit {place} of batch {}", sol(le(&d[12..])), named(at(2)?), le(d))));
                        }
                        [7] if pins.direct != Some(true) => {
                            vault(1)?;
                            out.push(info("Withdraw from frozen vault", format!("execute certified escape receipt {} on pinned vault", named(at(2)?))));
                        }
                        _ if pins.direct == Some(true) => {
                            let accounts = ix.accounts.iter().map(|&i| self.key(i)).collect::<Result<Vec<_>, _>>()?;
                            out.push(direct_effect(pins, me, &accounts, d).ok_or_else(unread)?);
                        }
                        _ => return Err(unread()),
                    }
                }
                (ED25519, _) if !inside => {
                    out.push(info("Verify signature", "Ed25519 consent signature"));
                }
                (p, _) if !inside && pins.escape.is_some_and(|e| e.0 == p) => {
                    out.push(info("Frozen escape receipt", format!("prepare or reclaim receipt on {}", named(&p))));
                }
                (p, _) if !inside && pins.exit_verifier.is_some_and(|e| e.0 == p) => {
                    out.push(info("Verify note proof", format!("stage or verify frozen note proof on {}", named(&p))));
                }
                // Anybody deploys programs on the ledger, so nobody can say here what one does. It gets the signature, and what that opens is this wallet's.
                (p, d) if inside && ![SYSTEM, BUDGET, BRIDGE].contains(&p) => {
                    let text = if d.is_empty() { "no data".into() } else { format!("the data {}{}", hex(&d[..d.len().min(64)]), if d.len() > 64 { "…" } else { "" }) };
                    out.push(danger("Calls a program", format!("{} with {text}. The wallet does not know what it does. It may take all that your address {} has in this ledger", named(&p), named(me))));
                }
                _ => return Err(unread()),
            }
        }
        if !inside {
            let priority = (price as u128 * limit as u128).div_ceil(1_000_000).min(u64::MAX as u128) as u64;
            let fee = sol(priority.saturating_add(SIGNATURE_FEE * self.signers as u64));
            let text = format!("up to {fee}{}", if priority == 0 { String::new() } else { format!(", {} of it for priority", sol(priority)) });
            out.push(if self.keys[0] == *me { warn(FEE, text) } else { info(FEE, text) });
        }
        Ok(out)
    }
}

/// The inbox authorizes its payer alone. This is deliberately separate from
/// ordinary Solana signing, which never accepts a raw ENQUEUE or Assign.
pub(crate) fn posted(bytes: &[u8], pins: &Pins, payer: &Address, program: &Address, out: &mut Vec<Effect>) -> Result<(), String> {
    let bad = "invalid posted instruction";
    let m = Message::parse(bytes).ok_or(bad)?;
    let [ix] = m.instructions.as_slice() else { return Err(bad.into()) };
    let target = m.key(ix.program)?;
    let writable = m.keys.len().checked_sub(bytes[2] as usize).ok_or(bad)?;
    if !pins.solana.is_some_and(|c| m.is_of(&c.0)) || message_signers(bytes) != Some(core::slice::from_ref(payer))
        || ix.program < writable || ix.accounts.len() >= 128 || program == payer || pins.runs(program)
        || [SYSTEM, BRIDGE, BUDGET, TOKEN, TOKEN_2022, ASSOCIATED, ED25519, MEMO].contains(program) {
        return Err(bad.into());
    }
    out.push(info("Fee payer", base58(payer)));
    if *target == SYSTEM {
        if m.keys.len() != 2 || ix.accounts != [0] || ix.data.strip_prefix(&[1, 0, 0, 0]) != Some(program.as_slice()) {
            return Err(bad.into());
        }
        out.push(danger("System Assign", format!("Give this ledger account and all it holds to {}", base58(program))));
    } else {
        if target != program { return Err(bad.into()); }
        out.push(danger("Calls a program", format!("{} may spend your entire balance here", base58(program))));
    }
    for &i in &ix.accounts {
        let label = if i == 0 { "Writable signer" } else if i < writable { "Writable" } else { "Read only" };
        out.push(info(label, base58(m.key(i)?)));
    }
    out.push(info("Instruction bytes", hex(&ix.data)));
    Ok(())
}

/// On this bridge the vault checks the openings itself. The same opcode on a receipt-based
/// vault can mean something else. The wallet reads only the forms it submits and shows where
/// they pay, even when the opening travels in a separate account.
fn direct_effect(pins: &Pins, me: &Address, accounts: &[&Address], data: &[u8]) -> Option<Effect> {
    use dsig_solana_wire::{bridge_vault as v, crossing as x, ledger_run as l, note_out as n, wire as w};
    let vault = &pins.vault?.0;
    let (op, d) = data.split_first()?;
    let len = |b: &[u8]| u32::from_le_bytes(b[..4].try_into().expect("4 bytes")) as usize;
    // crossing::brought reads a u32 offset including the buffer header, then a u32 byte count.
    let buffer = |b: &[u8]| b.len() == 9 && b[0] == 1 && len(&b[1..]) == w::VK_HEADER_BYTES && (44..=x::MAX_DATA).contains(&len(&b[5..]));
    let sends = |to: &Address| info("Withdraw SOL", format!("from the frozen vault to {}", base58(to)));
    if *op == x::SEND_TOKEN {
        let [key, owner, payer, _, at, _, system, mint, _, token] = accounts else { return None };
        return (d.is_empty() && *owner == me && *payer == me && *at == vault && **system == SYSTEM && **token == TOKEN).then(|| {
            danger("Deposit token account", format!(
                "Send all of mint {} in {} to the pinned vault. The vault controls this account until it returns. You lend the rent.",
                base58(*mint), base58(*key)))
        });
    }
    if *op == x::FETCH_TOKEN {
        let [key, _, payer, at, _, token] = accounts else { return None };
        return (d.is_empty() && *payer == me && *at == vault && **token == TOKEN)
            .then(|| info("Recover tokens", format!("return tokens to {} and reclaim rent", base58(*key))));
    }
    let (payer, rest) = accounts.split_first()?;
    if *payer != me { return None; }
    Some(match (*op, rest) {
        (x::ESCAPE, [at, _, key, _, system, _, _]) if *at == vault && **system == SYSTEM && buffer(d) =>
            info("Return account", format!("bring {} back from the frozen vault", base58(*key))),
        (v::ESCAPE_CONSENT, [at, _, system]) if *at == vault && **system == SYSTEM && d.len() == 120 =>
            info("One-time consent", format!("withdraw {} to {}", base58(&d[8..40]), base58(&d[72..104]))),
        (v::ESCAPE, [at, _, to, system, _, _]) | (v::ESCAPE_UNMADE, [at, _, _, to, system, _, _])
            if *at == vault && **system == SYSTEM && buffer(d) => sends(to),
        (v::RUN_ITEMS, [run]) if match d {
            [l::SHOWN, n @ 1..=16, b @ ..] => b.len() == usize::from(*n) * 32,
            [l::KEY_PATH, b @ ..] => b.len() == l::KEY_DEPTH * 32,
            _ => false,
        } => info("Show one-time signature", base58(*run)),
        (n::OPEN, [at, run, system, _]) if *at == vault && **system == SYSTEM && d.len() == 17 && buffer(&d[8..]) =>
            info("Start private withdrawal", base58(*run)),
        (n::ITEMS, [run]) if matches!(d, [0, _, ..]) => info("Show note opening", base58(*run)),
        (n::ITEMS, [run, _]) if buffer(d) => info("Show note opening", base58(*run)),
        (n::OUT, [at, _, _, to, _, _, system, verifier, _])
            if *at == vault && **system == SYSTEM && **verifier == pins.exit_verifier?.0 && d.is_empty() => sends(to),
        (w::OP_INIT_VK, [key, system]) if **system == SYSTEM && d.len() == 36 && (44..=x::MAX_DATA).contains(&len(&d[32..])) =>
            warn("Lend buffer rent", format!("{} bytes for {}", len(&d[32..]), base58(*key))),
        (w::OP_WRITE_VK, [key]) if (5..=4 + w::MAX_CHUNK_LEGACY).contains(&d.len()) && len(d) <= x::MAX_DATA - (d.len() - 4) =>
            info("Write opening", format!("{} bytes to {}", d.len() - 4, base58(*key))),
        (w::OP_CLOSE_VK | v::RUN_CLOSE | n::CLOSE, [key]) if d.is_empty() =>
            info("Reclaim rent", base58(*key)),
        _ => return None,
    })
}

/// A serialized transaction: where the signatures begin, and its message.
pub fn split(wire: &[u8]) -> Option<(usize, usize, &[u8])> {
    let mut r = Reader(wire);
    let n = r.len()?;
    let at = wire.len() - r.0.len();
    r.take(64 * n)?;
    Some((n, at, r.0))
}

fn le(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().expect("8 bytes"))
}

/// An amount of a mint with `decimals` places.
pub fn units(n: u64, decimals: u8) -> String {
    let (d, s) = (decimals as usize, n.to_string());
    if d == 0 {
        return s;
    }
    let s = format!("{s:0>width$}", width = d + 1);
    let (whole, part) = s.split_at(s.len() - d);
    let part = part.trim_end_matches('0');
    if part.is_empty() { whole.into() } else { format!("{whole}.{part}") }
}

pub fn sol(lamports: u64) -> String {
    format!("{} SOL", units(lamports, 9))
}

/// An account of the engine: a Solana address, or 50 bytes.
pub fn account(k: &[u8], me: &Address) -> String {
    let a: Address = k[..32].try_into().expect("32 bytes");
    if solana_key(&a)[..] != *k {
        hex(k)
    } else if a == *me {
        format!("{} (you)", base58(&a))
    } else {
        base58(&a)
    }
}

/// Text that looks like what it is: no controls, and nothing that turns the order of letters or hides.
pub fn plain(b: &[u8]) -> Option<String> {
    let s = std::str::from_utf8(b).ok()?;
    let hides = |c: char| {
        (c.is_control() && c != '\n' && c != '\t')
            || matches!(c, '\u{ad}' | '\u{61c}' | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}' | '\u{fff0}'..='\u{fffb}' | '\u{e0000}'..='\u{e0fff}')
    };
    (!s.is_empty() && !s.chars().any(hides)).then(|| s.into())
}
