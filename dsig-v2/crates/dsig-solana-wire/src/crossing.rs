// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that cross between Solana and an instance settled on it (Lean `PanZk.Zkvm.AccountHomes`).
//!
//! A Solana program's account goes down to an instance, is changed there by the same program, and comes back. It is on one layer at a
//! time. While it is away, its address on Solana belongs to the bridge, so the runtime lets no program write to it or make another
//! account there; a *shell* beside it ([`SHELL_SEED`]) holds the number of its departure. Below, the account wears that number: it is in the
//! digest the ledger keeps of its owner and data ([`marked`]). An exit that is an account has that digest, so only the shell with that
//! number takes it.
//!
//! **Going down.** The program that owns the account does it, in one instruction and three steps, because on Solana nobody else can:
//! 1. [`TAKE`], signed by the program's own address [`SIGNER_SEED`]: the bridge copies the account into a new shell. That the program
//!    owns the account the bridge reads from the runtime.
//! 2. The program empties the account and assigns it to the bridge.
//! 3. [`SEAL`]: the bridge has the account, takes its lamports into the vault and puts the crossing in the vault's queue as a deposit of
//!    kind [`crate::ledger_run::ACCOUNT`] whose data is the account's digest.
//!
//! **An address where nothing is** goes down too, so that a program can make its account there (Lean `one_ledger`): the content that crosses is the
//! System program's empty account. That is one instruction, [`TAKE`] without a bump, signed by the address itself: a program signs for an address it
//! derives, a holder for a key. It needs one lamport, as every entry of the queue does. Below, the System program makes an account there for whoever
//! has the address's signature, as on Solana, and nowhere else but at an address that came down.
//!
//! **Coming home.** [`LAND`] is anybody's call, with an exit of a settled batch that is the account's digest and the bytes it is of; or, for an account that
//! found its place below taken, with the exit that gives back the deposit of its number, whose bytes the shell has. The shell has the bytes then and the
//! account its lamports. Then the program takes the account back with [`BACK`], signed as before, and
//! copies the bytes out of the shell; a second [`BACK`] closes the shell. The runtime lets a program give away only an account that is empty,
//! so this step too is the owner's.
//! An account comes home as what it became, with the owner it has then. One that its program closed is an empty address, and one [`BACK`], which is anybody's, gives
//! that to the System program. An account that left as nothing, or as another program's, is given only to a program whose accounts cross.
//!
//! **A token account** cannot send itself: the token program has it, and knows nothing of this. Whoever owns it sends it, by [`SEND_TOKEN`] (Lean `TokenHomes`). Its tokens
//! go into the vault's reserve of that mint, an account of the token program at [`RESERVE_SEED`], and it stays where it is, empty and the vault's: that is the least the token
//! program's `SetAuthority` allows, and with it nobody can spend from it, close it or make another there. Below it is at the same address, with its tokens and its
//! owner. It leaves there by the same instruction, and lands as any account does. [`FETCH_TOKEN`], anybody's, then pays its tokens out of the reserve and makes it its
//! owner's, who may be another by then. Tokens that somebody paid into it here meanwhile are in it still. What the token program would not give back is refused at the start ([`Unfit`]).
//!
//! **The end.** When the vault is frozen, [`ESCAPE`] lands an account out of the last settled state, by its path there, and [`RECLAIM`] one whose
//! departure no batch took in. Both are anybody's.
//!
//! **Which programs.** Those the vault's ledger runs, whose code on Solana is the code the ledger has and can never change ([`MOVER`]). A
//! program that was another below, or became another above, would find in its accounts what it never wrote.

use crate::claim_run::{BRIDGE, Key, Reader, Refused, TOKEN, TOKEN_2022, bytes, dg};
use crate::ledger_run::{Dg, LIMIT, ZERO, chain_from, wide};
use crate::wind_out::{self, Instance, Went};
use dsig_field::keccak::Sponge;

pub const TAKE: u8 = 70;
pub const SEAL: u8 = 71;
pub const LAND: u8 = 72;
pub const BACK: u8 = 73;
pub const ESCAPE: u8 = 74;
pub const RECLAIM: u8 = 75;
pub const MOVER: u8 = 76;
pub const SEND_TOKEN: u8 = 77;
pub const FETCH_TOKEN: u8 = 78;

/// # Beside a proof vault
///
/// A proof vault has seven instructions and none for an account, so the instructions above are those of a program of their own
/// (Lean `SolanaLift.Vault.CleanCrossing`, `crossing.so`), which asks the vault for an entry of its queue and for the ways out of it.
///
/// An entry of that queue does not say who made it: whoever enqueues chooses whom it names and what it brings. What nobody chooses
/// is its mint, for the vault checks that the tokens came into its reserve. So the program has one mint for each vault, at
/// `[TICKET_SEED, vault]`, whose authority is the mint's own address, and a departure is two entries: the account's lamports, and
/// then one ticket with [`departure`]. The ledger reads an entry of the ticket's mint as the account that leaves Solana, with the
/// lamports of the entry before it, under the ticket's number; an entry of another mint with the same bytes is a deposit.
///
/// [`OPEN`] makes the mint. [`TAKE`] and [`SEAL`] are the program's as before and leave the account [`SEALED_UP`]; [`SEND`], by
/// whoever paid for the shell, makes the two entries. Home, the ledger's exit is a call of [`LAND`] by its bridge ([`land_call`]),
/// which the trampoline makes after the vault paid the account, and [`FILL`] gives the bytes of the digest that landed.
pub const OPEN: u8 = 79;
pub const SEND: u8 = 80;
pub const FILL: u8 = 81;
/// [`ESCAPE`] of an account that had gone on into a ledger inside the vault's: the data have that ledger's name first ([`name_along`]), and the receipt is of the item that the name, the address and the digest make
/// ([`crate::escape_item::below::home_id`]).
pub const ESCAPE_BELOW: u8 = 82;
/// What the program beside a proof vault has. Token accounts are not among them yet.
pub const BESIDE: [u8; 11] = [TAKE, SEAL, LAND, BACK, ESCAPE, RECLAIM, MOVER, OPEN, SEND, FILL, ESCAPE_BELOW];

pub const TICKET_SEED: &[u8; 8] = b"SSQXTIKT";
/// The program has the account and no entry is made.
pub const SEALED_UP: u8 = 5;
/// The digest of what comes home is in the shell (at [`S_LANDER`]), and its bytes are not.
pub const LANDED: u8 = 6;

/// What the ticket's entry brings: a tag, whose the account is, and its digest under the entry's number ([`marked`]).
pub const DEPARTURE_TAG: &[u8; 8] = b"SSQXACC1";
pub const DEPARTURE_LEN: usize = 72;

pub fn departure(owner: &Key, digest: &Key) -> [u8; DEPARTURE_LEN] {
    let mut b = [0; DEPARTURE_LEN];
    b[..8].copy_from_slice(DEPARTURE_TAG);
    b[8..40].copy_from_slice(owner);
    b[40..].copy_from_slice(digest);
    b
}

/// The owner and the digest of a departure.
pub fn read_departure(payload: &[u8]) -> Option<(&Key, &Key)> {
    let rest = payload.strip_prefix(DEPARTURE_TAG)?;
    (rest.len() == 64).then(|| (rest[..32].try_into().expect("32 bytes"), rest[32..].try_into().expect("32 bytes")))
}

/// The data of [`LAND`]: the digest of what the account is now, or none where its departure is given back.
pub const LAND_LEN: usize = 34;
pub fn land_data(now: Option<&Key>) -> [u8; LAND_LEN] {
    let mut d = [0; LAND_LEN];
    d[0] = LAND;
    if let Some(x) = now {
        d[1] = 1;
        d[2..].copy_from_slice(x);
    }
    d
}

/// The call that the exit of an account names, as [`crate::bridge_vault::Call`] reads it and from [`BRIDGE`]: of the program `crossing`,
/// with the address `caller` by which the vault's trampoline signs for the bridge (`[CALLER_SEED, vault, BRIDGE]`), the vault, the account,
/// its shell, the entry of its lamports and the vault's program. The exit pays the account.
#[cfg(feature = "std")]
pub fn land_call(crossing: &Key, caller: &Key, vault: &Key, key: &Key, shell: &Key, entry: &Key, vault_program: &Key, now: Option<&Key>) -> alloc::vec::Vec<u8> {
    let accounts: [(&Key, u8); 6] = [(caller, 0), (vault, 0), (key, 1), (shell, 1), (entry, 1), (vault_program, 0)];
    let mut c = alloc::vec::Vec::with_capacity(34 + 33 * accounts.len() + LAND_LEN);
    c.extend_from_slice(crossing);
    c.extend_from_slice(&[0, accounts.len() as u8]);
    for (k, written) in accounts {
        c.extend_from_slice(k);
        c.push(written);
    }
    c.extend_from_slice(&land_data(now));
    c
}

/// The shell of an account, at `[SHELL_SEED, account]`.
pub const SHELL_SEED: &[u8; 8] = b"SSQSHELL";
/// That a program's accounts cross to a vault, at `[MOVER_SEED, vault, program]`. The record has no data but its name.
pub const MOVER_SEED: &[u8; 8] = b"SSQMOVER";
/// The tokens of a mint whose accounts are away in a vault, at `[RESERVE_SEED, vault, mint]`: a token account that is the vault's.
pub const RESERVE_SEED: &[u8; 8] = b"SSQRESRV";
/// A program signs for its accounts with its address of this one seed.
pub const SIGNER_SEED: &[u8; 8] = b"crossing";

pub const S_VAULT: usize = 8;
pub const S_KEY: usize = S_VAULT + 32;
/// The program whose account it is.
pub const S_OWNER: usize = S_KEY + 32;
/// Who paid for the shell, and gets that back.
pub const S_PAYER: usize = S_OWNER + 32;
/// Who paid for its growth when the account came home larger, and how much. A token account does not grow: here are the lamports that came home with it, and those that its
/// payer lent it to go with ([`SEND_TOKEN`]).
pub const S_LANDER: usize = S_PAYER + 32;
pub const S_GROWTH: usize = S_LANDER + 32;
/// The number of the departure: the deposit's.
pub const S_MARK: usize = S_GROWTH + 8;
pub const S_PHASE: usize = S_MARK + 8;
/// The account's data.
pub const S_DATA: usize = S_PHASE + 8;

/// The bridge has a copy, and the program the account.
pub const TAKEN: u8 = 1;
pub const AWAY: u8 = 2;
/// It is back, and its program has not fetched it.
pub const HOME: u8 = 3;
/// Its program has it, and may still read the shell.
pub const FETCHED: u8 = 4;

/// The longest account that crosses: a shell is made in one instruction, which may give an account 10,240 bytes.
pub const MAX_DATA: usize = 10_240 - S_DATA;

/// The digest a ledger keeps of an account's owner and data while the account is below under the number `mark`. It is another than that
/// of an account born there with the same bytes.
pub fn marked(mark: u64, owner: &Key, data: &[u8]) -> Dg {
    parts(mark, owner, &[data])
}

/// The digest of the same account once its program below gave it to the bridge there, to go to `to`: the instance's own bridge, for home, or
/// a child's account. The bridge has it, and its data is `to`, who owned it and what it had ([`sealed_data`]). Nothing changes it any more.
pub fn sealed(mark: u64, to: &Key, owner: &Key, data: &[u8]) -> Dg {
    parts(mark, &BRIDGE, &[to, owner, data])
}

/// What the bridge's work costs a program on an instance, in the runtime's units.
pub const TAKE_UNITS: u64 = 1_500;

/// Who has, on an instance, the place of an account that went on into an instance below it: nobody. Its data is [`AWAY_LEN`] bytes: that instance's
/// account, the program whose account it is, and the digest it left with, which is its digest there, for its number goes with it (Lean
/// `own_number_is_fresh`).
pub const BELOW: Key = *b"SolanaSquared account gone below";
pub const AWAY_LEN: usize = 96;

/// Whether the accounts of `owner` are a token program's.
pub fn is_token(owner: &Key) -> bool {
    [TOKEN, TOKEN_2022].contains(owner)
}

/// Bytes of a token account and of a mint without extensions.
pub const TOKEN_LEN: usize = 165;
pub const MINT_LEN: usize = 82;

/// Why a token account does not cross. The bridge fails with this number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Unfit {
    /// It or its mint has an extension of Token-2022. An owner that cannot change, a hook, a fee or a delegate for good would each keep it, or its tokens, from coming home.
    Extended = 330,
    /// It is not open, or frozen.
    Frozen,
    /// It is wrapped lamports, which cross as lamports.
    Native,
    /// Somebody may spend from it. The token program forgets that when an account changes hands, so it is for its owner to revoke first.
    Delegated,
    /// Somebody but its owner may close it, and could while it is away. It is for them to give that up first.
    Closable,
}

/// A token account of [`TOKEN_LEN`] bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenAccount {
    pub mint: Key,
    pub owner: Key,
    pub amount: u64,
    /// Who may close it, if not its owner.
    pub closer: Option<Key>,
}

impl TokenAccount {
    pub fn read(data: &[u8]) -> Option<Self> {
        let key = |at: usize| -> Key { data[at..at + 32].try_into().expect("32 bytes") };
        let amount = |data: &[u8]| u64::from_le_bytes(data[64..72].try_into().expect("8 bytes"));
        (data.len() == TOKEN_LEN).then(|| TokenAccount { mint: key(0), owner: key(32), amount: amount(data), closer: (data[129..133] != [0; 4]).then(|| key(133)) })
    }

    /// The account, if it may leave a layer: all that it is can be given back to it. Who may close it is left to say where that matters ([`Unfit::Closable`]).
    pub fn leaves(data: &[u8]) -> Result<Self, Unfit> {
        let t = Self::read(data).ok_or(Unfit::Extended)?;
        match (data[108], data[109..113] == [0; 4], data[72..76] == [0; 4]) {
            (1, true, true) => Ok(t),
            (1, false, _) => Err(Unfit::Native),
            (1, _, false) => Err(Unfit::Delegated),
            _ => Err(Unfit::Frozen),
        }
    }
}

/// Whether an account that came down as a token program's, `was`, may be `now`'s on the instance. It stays a token account, or the bridge's: on Solana it is one
/// all the while, and only its key could make it another program's.
pub fn stays_token(was: &Key, now: &Key) -> bool {
    !is_token(was) || now == was || *now == BRIDGE
}

/// Whether an account of an instance may be given to `owner`. What [`BELOW`] has is a shell, and a token account's tokens would not be in the ledger's
/// record of an account that came down.
pub fn may_own(owner: &Key) -> bool {
    *owner != BELOW && !is_token(owner)
}

/// Whether an account of `owner` with `lamports` is gone when a transaction ends, as on Solana: with none, the address is empty then, whatever data was there. What is
/// in the bridge's hands stays; and so does a token account that a ledger has without lamports, which Solana never would, for its tokens would go with it.
pub fn ends(lamports: u64, owner: &Key) -> bool {
    lamports == 0 && *owner != BRIDGE && may_own(owner)
}

/// The bump, if an instruction with this data asks a program to send its account away through the hook (`solana_crossing::cross`): `SSQcross`, 0, and that bump.
/// Its second account is the program's signing address.
pub fn signing(data: &[u8]) -> Option<u8> {
    match data.strip_prefix(b"SSQcross")? {
        &[0, bump] => Some(bump),
        _ => None,
    }
}

/// Lamports a byte by the rent whose first two words are these, for the two thresholds that there have been, 1.0 and 2.0. An account needs that for each byte and 128 more.
pub fn per_byte(rent: [u64; 2]) -> Option<u64> {
    match rent[1] {
        0x3FF0_0000_0000_0000 => Some(rent[0]),
        0x4000_0000_0000_0000 => rent[0].checked_mul(2),
        _ => None,
    }
}

/// Whose an account is and how many bytes it has, whether it is in the bridge's hands or not; `None` of an address where nothing is, and of a shell.
pub fn content(owner: &Key, data: &[u8]) -> Option<u64> {
    let (owner, len) = if *owner == BRIDGE && data.len() >= SEALED { (&data[32..SEALED], data.len() - SEALED) } else { (&owner[..], data.len()) };
    (*owner != BELOW && (*owner != [0; 32] || len != 0)).then_some(len as u64)
}

/// Whether a transaction may leave an account that came down with `lamports`: enough by the instance's rent, `per_byte`, or no fewer than it had, `was`, with as many bytes. On Solana the
/// runtime asks for that too. So what comes home is exempt from rent there: it was when it left ([`SEAL`]), or has what the instance's rent asks for, and Solana's was no higher
/// when its program's accounts began to cross ([`MOVER`]) and has only been lowered since.
pub fn kept(per_byte: u64, owner: &Key, data: &[u8], lamports: u64, was: (Option<u64>, u64)) -> bool {
    let Some(len) = content(owner, data) else { return true };
    ends(lamports, owner) || lamports as u128 >= (128 + len as u128) * per_byte as u128 || (was.0 == Some(len) && lamports >= was.1)
}

/// An instruction of the System program that an instance has (Lean `Svm.System.Instruction`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum System<'a> {
    /// Its accounts are who pays and the address, which has to be without lamports. The other kind, `funded`, takes one that has some: it names the address first, and who
    /// pays only when `lamports` is not zero.
    Create { lamports: u64, space: u64, owner: &'a Key, funded: bool },
    Assign(&'a Key),
    Transfer(u64),
    Allocate(u64),
}

/// What the System program charges.
pub const SYSTEM_UNITS: u64 = 150;

impl<'a> System<'a> {
    /// Bytes after an instruction are not read, as on Solana.
    pub fn read(data: &'a [u8]) -> Option<Self> {
        let word = |at: usize| data.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes")));
        let key = |at: usize| -> Option<&'a Key> { data.get(at..at + 32)?.try_into().ok() };
        Some(match data.get(..4)? {
            [n @ (0 | 13), 0, 0, 0] => System::Create { lamports: word(4)?, space: word(12)?, owner: key(20)?, funded: *n == 13 },
            [1, 0, 0, 0] => System::Assign(key(4)?),
            [2, 0, 0, 0] => System::Transfer(word(4)?),
            [8, 0, 0, 0] => System::Allocate(word(4)?),
            _ => return None,
        })
    }
}

/// Instances below the vault's own that an account is followed into in one transaction, which has units for five openings. The first is an account of the vault's ledger, and what
/// leaves by it is counted where all that leaves that account is ([`crate::bridge_vault::WENT_SEED`]). What was paid since the freeze out of any account further down, a ledger's or not, by its key or through what
/// lies in it, is at `[PORT_SEED, vault, its name]`: one count (Lean `LedgersOut`).
pub const MAX_BELOW: usize = 2;
pub const PORT_SEED: &[u8; 8] = b"SSQPORTS";
pub const PORT_LEN: usize = 16;

/// An account of a settled state, followed down through the instances it went on into (Lean `At`, `Step.escape`).
pub struct Found {
    /// Its address.
    pub key: Dg,
    /// The digest of it where it is, and all its lamports, with what somebody paid its places above.
    pub x: Dg,
    pub lamports: u64,
    /// Each instance on the way.
    pub below: [Below; MAX_BELOW],
    pub depth: usize,
}

/// An instance that an account went on into.
#[derive(Clone, Copy, Default)]
pub struct Below {
    /// Of all those above it too.
    pub name: Dg,
    /// Its address in the ledger it is settled on.
    pub key: Dg,
    /// What that ledger holds for it, and the lamports that come out of it.
    pub port: u64,
    pub amount: u64,
}

/// Find the account `key` that came down under `mark`, in the state `state` of the vault `vault`. Data: how many instances
/// further down it is; [`wind_out::account`]'s of its record; then for each of those instances its address, whose the account was when it left and the digest it left with,
/// `account`'s of the instance's record in the same state, how many entries it had taken in, and `account`'s of the record in its own state. `went` is what left the first of
/// them since the freeze: its own state is where that says it stands, for one that it went on from is not its any more.
pub fn find(vault: &Key, state: &[u8], inbox: u64, key: &Key, mark: u64, went: Went, r: &mut Reader<'_>) -> Result<Found, Refused> {
    let depth = r.u8()? as usize;
    if depth > MAX_BELOW {
        return Err(Refused::Account);
    }
    let k = dg(key);
    let read = |state: &[u8], inbox: u64, r: &mut Reader<'_>| -> Result<(Dg, u64), Refused> {
        let [at, x, m, ..] = wind_out::account(state, inbox, r)?;
        if at != k || m[0] != 1 || m[1] >= LIMIT { Err(Refused::Account) } else { Ok((x, m[1])) }
    };
    let (mut x, lamports) = read(state, inbox, r)?;
    let mut f = Found { key: k, x, lamports, below: [Below::default(); MAX_BELOW], depth };
    let (mut at, mut inbox, mut name) = ([0; 50], inbox, dg(vault));
    at.copy_from_slice(state);
    for i in 0..depth {
        let gone = r.take(AWAY_LEN)?;
        let child: &Key = gone[..32].try_into().expect("32 bytes");
        if x != parts(mark, &BELOW, &[gone]) {
            return Err(Refused::Account);
        }
        let inst = Instance::read(&at, inbox, r)?;
        if inst.key != dg(child) {
            return Err(Refused::Account);
        }
        (at, inbox) = (wide(&if i == 0 { went.stands(&inst.commitment) } else { inst.commitment }), r.u64()?);
        let n;
        (x, n) = read(&at, inbox, r)?;
        name = dg(&inst.name(&name));
        f.below[i] = Below { name, key: inst.key, port: inst.port, amount: 0 };
        f.lamports = f.lamports.checked_add(n).ok_or(Refused::Amount)?;
        f.below[..=i].iter_mut().for_each(|b| b.amount += n);
    }
    f.x = x;
    Ok(f)
}

impl Found {
    /// Whether it is `data`, or what its program there gave to the bridge to go to `to`.
    pub fn is(&self, mark: u64, own: &Key, to: Option<&Key>, data: &[u8]) -> bool {
        self.x == to.map_or_else(|| marked(mark, own, data), |to| sealed(mark, to, own, data))
    }
}

/// The name of an instance settled on the one of the name `of`; a vault's is its address (Lean `nameBelow`).
pub fn name_below(of: &Dg, child: &Key) -> Key {
    *bytes(&chain_from(ZERO, &[*of, dg(child)]))
}

/// The name of the ledger that `way` leads to from a vault's, by its account in each before it; the vault's own where there is none.
pub fn name_along(vault: &Key, way: &[Key]) -> Key {
    way.iter().fold(*vault, |of, k| name_below(&dg(&of), k))
}

/// Bytes of a sealed account before its data.
pub const SEALED: usize = 64;

#[cfg(any(test, feature = "std"))]
pub fn sealed_data(to: &Key, owner: &Key, data: &[u8]) -> alloc::vec::Vec<u8> {
    [&to[..], owner, data].concat()
}

fn parts(mark: u64, owner: &Key, data: &[&[u8]]) -> Dg {
    let label = b"solana-squared.guest/v1";
    let mut s = Sponge::new(12);
    s.absorb_u64(label.len() as u64).absorb(label).absorb_u64(8).absorb_u64(mark).absorb_u64(32).absorb(owner);
    s.absorb_u64(data.iter().map(|d| d.len() as u64).sum());
    data.iter().for_each(|d| {
        s.absorb(d);
    });
    let mut d = [0; 50];
    s.finalize_into(0x1F, &mut d);
    dg(&d[..32])
}

/// The code and the read-only data of an ELF of the third version, as the runtime maps them, and its entry. The runtime loads a program of this
/// version only in this form: read-only data first, if any, then the code, which it runs from 2^32 on, and it changes neither.
pub fn strict_elf(elf: &[u8]) -> Option<(&[u8], &[u8], u64)> {
    let word = |at: usize| elf.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes")));
    let part = |i: usize| -> Option<(u32, &[u8])> {
        let h = 64 + 56 * i;
        let (at, len) = (word(h + 8)? as usize, word(h + 32)? as usize);
        Some(((word(h)? >> 32) as u32, elf.get(at..)?.get(..len)?))
    };
    if elf.get(..4)? != b"\x7fELF" || word(48)? as u32 != 3 {
        return None;
    }
    let (ro, code) = match part(0)? {
        (4, ro) => (ro, part(1)?),
        code => (&[][..], code),
    };
    (code.0 == 1).then_some((code.1, ro, word(24)?.checked_sub(1 << 32)? / 8))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::digest50_framed;

    /// The frame is the ledger's, and each part of an account is in its digest.
    #[test]
    fn a_marked_digest_is_of_all_of_it() {
        let (owner, data) = ([7; 32], [1u8, 2, 3]);
        let x = marked(5, &owner, &data);
        let framed = digest50_framed(b"solana-squared.guest/v1", &[&5u64.to_le_bytes(), &owner, &data]);
        assert_eq!(x, dg(&framed[..32]));
        for y in [marked(6, &owner, &data), marked(5, &[8; 32], &data), marked(5, &owner, &data[..2]), marked(5, &owner, &[1, 2, 3, 0])] {
            assert_ne!(x, y);
        }
        assert_eq!(sealed(5, &[9; 32], &owner, &data), marked(5, &BRIDGE, &sealed_data(&[9; 32], &owner, &data)));
    }
}
