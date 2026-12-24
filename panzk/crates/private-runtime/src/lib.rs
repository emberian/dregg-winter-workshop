// SPDX-License-Identifier: AGPL-3.0-or-later
//! The runtime of a private instance, as a program that runs in the sBPF book itself.
//!
//! An instance's operator proves each run of its users' programs, and shows its parent of a run only a root under a salt. What the
//! runtime does around the runs is this program: it is given a *transcript*, of the messages, the accounts they name, and what each
//! run touched, asked and used; it makes the root of each run from that, and checks that the run was started as the runtime starts
//! it, that each invocation is one the runtime makes, with no more than the caller's privileges and the addresses its seeds derive, and
//! that the accounts are left as their programs may leave them. Then it publishes one digest: of the instance, of the claims that the
//! transactions answer in the instance's ledger, and of the roots ([`run`]). It is run like any other program, by a hiding proof, so
//! nothing else of the transcript is seen.
//!
//! The rules are those of `panzk_zkvm::sbpf_zk_exec::cpi` (Lean `SolanaLift.Cpi`), over memory that is not all there: an account has
//! the pages that a transaction opens ([`data::Data`]), and the input of a run is computed word by word.
//!
//! It hashes nothing itself but the seeds of addresses. Its [`Host`] chains blocks of 32 bytes; in the book that is a recorded
//! invocation, and the host's book (Lean `PanZk.Zkvm.SbpfHost`) checks each.
//!
//! **What is different from an instance whose runs are seen.** A program's address is a digest of its code ([`address_of`]), so nobody
//! can put another at it. Accounts are made here and end here: only lamports cross. A signer is an account under a key of the ledger,
//! whose leg in the same transaction the ledger's own proof checks. To programs it is an account of the System program with the lamports
//! that its holder offers in the message.
#![no_std]
extern crate alloc;

pub mod curve;
pub mod data;
mod invoke;
mod transaction;
pub mod wire;

pub use transaction::run;

/// Four words: a digest, or an address.
pub type Dg = [u64; 4];
pub const ZERO: Dg = [0; 4];

/// Whoever chains digests for the program.
pub trait Host {
    /// `H(..H(H(state, blocks[0]), blocks[1])..)`, `H` being the book's compression of 64 bytes.
    fn chain(&self, state: &Dg, blocks: &[Dg]) -> Dg;
    fn join(&self, a: &Dg, b: &Dg) -> Dg {
        self.chain(a, core::slice::from_ref(b))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// The transcript ends early, or is of no known form.
    Shape = 1,
    /// A part of an account that the transcript does not open.
    NotShown,
    /// A run whose root is another.
    Root,
    /// A run that was not started as the runtime starts it.
    Start,
    /// A message that is not carried out here.
    Message,
    /// An account that is not in the message or the instruction.
    Account,
    /// A slice that the record of the invocation has not.
    Record,
    Pointer,
    /// More privileges than the caller has.
    Privilege,
    /// A change that the account's program may not make.
    Rule,
    Unbalanced,
    /// Too deep, too long, too large, or a program invoked again below itself.
    Limit,
    Units,
    /// An address that the seeds do not derive, or that is not shown to be off the curve.
    Address,
    Amount,
}

pub type Res<T = ()> = Result<T, Refused>;

pub(crate) fn sure(ok: bool, e: Refused) -> Res {
    if ok { Ok(()) } else { Err(e) }
}

/// The System program.
pub const SYSTEM: Dg = ZERO;
/// Who is asked for lamports to leave the instance.
pub const EXIT: Dg = words32(b"SolanaSquared private exit   v1.");
/// Who has a program's account.
const LOADER: Dg = [0x0202_0202_0202_0202; 4];
/// Units an instruction of a transaction has.
pub const UNITS: u64 = 1_400_000;

const T_PROGRAM: u64 = u64::from_le_bytes(*b"prvprog1");
const T_ACCOUNT: u64 = u64::from_le_bytes(*b"prvacct1");
const T_MESSAGE: u64 = u64::from_le_bytes(*b"prvmesg1");

const fn words32(b: &[u8; 32]) -> Dg {
    let mut d = ZERO;
    let mut i = 0;
    while i < 32 {
        d[i / 8] |= (b[i] as u64) << (8 * (i % 8));
        i += 1;
    }
    d
}

/// The address of the program whose image has this digest, run as sBPF of this version.
pub fn address_of(h: &impl Host, image: &Dg, version: u64) -> Dg {
    h.join(image, &[T_PROGRAM, version, 0, 0])
}

/// The digest that a transaction has of its message, whose first block is a salt of its signer's.
pub fn message_digest(h: &impl Host, message: &[Dg]) -> Dg {
    h.chain(&[T_MESSAGE, message.len() as u64, 0, 0], message)
}
