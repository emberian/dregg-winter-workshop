// SPDX-License-Identifier: AGPL-3.0-or-later
//! An agile-verifier account whose every move is proved for `ClosingBook` lane 18
//! (Lean `PanZk.Zkvm.SolanaSquared.Agile`).
//!
//! Unlike the legacy committee-checked `Proof::AgileFirst` / `Proof::Agile` path, every lifecycle
//! transition (`Init`, `Fund`, `Deposit`, `Step`, `Replace`, `Improve`, `Defer`) is proved inside the
//! 22-region `solana_squared_agile` SemVM book (`StateAbi ⟨4, 17⟩`, `ProvenKey::bound_vk()`):
//!
//! * `Init`, `Replace`, and `Improve` recursively verify multi-shard `ZoleanCertDag` proofs
//!   (`AdmitsVerifier`, `Migrates`, finder-named `ParetoEquiv ∧ finder = finder`) via
//!   `TransparentMachine` (`childM`) + `ShardedReceiver.checkPorts` over `DRGLINK/BUS/v1`.
//! * `Step`, `Replace`, and `Improve` execute the actual `AgileVerifier` machine AST (`chain`,
//!   `tree`, `rounds` with 2-round Fiat-Shamir challenges, or any admitted verifier) under
//!   `bookInterp` (TurboSHAKE12 `step::h`, `alu64`, and one-time `Keys` signatures `SigOk`).
//! * `Improve` computes `steps(cur) > steps(next)` in-circuit, caps the prize at `bounty`,
//!   translates state roots, and binds `tx` via `port_salt` (`SSQPORT1`) to pay only the named
//!   finder.
//! * `Defer` is an improvement of a committed account by somebody who has no opening of its state.
//!   The better verifier comes in force and its finder is paid; the root stays in the layout of
//!   [`AgileHeld::written`], whose verifier takes the steps until the holder's `Replace` moves it
//!   (Lean `AgileVerifier.Run'.defer`).

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

use super::closing::{Place, ProvenKey, ProvenLeg};
use super::contract::{Statement, With, port_salt};
use super::fold::FOLD_OPENING;
use super::last_wire::{LastOpening, LastWireProof};
use super::{FUEL, LIMIT, Moves, Root, Signature, StepError, ZERO, chain, h};
use crate::agile_verifier::{Bits, Code, Fm, Identity, Impl, Lbls, Mig, Tm, Tms, Translation};
use crate::floor_checker::{CodeTerm, ZkLeanFace};
use crate::named_goal::name_theorem;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::verifier_machine::Descriptor;
use crate::zolean::{
    BusPortDir, HolographicEnv, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusWitness, ZoleanWitness, digest48_to_words, expr_app_hash,
    expr_const_hash, zklean_semvm_program,
};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};
use dsig_field::keccak::digest50_framed;

/// Lean `entryId`.
const ENTRY: u64 = 19;
/// Dictionary starts at cell 64 (`33 * 2 = 66` cells: `64..130`); dynamic heap starts at cell 132.
const DICT: usize = 64;
const FREE: usize = 132;

/// Descriptor directory names under `sem_vm/verifier/`.
pub const ZOLEAN_SHARD_SHAPE: &str = "zolean-agile-shard";
pub const STEP_SHAPE: &str = "agile-step";
pub const UPGRADE_SHAPE: &str = "agile-upgrade";

/// The 32 plain constants of `AgileVerifierEnv` in the exact order of Lean `SolanaSquaredAgile.plain`.
mod id {
    pub const AND: u64 = 6;
    pub const NAT_ZERO: u64 = 16;
    pub const NAT_SUCC: u64 = 17;
    pub const BITS: u64 = 19;
    pub const BITS_NIL: u64 = 20;
    pub const BITS_B0: u64 = 21;
    pub const BITS_B1: u64 = 22;
    pub const PORTS_NIL: u64 = 27;
    pub const PORTS_CONS: u64 = 28;
    pub const LBLS_NIL: u64 = 31;
    pub const LBLS_CONS: u64 = 32;
    pub const CODE_SET: u64 = 35;
    pub const CODE_ASSERT: u64 = 36;
    pub const CODE_SEQ: u64 = 37;
    pub const CODE_LOOP: u64 = 38;
    pub const TM_LIT: u64 = 41;
    pub const TM_REG: u64 = 42;
    pub const TM_RD: u64 = 43;
    pub const TM_HASH: u64 = 44;
    pub const TM_ADD: u64 = 45;
    pub const TM_MUL: u64 = 46;
    pub const TM_OP: u64 = 47;
    pub const TM_SIG: u64 = 48;
    pub const TM_EXT: u64 = 49;
    pub const FM_TT: u64 = 52;
    pub const FM_EQ: u64 = 53;
    pub const FM_AND: u64 = 54;
    pub const FM_OR: u64 = 55;
    pub const TMS_NIL: u64 = 58;
    pub const TMS_CONS: u64 = 59;
    pub const ADMITS: u64 = 114;
    pub const MIGRATES: u64 = 119;
    pub const PARETO: u64 = 125;

    pub const PLAIN: [u64; 32] = [
        AND, NAT_ZERO, NAT_SUCC, BITS_NIL, BITS_B0, BITS_B1,
        PORTS_NIL, PORTS_CONS, LBLS_NIL, LBLS_CONS,
        CODE_SET, CODE_ASSERT, CODE_SEQ, CODE_LOOP,
        TM_LIT, TM_REG, TM_RD, TM_HASH, TM_ADD, TM_MUL, TM_OP, TM_SIG, TM_EXT,
        FM_TT, FM_EQ, FM_AND, FM_OR,
        TMS_NIL, TMS_CONS,
        ADMITS, MIGRATES, PARETO,
    ];
}

/// Load the emitted `solana_squared_agile.semstate` book.
pub fn agile_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_agile.semstate"
        ))
        .expect("the emitted agile book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

fn app(f: Root, a: Root) -> Root {
    expr_app_hash(f, a, false)
}

fn con(c: u64) -> Root {
    expr_const_hash(c, false)
}

fn eq_bits() -> Root {
    let eq = crate::zolean_statement::term_hash(&CodeTerm::Const(1, vec![1]), &Default::default());
    let w = digest48_to_words(&eq);
    app([w[0], w[1], w[2], w[3]], con(id::BITS))
}

fn nat_hash(n: u64) -> Root {
    (0..n).fold(con(id::NAT_ZERO), |acc, _| app(con(id::NAT_SUCC), acc))
}

fn bits_to_words(b: &Bits) -> Result<(Root, u64), StepError> {
    let mut len = b.0.len();
    while len > 0 && !b.0[len - 1] {
        len -= 1;
    }
    if len > 256 {
        return Err(StepError::Shape("literal exceeds 256 bits"));
    }
    let mut w = [0u64; 4];
    for (i, &bit) in b.0[..len].iter().enumerate() {
        if bit {
            w[i / 64] |= 1u64 << (i % 64);
        }
    }
    Ok((w, len as u64))
}

fn bits_hash(w: Root, bitlen: u64) -> Root {
    let mut acc = con(id::BITS_NIL);
    for i in (0..bitlen as usize).rev() {
        let bit = (w[i / 64] >> (i % 64)) & 1 == 1;
        acc = app(con(if bit { id::BITS_B1 } else { id::BITS_B0 }), acc);
    }
    acc
}

fn tm_hash(t: &Tm) -> Result<Root, StepError> {
    Ok(match t {
        Tm::Lit(b) => {
            let (w, bl) = bits_to_words(b)?;
            app(con(id::TM_LIT), bits_hash(w, bl))
        }
        Tm::Reg(r) => app(con(id::TM_REG), nat_hash(*r)),
        Tm::Rd(a, b) => app(app(con(id::TM_RD), tm_hash(a)?), tm_hash(b)?),
        Tm::Hash(a, b) => app(app(con(id::TM_HASH), tm_hash(a)?), tm_hash(b)?),
        Tm::Add(a, b) => app(app(con(id::TM_ADD), tm_hash(a)?), tm_hash(b)?),
        Tm::Mul(a, b) => app(app(con(id::TM_MUL), tm_hash(a)?), tm_hash(b)?),
        Tm::Op(o, a, b) => {
            let (w, bl) = bits_to_words(o)?;
            app(app(app(con(id::TM_OP), bits_hash(w, bl)), tm_hash(a)?), tm_hash(b)?)
        }
        Tm::Sig(k, m, r, s) => app(
            app(app(app(con(id::TM_SIG), tm_hash(k)?), tm_hash(m)?), tm_hash(r)?),
            tm_hash(s)?,
        ),
        Tm::Ext(n) => app(con(id::TM_EXT), nat_hash(*n)),
    })
}

fn fm_hash(f: &Fm) -> Result<Root, StepError> {
    Ok(match f {
        Fm::Tt => con(id::FM_TT),
        Fm::Eq(a, b) => app(app(con(id::FM_EQ), tm_hash(a)?), tm_hash(b)?),
        Fm::And(f, g) => app(app(con(id::FM_AND), fm_hash(f)?), fm_hash(g)?),
        Fm::Or(f, g) => app(app(con(id::FM_OR), fm_hash(f)?), fm_hash(g)?),
    })
}

fn code_hash(c: &Code) -> Result<Root, StepError> {
    Ok(match c {
        Code::Set(e) => app(con(id::CODE_SET), tm_hash(e)?),
        Code::Assert(f) => app(con(id::CODE_ASSERT), fm_hash(f)?),
        Code::Seq(a, b) => app(app(con(id::CODE_SEQ), code_hash(a)?), code_hash(b)?),
        Code::Loop(n, body) => {
            let (w, bl) = bits_to_words(n)?;
            app(app(con(id::CODE_LOOP), bits_hash(w, bl)), code_hash(body)?)
        }
    })
}

fn tms_hash(ts: &Tms) -> Result<Root, StepError> {
    let mut acc = con(id::TMS_NIL);
    for t in ts.iter().rev() {
        acc = app(app(con(id::TMS_CONS), tm_hash(t)?), acc);
    }
    Ok(acc)
}

fn ports_hash(ports: &[(u64, Bits)]) -> Result<Root, StepError> {
    let mut acc = con(id::PORTS_NIL);
    for (k, cap) in ports.iter().rev() {
        let (w, bl) = bits_to_words(cap)?;
        acc = app(app(app(con(id::PORTS_CONS), nat_hash(*k)), bits_hash(w, bl)), acc);
    }
    Ok(acc)
}

fn lbls_hash(lbls: &Lbls) -> Result<Root, StepError> {
    let mut acc = con(id::LBLS_NIL);
    for (n, spec) in lbls.iter().rev() {
        acc = app(app(app(con(id::LBLS_CONS), nat_hash(*n)), code_hash(spec)?), acc);
    }
    Ok(acc)
}

/// Canonical `Impl` digest matching Lean `openImplM`.
pub fn impl_book_digest(im: &Impl) -> Result<Root, StepError> {
    let (bw, bbl) = bits_to_words(&im.bound)?;
    Ok(chain(&[
        code_hash(&im.code)?,
        tms_hash(&im.vk)?,
        [im.rounds, 0, 0, 0],
        bits_hash(bw, bbl),
        tm_hash(&im.com)?,
        tms_hash(&im.view)?,
        fm_hash(&im.inv)?,
        lbls_hash(&im.labels)?,
    ]))
}

/// Canonical `Identity` digest matching Lean `entryProg` `gotId`.
pub fn identity_book_digest(id: &Identity) -> Result<Root, StepError> {
    Ok(chain(&[
        ports_hash(&id.ports)?,
        [id.exit, 0, 0, 0],
        lbls_hash(&id.permitted)?,
    ]))
}

/// Immutable terms of an agile-verifier account pinned in `ProvenKey::bound_vk()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgileTerms {
    pub identity: Identity,
    /// Asset ID of port 1 (port 0 is always `NATIVE = 0`).
    pub asset1: u64,
    /// `false` = `Opened`, `true` = `Committed`.
    pub committed: bool,
    /// Lamports per step saved on `Improve`.
    pub reward: u64,
    pub number: u64,
    /// Pinned `AgileVerifierEnv` root and depth.
    pub statement: Statement,
    /// Pinned descriptor digest of `zolean-agile-shard` (`zkLeanSemBook` transparent shard).
    pub zolean_shard_shape: Root,
}

impl AgileTerms {
    pub fn blocks(&self) -> Result<[Root; 5], StepError> {
        let r = self.statement.root;
        Ok([
            identity_book_digest(&self.identity)?,
            [self.asset1, u64::from(self.committed), self.reward, self.number],
            [r[0], r[1], r[2], r[3]],
            [r[4], r[5], self.statement.depth, 0],
            self.zolean_shard_shape,
        ])
    }

    pub fn hash(&self) -> Result<Root, StepError> {
        Ok(chain(&self.blocks()?))
    }

    pub fn key(&self, shapes: [Root; 2]) -> Result<ProvenKey, StepError> {
        Ok(ProvenKey { shapes: shapes.to_vec(), terms: self.hash()?, asset: self.asset1 })
    }
}

/// On-chain committed state of an agile-verifier account (Lean `heldComM`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgileHeld {
    /// The verifier in force: what the next improvement is measured against.
    pub by: Impl,
    /// The verifier that `root` is written for, which takes the steps from it. Another than `by` after a deferral.
    pub written: Impl,
    pub root: Root,
    pub bounty: u64,
    pub inbox: [u64; 2],
    /// One-time key tree root (`Keys::vk()`) of the holder/steward.
    pub steward: Root,
}

impl AgileHeld {
    pub fn commitment(&self) -> Result<Root, StepError> {
        Ok(chain(&[
            h(impl_book_digest(&self.by)?, impl_book_digest(&self.written)?),
            self.root,
            [self.bounty, self.inbox[0], self.inbox[1], 0],
            self.steward,
        ]))
    }
}

/// A one-time signature witness `(nonce, salt, sig)` for `signedAgileM`.
#[derive(Clone, Debug)]
pub struct OneTimeWitness {
    pub nonce: u64,
    pub sig: Signature,
}

/// One transparent `zkLeanSemBook` shard proof for `checkDagProg`.
#[derive(Clone, Debug)]
pub struct ZoleanShardProof {
    pub proof: LastWireProof,
    pub goal_hash: Root,
    pub ports: Vec<ZoleanBusWitness>,
}

/// A multi-shard `ZoleanCertDag` of transparent `LastWireProof` shards.
#[derive(Clone, Debug)]
pub struct ZoleanShardDag {
    pub shards: Vec<ZoleanShardProof>,
}

impl ZoleanShardDag {
    /// Prove every `ZoleanWitness` shard in topological order as a transparent `LastWireProof`
    /// over `zklean_semvm_program()`.
    pub fn prove(
        env: &HolographicEnv,
        witnesses: &[ZoleanWitness],
        room: &SemTileCounts,
        opening: LastOpening,
        entropy: [u8; 32],
    ) -> Result<Self, StepError> {
        // Reject disconnected cones before spending time proving any of them.
        link_ports(witnesses.iter().map(|w| w.bus_ports.as_slice()))?;
        let mut shards = Vec::with_capacity(witnesses.len());
        for (i, wit) in witnesses.iter().enumerate() {
            let (exec, goal48) = wit.execute(env).map_err(|_| StepError::Refused)?;
            if !SemTileCounts::of(&exec).fits(room) {
                return Err(StepError::Shape("zolean shard exceeds room"));
            }
            let mut seed = entropy;
            seed[0] ^= i as u8;
            let proof = LastWireProof::of(zklean_semvm_program(), exec, opening, room, seed)?;
            let gw = digest48_to_words(&goal48);
            shards.push(ZoleanShardProof {
                proof,
                goal_hash: [gw[0], gw[1], gw[2], gw[3]],
                ports: wit.bus_ports.clone(),
            });
        }
        Ok(Self { shards })
    }
}

/// One move of an agile-verifier account proved inside `solana_squared_agile`.
#[derive(Clone, Debug)]
pub enum AgileMove {
    Init {
        first: Impl,
        state: Vec<Root>,
        steward: Root,
        admits: ZoleanShardDag,
    },
    Fund {
        bounty: u64,
    },
    Deposit {
        amounts: [u64; 2],
    },
    Step {
        inn: [u64; 2],
        out: [u64; 2],
        swept: [u64; 2],
        new_root: Root,
        new_steward: Root,
        /// Messages for each round `0..=rounds`.
        proof: Vec<Vec<Root>>,
        /// One-time signatures available to `Tm::Sig` inside the verifier program, keyed by `(vk, msg)`.
        vm_sigs: Vec<(Root, Root, OneTimeWitness)>,
        /// Required when `terms.committed == true`.
        steward_sig: Option<OneTimeWitness>,
    },
    Replace {
        next: Impl,
        mig: Mig,
        new_root: Root,
        proof: Vec<Vec<Root>>,
        vm_sigs: Vec<(Root, Root, OneTimeWitness)>,
        admits: ZoleanShardDag,
        carries: ZoleanShardDag,
        holder_sig: OneTimeWitness,
    },
    Improve {
        next: Impl,
        trans: Translation,
        old_state: Vec<Root>,
        new_state: Vec<Root>,
        new_root: Root,
        admits: ZoleanShardDag,
        same: ZoleanShardDag,
    },
    /// Put `next` in force without an opening of the state. `same` and `carries` are from the verifier that the root is written for.
    Defer {
        next: Impl,
        trans: Translation,
        mig: Mig,
        admits: ZoleanShardDag,
        same: ZoleanShardDag,
        carries: ZoleanShardDag,
    },
}

/* ------------------------------------ heap serialization ------------------------------------ */

fn put(heap: &mut Vec<u64>, words: impl IntoIterator<Item = u64>) -> u64 {
    heap.resize(heap.len().next_multiple_of(4), 0);
    let at = heap.len() as u64 / 2;
    heap.extend(words);
    at
}

fn put_tm(heap: &mut Vec<u64>, t: &Tm) -> Result<u64, StepError> {
    Ok(match t {
        Tm::Lit(b) => {
            let (w, bl) = bits_to_words(b)?;
            put(heap, [0, bl, 0, 0, w[0], w[1], w[2], w[3]])
        }
        Tm::Reg(r) => put(heap, [1, *r, 0, 0]),
        Tm::Rd(a, b) => {
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [2, 0, pa, pb])
        }
        Tm::Hash(a, b) => {
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [3, 0, pa, pb])
        }
        Tm::Add(a, b) => {
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [4, 0, pa, pb])
        }
        Tm::Mul(a, b) => {
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [5, 0, pa, pb])
        }
        Tm::Op(o, a, b) => {
            let (w, bl) = bits_to_words(o)?;
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [6, (w[0] & 0xFF) | (bl << 8), pa, pb])
        }
        Tm::Sig(k, m, r, s) => {
            let (pk, pm, pr, ps) = (put_tm(heap, k)?, put_tm(heap, m)?, put_tm(heap, r)?, put_tm(heap, s)?);
            put(heap, [7, 0, pk, pm, pr, ps, 0, 0])
        }
        Tm::Ext(n) => put(heap, [8, *n, 0, 0]),
    })
}

fn put_fm(heap: &mut Vec<u64>, f: &Fm) -> Result<u64, StepError> {
    Ok(match f {
        Fm::Tt => put(heap, [9, 0, 0, 0]),
        Fm::Eq(a, b) => {
            let (pa, pb) = (put_tm(heap, a)?, put_tm(heap, b)?);
            put(heap, [10, 0, pa, pb])
        }
        Fm::And(a, b) => {
            let (pa, pb) = (put_fm(heap, a)?, put_fm(heap, b)?);
            put(heap, [11, 0, pa, pb])
        }
        Fm::Or(a, b) => {
            let (pa, pb) = (put_fm(heap, a)?, put_fm(heap, b)?);
            put(heap, [12, 0, pa, pb])
        }
    })
}

fn put_code(heap: &mut Vec<u64>, c: &Code) -> Result<u64, StepError> {
    Ok(match c {
        Code::Set(e) => {
            let pe = put_tm(heap, e)?;
            put(heap, [13, 0, pe, 0])
        }
        Code::Assert(f) => {
            let pf = put_fm(heap, f)?;
            put(heap, [14, 0, pf, 0])
        }
        Code::Seq(a, b) => {
            let (pa, pb) = (put_code(heap, a)?, put_code(heap, b)?);
            put(heap, [15, 0, pa, pb])
        }
        Code::Loop(n, body) => {
            let (w, bl) = bits_to_words(n)?;
            let pb = put_code(heap, body)?;
            put(heap, [16, w[0], pb, bl])
        }
    })
}

fn put_tms(heap: &mut Vec<u64>, ts: &Tms) -> Result<u64, StepError> {
    let mut cur = put(heap, [17, 0, 0, 0]);
    for t in ts.iter().rev() {
        let pt = put_tm(heap, t)?;
        cur = put(heap, [18, 0, pt, cur]);
    }
    Ok(cur)
}

fn put_ports(heap: &mut Vec<u64>, ports: &[(u64, Bits)]) -> Result<u64, StepError> {
    let mut cur = put(heap, [19, 0, 0, 0]);
    for (k, cap) in ports.iter().rev() {
        let (w, bl) = bits_to_words(cap)?;
        cur = put(heap, [20, *k, bl, cur, w[0], w[1], w[2], w[3]]);
    }
    Ok(cur)
}

fn put_lbls(heap: &mut Vec<u64>, lbls: &Lbls) -> Result<u64, StepError> {
    let mut cur = put(heap, [21, 0, 0, 0]);
    for (n, spec) in lbls.iter().rev() {
        let ps = put_code(heap, spec)?;
        cur = put(heap, [22, *n, ps, cur]);
    }
    Ok(cur)
}

fn put_impl(heap: &mut Vec<u64>, im: &Impl) -> Result<u64, StepError> {
    let (bw, bbl) = bits_to_words(&im.bound)?;
    let (cp, vp, comp, viewp, invp, lblp) = (
        put_code(heap, &im.code)?,
        put_tms(heap, &im.vk)?,
        put_tm(heap, &im.com)?,
        put_tms(heap, &im.view)?,
        put_fm(heap, &im.inv)?,
        put_lbls(heap, &im.labels)?,
    );
    Ok(put(
        heap,
        [cp, vp, im.rounds, bbl, bw[0], bw[1], bw[2], bw[3], comp, viewp, invp, lblp],
    ))
}

fn put_mig(heap: &mut Vec<u64>, m: &Mig) -> Result<u64, StepError> {
    let (bw, bbl) = bits_to_words(&m.bound)?;
    let (cp, vp) = (put_code(heap, &m.code)?, put_tms(heap, &m.vk)?);
    Ok(put(heap, [cp, vp, m.rounds, bbl, bw[0], bw[1], bw[2], bw[3]]))
}

fn put_translation(heap: &mut Vec<u64>, tr: &Translation) -> Result<u64, StepError> {
    let ptrs = [
        put_tms(heap, &tr.there.to)?,
        put_tms(heap, &tr.there.nxt)?,
        put_tms(heap, &tr.there.wit)?,
        put_tms(heap, &tr.back.to)?,
        put_tms(heap, &tr.back.nxt)?,
        put_tms(heap, &tr.back.wit)?,
    ];
    Ok(put(heap, [ptrs[0], ptrs[1], ptrs[2], ptrs[3], ptrs[4], ptrs[5], 0, 0]))
}

fn put_sig(heap: &mut Vec<u64>, w: &OneTimeWitness) -> (u64, u64, u64) {
    let sig_ptr = put(heap, w.sig.shown.iter().flat_map(|v| *v));
    let ksib_ptr = put(heap, w.sig.path.iter().flat_map(|v| *v));
    (sig_ptr, ksib_ptr, w.sig.salt)
}

fn put_holder_sig(heap: &mut Vec<u64>, w: &OneTimeWitness) -> u64 {
    let (sig_ptr, ksib_ptr, salt) = put_sig(heap, w);
    put(heap, [w.nonce, salt, sig_ptr, ksib_ptr])
}

struct DagPorts {
    shards: Vec<Vec<[u64; 16]>>,
    exports: Vec<[u64; 8]>,
}

/// Match HolographicEnv.Shards.linked and TheoremDag::discharge_with.
/// Each import sees the export table as it stood before this shard.
/// This is a host check; a verifier of an external heap still needs its
/// own evidence that the shard sequence is linked.
fn link_ports<'a>(shards: impl ExactSizeIterator<Item = &'a [ZoleanBusWitness]>) -> Result<DagPorts, StepError> {
    let count = shards.len();
    if count == 0 {
        return Err(StepError::Shape("empty zolean shard DAG"));
    }
    let mut indices = BTreeMap::new();
    let mut plan = DagPorts { shards: Vec::with_capacity(count), exports: Vec::new() };
    for (i, ports) in shards.enumerate() {
        let prior = plan.exports.len() as u64;
        let mut rows = Vec::with_capacity(ports.len());
        for (slot, bp) in ports.iter().enumerate() {
            if bp.schema != ZOLEAN_PROP_BUS_SCHEMA {
                return Err(StepError::Shape("expected a zolean proposition port"));
            }
            let key = bp.commit48();
            let [a, b, c, d, e, f] = digest48_to_words(&key);
            let index = match bp.direction {
                BusPortDir::ImportHyp => *indices.get(&key).filter(|&&n| n < prior)
                    .ok_or(StepError::Shape("unbacked zolean import port"))?,
                BusPortDir::Export => {
                    if indices.insert(key, plan.exports.len() as u64).is_some() {
                        return Err(StepError::Shape("duplicate zolean export port"));
                    }
                    plan.exports.push([bp.schema, e, f, 0, a, b, c, d]);
                    0
                }
            };
            let [w, x, y, z] = bp.payload_words;
            let [r, s, t, u] = bp.salt;
            let tag = ((slot as u64) << 1) | bp.direction.bit();
            rows.push([tag, bp.schema, e, f, w, x, y, z, r, s, t, u, index, 0, 0, 0]);
        }
        if i + 1 < count && plan.exports.len() as u64 == prior {
            return Err(StepError::Shape("non-final zolean shard has no export"));
        }
        plan.shards.push(rows);
    }
    Ok(plan)
}

/// Place a `ZoleanShardDag` into `heap`, returning `dagHeadPtr = (shardsArr, nShards, expArr, 0)`.
fn put_dag(heap: &mut Vec<u64>, desc: &Descriptor, dag: &ZoleanShardDag) -> Result<u64, StepError> {
    // Public fields allow callers to supply already proved shards.
    let plan = link_ports(dag.shards.iter().map(|s| s.ports.as_slice()))?;
    let mut shard_records: Vec<[u64; 8]> = Vec::with_capacity(dag.shards.len());
    for (shard, rows) in dag.shards.iter().zip(plan.shards) {
        let base = desc.append_main_block(heap, &shard.proof.streams()?)?;
        let port_ptrs = rows.into_iter().map(|row| put(heap, row)).collect::<Vec<_>>();
        let port_arr = put(heap, port_ptrs.iter().flat_map(|&p| [0u64, p]));
        let gh = shard.goal_hash;
        shard_records.push([base, port_arr, shard.ports.len() as u64, 0, gh[0], gh[1], gh[2], gh[3]]);
    }

    let shards_arr = put(heap, shard_records.into_iter().flatten());
    let exp_arr = put(heap, plan.exports.into_iter().flatten());
    Ok(put(heap, [shards_arr, dag.shards.len() as u64, exp_arr, 0]))
}

/* ------------------------------ bookInterp evaluator & hint recorder ------------------------------ */

fn add256(a: Root, b: Root) -> Result<Root, StepError> {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let s = a[i] as u128 + b[i] as u128 + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    if carry != 0 { Err(StepError::Refused) } else { Ok(out) }
}

fn mul256(a: Root, b: Root) -> Result<Root, StepError> {
    let mut acc = [0u128; 8];
    for i in 0..4 {
        for j in 0..4 {
            let p = a[i] as u128 * b[j] as u128;
            acc[i + j] += p & 0xFFFF_FFFF_FFFF_FFFF;
            acc[i + j + 1] += p >> 64;
        }
    }
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..8 {
        let s = acc[i] + carry;
        if i < 4 {
            out[i] = s as u64;
        } else if (s as u64) != 0 {
            return Err(StepError::Refused);
        }
        carry = s >> 64;
    }
    if carry != 0 { Err(StepError::Refused) } else { Ok(out) }
}

fn alu64_eval(o: u64, a: u64, b: u64) -> Result<u64, StepError> {
    Ok(match o {
        0 => a.wrapping_add(b),
        1 => a.wrapping_sub(b),
        2 => a.wrapping_mul(b),
        3 => ((a as u128 * b as u128) >> 64) as u64,
        4 => u64::from(a < b),
        5 => a ^ b,
        6 => a & b,
        7 => a | b,
        13.. => 0,
        _ => return Err(StepError::Refused),
    })
}

fn absorb(seed: Root, msg: &[Root]) -> Root {
    let mut st = h(seed, [msg.len() as u64, 0, 0, 0]);
    for &w in msg {
        st = h(st, w);
    }
    st
}

fn build_tapes(
    rounds: u64,
    hd: [Root; 3],
    inn: [u64; 2],
    out: [u64; 2],
    seed: Root,
    proof: &[Vec<Root>],
) -> Vec<Vec<Root>> {
    let mut chals = Vec::new();
    let mut st = seed;
    for r in 0..rounds as usize {
        let m = proof.get(r).map_or(&[][..], Vec::as_slice);
        st = absorb(st, m);
        chals.insert(0, [st[0], st[1], 0, 0]);
    }
    let mut tapes = vec![
        vec![],
        hd.to_vec(),
        vec![[inn[0], 0, 0, 0], [inn[1], 0, 0, 0]],
        vec![[out[0], 0, 0, 0], [out[1], 0, 0, 0]],
        chals,
    ];
    for r in (0..=rounds as usize).rev() {
        tapes.push(proof.get(r).cloned().unwrap_or_default());
    }
    while tapes.len() < 8 {
        tapes.push(vec![]);
    }
    tapes
}

fn put_tapes(heap: &mut Vec<u64>, tapes: &[Vec<Root>]) -> u64 {
    let mut hdrs = Vec::with_capacity(16);
    for t in tapes {
        let base = if t.is_empty() { 0 } else { put(heap, t.iter().flat_map(|w| *w)) };
        hdrs.extend([base, t.len() as u64]);
    }
    put(heap, hdrs)
}

struct HintRecorder<'a> {
    tapes: &'a [Vec<Root>],
    sigs: &'a [(Root, Root, OneTimeWitness)],
    hints: Vec<[u64; 2]>,
}

impl HintRecorder<'_> {
    fn eval_tm(&mut self, heap: &mut Vec<u64>, regs: &[Root], t: &Tm) -> Result<Root, StepError> {
        Ok(match t {
            Tm::Lit(b) => bits_to_words(b)?.0,
            Tm::Reg(r) => regs.get(*r as usize).copied().unwrap_or(ZERO),
            Tm::Rd(ta, ia) => {
                let tv = self.eval_tm(heap, regs, ta)?;
                let iv = self.eval_tm(heap, regs, ia)?;
                if tv[1..] == [0; 3] && iv[1..] == [0; 3] {
                    self.tapes
                        .get(tv[0] as usize)
                        .and_then(|tp| tp.get(iv[0] as usize))
                        .copied()
                        .unwrap_or(ZERO)
                } else {
                    ZERO
                }
            }
            Tm::Hash(a, b) => {
                let va = self.eval_tm(heap, regs, a)?;
                let vb = self.eval_tm(heap, regs, b)?;
                h(va, vb)
            }
            Tm::Add(a, b) => {
                let va = self.eval_tm(heap, regs, a)?;
                let vb = self.eval_tm(heap, regs, b)?;
                add256(va, vb)?
            }
            Tm::Mul(a, b) => {
                let va = self.eval_tm(heap, regs, a)?;
                let vb = self.eval_tm(heap, regs, b)?;
                mul256(va, vb)?
            }
            Tm::Op(o, a, b) => {
                let (ow, _) = bits_to_words(o)?;
                let va = self.eval_tm(heap, regs, a)?;
                let vb = self.eval_tm(heap, regs, b)?;
                [alu64_eval(ow[0], va[0], vb[0])?, 0, 0, 0]
            }
            Tm::Sig(k, m, r, s) => {
                let vk = self.eval_tm(heap, regs, k)?;
                let vm = self.eval_tm(heap, regs, m)?;
                let vr = self.eval_tm(heap, regs, r)?;
                let _ = self.eval_tm(heap, regs, s)?;
                let (_, _, wit) = self
                    .sigs
                    .iter()
                    .find(|(sk, sm, w)| *sk == vk && *sm == vm && w.nonce == vr[0])
                    .ok_or(StepError::Refused)?;
                let (sig_ptr, ksib_ptr, salt) = put_sig(heap, wit);
                self.hints.push([sig_ptr, ksib_ptr]);
                self.hints.push([salt, 0]);
                [1, 0, 0, 0]
            }
            Tm::Ext(_) => ZERO,
        })
    }

    fn eval_fm(&mut self, heap: &mut Vec<u64>, regs: &[Root], f: &Fm) -> Result<bool, StepError> {
        Ok(match f {
            Fm::Tt => true,
            Fm::Eq(a, b) => {
                let va = self.eval_tm(heap, regs, a)?;
                let vb = self.eval_tm(heap, regs, b)?;
                va == vb
            }
            Fm::And(a, b) => self.eval_fm(heap, regs, a)? && self.eval_fm(heap, regs, b)?,
            Fm::Or(a, b) => {
                // Probe left branch first on a scratch copy so an untaken `Sig` doesn't corrupt hints.
                let saved_hints = self.hints.len();
                let saved_heap = heap.len();
                self.hints.push([1, 0]);
                if self.eval_fm(heap, regs, a).unwrap_or(false) {
                    true
                } else {
                    self.hints.truncate(saved_hints);
                    heap.truncate(saved_heap);
                    self.hints.push([0, 0]);
                    self.eval_fm(heap, regs, b)?
                }
            }
        })
    }

    fn eval_code(&mut self, heap: &mut Vec<u64>, regs: &mut Vec<Root>, c: &Code) -> Result<(), StepError> {
        match c {
            Code::Set(e) => {
                let v = self.eval_tm(heap, regs, e)?;
                regs.insert(0, v);
            }
            Code::Assert(f) => {
                if !self.eval_fm(heap, regs, f)? {
                    return Err(StepError::Refused);
                }
            }
            Code::Seq(a, b) => {
                self.eval_code(heap, regs, a)?;
                self.eval_code(heap, regs, b)?;
            }
            Code::Loop(n, body) => {
                let (nw, _) = bits_to_words(n)?;
                for _ in 0..nw[0] {
                    self.eval_code(heap, regs, body)?;
                }
            }
        }
        Ok(())
    }
}

/// Evaluate `Tm` without hints (used for `com`, `view`, `Translation.there.to`).
pub fn eval_pure_tm(state: &[Root], t: &Tm) -> Result<Root, StepError> {
    let tapes = vec![state.to_vec()];
    let mut rec = HintRecorder { tapes: &tapes, sigs: &[], hints: vec![] };
    let mut scratch = Vec::new();
    rec.eval_tm(&mut scratch, &[], t)
}

/// Exact step context `ctx` matching Lean `entryProg`.
pub fn step_context(
    inst: Root,
    tx: Root,
    me: Root,
    nonce: u64,
    slot: u64,
    gain0: i64,
    gain1: i64,
    before: Root,
    after: Root,
) -> Root {
    chain(&[
        inst,
        tx,
        me,
        [nonce, slot, gain0 as u64, gain1 as u64],
        before,
        after,
    ])
}

/// Exact `dig` (Fiat-Shamir seed for 3 ports) matching Lean `entryProg` & `family::step_digest`.
pub fn step_dig(ctx: Root, cur_root: Root, new_root: Root, inn: [u64; 2], out: [u64; 2]) -> Root {
    let f2 = h(ZERO, h(ZERO, ZERO));
    let f1 = h([inn[1], 0, 0, 0], h([out[1], 0, 0, 0], f2));
    let f0 = h([inn[0], 0, 0, 0], h([out[0], 0, 0, 0], f1));
    h(ctx, h(cur_root, h(new_root, f0)))
}

/* ------------------------------------ AgileLeg prover ------------------------------------ */

/// Blocks of the move header (Lean `entryProg`), from cell 2.
const BLOCKS: usize = 25;

/// One move and all its witnesses, ready to run or prove in `solana_squared_agile`.
pub struct AgileLeg<'a> {
    pub terms: &'a AgileTerms,
    /// `None` only on `AgileMove::Init` (where `before == ZERO`).
    pub before: Option<&'a AgileHeld>,
    pub action: &'a AgileMove,
    pub place: &'a Place,
    pub vk: Root,
    pub with: Option<With>,
    /// Descriptor of `zolean-agile-shard`, required for `Init` / `Replace` / `Improve` / `Defer`.
    pub zolean_desc: Option<&'a Descriptor>,
}

fn front(blocks: &[Root; BLOCKS]) -> Vec<u64> {
    let mut a = vec![0; 4];
    a.extend_from_slice(blocks.as_flattened());
    a.resize(2 * DICT, 0);
    a.extend(id::PLAIN.into_iter().flat_map(con));
    a.extend(eq_bits());
    a.resize(2 * FREE, 0);
    a
}

impl AgileLeg<'_> {
    /// Expected post-state `AgileHeld` and `(gain_lamports, gain_asset)`.
    pub fn outcome(&self) -> Result<(AgileHeld, [i64; 2]), StepError> {
        let few = |n: Option<u64>| n.filter(|n| *n < LIMIT).ok_or(StepError::Shape("amount out of range"));
        match self.action {
            AgileMove::Init { first, state, steward, .. } => {
                let root = eval_pure_tm(state, &first.com)?;
                Ok((
                    AgileHeld { by: first.clone(), written: first.clone(), root, bounty: 0, inbox: [0, 0], steward: *steward },
                    [0, 0],
                ))
            }
            AgileMove::Fund { bounty } => {
                let b = self.before.ok_or(StepError::Refused)?;
                let nb = few(b.bounty.checked_add(*bounty))?;
                Ok((AgileHeld { bounty: nb, ..b.clone() }, [few(Some(*bounty))? as i64, 0]))
            }
            AgileMove::Deposit { amounts } => {
                let b = self.before.ok_or(StepError::Refused)?;
                let in0 = few(b.inbox[0].checked_add(amounts[0]))?;
                let in1 = few(b.inbox[1].checked_add(amounts[1]))?;
                Ok((
                    AgileHeld { inbox: [in0, in1], ..b.clone() },
                    [few(Some(amounts[0]))? as i64, few(Some(amounts[1]))? as i64],
                ))
            }
            AgileMove::Step { inn, out, swept, new_root, new_steward, .. } => {
                let b = self.before.ok_or(StepError::Refused)?;
                let in0 = b.inbox[0].checked_sub(swept[0]).ok_or(StepError::Refused)?;
                let in1 = b.inbox[1].checked_sub(swept[1]).ok_or(StepError::Refused)?;
                let net0 = inn[0].checked_sub(swept[0]).ok_or(StepError::Refused)?;
                let net1 = inn[1].checked_sub(swept[1]).ok_or(StepError::Refused)?;
                let g0 = net0 as i64 - out[0] as i64;
                let g1 = net1 as i64 - out[1] as i64;
                Ok((
                    AgileHeld { root: *new_root, inbox: [in0, in1], steward: *new_steward, ..b.clone() },
                    [g0, g1],
                ))
            }
            AgileMove::Replace { next, new_root, .. } => {
                let b = self.before.ok_or(StepError::Refused)?;
                Ok((AgileHeld { by: next.clone(), written: next.clone(), root: *new_root, ..b.clone() }, [0, 0]))
            }
            AgileMove::Improve { next, new_root, .. } => {
                let b = self.before.ok_or(StepError::Refused)?;
                let prize = self.prize(b, next)?;
                Ok((
                    AgileHeld { by: next.clone(), written: next.clone(), root: *new_root, bounty: b.bounty - prize, ..b.clone() },
                    [-(prize as i64), 0],
                ))
            }
            AgileMove::Defer { next, .. } => {
                let b = self.before.ok_or(StepError::Refused)?;
                if !self.terms.committed {
                    return Err(StepError::Shape("the state of an opened account is there to be moved"));
                }
                let prize = self.prize(b, next)?;
                Ok((AgileHeld { by: next.clone(), bounty: b.bounty - prize, ..b.clone() }, [-(prize as i64), 0]))
            }
        }
    }

    /// What `next` earns: the reward for each step fewer than the verifier in force takes, up to the bounty.
    fn prize(&self, b: &AgileHeld, next: &Impl) -> Result<u64, StepError> {
        let [old, new] = [&b.by, next].map(|i| crate::solana_squared::agile::steps(&i.code));
        let saved = old.checked_sub(new).filter(|n| *n > 0).ok_or(StepError::Refused)?;
        Ok(u128::from(self.terms.reward).saturating_mul(saved).min(b.bounty.into()) as u64)
    }

    /// Build the exact heap for `solana_squared_agile::entryProg`.
    pub fn heap(&self) -> Result<Vec<u64>, StepError> {
        let t = self.terms.blocks()?;
        let p = self.place;
        let with = self.with.unwrap_or(With { other: ZERO, first: false });
        let before_com = match self.before {
            Some(b) => b.commitment()?,
            None => ZERO,
        };
        let (after, [g0, g1]) = self.outcome()?;
        let after_com = after.commitment()?;
        let (cur_root, bounty, inbox, steward) = match self.before {
            Some(b) => (b.root, b.bounty, b.inbox, b.steward),
            None => (ZERO, 0, [0, 0], ZERO),
        };
        let salt = port_salt(
            p.key,
            self.vk,
            before_com,
            after_com,
            p.nonce,
            Moves { lamports: g0, asset: self.terms.asset1, amount: g1 },
        );

        let mut blocks = [ZERO; BLOCKS];
        blocks[0] = cur_root;
        blocks[1] = [bounty, inbox[0], inbox[1], 0];
        blocks[2] = steward;
        blocks[3] = t[0];
        blocks[4] = t[1];
        blocks[5] = t[2];
        blocks[6] = t[3];
        blocks[7] = t[4];
        blocks[8] = p.tx;
        blocks[9] = [p.nonce, p.slot, 0, 0];
        blocks[10] = p.key;
        blocks[11] = p.inst;
        blocks[12] = with.other;
        blocks[13] = salt;
        blocks[14] = self.vk;
        blocks[15] = after.root;
        blocks[17][2] = u64::from(with.first);
        blocks[21] = after.steward;

        let mut data = front(&blocks);
        if let Some(b) = self.before {
            blocks[18][0] = put_impl(&mut data, &b.written)?;
            blocks[22] = impl_book_digest(&b.by)?;
            blocks[23] = impl_book_digest(&b.written)?;
            if blocks[22] != blocks[23] && matches!(self.action, AgileMove::Improve { .. } | AgileMove::Defer { .. }) {
                blocks[24][0] = put_impl(&mut data, &b.by)?;
            }
        }

        let put_id_ast = |data: &mut Vec<u64>, blocks: &mut [Root; BLOCKS]| -> Result<(), StepError> {
            blocks[20][0] = put_ports(data, &self.terms.identity.ports)?;
            blocks[20][1] = self.terms.identity.exit;
            blocks[20][2] = put_lbls(data, &self.terms.identity.permitted)?;
            Ok(())
        };

        match self.action {
            AgileMove::Init { first, state, steward: stw, admits } => {
                let desc = self.zolean_desc.ok_or(StepError::Shape("missing zolean shard descriptor"))?;
                blocks[1][3] = 0;
                put_id_ast(&mut data, &mut blocks)?;
                blocks[18][1] = put_impl(&mut data, first)?;
                blocks[19][0] = put_dag(&mut data, desc, admits)?;
                let mut tapes = vec![state.clone()];
                tapes.resize(8, vec![]);
                blocks[19][2] = put_tapes(&mut data, &tapes);
                blocks[18][3] = put(&mut data, [ZERO, ZERO, *stw].into_iter().flatten());
            }
            AgileMove::Fund { bounty } => {
                blocks[1][3] = 1;
                blocks[9][2] = *bounty;
            }
            AgileMove::Deposit { amounts } => {
                blocks[1][3] = 2;
                blocks[9][2] = amounts[0];
                blocks[9][3] = amounts[1];
            }
            AgileMove::Step { inn, out, swept, new_root, proof, vm_sigs, steward_sig, .. } => {
                let b = self.before.ok_or(StepError::Refused)?;
                blocks[1][3] = 3;
                blocks[16] = [inn[0], inn[1], out[0], out[1]];
                blocks[17][0] = swept[0];
                blocks[17][1] = swept[1];
                let ctx = step_context(p.inst, p.tx, p.key, p.nonce, p.slot, g0, g1, before_com, after_com);
                let dig = step_dig(ctx, cur_root, *new_root, *inn, *out);
                let tapes = build_tapes(b.written.rounds, [cur_root, *new_root, ctx], *inn, *out, dig, proof);
                blocks[19][2] = put_tapes(&mut data, &tapes);
                let mut rec = HintRecorder { tapes: &tapes, sigs: vm_sigs, hints: vec![] };
                let mut regs = Vec::new();
                rec.eval_code(&mut data, &mut regs, &b.written.code)?;
                blocks[19][3] = put(&mut data, rec.hints.into_iter().flatten());
                if let Some(sig) = steward_sig {
                    blocks[20][3] = put_holder_sig(&mut data, sig);
                }
            }
            AgileMove::Replace { next, mig, new_root, proof, vm_sigs, admits, carries, holder_sig } => {
                let desc = self.zolean_desc.ok_or(StepError::Shape("missing zolean shard descriptor"))?;
                blocks[1][3] = 4;
                put_id_ast(&mut data, &mut blocks)?;
                blocks[18][1] = put_impl(&mut data, next)?;
                blocks[18][2] = put_mig(&mut data, mig)?;
                blocks[19][0] = put_dag(&mut data, desc, admits)?;
                blocks[19][1] = put_dag(&mut data, desc, carries)?;
                blocks[20][3] = put_holder_sig(&mut data, holder_sig);
                let ctx = step_context(p.inst, p.tx, p.key, p.nonce, p.slot, 0, 0, before_com, after_com);
                let tapes = build_tapes(mig.rounds, [cur_root, *new_root, ctx], [0, 0], [0, 0], ZERO, proof);
                blocks[19][2] = put_tapes(&mut data, &tapes);
                let mut rec = HintRecorder { tapes: &tapes, sigs: vm_sigs, hints: vec![] };
                let mut regs = Vec::new();
                rec.eval_code(&mut data, &mut regs, &mig.code)?;
                blocks[19][3] = put(&mut data, rec.hints.into_iter().flatten());
            }
            AgileMove::Improve { next, trans, old_state, new_state, admits, same, .. } => {
                let desc = self.zolean_desc.ok_or(StepError::Shape("missing zolean shard descriptor"))?;
                blocks[1][3] = 5;
                put_id_ast(&mut data, &mut blocks)?;
                blocks[18][1] = put_impl(&mut data, next)?;
                blocks[18][2] = put_translation(&mut data, trans)?;
                blocks[19][0] = put_dag(&mut data, desc, admits)?;
                blocks[19][1] = put_dag(&mut data, desc, same)?;
                let mut old_t = vec![old_state.clone()];
                old_t.resize(8, vec![]);
                blocks[19][2] = put_tapes(&mut data, &old_t);
                let mut new_t = vec![new_state.clone()];
                new_t.resize(8, vec![]);
                blocks[18][3] = put_tapes(&mut data, &new_t);
            }
            AgileMove::Defer { next, trans, mig, admits, same, carries } => {
                let desc = self.zolean_desc.ok_or(StepError::Shape("missing zolean shard descriptor"))?;
                blocks[1][3] = 6;
                put_id_ast(&mut data, &mut blocks)?;
                blocks[18][1] = put_impl(&mut data, next)?;
                blocks[18][2] = put_translation(&mut data, trans)?;
                blocks[18][3] = put_mig(&mut data, mig)?;
                blocks[19][0] = put_dag(&mut data, desc, admits)?;
                blocks[19][1] = put_dag(&mut data, desc, same)?;
                blocks[19][2] = put_dag(&mut data, desc, carries)?;
            }
        }

        data[4..4 + 4 * blocks.len()].copy_from_slice(blocks.as_flattened());
        data.resize(data.len().next_multiple_of(4), 0);
        Ok(data)
    }

    pub fn run(&self) -> Result<(AgileHeld, [i64; 2], SemExecution), StepError> {
        let (after, [g0, g1]) = self.outcome()?;
        let before = match self.before {
            Some(b) => b.commitment()?,
            None => ZERO,
        };
        let exec = agile_book().execute_with_args(ENTRY, 0, 0, &self.terms.hash()?, FUEL, before, self.heap()?)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        let outs = [&[0, g0 as u64, g1 as u64][..], &self.place.outs()].concat();
        if exec.statement.settled_root != after.commitment()? || exec.statement.outs != outs {
            return Err(StepError::Shape("agile book statement mismatch"));
        }
        Ok((after, [g0, g1], exec))
    }

    pub fn shape(&self) -> &'static str {
        if matches!(self.action, AgileMove::Init { .. } | AgileMove::Replace { .. } | AgileMove::Improve { .. } | AgileMove::Defer { .. }) {
            UPGRADE_SHAPE
        } else {
            STEP_SHAPE
        }
    }

    pub fn prove(&self, entropy: [u8; 32]) -> Result<(AgileHeld, [i64; 2], LastWireProof), StepError> {
        let (after, gains, exec) = self.run()?;
        let (room, opening) = room(self.shape());
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("agile move exceeds proof room"));
        }
        Ok((after, gains, LastWireProof::of(agile_book(), exec, opening, &room, entropy)?))
    }

    pub fn show(&self, shapes: &[Descriptor; 2], entropy: [u8; 32]) -> Result<(AgileHeld, [i64; 2], ProvenLeg), StepError> {
        let (after, gains, proof) = self.prove(entropy)?;
        let shape = shapes[usize::from(self.shape() == UPGRADE_SHAPE)].clone();
        Ok((
            after,
            gains,
            ProvenLeg { key: self.terms.key([shapes[0].digest(), shapes[1].digest()])?, shape, proof },
        ))
    }
}

/// Room for transparent `zkLeanSemBook` shard proofs (`zolean-agile-shard`): what the largest certificate of the agile cones takes, a region at a time, up to a power of two.
/// `all_agile_zolean_shards_fit_room` prints what they take and refuses a room that one of them does not fit.
pub fn zolean_shard_room() -> (SemTileCounts, LastOpening) {
    let mut activations = vec![
        1,       // R_0 root
        1 << 11, // R_1 merkle_climb
        1 << 8,  // R_2 merkle_open
        1 << 4,  // R_3 bus_port_chain
        1 << 17, // R_4 check_table
        1 << 8,  // R_5 check_lvl
        1 << 10, // R_6 check_expr_leaf
        1 << 16, // R_7 check_expr_node
        20_480,  // R_8 cite_ctx
        1 << 16, // R_9 eq_struct
        1 << 17, // R_10 cong_subst_app
        1 << 15, // R_11 bind_iota
        1 << 19, // R_12 open_ent
        1 << 19, // R_13 prem
    ];
    activations.resize(zklean_semvm_program().regions().len(), 0);
    // R_24 port_tree when shard has bus ports
    if activations.len() > 24 {
        activations[24] = 1 << 4;
    }
    (SemTileCounts { activations, arena_words: 1 << 23, hash_ops: 1 << 17 }, FOLD_OPENING)
}

/// The most certificates that one move brings: a deferral's, one of the admission, five of the equivalence and one of the change of layout.
const UPGRADE_CHILDREN: usize = 7;
/// The lanes of the regions 0 to 8 for one proof of the shape [`ZOLEAN_SHARD_SHAPE`]. The full lifecycle's test prints what each move takes.
const CHILD: [usize; 9] = [1, 16_128, 1_280, 4_288, 11, 24_448, 99_328, 1_152, 4];

/// Products of 256-bit words and of 64-bit words in one move. Each lane of these ties every product's words to the multiplier, which whoever checks the proof reads, so there are few.
const PRODUCTS: (usize, usize) = (8, 64);

/// Room sizes for `[agile-step, agile-upgrade]`.
pub fn room(shape: &str) -> (SemTileCounts, LastOpening) {
    if shape == UPGRADE_SHAPE {
        let mut a = vec![0; 22];
        // The verifier of children (0..8), as [`super::fold::fold_room`] has it for two.
        a[..9].copy_from_slice(&CHILD.map(|n| n * UPGRADE_CHILDREN));
        // Sig + climb (holder signature on Replace)
        a[9] = 32;
        a[10] = 64;
        // AST + Bits + Nat + Interpreter + DAG
        a[11] = 1_024;
        a[12] = 512;
        a[13] = 2_048;
        a[14] = 256;
        a[15] = 128;
        a[16] = 128;
        a[17] = 64;
        a[18] = 16;
        a[19] = 1;
        (a[20], a[21]) = PRODUCTS;
        (SemTileCounts { activations: a, arena_words: 10 << 20, hash_ops: 1 << 15 }, FOLD_OPENING)
    } else {
        let mut a = vec![0; 22];
        a[9] = 32;
        a[10] = 64;
        a[11] = 256;
        a[12] = 256;
        a[13] = 512;
        a[14] = 512;
        a[15] = 256;
        a[16] = 128;
        a[19] = 1;
        (a[20], a[21]) = PRODUCTS;
        (SemTileCounts { activations: a, arena_words: 1 << 18, hash_ops: 1 << 13 }, FOLD_OPENING)
    }
}

/* ------------------------- Sharded .zolean compiler & shape recording ------------------------- */

struct ShardSpec {
    id: &'static str,
    decl: &'static str,
    imports: &'static [&'static str],
    export: bool,
}

/// The certificates' theorems, each in one proof with whatever it needs that is not imported. A theorem is a proof of its own where two do not fit
/// [`zolean_shard_room`] together, since every proof is one more that an upgrade checks ([`UPGRADE_CHILDREN`]).
const SHARDS: &[ShardSpec] = &[
    ShardSpec { id: "direct", decl: "PanZk.ZkLean.AgileVerifier.Export.direct", imports: &[], export: false },
    ShardSpec { id: "tree_admitted", decl: "PanZk.ZkLean.AgileVerifier.Proofs.tree_admitted", imports: &[], export: true },
    ShardSpec { id: "tree", decl: "PanZk.ZkLean.AgileVerifier.Export.tree", imports: &[], export: false },
    ShardSpec { id: "fold_sound", decl: "PanZk.ZkLean.AgileVerifier.Proofs.fold_sound", imports: &[], export: true },
    ShardSpec { id: "fold", decl: "PanZk.ZkLean.AgileVerifier.Export.fold", imports: &["tree_admitted", "fold_sound"], export: false },
    ShardSpec { id: "migrate_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.migrate_a_b", imports: &[], export: false },
    ShardSpec { id: "migrate_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.migrate_b_a", imports: &[], export: false },
    ShardSpec { id: "migrate_same", decl: "PanZk.ZkLean.AgileVerifier.Export.migrate_same", imports: &[], export: false },
    ShardSpec { id: "binding_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.binding_a_b", imports: &[], export: true },
    ShardSpec { id: "follows_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.follows_a_b", imports: &["binding_a_b"], export: true },
    ShardSpec { id: "binding_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.binding_b_a", imports: &[], export: true },
    ShardSpec { id: "follows_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.follows_b_a", imports: &["binding_b_a"], export: true },
    ShardSpec { id: "pareto_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.pareto_a_b", imports: &["follows_a_b", "follows_b_a"], export: false },
    ShardSpec { id: "pareto_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.pareto_b_a", imports: &["follows_b_a", "follows_a_b"], export: false },
];

fn shard_spec(id: &str) -> Result<&'static ShardSpec, String> {
    SHARDS.iter().find(|s| s.id == id).ok_or_else(|| format!("unknown agile shard '{id}'"))
}

fn shard_salt(export_digest: &[u8], shard_id: &str) -> [u64; 4] {
    let d = digest50_framed(b"panzk/agile-shard-salt/v1", &[export_digest, shard_id.as_bytes()]);
    let w = |i: usize| u64::from_le_bytes(d[8 * i..8 * (i + 1)].try_into().expect("8 bytes"));
    [w(0), w(1), w(2), w(3)]
}

fn shard_cone(target_id: &str) -> Result<Vec<&'static ShardSpec>, String> {
    fn visit(id: &str, seen: &mut std::collections::BTreeSet<&'static str>, out: &mut Vec<&'static ShardSpec>) -> Result<(), String> {
        let spec = shard_spec(id)?;
        if !seen.insert(spec.id) {
            return Ok(());
        }
        for &imp in spec.imports {
            visit(imp, seen, out)?;
        }
        out.push(spec);
        Ok(())
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    visit(target_id, &mut seen, &mut out)?;
    Ok(out)
}

/// Compile the topological shard cone for `target_id` (e.g. `"direct"`, `"tree"`, `"fold"`,
/// `"migrate_same"`, `"pareto_a_b"`) from `zklean_agile_proofs.export` in `dir`, naming `finder`
/// in `pareto_*` goals.
pub fn compile_agile_shard_witnesses(
    dir: &Path,
    target_id: &str,
    finder: &[u8; 32],
) -> Result<(HolographicEnv, Vec<ZoleanWitness>), String> {
    let read = |name: &str| {
        std::fs::read_to_string(dir.join(name))
            .map_err(|e| format!("{}/{name}: {e}", dir.display()))
    };
    let face = ZkLeanFace::parse(&read("zklean_agile.zlface")?).map_err(|e| format!("{e:?}"))?;
    let env = face.genesis_env("agile", &std::collections::BTreeSet::new()).map_err(|e| format!("{e:?}"))?;
    let src = read("zklean_agile_proofs.export")?;
    let digest = digest50_framed(b"panzk/agile-export/v1", &[src.as_bytes()]);
    let mut file = LeanExportFile::parse(&src).map_err(|e| format!("{e:?}"))?;
    let export_env = HolographicExportEnv::from_zlface_and_export(&env, &read("zklean_agile.zlnames")?, &file)
        .map_err(|e| format!("{e:?}"))?;
    for spec in SHARDS.iter().filter(|s| s.id.starts_with("pareto")) {
        name_theorem(&mut file, spec.decl, finder)?;
    }
    let cone = shard_cone(target_id)?;
    let mut witnesses = Vec::with_capacity(cone.len());
    for spec in cone {
        let imports: Vec<(&str, [u64; 4])> = spec
            .imports
            .iter()
            .map(|&id| Ok((shard_spec(id)?.decl, shard_salt(&digest, id))))
            .collect::<Result<_, String>>()?;
        let salt = spec.export.then(|| shard_salt(&digest, spec.id));
        let named = format!("{}.named", spec.decl);
        let decl = if file.find_decl(&named).is_some() { &named } else { spec.decl };
        let wit = ZoleanDerivationCompiler::compile_sharded_theorem(&export_env, &file, decl, &imports, salt, true)
            .map_err(|e| format!("compile agile shard {}: {e:?}", spec.id))?
            .witness;
        witnesses.push(wit);
    }
    Ok((env, witnesses))
}

/// Record the transparent `zolean-agile-shard` shape files for `panzk-verifier-emit`.
pub fn shape_files_zolean_shard(dir: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let (env, wits) = compile_agile_shard_witnesses(dir, "migrate_same", &[0u8; 32])?;
    let (r, opening) = zolean_shard_room();
    let dag = ZoleanShardDag::prove(&env, &wits, &r, opening, [0; 32]).map_err(|e| format!("{e:?}"))?;
    dag.shards[0].proof.files().map_err(|e| format!("{e:?}"))
}

/// Record the `[agile-step, agile-upgrade]` shape files for `panzk-verifier-emit`.
pub fn shape_files(shape: &str, dir: &Path) -> Result<Vec<(&'static str, String)>, String> {
    use crate::solana_squared::agile::{chain, wallet};
    let why = |e: StepError| format!("{e:?}");
    let zdesc = Descriptor::from_bytes(
        &std::fs::read(dir.join("sem_vm/verifier").join(ZOLEAN_SHARD_SHAPE).join("verifier.desc"))
            .map_err(|e| format!("zolean-agile-shard verifier.desc: {e}"))?,
    )
    .map_err(|e| format!("{e:?}"))?;
    let (env, wits) = compile_agile_shard_witnesses(dir, "direct", &[0u8; 32])?;
    let terms = AgileTerms {
        identity: wallet(),
        asset1: 1,
        committed: false,
        reward: 1_000_000,
        number: 0,
        statement: Statement::of(&env),
        zolean_shard_shape: zdesc.digest(),
    };
    let holder = super::Keys::new([0x61; 32]);
    let state = vec![ZERO, ZERO, holder.vk()];
    let first = chain();
    let place = Place { tx: [1; 4], nonce: 0, slot: 1, key: [2; 4], inst: [3; 4] };
    if shape == UPGRADE_SHAPE {
        let (zr, zo) = zolean_shard_room();
        let admits = ZoleanShardDag::prove(&env, &wits, &zr, zo, [1; 32]).map_err(why)?;
        let action = AgileMove::Init { first, state, steward: holder.vk(), admits };
        let (_, _, proof) = AgileLeg {
            terms: &terms,
            before: None,
            action: &action,
            place: &place,
            vk: [4; 4],
            with: None,
            zolean_desc: Some(&zdesc),
        }
        .prove([0; 32])
        .map_err(why)?;
        proof.files().map_err(|e| format!("{e:?}"))
    } else {
        let root = eval_pure_tm(&state, &first.com).map_err(why)?;
        let before = AgileHeld { by: first.clone(), written: first, root, bounty: 0, inbox: [0, 0], steward: holder.vk() };
        let action = AgileMove::Fund { bounty: 10_000_000 };
        let (_, _, proof) = AgileLeg {
            terms: &terms,
            before: Some(&before),
            action: &action,
            place: &place,
            vk: [4; 4],
            with: None,
            zolean_desc: None,
        }
        .prove([0; 32])
        .map_err(why)?;
        proof.files().map_err(|e| format!("{e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::agile::{chain, fold, tree, wallet};

    fn artifacts() -> std::path::PathBuf {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts").into()
    }

    /// Execute `Fund`, `Deposit`, and `Step` across `chain`, `tree`, and 2-round `fold`
    /// inside `solana_squared_agile`, verifying negative controls (wrong recipient, missing
    /// steward signature on `Committed`, bad balance conservation) all fail execution.
    #[test]
    fn agile_book_executes_chain_tree_and_two_round_fold_with_controls() {
        let dir = artifacts();
        let face = ZkLeanFace::parse(&std::fs::read_to_string(dir.join("zklean_agile.zlface")).unwrap()).unwrap();
        let env = face.genesis_env("agile", &std::collections::BTreeSet::new()).unwrap();
        let holder = super::super::Keys::new([0x61; 32]);
        let inst = [0xAA; 4];
        let me = [0xBB; 4];
        let vk = [0xCC; 4];
        let place = |tx, nonce, slot| Place { tx, nonce, slot, key: me, inst };

        for committed in [false, true] {
            let terms = AgileTerms {
                identity: wallet(),
                asset1: 1,
                committed,
                reward: 1_000_000,
                number: u64::from(committed),
                statement: Statement::of(&env),
                zolean_shard_shape: [7; 4],
            };
            for (name, im, is_tree) in [("chain", chain(), false), ("tree", tree(), true), ("fold", fold(), true)] {
                let lay = |b0: u64, b1: u64| {
                    if is_tree {
                        vec![holder.vk(), [b0, 0, 0, 0], [b1, 0, 0, 0]]
                    } else {
                        vec![[b0, 0, 0, 0], [b1, 0, 0, 0], holder.vk()]
                    }
                };
                let s0 = lay(0, 0);
                let r0 = eval_pure_tm(&s0, &im.com).unwrap();
                let mut held = AgileHeld { by: im.clone(), written: im.clone(), root: r0, bounty: 0, inbox: [0, 0], steward: holder.vk() };

                // 1. Fund bounty
                let act = AgileMove::Fund { bounty: 10_000_000 };
                let (h1, g1, _) = AgileLeg {
                    terms: &terms, before: Some(&held), action: &act, place: &place([1; 4], 0, 1),
                    vk, with: None, zolean_desc: None,
                }.run().unwrap_or_else(|e| panic!("{name} committed={committed} Fund: {e:?}"));
                assert_eq!((h1.bounty, g1), (10_000_000, [10_000_000, 0]));
                held = h1;

                // 2. Deposit into inbox (root unchanged!)
                let act = AgileMove::Deposit { amounts: [50_000, 0] };
                let (h2, g2, _) = AgileLeg {
                    terms: &terms, before: Some(&held), action: &act, place: &place([2; 4], 1, 2),
                    vk, with: None, zolean_desc: None,
                }.run().unwrap_or_else(|e| panic!("{name} committed={committed} Deposit: {e:?}"));
                assert_eq!((h2.root, h2.inbox, g2), (r0, [50_000, 0], [50_000, 0]));
                held = h2;

                // 3. Step: sweep 50_000 from inbox and withdraw 20_000 (signed by holder via one-time key!)
                let s1 = lay(30_000, 0);
                let r1 = eval_pure_tm(&s1, &im.com).unwrap();
                let tx = [3; 4];
                let after_expected = AgileHeld { root: r1, inbox: [0, 0], ..held.clone() };
                let ctx = step_context(inst, tx, me, 2, 3, -20_000, 0, held.commitment().unwrap(), after_expected.commitment().unwrap());
                let dig = step_dig(ctx, r0, r1, [50_000, 0], [20_000, 0]);
                let sig_vm = OneTimeWitness { nonce: 0, sig: holder.sign(0, &dig).unwrap() };
                let steward_sig = committed.then(|| OneTimeWitness { nonce: 1, sig: holder.sign(1, &ctx).unwrap() });
                let msg0 = vec![[0, 0, 0, 0], [0, 0, 0, 0], holder.vk(), [30_000, 0, 0, 0], [0, 0, 0, 0], holder.vk(), [0, 0, 0, 0], ZERO];
                let proof = if im.rounds == 2 { vec![msg0, vec![], vec![]] } else { vec![msg0] };
                let step = AgileMove::Step {
                    inn: [50_000, 0], out: [20_000, 0], swept: [50_000, 0],
                    new_root: r1, new_steward: holder.vk(),
                    proof: proof.clone(),
                    vm_sigs: vec![(holder.vk(), dig, sig_vm.clone())],
                    steward_sig: steward_sig.clone(),
                };
                let (h3, g3, _) = AgileLeg {
                    terms: &terms, before: Some(&held), action: &step, place: &place(tx, 2, 3),
                    vk, with: None, zolean_desc: None,
                }.run().unwrap_or_else(|e| panic!("{name} committed={committed} Step: {e:?}"));
                assert_eq!((h3.root, h3.inbox, g3), (r1, [0, 0], [-20_000, 0]));

                // Negative control 1: changing `tx` (different recipient) must be refused!
                assert!(AgileLeg {
                    terms: &terms, before: Some(&held), action: &step, place: &place([0xBA; 4], 2, 3),
                    vk, with: None, zolean_desc: None,
                }.run().is_err(), "{name}: signature for one tx must not authorize another");

                // Negative control 2: inflating balance (30_001 instead of 30_000) must be refused!
                let bad_s = lay(30_001, 0);
                let bad_r = eval_pure_tm(&bad_s, &im.com).unwrap();
                let bad_after = AgileHeld { root: bad_r, inbox: [0, 0], ..held.clone() };
                let bad_ctx = step_context(inst, tx, me, 2, 3, -20_000, 0, held.commitment().unwrap(), bad_after.commitment().unwrap());
                let bad_dig = step_dig(bad_ctx, r0, bad_r, [50_000, 0], [20_000, 0]);
                let bad_sig = OneTimeWitness { nonce: 2, sig: holder.sign(2, &bad_dig).unwrap() };
                let bad_msg0 = vec![[0, 0, 0, 0], [0, 0, 0, 0], holder.vk(), [30_001, 0, 0, 0], [0, 0, 0, 0], holder.vk(), [2, 0, 0, 0], ZERO];
                let bad_step = AgileMove::Step {
                    inn: [50_000, 0], out: [20_000, 0], swept: [50_000, 0],
                    new_root: bad_r, new_steward: holder.vk(),
                    proof: if im.rounds == 2 { vec![bad_msg0, vec![], vec![]] } else { vec![bad_msg0] },
                    vm_sigs: vec![(holder.vk(), bad_dig, bad_sig)],
                    steward_sig: committed.then(|| OneTimeWitness { nonce: 3, sig: holder.sign(3, &bad_ctx).unwrap() }),
                };
                assert!(AgileLeg {
                    terms: &terms, before: Some(&held), action: &bad_step, place: &place(tx, 2, 3),
                    vk, with: None, zolean_desc: None,
                }.run().is_err(), "{name}: inflated balance must be refused");
                // Negative control 3 (Opened): attempting a `stays` Step that mutates `steward`
                // without the existing steward's signature must be refused!
                if !committed {
                    let attacker = super::super::Keys::new([0x99; 32]);
                    let stay_msg0 = vec![[0, 0, 0, 0], [0, 0, 0, 0], holder.vk(), [0, 0, 0, 0], [0, 0, 0, 0], holder.vk(), ZERO, ZERO];
                    let hijack = AgileMove::Step {
                        inn: [0, 0], out: [0, 0], swept: [0, 0],
                        new_root: r0, new_steward: attacker.vk(),
                        proof: if im.rounds == 2 { vec![stay_msg0, vec![], vec![]] } else { vec![stay_msg0] },
                        vm_sigs: vec![],
                        steward_sig: None,
                    };
                    assert!(AgileLeg {
                        terms: &terms, before: Some(&held), action: &hijack, place: &place([0xDE; 4], 2, 3),
                        vk, with: None, zolean_desc: None,
                    }.run().is_err(), "{name}: Opened Step mutating steward without steward sig must be refused");
                }
            }
        }
    }

    #[test]
    fn ports_link_only_to_previous_shards() {
        let export = ZoleanBusWitness {
            direction: BusPortDir::Export, schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: [1, 2, 3, 4], salt: [5, 6, 7, 8],
        };
        let other = ZoleanBusWitness { salt: [9; 4], ..export.clone() };
        let import = |p: &ZoleanBusWitness| ZoleanBusWitness { direction: BusPortDir::ImportHyp, ..p.clone() };
        let plan = |xs: &[&[ZoleanBusWitness]]| link_ports(xs.iter().copied());
        assert!(plan(&[]).is_err());
        assert!(plan(&[&[]]).is_ok());
        assert!(plan(&[&[], &[]]).is_err());
        assert!(plan(&[&[export.clone(), import(&export)]]).is_err());
        assert!(plan(&[&[export.clone(), export.clone()]]).is_err());
        assert!(plan(&[&[export.clone()], &[export.clone()]]).is_err());
        assert!(plan(&[&[export.clone()], &[import(&other)]]).is_err());
        assert!(plan(&[&[ZoleanBusWitness { schema: 7, ..export.clone() }]]).is_err());
        let linked = plan(&[&[export.clone()], &[other.clone(), import(&export)], &[import(&other), import(&other)]]).unwrap();
        assert_eq!(linked.shards[1][1][12], 0);
        assert_eq!(linked.shards[2][0][12], 1);
        assert_eq!(linked.shards[2][1][12], 1);
        let [a,b,c,d,e,f] = digest48_to_words(&other.commit48());
        assert_eq!(linked.exports[1], [other.schema,e,f,0,a,b,c,d]);
        assert_eq!(linked.shards[2][1], [3,other.schema,e,f,1,2,3,4,9,9,9,9,1,0,0,0]);
    }

    /// Compile and execute every shard of the agile `.zolean` cones (`direct`, `tree`, `fold`,
    /// `migrate_same`, `pareto_a_b`, `pareto_b_a`, `migrate_a_b`, `migrate_b_a`) against
    /// `zklean_semvm_program()`, asserting all fit `zolean_shard_room()`.
    #[test]
    fn all_agile_zolean_shards_fit_room() {
        let dir = artifacts();
        let (room, _) = zolean_shard_room();
        let finder = [0x42u8; 32];
        let mut max_acts = vec![0usize; room.activations.len()];
        let mut max_arena = 0usize;
        let mut max_hash = 0usize;
        let mut over = Vec::new();
        for target in ["direct", "tree", "fold", "migrate_same", "migrate_a_b", "migrate_b_a", "pareto_a_b", "pareto_b_a"] {
            let (env, wits) = compile_agile_shard_witnesses(&dir, target, &finder)
                .unwrap_or_else(|e| panic!("compile {target}: {e}"));
            link_ports(wits.iter().map(|w| w.bus_ports.as_slice())).unwrap_or_else(|e| panic!("link {target}: {e:?}"));
            for (i, wit) in wits.iter().enumerate() {
                let (exec, _) = wit.execute(&env)
                    .unwrap_or_else(|e| panic!("execute {target}[{i}]: {e:?}"));
                let c = SemTileCounts::of(&exec);
                for (m, &v) in max_acts.iter_mut().zip(&c.activations) {
                    *m = (*m).max(v);
                }
                max_arena = max_arena.max(c.arena_words);
                max_hash = max_hash.max(c.hash_ops);
                if !c.fits(&room) {
                    over.push(format!("{target}[{i}] acts={:?} arena={} hash={}", c.activations, c.arena_words, c.hash_ops));
                }
            }
        }
        let most = format!(
            "most:  acts={max_acts:?} arena={max_arena} hash={max_hash}\nroom:  acts={:?} arena={} hash={}",
            room.activations, room.arena_words, room.hash_ops,
        );
        eprintln!("{most}");
        assert!(over.is_empty(), "certificates larger than zolean_shard_room:\n{}\n{most}", over.join("\n"));
    }

    /// The installed shapes of the account's two proofs and of a certificate's, and an account whose holder has a one-time key.
    struct Stage {
        dir: std::path::PathBuf,
        shapes: [Descriptor; 2],
        zdesc: Descriptor,
        holder: super::super::Keys,
    }

    const INST: Root = [0xAA; 4];
    const ME: Root = [0xBB; 4];

    impl Stage {
        fn new() -> Self {
            let dir = artifacts();
            let of = |name| crate::solana_squared::step::closing::descriptor(&dir.join("sem_vm/verifier"), name).unwrap_or_else(|e| panic!("{name}: {e}"));
            Stage { shapes: [of(STEP_SHAPE), of(UPGRADE_SHAPE)], zdesc: of(ZOLEAN_SHARD_SHAPE), holder: super::super::Keys::new([0x61; 32]), dir }
        }

        /// Proofs of the certificates of `target`, with `finder` in the goal of an equivalence.
        fn certified(&self, target: &str, finder: &[u8; 32], seed: u8) -> (HolographicEnv, ZoleanShardDag) {
            let (env, wits) = compile_agile_shard_witnesses(&self.dir, target, finder).unwrap_or_else(|e| panic!("compile {target}: {e}"));
            let (room, opening) = zolean_shard_room();
            let dag = ZoleanShardDag::prove(&env, &wits, &room, opening, [seed; 32]).unwrap_or_else(|e| panic!("prove {target}: {e:?}"));
            (env, dag)
        }

        fn terms(&self, env: &HolographicEnv) -> (AgileTerms, Root) {
            let terms = AgileTerms {
                identity: wallet(), asset1: 1, committed: false, reward: 1_000_000, number: 0, statement: Statement::of(env), zolean_shard_shape: self.zdesc.digest(),
            };
            let vk = terms.key([self.shapes[0].digest(), self.shapes[1].digest()]).unwrap().bound_vk();
            (terms, vk)
        }
    }

    /// Run a move, print what it takes, and hold it to the room of its proofs.
    fn measured(label: &str, leg: &AgileLeg<'_>) -> (AgileHeld, [i64; 2], SemExecution) {
        let (after, gains, exec) = leg.run().unwrap_or_else(|e| panic!("{label}: {e:?}"));
        let (counts, (room, _)) = (SemTileCounts::of(&exec), room(leg.shape()));
        eprintln!(
            "{label} ({}): fits={} acts={:?} arena={}/{} hash={}/{}",
            leg.shape(), counts.fits(&room), counts.activations, counts.arena_words, room.arena_words, counts.hash_ops, room.hash_ops,
        );
        assert!(counts.fits(&room), "{label} exceeded room {}", leg.shape());
        (after, gains, exec)
    }

    /// A stranger puts a cheaper verifier in force on six certificates and is paid out of the bounty: nobody else is by the same certificates, nor anybody by others, and a node takes the proof.
    #[test]
    fn a_stranger_improves_the_verifier_and_is_paid() {
        use super::super::claims::Claim;
        use super::super::closing::ProgramCall;
        use super::super::tx_of;
        use crate::solana_squared::agile::chain_to_tree;

        let stage = Stage::new();
        let finder_key: Root = [0xF1, 0xF2, 0xF3, 0xF4];
        let finder_bytes: [u8; 32] = std::array::from_fn(|i| finder_key[i / 8].to_le_bytes()[i % 8]);
        let (env, tree_dag) = stage.certified("tree", &[0; 32], 2);
        let (_, pareto_dag) = stage.certified("pareto_a_b", &finder_bytes, 3);
        let ((terms, vk), Stage { shapes, zdesc, holder, .. }) = (stage.terms(&env), &stage);
        let (inst, me, nonce) = (INST, ME, 2);
        let s0 = vec![ZERO, ZERO, holder.vk()];
        let held = AgileHeld { by: chain(), written: chain(), root: eval_pure_tm(&s0, &chain().com).unwrap(), bounty: 10_000_000, inbox: [0; 2], steward: holder.vk() };

        let new_state = vec![holder.vk(), ZERO, ZERO];
        let new_root = eval_pure_tm(&new_state, &tree().com).unwrap();
        let imp_act = AgileMove::Improve {
            next: tree(), trans: chain_to_tree(),
            old_state: s0.clone(), new_state: new_state.clone(), new_root,
            admits: tree_dag.clone(), same: pareto_dag.clone(),
        };
        let (imp_after, imp_gains) = AgileLeg {
            terms: &terms, before: Some(&held), action: &imp_act,
            place: &Place { tx: ZERO, nonce, slot: 3, key: me, inst },
            vk, with: Some(With { other: finder_key, first: false }), zolean_desc: Some(zdesc),
        }.outcome().unwrap();
        assert!(imp_gains[0] < 0, "Improve must pay strictly positive prize");
        let imp_salt = port_salt(me, vk, held.commitment().unwrap(), imp_after.commitment().unwrap(), nonce, Moves { lamports: imp_gains[0], asset: terms.asset1, amount: 0 });
        let imp_tx = tx_of(&imp_salt, &[], [me, finder_key].into_iter());
        let p2 = Place { tx: imp_tx, nonce, slot: 3, key: me, inst };
        let imp_leg = AgileLeg {
            terms: &terms, before: Some(&held), action: &imp_act, place: &p2,
            vk, with: Some(With { other: finder_key, first: false }), zolean_desc: Some(zdesc),
        };
        let (h2, g2, _) = measured("Improve(chain->tree)", &imp_leg);
        // Negative control: wrong finder key (`other`) trying to steal the prize must be refused!
        let thief: Root = [0x99; 4];
        let thief_tx = tx_of(&imp_salt, &[], [me, thief].into_iter());
        assert!(AgileLeg {
            terms: &terms, before: Some(&held), action: &imp_act,
            place: &Place { tx: thief_tx, nonce, slot: 3, key: me, inst },
            vk, with: Some(With { other: thief, first: false }), zolean_desc: Some(zdesc),
        }.run().is_err(), "front-runner thief must be refused by finder-named ParetoEquiv");
        // Negative control: wrong certificate (passing `tree_dag` in place of `pareto_dag`) refused!
        let bad_imp = AgileMove::Improve {
            next: tree(), trans: chain_to_tree(),
            old_state: s0, new_state, new_root,
            admits: tree_dag.clone(), same: tree_dag,
        };
        assert!(AgileLeg {
            terms: &terms, before: Some(&held), action: &bad_imp, place: &p2,
            vk, with: Some(With { other: finder_key, first: false }), zolean_desc: Some(zdesc),
        }.run().is_err(), "wrong certificate for ParetoEquiv must be refused");
        {
            let (_, _, pl) = imp_leg.show(shapes, [12; 32]).unwrap();
            let call = ProgramCall::from_node_bytes(&pl.node_bytes().unwrap()).unwrap();
            let claim = Claim::Leg {
                tx: p2.tx, key: me, commitment: h2.commitment().unwrap(),
                moves: Moves { lamports: g2[0], asset: terms.asset1, amount: g2[1] },
                before: held.commitment().unwrap(), vk, nonce, slot: 3,
            };
            call.check_node(&inst, &claim).expect("ClosingBook lane-18 check_node on Improve");
        }
    }

    /// The holder puts a dearer verifier of two rounds in force on four certificates; nobody does without the holder's signature, and a node takes the proof.
    #[test]
    fn the_holder_replaces_the_verifier() {
        use super::super::claims::Claim;
        use super::super::closing::ProgramCall;
        use crate::solana_squared::agile::stay;

        let stage = Stage::new();
        let (env, fold_dag) = stage.certified("fold", &[0; 32], 4);
        let (_, stay_dag) = stage.certified("migrate_same", &[0; 32], 5);
        let ((terms, vk), Stage { shapes, zdesc, holder, .. }) = (stage.terms(&env), &stage);
        let stranger = super::super::Keys::new([0x77; 32]);
        let (inst, me, nonce) = (INST, ME, 3);
        let state = [holder.vk(), ZERO, ZERO];
        let held = AgileHeld { by: tree(), written: tree(), root: eval_pure_tm(&state, &tree().com).unwrap(), bounty: 7_000_000, inbox: [0; 2], steward: holder.vk() };

        let rep_after = AgileHeld { by: fold(), written: fold(), root: held.root, ..held.clone() };
        let rep_tx = [13; 4];
        let rep_ctx = step_context(inst, rep_tx, me, nonce, 4, 0, 0, held.commitment().unwrap(), rep_after.commitment().unwrap());
        let rep_sig = OneTimeWitness { nonce: 10, sig: holder.sign(10, &rep_ctx).unwrap() };
        let rep_act = AgileMove::Replace {
            next: fold(), mig: stay(), new_root: held.root,
            proof: vec![vec![]], vm_sigs: vec![],
            admits: fold_dag.clone(), carries: stay_dag.clone(), holder_sig: rep_sig,
        };
        let p3 = Place { tx: rep_tx, nonce, slot: 4, key: me, inst };
        let rep_leg = AgileLeg { terms: &terms, before: Some(&held), action: &rep_act, place: &p3, vk, with: None, zolean_desc: Some(zdesc) };
        let (h3, _, _) = measured("Replace(tree->fold)", &rep_leg);
        // Negative control: stranger signing Replace must be refused!
        let bad_sig = OneTimeWitness { nonce: 10, sig: stranger.sign(10, &rep_ctx).unwrap() };
        let bad_rep = AgileMove::Replace {
            next: fold(), mig: stay(), new_root: held.root,
            proof: vec![vec![]], vm_sigs: vec![],
            admits: fold_dag, carries: stay_dag, holder_sig: bad_sig,
        };
        assert!(AgileLeg {
            terms: &terms, before: Some(&held), action: &bad_rep, place: &p3,
            vk, with: None, zolean_desc: Some(zdesc),
        }.run().is_err(), "stranger signature on Replace must be refused");
        {
            let (_, _, pl) = rep_leg.show(shapes, [13; 32]).unwrap();
            let call = ProgramCall::from_node_bytes(&pl.node_bytes().unwrap()).unwrap();
            let claim = Claim::Leg {
                tx: p3.tx, key: me, commitment: h3.commitment().unwrap(),
                moves: Moves { lamports: 0, asset: terms.asset1, amount: 0 },
                before: held.commitment().unwrap(), vk, nonce, slot: 4,
            };
            call.check_node(&inst, &claim).expect("ClosingBook lane-18 check_node on Replace");
        }
    }

    /// A stranger improves a committed account without its state. The holder steps under the verifier that the root is written for, then moves the root.
    /// It needs the emitted `zolean-agile-shard` descriptor.
    #[test]
    fn a_stranger_defers_and_the_holder_steps_then_settles() {
        use super::super::claims::Claim;
        use super::super::closing::{ProgramCall, descriptor};
        use super::super::{chain as chain_of, tx_of};
        use crate::solana_squared::agile::{chain_to_tree, steps, to_tree};

        let dir = artifacts();
        let of = |name| descriptor(&dir.join("sem_vm/verifier"), name).unwrap_or_else(|e| panic!("{name}: {e}"));
        let (shapes, zdesc) = ([of(STEP_SHAPE), of(UPGRADE_SHAPE)], of(ZOLEAN_SHARD_SHAPE));
        let finder: Root = [0xF1, 0xF2, 0xF3, 0xF4];
        let named: [u8; 32] = finder.map(u64::to_le_bytes).as_flattened().try_into().unwrap();
        let cone = |target: &str, seed: u8| {
            let (env, wits) = compile_agile_shard_witnesses(&dir, target, &named).unwrap_or_else(|e| panic!("compile {target}: {e}"));
            let (zr, zo) = zolean_shard_room();
            (ZoleanShardDag::prove(&env, &wits, &zr, zo, [seed; 32]).unwrap_or_else(|e| panic!("prove {target}: {e:?}")), env)
        };
        let [(admits, env), (same, _), (carries, _)] = std::thread::scope(|t| {
            let cone = &cone;
            [("tree", 1), ("pareto_a_b", 2), ("migrate_a_b", 3)].map(|(of, seed)| t.spawn(move || cone(of, seed))).map(|h| h.join().expect("a cone"))
        });
        let bytes = |d: &ZoleanShardDag| {
            let mut heap = vec![];
            put_dag(&mut heap, &zdesc, d).unwrap();
            let sent = d.shards.iter().map(|s| s.proof.streams().unwrap().iter().map(|v| v.len()).sum::<usize>()).sum::<usize>();
            (8 * heap.len(), 8 * sent)
        };
        eprintln!("DEFER_EVIDENCE (read, sent) admits={:?} same={:?} carries={:?}", bytes(&admits), bytes(&same), bytes(&carries));

        let holder = super::super::Keys::new([0x61; 32]);
        let (inst, me) = ([0xAA; 4], [0xBB; 4]);
        let terms = AgileTerms {
            identity: wallet(), asset1: 1, committed: true, reward: 100, number: 0,
            statement: Statement::of(&env), zolean_shard_shape: zdesc.digest(),
        };
        let vk = terms.key([shapes[0].digest(), shapes[1].digest()]).unwrap().bound_vk();
        let n = |x: u64| [x, 0, 0, 0];
        let laid = |a, b| vec![n(a), n(b), holder.vk()];
        let root_of = |s: &[Root], i: &Impl| eval_pure_tm(s, &i.com).unwrap();
        let held = AgileHeld {
            by: chain(), written: chain(), root: root_of(&laid(70, 5), &chain()), bounty: 1_000_000, inbox: [30, 0], steward: holder.vk(),
        };
        let place = |tx, nonce| Place { tx, nonce, slot: 9, key: me, inst };
        // The move paid to `to`, in the transaction that its salt names.
        let paid = |terms: &AgileTerms, before: &AgileHeld, action: &AgileMove, to: Root| {
            let with = Some(With { other: to, first: false });
            let leg = |p: &Place| AgileLeg { terms, before: Some(before), action, place: p, vk, with, zolean_desc: Some(&zdesc) }.outcome();
            let (after, gains) = leg(&place(ZERO, 0))?;
            let salt = port_salt(me, vk, before.commitment()?, after.commitment()?, 0, Moves { lamports: gains[0], asset: 1, amount: 0 });
            let p = place(tx_of(&salt, &[], [me, to].into_iter()), 0);
            AgileLeg { terms, before: Some(before), action, place: &p, vk, with, zolean_desc: Some(&zdesc) }.run()
        };
        let offer = AgileMove::Defer {
            next: tree(), trans: chain_to_tree(), mig: to_tree(), admits: admits.clone(), same: same.clone(), carries: carries.clone(),
        };

        // The replay takes only synthetic test data. Use the actual VM statement
        // and heap, including the shard headers and the pointer tables they own.
        let replay = |which: &str, result: &AgileHeld, execution: &SemExecution| {
            let Some(check) = std::env::var_os("SSQ_AGILE_DEFERRED_CHECK") else { return };
            use std::io::Write;
            let statement = execution.statement.to_bytes();
            assert_eq!(statement.len(), 36 * 8);
            let mut child = std::process::Command::new(check)
                .arg(which)
                .stdin(std::process::Stdio::piped())
                .spawn()
                .expect("start agile-deferred-replay");
            let sent = (|| -> std::io::Result<()> {
                let mut out = std::io::BufWriter::new(child.stdin.take().unwrap());
                out.write_all(&result.bounty.to_le_bytes())?;
                out.write_all(&statement)?;
                out.write_all(&(execution.arena_words.len() as u64).to_le_bytes())?;
                for word in &execution.arena_words {
                    out.write_all(&word.to_le_bytes())?;
                }
                out.flush()
            })();
            assert!(child.wait().unwrap().success(), "Lean replay of {which} deferral");
            sent.expect("complete Agile capture");
        };

        let (pending, gains, exec) = paid(&terms, &held, &offer, finder).unwrap();
        replay("direct", &pending, &exec);
        let prize = (steps(&chain().code) - steps(&tree().code)) as u64 * 100;
        assert_eq!((gains, pending.bounty), ([-(prize as i64), 0], 1_000_000 - prize));
        assert_eq!(pending, AgileHeld { by: tree(), bounty: pending.bounty, ..held.clone() });
        let (rm, _) = room(UPGRADE_SHAPE);
        let c = SemTileCounts::of(&exec);
        eprintln!("DEFER acts={:?} arena={}/{} hash={}/{}", c.activations, c.arena_words, rm.arena_words, c.hash_ops, rm.hash_ops);

        // Its proof, as a node takes it. It has the shape of every other upgrade, which `a_closing_takes_either_shape_in` closes.
        let salt = port_salt(me, vk, held.commitment().unwrap(), pending.commitment().unwrap(), 0, Moves { lamports: gains[0], asset: 1, amount: 0 });
        let p = place(tx_of(&salt, &[], [me, finder].into_iter()), 0);
        let with = Some(With { other: finder, first: false });
        let (_, _, shown) = AgileLeg { terms: &terms, before: Some(&held), action: &offer, place: &p, vk, with, zolean_desc: Some(&zdesc) }.show(&shapes, [6; 32]).unwrap();
        let sent = shown.node_bytes().unwrap();
        eprintln!("DEFER proof: {} bytes to the node", sent.len());
        let claim = |prize| Claim::Leg {
            tx: p.tx, key: me, commitment: pending.commitment().unwrap(), moves: Moves { lamports: prize, asset: 1, amount: 0 },
            before: held.commitment().unwrap(), vk, nonce: 0, slot: 9,
        };
        let call = ProgramCall::from_node_bytes(&sent).unwrap();
        call.check_node(&inst, &claim(gains[0])).unwrap();
        assert!(call.check_node(&inst, &claim(gains[0] - 1)).is_err(), "the proof is of this prize");

        // Refused: another finder, an opened account, each certificate in another's place, and no saving over the verifier in force.
        assert!(paid(&terms, &held, &offer, [0x99; 4]).is_err(), "the certificate names its finder");
        let AgileMove::Defer { next, trans, mig, .. } = offer.clone() else { unreachable!() };
        for (what, a, s, m) in [("admits", &same, &same, &carries), ("same", &admits, &admits, &carries), ("carries", &admits, &same, &admits)] {
            let bad = AgileMove::Defer { next: next.clone(), trans: trans.clone(), mig: mig.clone(), admits: a.clone(), same: s.clone(), carries: m.clone() };
            assert!(paid(&terms, &held, &bad, finder).is_err(), "{what} is checked");
        }
        assert!(paid(&AgileTerms { committed: false, ..terms.clone() }, &held, &offer, finder).is_err(), "an opened account takes Improve");
        assert!(paid(&terms, &pending, &offer, finder).is_err(), "it is paid once");

        // Over a deferral that is still pending the prize is for the steps saved since: from a tree verifier with one idle assertion to the tree verifier.
        // The certificates are again from the chain verifier, which the root is still written for.
        let idle = Impl { code: Code::Seq(Box::new(Code::Assert(Fm::Tt)), Box::new(tree().code)), ..tree() };
        let [first, between, last] = [chain(), idle.clone(), tree()].map(|i| steps(&i.code) as u64);
        assert!(first > between && between > last, "{first} {between} {last}");
        let was = AgileHeld { by: idle, bounty: held.bounty - (first - between) * 100, ..held.clone() };
        let (pending, gains, second) = paid(&terms, &was, &offer, finder).expect("a deferral over a pending one");
        replay("pending", &pending, &second);
        drop(second);
        assert_eq!(gains, [-(((between - last) * 100) as i64), 0]);
        assert_eq!(pending, AgileHeld { by: tree(), bounty: held.bounty - prize, ..held.clone() }, "both together cost what one does");

        // The holder's step from the root as it is, by the old verifier. It takes the inbox and pays 20 out.
        let (s0, s1) = (laid(70, 5), laid(80, 5));
        let root = root_of(&s1, &chain());
        let next = AgileHeld { root, inbox: [0, 0], ..pending.clone() };
        let ctx = step_context(inst, [3; 4], me, 1, 9, -20, 0, pending.commitment().unwrap(), next.commitment().unwrap());
        let dig = step_dig(ctx, pending.root, root, [30, 0], [20, 0]);
        let sign = |k, m: &Root| OneTimeWitness { nonce: k, sig: holder.sign(k, m).unwrap() };
        let msg = [&s0[..], &s1[..], &[ZERO, ZERO]].concat();
        let step = AgileMove::Step {
            inn: [30, 0], out: [20, 0], swept: [30, 0], new_root: root, new_steward: holder.vk(), proof: vec![msg],
            vm_sigs: vec![(holder.vk(), dig, sign(0, &dig))], steward_sig: Some(sign(1, &ctx)),
        };
        let plain = |before: &AgileHeld, action: &AgileMove, p: &Place, z| AgileLeg { terms: &terms, before: Some(before), action, place: p, vk, with: None, zolean_desc: z }.run();
        let (stepped, gains, _) = plain(&pending, &step, &place([3; 4], 1), None).expect("a step while a layout is pending");
        assert_eq!((&stepped, gains), (&next, [-20, 0]));
        assert_eq!((&stepped.by, &stepped.written), (&tree(), &chain()));

        // The holder moves the root to the layout of the verifier in force. All that the holder does not have is in the move that deferred it, so whoever serves the
        // account has to keep of that move: the verifier, the program of the change of layout and its translation, and two of the three certificates.
        let AgileMove::Defer { next: force, trans, mig, admits, carries, .. } = offer.clone() else { unreachable!() };
        assert_eq!(impl_book_digest(&stepped.by).unwrap(), impl_book_digest(&force).unwrap());
        let moved = trans.there.to.iter().map(|word| eval_pure_tm(&s1, word)).collect::<Result<Vec<_>, _>>().unwrap();
        assert_eq!(moved, [holder.vk(), n(80), n(5)]);
        let root = root_of(&moved, &force);
        let settled = AgileHeld { written: force.clone(), root, ..stepped.clone() };
        let ctx = step_context(inst, [4; 4], me, 2, 9, 0, 0, stepped.commitment().unwrap(), settled.commitment().unwrap());
        let settle = |by| AgileMove::Replace {
            next: force.clone(), mig: mig.clone(), new_root: root, proof: vec![s1.clone()], vm_sigs: vec![],
            admits: admits.clone(), carries: carries.clone(), holder_sig: by,
        };
        let (got, gains, _) = plain(&stepped, &settle(sign(2, &ctx)), &place([4; 4], 2), Some(&zdesc)).expect("the holder settles");
        assert_eq!((got, gains), (settled, [0, 0]));
        let other = super::super::Keys::new([0x77; 32]);
        let forged = OneTimeWitness { nonce: 2, sig: other.sign(2, &ctx).unwrap() };
        assert!(plain(&stepped, &settle(forged), &place([4; 4], 2), Some(&zdesc)).is_err(), "only the holder settles");

        // An account of the book before this one committed to one verifier, by its digest alone. No move of this book opens such a commitment.
        let terms_hash = terms.hash().unwrap();
        let fund = AgileMove::Fund { bounty: 1 };
        let heap = AgileLeg { terms: &terms, before: Some(&held), action: &fund, place: &place([5; 4], 3), vk, with: None, zolean_desc: None }.heap().unwrap();
        let opens = |pre| agile_book().execute_with_args(ENTRY, 0, 0, &terms_hash, FUEL, pre, heap.clone()).unwrap().statement.outcome == SemOutcome::Ok;
        let old = chain_of(&[impl_book_digest(&chain()).unwrap(), held.root, [held.bounty, held.inbox[0], held.inbox[1], 0], held.steward]);
        assert!(opens(held.commitment().unwrap()) && !opens(old), "an old commitment is not read anew");
        assert!(c.fits(&rm), "a deferral exceeds the room of {UPGRADE_SHAPE}: {:?}", rm.activations);
    }

    /// A batch whose only claim is the account's leg, closed with the proof that shows it, in the room of a closing, by its maker and as the bytes that somebody sent. Proofs of one shape
    /// are of one size, so a beginning with its one certificate costs a closing what an improvement with six does.
    #[test]
    fn a_closing_takes_either_shape_in() {
        use super::super::closing::{ProgramCall, Shown, closing_book, descriptor, room as closing_room};
        use super::super::fold::Keys as FoldKeys;
        use super::super::{Auth, Batch, Keys, Ledger, StepLeg, Transaction, account, tx_of};

        let (dir, inst, me, other, salt) = (artifacts(), [0xAA; 4], [0xBB; 4], [0xCC; 4], [0xDD; 4]);
        let vdir = dir.join("sem_vm/verifier");
        let of = |name| descriptor(&vdir, name).unwrap_or_else(|e| panic!("{name}: {e}"));
        let (shapes, zdesc) = ([of(STEP_SHAPE), of(UPGRADE_SHAPE)], of(ZOLEAN_SHARD_SHAPE));
        let (env, wits) = compile_agile_shard_witnesses(&dir, "direct", &[0; 32]).unwrap();
        let (zr, zo) = zolean_shard_room();
        let admits = ZoleanShardDag::prove(&env, &wits, &zr, zo, [1; 32]).unwrap();
        let (holder, payer) = (Keys::new([0x61; 32]), Keys::new([0x62; 32]));
        let terms = AgileTerms {
            identity: wallet(), asset1: 1, committed: false, reward: 1_000_000, number: 0, statement: Statement::of(&env), zolean_shard_shape: zdesc.digest(),
        };
        let vk = terms.key([shapes[0].digest(), shapes[1].digest()]).unwrap().bound_vk();
        let state = vec![ZERO, ZERO, holder.vk()];
        let begun = AgileHeld { by: chain(), written: chain(), root: eval_pure_tm(&state, &chain().com).unwrap(), bounty: 0, inbox: [0; 2], steward: holder.vk() };
        let keys = FoldKeys::read(&vdir).unwrap();
        for (before, action, bounty) in [
            (Some(&begun), AgileMove::Fund { bounty: 5_000 }, 5_000u64),
            (None, AgileMove::Init { first: chain(), state, steward: holder.vk(), admits }, 0),
        ] {
            let held = before.map_or(ZERO, |b| b.commitment().unwrap());
            let from = Ledger::genesis(vec![(me, account(&vk, &held)), (other, account(&payer.vk(), &ZERO))], &[]).unwrap();
            let mut funded = Batch::new(inst, &from);
            funded.deposit(other, 10_000).unwrap();
            let mut b = Batch::new(inst, funded.ledger());
            let parties: &[Root] = if bounty == 0 { &[me] } else { &[me, other] };
            let place = Place { tx: tx_of(&salt, &[], parties.iter().copied()), nonce: 0, slot: b.ledger().slot, key: me, inst };
            let leg = AgileLeg { terms: &terms, before, action: &action, place: &place, vk, with: None, zolean_desc: Some(&zdesc) };
            let (after, gains, shown) = leg.show(&shapes, [7; 32]).unwrap();
            assert_eq!(gains, [bounty as i64, 0]);
            let mut legs = vec![StepLeg {
                key: me, commitment: after.commitment().unwrap(), auth: Auth::Claimed,
                moves: Moves { lamports: gains[0], asset: terms.asset1, amount: gains[1] },
            }];
            if bounty != 0 {
                let theirs = Moves::lamports(-gains[0]);
                let signature = payer.sign(0, &b.leg_digest(&place.tx, &other, &ZERO, &theirs).unwrap()).unwrap();
                legs.push(StepLeg { key: other, commitment: ZERO, moves: theirs, auth: Auth::Signed(signature) });
            }
            b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
            let [claim] = b.claims() else { panic!("one claim") };
            let claim = claim.clone();
            let bytes = shown.node_bytes().unwrap();
            println!("{}: {} bytes to the node", leg.shape(), bytes.len());
            let call = ProgramCall::from_node_bytes(&bytes).unwrap();
            assert!(call.node_bytes() == bytes && call.requires_first());
            call.check_node(&inst, &claim).unwrap();
            // The names of both shapes, the tag, the place of this one, and then its streams and nothing more.
            let front = 16 + 64;
            let refused = |b: &[u8]| ProgramCall::from_node_bytes(b).and_then(|c| c.check_node(&inst, &claim)).is_err();
            for (what, at) in [("the shape's place", front + 8), ("a shape's name", 16), ("an absorbed word", front + 16 + 800), ("the last word", bytes.len() - 1)] {
                let mut other = bytes.clone();
                other[at] ^= 1;
                assert!(refused(&other), "taken: {what}");
            }
            assert!(refused(&bytes[..bytes.len() - 8]) && refused(&[&bytes[..], &[0; 8]].concat()));
            let batch = b.prove_child("small", [9; 32]).unwrap().0;
            for by in [Shown::Bound(&claim, &shown), Shown::Transmitted(&claim, &call)] {
                let exec = closing_book().run(&inst, &keys, &batch, &[by]).unwrap();
                assert_eq!(exec.statement.outs[1..5], ZERO, "a claim is left");
                let counts = SemTileCounts::of(&exec);
                println!("closing: {counts:?}\n   room: {:?}", closing_room());
                assert!(counts.fits(&closing_room()), "the closing's room does not hold it");
            }
        }
    }

    /// Whether the book takes a move of an account under `code`, and whether it then counted `steps(code)` reduced to a word.
    fn counted(code: &Code) -> Option<bool> {
        let key = [5; 4];
        let by = Impl { code: code.clone(), ..chain() };
        let terms = AgileTerms {
            identity: wallet(), asset1: 1, committed: true, reward: 1, number: 0, statement: Statement { root: [7; 6], depth: 1 }, zolean_shard_shape: [8; 4],
        };
        let held = AgileHeld { by: by.clone(), written: by, root: [6; 4], bounty: 0, inbox: [0; 2], steward: key };
        let place = Place { tx: [1; 4], nonce: 0, slot: 1, key: [2; 4], inst: [3; 4] };
        let fund = AgileMove::Fund { bounty: 5 };
        let leg = AgileLeg { terms: &terms, before: Some(&held), action: &fund, place: &place, vk: [4; 4], with: None, zolean_desc: None };
        let (_, _, exec) = leg.run().ok()?;
        let n = crate::solana_squared::agile::steps(code) as u64;
        Some(exec.arena_words.chunks_exact(2).any(|cell| cell[1] == n))
    }

    /// The prize and the order of verifiers go by the count of steps, so a program of 2^64 of them or more may not pass for a short one.
    #[test]
    fn a_long_program_is_not_counted_as_a_short_one() {
        use crate::solana_squared::agile::steps;
        for code in [chain().code, tree().code, fold().code] {
            assert_eq!(counted(&code), Some(true));
        }
        let bits = |n: u64| Bits((0..64 - n.leading_zeros()).map(|i| n >> i & 1 == 1).collect());
        let again = |n, c| Code::Loop(bits(n), Box::new(c));
        // Eight loops round an assertion that always holds.
        let long = again(100, (0..7).fold(Code::Assert(Fm::Tt), |c, _| again(256, c)));
        let twice = Code::Seq(Box::new(long.clone()), Box::new(long.clone()));
        assert!(steps(&long) > 1 << 63 && steps(&long) < 1 << 64 && steps(&twice) > 1 << 64);
        println!("one: {} steps, taken {:?}; two: {} steps, as a word {}, taken {:?}", steps(&long), counted(&long), steps(&twice), steps(&twice) as u64, counted(&twice));
        assert_eq!((counted(&long), counted(&twice)), (None, None), "a count that is not the program's");
    }
}
