// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate lane 18 for the D12 two-note Shield program. Its four terms are
//! the original v5 digest. The wrapper commits to these terms and the inner
//! descriptor. A receiver can also register Shield as the first member of a BoundSet.
//! The transparent proof stays with the local closing prover.

use std::sync::OnceLock;

use sha2::{Digest, Sha256};

use super::{Claim, Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::shielded_amm::ShieldedKey;
use crate::solana_squared::step::{
    FUEL, LIMIT, Root, StepError, last_wire::{LastOpening, LastWireProof}, short,
    span::recursive::mosaic::portfolio_kv::{BoundSetRegistration, RvCfgWrapper, sdk::hash::wrap_terms},
};
use crate::verifier_machine::Descriptor;

pub const SHAPE: &str = "pool5_shield_leg";
pub const SHAPE_NAME: Root = [7772452073725727521, 11941383739845023391, 2033270954755082473, 11826479140341447295];
const BOOK_SHA256: [u8; 32] = [
    0xea, 0xff, 0xf6, 0x7e, 0xdb, 0xe8, 0x80, 0x00, 0xbe, 0x67, 0xf9, 0x62, 0xaa, 0xf3, 0x96, 0x7c,
    0x0c, 0x02, 0xc8, 0x18, 0xbf, 0xe3, 0x40, 0xaa, 0x5e, 0x17, 0x1d, 0x60, 0x9b, 0x0d, 0x2e, 0x2e,
];
const INPUT: usize = 2 * 841;

/// One straight-line region. The fixed private input and the return spine
/// (including the aligned digest) occupy the same room even at anchor rollover.
pub fn room() -> SemTileCounts {
    SemTileCounts { activations: vec![1], arena_words: 1724, hash_ops: 4 }
}

/// Load the emitted book independently of the proof and the recorder's output.
pub fn program(bytes: &[u8]) -> Result<&'static SemVmProgram, String> {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    if bytes.len() != 1_093_558 || <[u8; 32]>::from(Sha256::digest(bytes)) != BOOK_SHA256 {
        return Err("different Pool5Shield program".into());
    }
    if let Some(book) = BOOK.get() { return Ok(book); }
    let book = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|e| format!("{e:?}"))?;
    if book.name() != SHAPE || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
        return Err("wrong Pool5Shield interface".into());
    }
    Ok(BOOK.get_or_init(|| book))
}

/// Local descriptor, decoded from the six-file recording export.
pub struct ShieldBook {
    book: &'static SemVmProgram,
    shape: Descriptor,
}

impl ShieldBook {
    pub fn load(bytes: &[u8], desc: &[u8]) -> Result<Self, String> {
        let book = program(bytes)?;
        let shape = Descriptor::from_bytes(desc).map_err(|e| format!("{e:?}"))?;
        if shape.digest() != SHAPE_NAME {
            return Err("different Pool5Shield descriptor".into());
        }
        Ok(Self { book, shape })
    }

    pub fn key(&self, key: &ShieldedKey) -> Result<ProvenKey, StepError> {
        if key.is_masp() || key.on_l1() || key.out.is_none() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        Ok(ProvenKey { shapes: vec![SHAPE_NAME], terms: short(&key.digest()), asset: key.asset })
    }

    fn frame(k: ProvenKey, inst: Root, claim: &Claim)
        -> Result<(ProvenKey, Root, Root, [u64; 17]), StepError>
    {
        let Claim::Leg { vk, before, commitment, moves, nonce, .. } = claim else {
            return Err(StepError::Refused);
        };
        if *vk != k.bound_vk() || moves.asset != k.asset || *nonce == u64::MAX
            || !(1..LIMIT as i64).contains(&moves.lamports) || !(1..LIMIT as i64).contains(&moves.amount)
        {
            return Err(StepError::Refused);
        }
        let place = Place::of(&inst, claim).ok_or(StepError::Refused)?;
        let mut outs = [0; 17];
        outs[..3].copy_from_slice(&[3, moves.lamports as u64, moves.amount as u64]);
        outs[3..].copy_from_slice(&place.outs());
        Ok((k, *before, *commitment, outs))
    }

    pub fn execute(&self, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>) -> Result<SemExecution, StepError> {
        self.execute_as(self.key(key)?, key, inst, claim, heap)
    }

    fn execute_as(&self, k: ProvenKey, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>)
        -> Result<SemExecution, StepError>
    {
        let (_, before, after, outs) = Self::frame(k, inst, claim)?;
        if heap.len() != INPUT { return Err(StepError::Refused); }
        let run = self.book.execute_with_args(0, 0, 0, &short(&key.digest()), FUEL, before, heap)?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != after || s.outs != outs || !SemTileCounts::of(&run).fits(&room()) {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    pub fn prove(&self, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>, seed: [u8; 32])
        -> Result<ProvenLeg, StepError>
    {
        let run = self.execute(key, inst, claim, heap)?;
        let proof = LastWireProof::of(self.book, run, LastOpening::ROOM, &room(), seed)?;
        Ok(ProvenLeg { key: self.key(key)?, shape: self.shape.clone(), proof })
    }

    /// Check against the receiver's own v5 key and the actual Step claim.
    /// A sender checks the asset and the entire first member before
    /// signing. The receiver pins the outer descriptor at registration.
    pub fn set_key(&self, key: &ShieldedKey, set: &BoundSetRegistration<'_>) -> Result<ProvenKey, StepError> {
        let raw = self.key(key)?;
        let first = set.member(0).ok_or(StepError::Refused)?;
        if set.key().asset != raw.asset || first.name != SHAPE_NAME || first.entry != 0 || first.args != raw.terms {
            return Err(StepError::Refused);
        }
        Ok(set.key().clone())
    }

    pub fn execute_set(&self, set: &BoundSetRegistration<'_>, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>)
        -> Result<SemExecution, StepError>
    {
        self.execute_as(self.set_key(key, set)?, key, inst, claim, heap)
    }

    pub fn prove_set(&self, set: &BoundSetRegistration<'_>, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>, seed: [u8; 32])
        -> Result<ProvenLeg, StepError>
    {
        let run = self.execute_set(set, key, inst, claim, heap)?;
        let inner_seed = blake3::derive_key("ssq BoundSet Shield inner proof v1", &seed);
        let inner = LastWireProof::of(self.book, run, LastOpening::ROOM, &room(), inner_seed)?;
        set.wrap_leg(&inst, claim, 0, &inner, seed)
    }

    /// The proof supplies neither the program, the shape list nor the room.
    pub fn verify(&self, key: &ShieldedKey, inst: Root, claim: &Claim, leg: &ProvenLeg) -> Result<(), StepError> {
        self.verify_as(self.key(key)?, inst, claim, leg, 0, &room())
    }

    fn verify_as(&self, k: ProvenKey, inst: Root, claim: &Claim, leg: &ProvenLeg, entry: u64, counts: &SemTileCounts)
        -> Result<(), StepError>
    {
        let (k, before, after, outs) = Self::frame(k, inst, claim)?;
        let p = &leg.proof;
        let s = &p.statement;
        if leg.key != k || leg.shape.words() != self.shape.words() || !std::ptr::eq(p.program, self.book)
            || p.opening != LastOpening::ROOM || p.proof.trace_shape != self.book.shape_in_room(counts)
            || s.entry_region != entry || s.arg0 != 0 || s.arg1 != 0 || s.fuel_limit != FUEL
            || s.args != k.terms || s.pre_root != before || s.settled_root != after
            || s.outcome != SemOutcome::Ok || s.outs != outs
        {
            return Err(StepError::Refused);
        }
        Ok(p.verify()?)
    }
}

pub const WRAP_SHAPE: &str = "pool5_shield_wrap";
pub const WRAP_SHAPE_NAME: Root = [9859519395536362937, 15979181224720135283, 5993925967192684372, 8668062514231756984];
const WRAP_SHA256: [u8; 32] = [
    0x69, 0x7d, 0xad, 0xeb, 0x78, 0xcf, 0x6e, 0x25, 0xf3, 0xfc, 0x33, 0x32, 0x3c, 0xa4, 0x72, 0x2f,
    0xa4, 0xc1, 0x81, 0x78, 0xce, 0x80, 0xc1, 0x10, 0x72, 0x34, 0x1d, 0x8a, 0xad, 0x55, 0xdf, 0x08,
];

/// The inner verifier block, four prefix words and the 40-word state return.
pub fn wrap_room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![1, 29_719, 882, 845, 10, 7_540, 228_106, 460, 3, 1],
        arena_words: 4 + 2_392_816 + 40,
        hash_ops: 2,
    }
}

pub fn wrap_program(bytes: &[u8]) -> Result<&'static SemVmProgram, String> {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    if bytes.len() != 106_924 || <[u8; 32]>::from(Sha256::digest(bytes)) != WRAP_SHA256 {
        return Err("different RvCfgWrap program".into());
    }
    if let Some(book) = BOOK.get() { return Ok(book); }
    let book = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|e| format!("{e:?}"))?;
    Ok(BOOK.get_or_init(|| book))
}

/// One entry-zero child. The wrapper is needed to fit beside the signed
/// Step proof. No rights marker or additional program is in this account.
pub struct WrappedShieldBook {
    inner: ShieldBook,
    outer: ShieldBook,
}

impl WrappedShieldBook {
    pub fn load(bytes: &[u8], desc: &[u8], wrap: &[u8], wrap_desc: &[u8]) -> Result<Self, String> {
        let inner = ShieldBook::load(bytes, desc)?;
        let book = wrap_program(wrap)?;
        let shape = Descriptor::from_bytes(wrap_desc).map_err(|e| format!("{e:?}"))?;
        if shape.digest() != WRAP_SHAPE_NAME {
            return Err("different wrapped Pool5Shield descriptor".into());
        }
        Ok(Self { inner, outer: ShieldBook { book, shape } })
    }

    pub fn key(&self, key: &ShieldedKey) -> Result<ProvenKey, StepError> {
        let raw = self.inner.key(key)?;
        let terms = wrap_terms(SHAPE_NAME, raw.terms);
        Ok(ProvenKey { shapes: vec![WRAP_SHAPE_NAME], terms, asset: raw.asset })
    }

    /// Execute the private entry against the wrapped account's Step claim.
    pub fn execute(&self, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>) -> Result<SemExecution, StepError> {
        self.inner.execute_as(self.key(key)?, key, inst, claim, heap)
    }

    pub fn prove(&self, key: &ShieldedKey, inst: Root, claim: &Claim, heap: Vec<u64>, seed: [u8; 32])
        -> Result<ProvenLeg, StepError>
    {
        let run = self.execute(key, inst, claim, heap)?;
        let inner_seed = blake3::derive_key("ssq Pool5Shield inner proof v1", &seed);
        let inner = LastWireProof::of(self.inner.book, run, LastOpening::ROOM, &room(), inner_seed)?;
        let wrapper = RvCfgWrapper::new(self.outer.book, self.inner.shape.clone(), short(&key.digest()), key.asset)?;
        let proof = wrapper.prove(&inner, &wrap_room(), LastOpening::ROOM, seed)?;
        Ok(ProvenLeg { key: self.key(key)?, shape: self.outer.shape.clone(), proof })
    }

    pub fn verify(&self, key: &ShieldedKey, inst: Root, claim: &Claim, leg: &ProvenLeg) -> Result<(), StepError> {
        self.outer.verify_as(self.key(key)?, inst, claim, leg, 9, &wrap_room())
    }
}
