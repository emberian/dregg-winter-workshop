// SPDX-License-Identifier: AGPL-3.0-or-later
//! One fixed key for sparse executions and inline RV64 and sBPF loop certificates.
//! A publisher builds the image. The verifier takes only the public statement,
//! proof, and (after promotion) a locally admitted Mosaic registry.
//!
//! The cold RV64 suffix is transparent and replayed. The compiled prefix is
//! checked by a slab proof, including every branch and the exit register file.
//! The sBPF arm uses the pinned sparse SemVM book with its own image format.
//! RV64 stops on ECALL with a7 equal to 0 or 93. Its public RAM is never
//! executable. The per-run limits below bound the verifier's working sets.

use super::{Digest, LegStatement, VkAccount, digest50};
use crate::sbpf_zk_exec::{SbpfShardInput, SparseProgramImage, SparsePublicIo, SparseRunProof, prove_sparse_run, verify_sparse_run};
use dsig_binfield::BinZkProfile;
use std::collections::HashMap;

mod guest;
mod sbpf;
mod superblock;
pub use guest::{RvImage, State};
use guest::Opening;
use superblock::{HotProof, Kernel};

pub const TAG: &[u8; 9] = b"SSQUNIVK1";
pub type Hash = [u8; 32];
pub type Result<T> = std::result::Result<T, String>;
pub const MAX_FUEL: u64 = 1_000_000;
pub const MAX_COLD_SLOTS: usize = 1 << 16;
pub const MAX_RAM_WORDS: usize = 1 << 20;

pub fn universal_key() -> Digest {
    let mut key = [0; 50];
    key[..9].copy_from_slice(TAG);
    key
}

fn mosaic_key(vk: Hash) -> Digest {
    let mut key = [0; 50];
    key[..9].copy_from_slice(b"SSQMOSVK1");
    key[16..48].copy_from_slice(&vk);
    key
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RvIo {
    pub prog_merkle_root: Hash,
    pub start: State,
    pub finish: State,
    pub fuel: u64,
    pub steps: u64,
}

/// The discriminant selects the ISA. The sBPF program digest commits to
/// the version, entry and roots of the instruction and read-only trees.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PublicIo {
    Sbpf(SparsePublicIo),
    Rv64(Box<RvIo>),
}

impl PublicIo {
    /// A sparse sBPF receipt commits the requested image and register
    /// input, plus the expected touched-memory and call transcripts.
    pub fn before(&self) -> Digest {
        match self {
            Self::Rv64(rv) => rv.before(),
            Self::Sbpf(s) => {
                let mut input = Vec::new();
                for w in s.prog_digest.into_iter().chain(s.init_regs_digest).chain(s.words_digest).chain(s.calls_digest) {
                    input.extend_from_slice(&w.to_le_bytes());
                }
                digest50(b"SSQUNIVK1/sBPF/in", &[&s.version.as_u64().to_le_bytes(), &input])
            }
        }
    }

    pub fn after(&self) -> Digest {
        match self {
            Self::Rv64(rv) => rv.after(),
            Self::Sbpf(s) => {
                let bytes: Vec<u8> = s.settled_root().into_iter().flat_map(u64::to_le_bytes).collect();
                digest50(b"SSQUNIVK1/sBPF/out", &[&bytes])
            }
        }
    }
}

pub enum Proof {
    Sbpf(Box<SparseRunProof>),
    SbpfLoop(Box<sbpf::LoopReceipt>),
    Rv64(Box<RvProof>),
}

pub enum Gear {
    U0,
    U1 { slots: u32 },
    U2 { key: Digest },
}

struct Certificate {
    opened_slots: Vec<Opening>,
    mosvk: Vec<u8>,
}

enum Descriptor {
    Inline(Certificate),
    Registered(Digest),
}

pub struct RvProof {
    hot: Option<(Descriptor, HotProof)>,
    cold: HashMap<u64, Opening>,
}

fn validate(start: &State, fuel: u64) -> Result<()> {
    if !(1..=MAX_FUEL).contains(&fuel) || start.regs[0] != 0 || start.pc & 3 != 0 || start.pc >= 1 << 63
        || start.ram.len() > MAX_RAM_WORDS || start.ram.keys().any(|&addr| addr < 1 << 63 || addr & 7 != 0)
    {
        return Err("invalid initial state or fuel".into());
    }
    Ok(())
}

fn lower(root: Hash, entry: u64, opened: &[Opening]) -> Result<Kernel> {
    if !(2..=1025).contains(&opened.len()) { return Err("superblock size".into()); }
    let mut words = Vec::with_capacity(opened.len());
    for (i, path) in opened.iter().enumerate() {
        let addr = entry.checked_add(4 * i as u64).ok_or("slice overflow")?;
        words.push(path.check(root, entry, addr)?.instruction()?);
    }
    Kernel::compile(root, entry, &words)
}

/// Independent of the iteration count. Each static instruction incurs one
/// fixed-depth opening and a bounded number of deterministic lowering rows.
fn check_futamura_superblock(root: Hash, entry: u64, cert: &Certificate) -> Result<Kernel> {
    let kernel = lower(root, entry, &cert.opened_slots)?;
    if cert.mosvk != kernel.artifact.to_mosvk_bytes() { return Err("noncanonical descriptor".into()); }
    Ok(kernel)
}

fn stitch_skew(start: &State, kernel: &Kernel, proof: &HotProof, fuel: u64) -> Result<(State, u64)> {
    let steps = u64::from(kernel.slots) * u64::from(proof.count);
    if steps == 0 || steps >= fuel || kernel.entry != start.pc || proof.end[0] != 0 { return Err("loop boundary".into()); }
    let resume_pc = start.pc.checked_add(4 * u64::from(kernel.slots)).ok_or("resume pc")?;
    Ok((State { pc: resume_pc, regs: proof.end, ram: start.ram.clone() }, steps))
}

#[derive(Default)]
pub struct UniversalHolographicVk {
    registered: HashMap<Digest, Kernel>,
    registered_sbpf: HashMap<Digest, Kernel>,
}

impl UniversalHolographicVk {
    fn lookup(&self, key: &Digest, root: Hash, entry: u64) -> Result<&Kernel> {
        self.registered.get(key).filter(|k| k.root == root && k.entry == entry).ok_or_else(|| "unregistered image".into())
    }

    pub fn prove_sbpf(input: &SbpfShardInput, image: &SparseProgramImage) -> Result<(PublicIo, Proof)> {
        let (proof, _) = prove_sparse_run(input, image, BinZkProfile::Standard128, [0; 32]).map_err(|e| format!("sBPF: {e:?}"))?;
        Ok((PublicIo::Sbpf(proof.public_io.clone()), Proof::Sbpf(Box::new(proof))))
    }

    /// Load a strict v3 shared object with the ledger's existing loader.
    /// The caller supplies the initial registers, memory, layout and meter.
    /// For repeated use, retain the loaded program's sparse image instead.
    pub fn prove_sbpf_elf(elf: &[u8], mut input: SbpfShardInput) -> Result<(PublicIo, Proof)> {
        let (code, rodata, entry) = dsig_solana_wire::crossing::strict_elf(elf).ok_or("invalid sBPF ELF")?;
        if input.version != crate::sbpf_zk_exec::SbpfVersion::V3 || elf[24] & 7 != 0 || code.len() % 8 != 0
            || entry >= (code.len() / 8) as u64
        {
            return Err("sBPF v3 text or entry".into());
        }
        input.code_slots = code.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        input.rodata = rodata.to_vec();
        input.entry_pc = entry as usize;
        let image = SparseProgramImage::new(input.version, &input.code_slots, input.entry_pc, &input.rodata);
        Self::prove_sbpf(&input, &image)
    }

    pub fn prove_rv64(&self, image: &RvImage, start: State, fuel: u64, gear: Gear) -> Result<(PublicIo, Proof)> {
        validate(&start, fuel)?;
        let entry = image.entry;
        if start.pc != entry { return Err("wrong entry".into()); }
        let root = image.root();
        let run = |kernel: &Kernel, desc| {
            let proof = kernel.prove(&start.regs, fuel)?;
            let (mid, used) = stitch_skew(&start, kernel, &proof, fuel)?;
            Ok::<_, String>((Some((desc, proof)), mid, used))
        };
        let (hot, mid, used) = match gear {
            Gear::U0 => (None, start.clone(), 0),
            Gear::U1 { slots } => {
                if !(2..=1025).contains(&slots) { return Err("hot slice size".into()); }
                let opened_slots = (0..slots).map(|i| image.open(entry + 4 * u64::from(i))).collect::<Result<Vec<_>>>()?;
                let kernel = lower(root, entry, &opened_slots)?;
                let cert = Certificate { opened_slots, mosvk: kernel.artifact.to_mosvk_bytes() };
                run(&kernel, Descriptor::Inline(cert))?
            }
            Gear::U2 { key } => run(self.lookup(&key, root, entry)?, Descriptor::Registered(key))?,
        };
        let mut cold = HashMap::<u64, Opening>::new();
        let (finish, rest) = guest::cold(mid, fuel - used, |addr| {
            if let Some(op) = cold.get(&addr) { return Ok(op.slot); }
            if cold.len() >= MAX_COLD_SLOTS { return Err("cold working set".into()); }
            let op = image.open(addr)?;
            let value = op.slot;
            cold.insert(addr, op);
            Ok(value)
        })?;
        let io = RvIo { prog_merkle_root: root, start, finish, fuel, steps: used + rest };
        Ok((PublicIo::Rv64(Box::new(io)), Proof::Rv64(Box::new(RvProof { hot, cold }))))
    }

    pub fn verify(&self, key: &Digest, io: &PublicIo, proof: &Proof) -> Result<()> {
        match (io, proof) {
            (PublicIo::Sbpf(io), Proof::Sbpf(p)) if *key == universal_key() =>
                verify_sparse_run(io, p, BinZkProfile::Standard128).map_err(|e| format!("sBPF: {e:?}")),
            (PublicIo::Sbpf(io), Proof::SbpfLoop(p)) => self.checked_sbpf(key, io, p, u32::MAX).map(|_| ()),
            (PublicIo::Rv64(io), Proof::Rv64(p)) => self.verify_rv(key, io, p),
            _ => Err("ISA or key mismatch".into()),
        }
    }

    fn verify_rv(&self, key: &Digest, io: &RvIo, proof: &RvProof) -> Result<()> {
        self.checked_run(key, io, proof, u32::MAX).map(|_| ())
    }

    // Promotion takes ownership of the verified descriptor. No second
    // compilation and no need to persist the inline openings.
    fn checked_run(&self, key: &Digest, io: &RvIo, proof: &RvProof, budget: u32) -> Result<Option<Kernel>> {
        validate(&io.start, io.fuel)?;
        if io.finish.ram.len() != io.start.ram.len() || proof.cold.len() > MAX_COLD_SLOTS
            || proof.cold.len() as u64 > 3 * io.fuel
        {
            return Err("RV64 working set".into());
        }
        let mut admitted = None;
        let root = io.prog_merkle_root;
        let entry = io.start.pc;
        let (mid, used) = if let Some((desc, hot)) = &proof.hot {
            let kernel: &Kernel = match desc {
                Descriptor::Inline(cert) if *key == universal_key() => {
                    admitted.insert(check_futamura_superblock(root, entry, cert)?)
                }
                Descriptor::Registered(k) if k == key => self.lookup(k, root, entry)?,
                _ => return Err("descriptor key mismatch".into()),
            };
            if kernel.realize_steps() > budget { return Err("witness budget".into()); }
            let boundary = stitch_skew(&io.start, kernel, hot, io.fuel)?;
            kernel.verify(&io.start.regs, hot)?;
            boundary
        } else {
            if *key != universal_key() { return Err("cold proof under registered key".into()); }
            (io.start.clone(), 0)
        };
        let mut seen = HashMap::new();
        let (finish, rest) = guest::cold(mid, io.fuel - used, |addr| {
            if let Some(&slot) = seen.get(&addr) { return Ok(slot); }
            let slot = proof.cold.get(&addr).ok_or("missing opening")?.check(root, entry, addr)?;
            seen.insert(addr, slot);
            Ok(slot)
        })?;
        if seen.len() != proof.cold.len() || io.steps != used + rest || io.finish != finish {
            return Err("noncanonical openings or wrong output".into());
        }
        Ok(admitted)
    }

    /// Admit only a verified inline run. The witness budget is in deterministic
    /// row evaluations per iteration. No authority or balances are transferred.
    pub fn promote(&mut self, io: &PublicIo, proof: &Proof, budget: u32) -> Result<VkAccount> {
        let (verified, registry) = match (io, proof) {
            (PublicIo::Rv64(rv), Proof::Rv64(p)) => (self.checked_run(&universal_key(), rv, p, budget)?, &mut self.registered),
            (PublicIo::Sbpf(s), Proof::SbpfLoop(p)) => (self.checked_sbpf(&universal_key(), s, p, budget)?, &mut self.registered_sbpf),
            _ => return Err("expected an inline receipt".into()),
        };
        let k = verified.ok_or("missing certificate")?;
        let vk = mosaic_key(k.artifact.vk);
        registry.insert(vk, k);
        Ok(VkAccount { vk, floor: None, commitment: io.before(), port: vec![], nonce: 0 })
    }

    /// A computation-only ledger leg. Neither proofs nor registration confer
    /// authority to debit a port. The ledger checks the nonce and account key.
    pub fn verify_leg(&self, key: &Digest, leg: &LegStatement, io: &PublicIo, proof: &Proof) -> Result<()> {
        if let PublicIo::Rv64(rv) = io {
            if rv.start.ram.len() > MAX_RAM_WORDS || rv.finish.ram.len() != rv.start.ram.len() {
                return Err("RV64 public memory".into());
            }
        }
        if !leg.deltas.is_empty() || leg.before != io.before() || leg.after != io.after() { return Err("leg binding".into()); }
        self.verify(key, io, proof)
    }
}

/// Backend for computation-only accounts. A receipt authorizes a single
/// state transition, never a write, a rekey or a floor admission.
impl super::Backend<(&PublicIo, &Proof)> for UniversalHolographicVk {
    fn builtin(&self, _: &super::SvmStatement, _: &(&PublicIo, &Proof)) -> bool { false }
    fn bytecode(&self, _: &super::SvmStatement, _: &(&PublicIo, &Proof)) -> bool { false }
    fn leg(&self, key: &Digest, leg: &LegStatement, receipt: &(&PublicIo, &Proof)) -> bool {
        self.verify_leg(key, leg, receipt.0, receipt.1).is_ok()
    }
    fn handover(&self, _: &Digest, _: &Digest, _: &super::Key, _: u64, _: &Digest, _: &(&PublicIo, &Proof)) -> bool { false }
    fn floor(&self, _: &Digest, _: &Digest, _: Option<&(&PublicIo, &Proof)>) -> bool { false }
}

impl RvIo {
    fn commitment(&self, s: &State) -> Digest {
        let mut bytes = Vec::new();
        for w in s.regs { bytes.extend_from_slice(&w.to_le_bytes()); }
        for (addr, w) in &s.ram {
            bytes.extend_from_slice(&addr.to_le_bytes());
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        digest50(b"SSQUNIVK1/RV64", &[&self.prog_merkle_root, &self.fuel.to_le_bytes(), &s.pc.to_le_bytes(), &bytes])
    }
    pub fn before(&self) -> Digest { self.commitment(&self.start) }
    pub fn after(&self) -> Digest { self.commitment(&self.finish) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rv64im_gpt::build_rv64_mini_elf64;
    use crate::sbpf_zk_exec::{SbpfLayout, SbpfSysCfg, SbpfVersion, insn};

    const ENTRY: u64 = 0x1000;

    fn image(code: &[u32]) -> RvImage {
        RvImage::from_elf(&build_rv64_mini_elf64(ENTRY, ENTRY, code)).unwrap()
    }

    fn execute_leg(vk: &UniversalHolographicVk, key: Digest, io: &PublicIo, proof: &Proof) {
        use super::super::{Action, Exec, Leg, Refused, Rules, State as Ledger};
        let addr = [42; 50];
        let rules = Rules {
            bridged: &|_| false, asset_of: &|_| None, first: 0, deposits: &[], empty: [0; 50], place: None,
            names: &|_| Some(vec![addr]), handover_tx: &|_, _, _| [0; 50], home: &|_, _, _, _| addr,
        };
        // Register only the common dispatch key or the promoted key. No
        // application key enters the ledger for the two unregistered gears.
        let ledger = Ledger::default().apply(&rules, vk, &Action::Register(key)).unwrap();
        let ledger = ledger.apply(&rules, vk, &Action::Create {
            vk: key, floor: None, commitment: io.before(), number: 0, admission: None,
        }).unwrap();
        let action = Action::Exec(Exec {
            tx: [7; 50], writes: vec![], evidence: None, exits: vec![], fee: 0,
            legs: vec![Leg { key: addr, commitment: io.after(), deltas: vec![], proof: (io, proof), skip: 0 }],
        });
        let done = ledger.apply(&rules, vk, &action).unwrap();
        let after = done.accounts.get(&addr).unwrap().unwrap().as_vk().unwrap();
        assert_eq!((after.commitment, after.nonce), (io.after(), 1));
        assert!(matches!(done.apply(&rules, vk, &action), Err(Refused::Done)));
    }

    #[test]
    fn cold_sparse_elf() {
        // ld a0, 8(ra); ecall. The load straddles two static slots.
        for offset in [20, 52, 54] {
            let mut malformed = build_rv64_mini_elf64(ENTRY, ENTRY, &[0x73]);
            malformed[offset] ^= 1;
            assert!(RvImage::from_elf(&malformed).is_err());
        }
        // An untrusted opening provider must never be consulted for an
        // instruction in RAM, even after an indirect jump.
        let mut jump = State { pc: ENTRY, ..Default::default() };
        jump.regs[10] = 1 << 63;
        assert!(guest::cold(jump, 2, |pc| {
            assert_eq!(pc, ENTRY);
            Ok(guest::Slot { value: 0x0005_0067, rights: 1, mask: 15 })
        }).is_err());
        let mut code = vec![0x0080_b503, 0x73, 0x89ab_cdef, 0x0123_4567];
        code.resize(1024, 0);
        let image = image(&code);
        let mut start = State { pc: ENTRY, ..Default::default() };
        start.regs[1] = ENTRY;
        let vk = UniversalHolographicVk::default();
        let key = universal_key();
        let (io, mut p) = vk.prove_rv64(&image, start, 2, Gear::U0).unwrap();
        execute_leg(&vk, key, &io, &p);
        let PublicIo::Rv64(rv) = &io else { panic!() };
        assert_eq!(rv.finish.regs[10], 0x0123_4567_89ab_cdef);
        assert_eq!(rv.steps, 2);
        let mut bad = rv.clone();
        bad.prog_merkle_root[0] ^= 1;
        assert!(vk.verify(&key, &PublicIo::Rv64(bad), &p).is_err());
        let Proof::Rv64(r) = &mut p else { panic!() };
        assert_eq!(r.cold.len(), 4);
        r.cold.get_mut(&(ENTRY + 8)).unwrap().slot.value ^= 1;
        assert!(vk.verify(&key, &io, &p).is_err());
    }

    #[test]
    fn cold_sparse_sbpf() {
        let version = SbpfVersion::V0;
        let input = SbpfShardInput {
            shard_index: 0, version, code_slots: vec![insn::mov64_imm(0, 7), insn::exit()],
            entry_pc: 0, rodata: vec![0; 1024], initial_regs: [0; 10], initial_ram: Default::default(),
            layout: SbpfLayout::for_version(version, 64), sys: SbpfSysCfg::default(), fuel_budget: 64,
        };
        let image = SparseProgramImage::new(version, &input.code_slots, input.entry_pc, &input.rodata);
        let (mut io, proof) = UniversalHolographicVk::prove_sbpf(&input, &image).unwrap();
        let vk = UniversalHolographicVk::default();
        vk.verify(&universal_key(), &io, &proof).unwrap();
        // Feed the same program through the strict v3 loader.
        let mut elf = vec![0u8; 120];
        elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        for (pos, value) in [(24, 1u64 << 32), (32, 64), (48, 3), (64, (1 << 32) + 1), (72, 120),
                             (80, 1 << 32), (96, 16), (104, 16)] {
            elf[pos..pos + 8].copy_from_slice(&value.to_le_bytes());
        }
        elf[52..58].copy_from_slice(&[64, 0, 56, 0, 1, 0]);
        elf.extend(input.code_slots.iter().flat_map(|w| w.to_le_bytes()));
        let v3 = SbpfShardInput {
            version: SbpfVersion::V3, layout: SbpfLayout::for_version(SbpfVersion::V3, 64), code_slots: vec![], ..input
        };
        let (guest, pi) = UniversalHolographicVk::prove_sbpf_elf(&elf, v3).unwrap();
        let leg = LegStatement {
            tx: [0; 50], key: [2; 50], nonce: 0, slot: 1, before: guest.before(), after: guest.after(), deltas: vec![],
        };
        execute_leg(&vk, universal_key(), &guest, &pi);
        assert!(vk.verify_leg(&universal_key(), &leg, &io, &proof).is_err());
        let PublicIo::Sbpf(s) = &mut io else { panic!() };
        assert_eq!(s.exit_code, 7);
        s.prog_digest[0] ^= 1;
        assert!(vk.verify(&universal_key(), &io, &proof).is_err());
    }

    #[test]
    fn sbpf_loop_handover_and_promotion() {
        let version = SbpfVersion::V3;
        let mut code = vec![insn::exit(); 7];
        // The hot block straddles two leaves. The cold suffix consumes r2.
        code.extend([
            insn::add64_imm(2, 3), insn::add64_imm(1, -1), insn::mov64_reg(4, 10), insn::or64_imm(4, 7),
            insn::and64_imm(4, 15), insn::lsh64_imm(4, 4), insn::rsh64_imm(4, 4), insn::xor64_reg(5, 4),
            insn::jne_imm(1, 0, -9), insn::stxdw(version, 3, 2, 0), insn::mov64_reg(0, 2),
            insn::add64_imm(0, 7), insn::exit(),
        ]);
        code.resize(27, insn::exit());
        let mut input = SbpfShardInput {
            shard_index: 0, version, code_slots: code, entry_pc: 7, rodata: vec![9; 130],
            initial_regs: [0; 10], initial_ram: Default::default(), layout: SbpfLayout::for_version(version, 64),
            sys: SbpfSysCfg::default(), fuel_budget: 292,
        };
        input.initial_regs[0] = 32;
        input.initial_regs[1] = u64::MAX - 1;
        let addr = crate::sbpf_zk_exec::SBPF_MM_INPUT_START;
        input.initial_regs[2] = addr;
        input.initial_regs[9] = 0x200001000;
        input.initial_ram.insert(addr, 42);
        let image = SparseProgramImage::new(version, &input.code_slots, input.entry_pc, &input.rodata);
        let mut vk = UniversalHolographicVk::default();
        let key = universal_key();
        let (reference, _) = UniversalHolographicVk::prove_sbpf(&input, &image).unwrap();
        let (io, mut inline) = vk.prove_sbpf_gear(input.clone(), &image, Gear::U1 { slots: 9 }).unwrap();
        assert_eq!(io, reference);
        let PublicIo::Sbpf(s) = &io else { panic!() };
        assert_eq!((s.exit_code, s.cu_used, s.words), (101, 292, 1));
        let written = crate::gigacircuit_ram::SparseBoundarySlot { addr, pre_val: 42, post_val: 94 };
        assert_eq!(s.words_digest, crate::sbpf_zk_exec::touched_digest(&[written]));
        execute_leg(&vk, key, &io, &inline);
        assert!(vk.promote(&io, &inline, 1).is_err());
        let acct = vk.promote(&io, &inline, 128).unwrap();
        let (again, registered) = vk.prove_sbpf_gear(input.clone(), &image, Gear::U2 { key: acct.vk }).unwrap();
        assert_eq!(again, reference);
        execute_leg(&vk, acct.vk, &again, &registered);
        assert!(vk.verify(&key, &again, &registered).is_err());
        assert!(UniversalHolographicVk::default().verify(&acct.vk, &again, &registered).is_err());
        input.fuel_budget -= 1;
        assert!(vk.prove_sbpf_gear(input, &image, Gear::U2 { key: acct.vk }).is_err());
        let mut altered = s.clone();
        altered.cu_used -= 1;
        assert!(vk.verify(&key, &PublicIo::Sbpf(altered), &inline).is_err());
        let Proof::SbpfLoop(p) = &mut inline else { panic!() };
        p.check_boundaries(&vk, s);
    }

    #[test]
    fn sbpf_loop_then_recorded_call() {
        use crate::sbpf_zk_exec::{SYSVAR_RENT_ID, cpi::RENT, syscall_number::GET_RENT_SYSVAR, tape_digest};
        let version = SbpfVersion::V3;
        // Four turns of a three-slot loop, then the rent is asked for: a call
        // the book has a record of, made after 12 + 2 units of the whole run.
        let code = vec![
            insn::add64_imm(2, 3), insn::add64_imm(1, -1), insn::jne_imm(1, 0, -3),
            insn::mov64_reg(1, 3), insn::syscall(GET_RENT_SYSVAR), insn::mov64_reg(0, 2), insn::exit(),
        ];
        let out = crate::sbpf_zk_exec::SBPF_MM_INPUT_START + 8;
        let mut input = SbpfShardInput {
            shard_index: 0, version, code_slots: code, entry_pc: 0, rodata: vec![],
            initial_regs: [0; 10], initial_ram: Default::default(), layout: SbpfLayout::for_version(version, 64),
            sys: SbpfSysCfg { sysvars: vec![(SYSVAR_RENT_ID, RENT.to_vec())], ..Default::default() }, fuel_budget: 1_000,
        };
        input.initial_regs[0] = 4;
        input.initial_regs[2] = out;
        input.initial_regs[9] = 0x200001000;
        let image = SparseProgramImage::new(version, &input.code_slots, input.entry_pc, &input.rodata);
        let mut vk = UniversalHolographicVk::default();
        let key = universal_key();
        let (reference, _) = UniversalHolographicVk::prove_sbpf(&input, &image).unwrap();
        let PublicIo::Sbpf(r) = &reference else { panic!() };
        assert_eq!((r.exit_code, r.cu_used), (12, 12 + 4 + 124));
        assert_ne!(r.calls_digest, tape_digest(&[]));
        let (io, mut inline) = vk.prove_sbpf_gear(input.clone(), &image, Gear::U1 { slots: 3 }).unwrap();
        assert_eq!(io, reference);
        vk.verify(&key, &io, &inline).unwrap();
        let acct = vk.promote(&io, &inline, u32::MAX).unwrap();
        let (again, registered) = vk.prove_sbpf_gear(input, &image, Gear::U2 { key: acct.vk }).unwrap();
        assert_eq!(again, reference);
        vk.verify(&acct.vk, &again, &registered).unwrap();
        let Proof::SbpfLoop(p) = &mut inline else { panic!() };
        p.check_calls(&vk, r, 12);
    }

    #[test]
    fn loop_handover_and_promotion() {
        // addi a0,a0,3; addi t0,t0,-1; bne t0,zero,-8; addi a0,a0,7; ecall
        let image = image(&[0x0035_0513, 0xfff2_8293, 0xfe02_9ce3, 0x0075_0513, 0x73]);
        let mut start = State { pc: ENTRY, ..Default::default() };
        start.regs[5] = 32;
        start.regs[10] = u64::MAX - 1;
        start.ram.insert(1 << 63, 42);
        let mut vk = UniversalHolographicVk::default();
        let key = universal_key();
        let (reference, _) = vk.prove_rv64(&image, start.clone(), 98, Gear::U0).unwrap();
        let (io, mut inline) = vk.prove_rv64(&image, start.clone(), 98, Gear::U1 { slots: 3 }).unwrap();
        assert_eq!(io, reference);
        let PublicIo::Rv64(rv) = &io else { panic!() };
        assert_eq!((rv.steps, rv.finish.regs[10], rv.finish.pc), (98, 101, ENTRY + 16));
        execute_leg(&vk, key, &io, &inline);
        let Proof::Rv64(p) = &inline else { panic!() };
        let Some((Descriptor::Inline(cert), h)) = &p.hot else { panic!() };
        assert_eq!((cert.opened_slots.len(), h.count, p.cold.len()), (3, 32, 2));
        let k = check_futamura_superblock(image.root(), ENTRY, cert).unwrap();
        let other = Kernel::compile([7; 32], ENTRY, &[0x0035_0513, 0xfff2_8293, 0xfe02_9ce3]).unwrap();
        assert_ne!(k.artifact.vk, other.artifact.vk);
        assert!(other.verify(&start.regs, h).is_err());
        let rows = k.realize_steps();
        eprintln!("3 static slots, {rows} witness rows/iteration, {} proof bytes before fold", h.pi.to_bytes().len());
        assert!(vk.promote(&io, &inline, rows - 1).is_err());
        assert!(vk.registered.is_empty());
        let account = vk.promote(&io, &inline, rows).unwrap();
        assert_eq!(&account.vk[..9], b"SSQMOSVK1");
        let (again, promoted) = vk.prove_rv64(&image, start.clone(), 98, Gear::U2 { key: account.vk }).unwrap();
        assert_eq!(again, reference);
        let Proof::Rv64(p) = &promoted else { panic!() };
        assert!(matches!(&p.hot, Some((Descriptor::Registered(_), _))));
        assert_eq!(p.cold.len(), 2);
        assert!(vk.verify(&key, &again, &promoted).is_err());
        assert!(UniversalHolographicVk::default().verify(&account.vk, &again, &promoted).is_err());
        let mut leg = LegStatement {
            tx: [1; 50], key: [2; 50], nonce: 0, slot: 3, before: account.commitment, after: rv.after(), deltas: vec![],
        };
        execute_leg(&vk, account.vk, &again, &promoted);
        leg.after[0] ^= 1;
        assert!(vk.verify_leg(&account.vk, &leg, &again, &promoted).is_err());
        // The same registered descriptor can run for a different number
        // of iterations. A missing unit of fuel must refuse the cold exit.
        start.regs[5] = 1;
        assert!(vk.prove_rv64(&image, start.clone(), 4, Gear::U2 { key: account.vk }).is_err());
        let (short, short_pi) = vk.prove_rv64(&image, start.clone(), 5, Gear::U2 { key: account.vk }).unwrap();
        assert_eq!(vk.prove_rv64(&image, start, 5, Gear::U0).unwrap().0, short);
        vk.verify(&account.vk, &short, &short_pi).unwrap();
        let Proof::Rv64(p) = &mut inline else { panic!() };
        let Some((Descriptor::Inline(cert), _)) = &mut p.hot else { panic!() };
        cert.mosvk[0] ^= 1;
        assert!(vk.verify_rv(&key, rv, p).is_err());
        let Some((Descriptor::Inline(cert), h)) = &mut p.hot else { panic!() };
        cert.mosvk[0] ^= 1;
        h.end[10] ^= 1;
        assert!(vk.verify_rv(&key, rv, p).is_err());
        let h = &mut p.hot.as_mut().unwrap().1;
        h.end[10] ^= 1;
        h.count -= 1;
        assert!(vk.verify_rv(&key, rv, p).is_err());
        let h = &mut p.hot.as_mut().unwrap().1;
        h.count += 1;
        h.fold.struct_sumcheck.clear();
        assert!(vk.verify_rv(&key, rv, p).is_err());
    }
}
