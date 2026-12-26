// SPDX-License-Identifier: AGPL-3.0-or-later
//! One fixed key for sparse executions and inline RV64 loop certificates.
//! A publisher builds the image. The verifier takes only the public statement,
//! proof, and (after promotion) a locally admitted Mosaic registry.
//!
//! The cold RV64 suffix is transparent and replayed. The compiled prefix is
//! checked by a slab proof, including every branch and the exit register file.
//! The sBPF arm uses the pinned sparse SemVM book with its own image format.

use super::{Digest, LegStatement, VkAccount, digest50};
use crate::sbpf_zk_exec::{SbpfShardInput, SparseProgramImage, SparsePublicIo, SparseRunProof, prove_sparse_run, verify_sparse_run};
use dsig_binfield::BinZkProfile;
use std::collections::HashMap;

mod guest;
mod superblock;
pub use guest::{RvImage, State};
use guest::Opening;
use superblock::{HotProof, Kernel};

pub const TAG: &[u8; 9] = b"SSQUNIVK1";
pub type Hash = [u8; 32];
pub type Result<T> = std::result::Result<T, String>;
const MAX_FUEL: u64 = 1_000_000;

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

pub enum Proof {
    Sbpf(Box<SparseRunProof>),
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
        || start.ram.keys().any(|&addr| addr < 1 << 63 || addr & 7 != 0)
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
}

impl UniversalHolographicVk {
    fn lookup(&self, key: &Digest, root: Hash, entry: u64) -> Result<&Kernel> {
        self.registered.get(key).filter(|k| k.root == root && k.entry == entry).ok_or_else(|| "unregistered image".into())
    }

    pub fn prove_sbpf(input: &SbpfShardInput, image: &SparseProgramImage) -> Result<(PublicIo, Proof)> {
        let (proof, _) = prove_sparse_run(input, image, BinZkProfile::Standard128, [0; 32]).map_err(|e| format!("sBPF: {e:?}"))?;
        Ok((PublicIo::Sbpf(proof.public_io.clone()), Proof::Sbpf(Box::new(proof))))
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
            (PublicIo::Rv64(io), Proof::Rv64(p)) => self.verify_rv(key, io, p),
            _ => Err("ISA or key mismatch".into()),
        }
    }

    fn verify_rv(&self, key: &Digest, io: &RvIo, proof: &RvProof) -> Result<()> {
        validate(&io.start, io.fuel)?;
        let root = io.prog_merkle_root;
        let entry = io.start.pc;
        let (mid, used) = if let Some((desc, hot)) = &proof.hot {
            let inline;
            let kernel = match desc {
                Descriptor::Inline(cert) if *key == universal_key() => {
                    inline = check_futamura_superblock(root, entry, cert)?;
                    &inline
                }
                Descriptor::Registered(k) if k == key => self.lookup(k, root, entry)?,
                _ => return Err("descriptor key mismatch".into()),
            };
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
        Ok(())
    }

    /// Admit only a verified inline run. The witness budget is in deterministic
    /// row evaluations per iteration. No authority or balances are transferred.
    pub fn promote(&mut self, io: &PublicIo, proof: &Proof, budget: u32) -> Result<VkAccount> {
        let (PublicIo::Rv64(io), Proof::Rv64(p)) = (io, proof) else { return Err("expected RV64".into()); };
        let Some((Descriptor::Inline(cert), _)) = &p.hot else { return Err("missing certificate".into()); };
        let k = check_futamura_superblock(io.prog_merkle_root, io.start.pc, cert)?;
        if k.realize_steps() > budget { return Err("witness budget".into()); }
        self.verify_rv(&universal_key(), io, p)?;
        let vk = mosaic_key(k.artifact.vk);
        self.registered.insert(vk, k);
        Ok(VkAccount { vk, floor: None, commitment: io.before(), port: vec![], nonce: 0 })
    }

    /// A computation-only ledger leg. Neither proofs nor registration confer
    /// authority to debit a port. The ledger checks the nonce and account key.
    pub fn verify_leg(&self, key: &Digest, leg: &LegStatement, io: &PublicIo, proof: &Proof) -> Result<()> {
        let PublicIo::Rv64(rv) = io else { return Err("expected RV64 leg".into()); };
        if !leg.deltas.is_empty() || leg.before != rv.before() || leg.after != rv.after() { return Err("leg binding".into()); }
        self.verify(key, io, proof)
    }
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

    #[test]
    fn cold_sparse_elf() {
        // ld a0, 8(ra); ecall. The load straddles two static slots.
        let mut code = vec![0x0080_b503, 0x73, 0x89ab_cdef, 0x0123_4567];
        code.resize(1024, 0);
        let image = image(&code);
        let mut start = State { pc: ENTRY, ..Default::default() };
        start.regs[1] = ENTRY;
        let vk = UniversalHolographicVk::default();
        let key = universal_key();
        let (io, mut p) = vk.prove_rv64(&image, start, 2, Gear::U0).unwrap();
        vk.verify(&key, &io, &p).unwrap();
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
        let PublicIo::Sbpf(s) = &mut io else { panic!() };
        assert_eq!(s.exit_code, 7);
        s.prog_digest[0] ^= 1;
        assert!(vk.verify(&universal_key(), &io, &proof).is_err());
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
        vk.verify(&key, &io, &inline).unwrap();
        let Proof::Rv64(p) = &inline else { panic!() };
        let Some((Descriptor::Inline(cert), h)) = &p.hot else { panic!() };
        assert_eq!((cert.opened_slots.len(), h.count, p.cold.len()), (3, 32, 2));
        let rows = check_futamura_superblock(image.root(), ENTRY, cert).unwrap().realize_steps();
        eprintln!("3 static slots, {rows} witness rows/iteration, {} proof bytes before fold", h.pi.to_bytes().len());
        assert!(vk.promote(&io, &inline, rows - 1).is_err());
        assert!(vk.registered.is_empty());
        let account = vk.promote(&io, &inline, rows).unwrap();
        assert_eq!(&account.vk[..9], b"SSQMOSVK1");
        let (again, promoted) = vk.prove_rv64(&image, start, 98, Gear::U2 { key: account.vk }).unwrap();
        assert_eq!(again, reference);
        let Proof::Rv64(p) = &promoted else { panic!() };
        assert!(matches!(&p.hot, Some((Descriptor::Registered(_), _))));
        assert_eq!(p.cold.len(), 2);
        assert!(vk.verify(&key, &again, &promoted).is_err());
        assert!(UniversalHolographicVk::default().verify(&account.vk, &again, &promoted).is_err());
        let mut leg = LegStatement {
            tx: [1; 50], key: [2; 50], nonce: 0, slot: 3, before: account.commitment, after: rv.after(), deltas: vec![],
        };
        vk.verify_leg(&account.vk, &leg, &again, &promoted).unwrap();
        leg.after[0] ^= 1;
        assert!(vk.verify_leg(&account.vk, &leg, &again, &promoted).is_err());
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
        h.fold.struct_sumcheck.clear();
        assert!(vk.verify_rv(&key, rv, p).is_err());
    }
}
