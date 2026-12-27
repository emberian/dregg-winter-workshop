// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic specialization of register-only entry loops. Every row
//! defines exactly one word from earlier words. Repetition uses affine SLBC
//! references, with the last 32 words of each copy the inputs of the next.

use super::guest::{branch, fields, sext};
use super::{Hash, Result, TAG};
use dsig_binfield::mosaic_gbf2::{
    DeferredAccState, Gbf2BatchFoldProof, OuterAccClaim, prove_gbf2_batch_fold, verify_gbf2_batch_fold,
};
use dsig_binfield::poly::mle_eval;
use dsig_binfield::{BinExt, BinTarget, BinTranscript, Destination, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::mosaic_vk::MosaicVkArtifact;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent, verify_slab_circuit_transparent,
};
use dsig_solana_wire::prover::{SlbcBlock, SlbcBuilder, SlbcLin as Lin};
use dsig_solana_wire::slbc::BlockRef;
use dsig_solana_wire::wprg::LeanShiftOp::{self, Sll, Srl};

const MAX_WORDS: u32 = 1 << 20;
const TARGET: BinTarget = BinTarget::Qrom128;

fn word(i: u32) -> Lin { Lin::word(i) }
fn lit(x: u64) -> Lin { Lin::new(x, &[]) }
fn shift(i: u32, op: LeanShiftOp) -> Lin { Lin::new(0, &[(i, op)]) }
fn xor(mut a: Lin, b: Lin) -> Lin {
    a.constant ^= b.constant;
    a.terms.extend(b.terms);
    a
}

struct Builder(Vec<[Lin; 3]>);

impl Builder {
    fn gate(&mut self, a: Lin, b: Lin) -> u32 {
        let out = self.0.len() as u32 + 32;
        self.0.push([a, b, word(out)]);
        out
    }
    fn copy(&mut self, a: Lin) -> u32 { self.gate(a, lit(u64::MAX)) }
    fn or(&mut self, a: Lin, b: Lin) -> u32 {
        let both = self.gate(a.clone(), b.clone());
        self.copy(xor(xor(a, b), word(both)))
    }
    // Parallel prefix carry. After distance d, propagate and generate
    // summarize 2*d consecutive bits. The two generate terms are disjoint.
    fn add(&mut self, a: Lin, b: Lin) -> u32 {
        let mut g = self.gate(a.clone(), b.clone());
        let low = self.copy(xor(a, b));
        let mut p = low;
        for d in [1, 2, 4, 8, 16, 32] {
            let link = self.gate(word(p), shift(g, Sll(d)));
            g = self.copy(xor(word(g), word(link)));
            if d < 32 { p = self.gate(word(p), shift(p, Sll(d))); }
        }
        self.copy(xor(word(low), shift(g, Sll(1))))
    }
    fn branch(&mut self, a: u32, b: u32, equal: bool) -> u32 {
        let mut v = self.copy(xor(word(a), word(b)));
        for d in [32, 16, 8, 4, 2, 1] {
            v = self.or(word(v), shift(v, Srl(d)));
        }
        self.gate(xor(word(v), lit(equal as u64)), lit(1))
    }
}

pub(super) struct Kernel {
    pub root: Hash,
    pub entry: u64,
    pub slots: u32,
    pub artifact: MosaicVkArtifact,
    rows: Vec<[Lin; 3]>,
    structure: Vec<BinExt>,
    boundary_size: usize,
}

fn slab(b: SlbcBuilder) -> Result<LoadedSlabCircuit> {
    LoadedSlabCircuit::from_slbc_bytes(&b.encode()).map_err(|e| format!("loop descriptor: {e:?}"))
}

fn table(words: impl Iterator<Item = u64>) -> Vec<BinExt> {
    let mut t: Vec<_> = words.map(|x| BinExt::from_gf64(GF2_64(x))).collect();
    t.resize(t.len().max(256).next_power_of_two(), BinExt::ZERO);
    t
}

fn hash_words(h: Hash) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(h[i * 8..][..8].try_into().unwrap()))
}

impl Kernel {
    pub fn compile(root: Hash, entry: u64, slots: &[u32]) -> Result<Self> {
        if !(2..=1025).contains(&slots.len()) || entry & 3 != 0 { return Err("hot slice size or alignment".into()); }
        let mut b = Builder(Vec::new());
        // Make the .mosvk specific to the authenticated image even when
        // two images lower to arithmetically identical bodies.
        for v in hash_words(root).into_iter().chain([entry, slots.len() as u64]).chain(slots.iter().copied().map(u64::from)) {
            b.copy(lit(v));
        }
        let mut regs: [u32; 32] = std::array::from_fn(|i| i as u32);
        let (&last, body) = slots.split_last().unwrap();
        for &i in body {
            let (rd, x, y, f) = fields(i);
            let a = word(regs[x]);
            let imm = sext(i >> 20, 12);
            let rhs = if i & 127 == 0x13 { lit(imm) } else { word(regs[y]) };
            let value = match (i & 127, f, i >> 25) {
                (0x13, 0, _) | (0x33, 0, 0) => b.add(a, rhs),
                (0x13, 4, _) | (0x33, 4, 0) => b.copy(xor(a, rhs)),
                (0x13, 6, _) | (0x33, 6, 0) => b.or(a, rhs),
                (0x13, 7, _) | (0x33, 7, 0) => b.gate(a, rhs),
                (0x13, 1, 0 | 1) => b.copy(shift(regs[x], Sll((imm & 63) as u8))),
                (0x13, 5, 0 | 1) => b.copy(shift(regs[x], Srl((imm & 63) as u8))),
                _ => return Err("instruction outside the hot fragment".into()),
            };
            if rd != 0 { regs[rd] = value; }
        }
        let (_, x, y, f) = fields(last);
        let pc = entry.checked_add(4 * body.len() as u64).ok_or("loop address")?;
        if last & 127 != 0x63 || f > 1 || pc.wrapping_add(branch(last)) != entry || pc.checked_add(4).is_none() {
            return Err("expected BEQ/BNE back to entry".into());
        }
        let taken = b.branch(regs[x], regs[y], f == 0);
        Self::finish(root, entry, slots.len() as u32, b, regs, taken)
    }

    /// An sBPF branch is relative to the following slot. The sparse entry
    /// book initializes r0 to zero, so this prefix never writes r0. It
    /// preserves the frame pointer, RAM, stack, call tape and return data.
    pub fn compile_sbpf(root: Hash, entry: u64, slots: &[u64]) -> Result<Self> {
        if !(2..=1025).contains(&slots.len()) { return Err("sBPF loop size".into()); }
        let mut b = Builder(Vec::new());
        for v in [u64::from_le_bytes(*b"sBPFloop")].into_iter().chain(hash_words(root))
            .chain([entry, slots.len() as u64]).chain(slots.iter().copied())
        {
            b.copy(lit(v));
        }
        let mut regs: [u32; 32] = std::array::from_fn(|i| i as u32);
        let mut taken = None;
        for (i, &raw) in slots.iter().enumerate() {
            let op = raw as u8;
            let dst = ((raw >> 8) & 15) as usize;
            let src = ((raw >> 12) & 15) as usize;
            let off = (raw >> 16) as i16;
            let imm = ((raw as i64) >> 32) as u64;
            let reg = op & 8 != 0;
            if dst > 10 || src > 10 || (reg && imm != 0) || (!reg && src != 0) {
                return Err("sBPF operands".into());
            }
            let a = word(regs[dst]);
            let rhs = if reg { word(regs[src]) } else { lit(imm) };
            if i + 1 == slots.len() {
                if !matches!(op, 0x15 | 0x1d | 0x55 | 0x5d) || off != -(slots.len() as i16) {
                    return Err("expected JEQ/JNE back to entry".into());
                }
                let r = if reg { regs[src] } else { b.copy(rhs) };
                taken = Some(b.branch(regs[dst], r, op >> 4 == 1));
                break;
            }
            if !(1..=9).contains(&dst) || off != 0 { return Err("sBPF loop destination or offset".into()); }
            regs[dst] = match op {
                0x07 | 0x0f => b.add(a, rhs),
                0x47 | 0x4f => b.or(a, rhs),
                0x57 | 0x5f => b.gate(a, rhs),
                0xa7 | 0xaf => b.copy(xor(a, rhs)),
                0xb7 | 0xbf => b.copy(rhs),
                0x67 if imm < 64 => b.copy(shift(regs[dst], Sll(imm as u8))),
                0x77 if imm < 64 => b.copy(shift(regs[dst], Srl(imm as u8))),
                _ => return Err("outside sBPF hot fragment".into()),
            };
        }
        Self::finish(root, entry, slots.len() as u32, b, regs, taken.ok_or("missing branch")?)
    }

    fn finish(root: Hash, entry: u64, slots: u32, mut b: Builder, regs: [u32; 32], taken: u32) -> Result<Self> {
        for r in regs { b.copy(word(r)); }
        let stride = b.0.len() as u32;
        debug_assert_eq!(taken, stride - 1);
        let c = slab(SlbcBuilder {
            num_words: stride + 32, pub_words: (0..32).chain(stride..stride + 32).chain([taken]).collect(),
            and_rows: b.0.clone(), ..Default::default()
        })?;
        let artifact = MosaicVkArtifact::from_circuit(&c);
        if !artifact.desc.valid() || !artifact.desc.all_in_deployable_range() { return Err("Mosaic layout".into()); }
        let mut structure = table(c.source_bytes().chunks(8).map(|slice| {
            let mut w = [0; 8];
            w[..slice.len()].copy_from_slice(slice);
            u64::from_le_bytes(w)
        }));
        // Use the very two slots committed by SSQMOSVK1. Substituting a
        // fresh layout of the same byte length would change their suffixes.
        let boundary_size = artifact.desc.find_slot(0).ok_or("missing boundary subcube")?.size();
        let structure_size = artifact.desc.find_slot(1).ok_or("missing structure subcube")?.size();
        if artifact.desc.slots.len() != 2 || structure.len() > structure_size || boundary_size < 64 {
            return Err("loop does not fit its Mosaic slots".into());
        }
        structure.resize(structure_size, BinExt::ZERO);
        Ok(Self { root, entry, slots, artifact, rows: b.0, structure, boundary_size })
    }

    pub fn realize_steps(&self) -> u32 { self.rows.len() as u32 }

    fn circuit(&self, count: u32) -> Result<LoadedSlabCircuit> {
        let stride = self.realize_steps();
        let last = stride.checked_mul(count).filter(|&n| n > 0 && n <= MAX_WORDS - 32).ok_or("loop work bound")?;
        let body = SlbcBlock {
            count, idx_base: 0, refs: (0..stride + 32).map(|off| BlockRef::Affine { off, stride }).collect(),
            and_rows: self.rows.clone(), reads: vec![],
        };
        let mut blocks = vec![body];
        if count > 1 {
            blocks.push(SlbcBlock {
                count: count - 1, idx_base: 0, refs: vec![BlockRef::Affine { off: stride - 1, stride }],
                and_rows: vec![[word(0), lit(1), lit(1)]], reads: vec![],
            });
        }
        // The last branch must fall through. All preceding branches must be taken.
        slab(SlbcBuilder {
            num_words: last + 32, pub_words: (0..32).chain(last..last + 32).collect(),
            and_rows: vec![[word(last - 1), lit(1), lit(0)]], blocks, ..Default::default()
        })
    }

    /// Execute the checked schedule without decoding the guest again.
    fn realize(&self, initial: &[u64; 32], fuel: u64) -> Result<(Vec<u64>, u32)> {
        let mut w = initial.to_vec();
        for round in 1..=fuel / u64::from(self.slots) {
            let start = w.len() - 32;
            if w.len() + self.rows.len() > MAX_WORDS as usize { break; }
            for [a, b, _] in &self.rows {
                let eval = |l: &Lin| l.terms.iter().fold(l.constant, |x, &(i, op)| x ^ op.apply(w[start + i as usize]));
                w.push(eval(a) & eval(b));
            }
            if w[w.len() - 33] == 0 { return Ok((w, round as u32)); }
        }
        Err("loop did not exit within budget".into())
    }

    // The VK fixes the single-iteration template. TAG fixes the affine
    // wiring and guards in circuit(count). There is one folded claim per
    // loop proof, independent of its number of iterations.
    fn context(&self, count: u32) -> Vec<u8> {
        [&TAG[..], &self.artifact.vk, &count.to_le_bytes()].concat()
    }

    pub fn prove(&self, regs: &[u64; 32], fuel: u64) -> Result<HotProof> {
        let (w, count) = self.realize(regs, fuel)?;
        let end: [u64; 32] = w[w.len() - 32..].try_into().unwrap();
        let io = [&regs[..], &end[..]].concat();
        let c = self.circuit(count)?;
        let seed = crate::fresh_zk_seed(b"ssqunivk1/loop", [0; 32]).map_err(|e| e.to_string())?;
        let pi = prove_slab_circuit_transparent(&c, &io, &w, &self.context(count), TARGET, Destination::Offchain, &mut XofRng::from_seed(seed))
            .map_err(|e| format!("prove loop: {e:?}"))?;
        let (mut transcript, claim, eval) = self.claim(&io, count, &pi);
        let (fold, _) = prove_gbf2_batch_fold(&mut transcript, &[claim], &[eval], std::slice::from_ref(&self.structure))
            .map_err(|e| format!("fold: {e:?}"))?;
        Ok(HotProof { count, end, pi, fold })
    }

    // Bind both the dynamic boundary and the canonical SLBC structure to
    // the very proof whose wiring and edge constraints the receiver checks.
    fn claim(&self, io: &[u64], count: u32, pi: &SlabCircuitTransparentProof) -> (BinTranscript, OuterAccClaim<BinExt>, Vec<BinExt>) {
        let mut eval = table(io.iter().copied());
        eval.resize(self.boundary_size, BinExt::ZERO);
        let mut tr = BinTranscript::new(TAG);
        let word_root = *blake3::hash(&pi.to_bytes()).as_bytes();
        tr.absorb_words(b"proof", &hash_words(word_root));
        tr.absorb_words(b"vk", &hash_words(self.artifact.vk));
        tr.absorb_word(b"iterations", count as u64);
        tr.absorb_words(b"boundary", io);
        let eval_point = tr.challenge_fields(eval.len().ilog2() as usize);
        let struct_point = tr.challenge_fields(self.structure.len().ilog2() as usize);
        let claim = OuterAccClaim {
            word_root, vk_digest: self.artifact.vk, eval_target: mle_eval(&eval, &eval_point),
            gbf_struct_target: mle_eval(&self.structure, &struct_point), eval_point, struct_point, step_rbr_charge: 1,
        };
        (tr, claim, eval)
    }

    pub fn verify(&self, regs: &[u64; 32], proof: &HotProof) -> Result<()> {
        let io = [&regs[..], &proof.end[..]].concat();
        let c = self.circuit(proof.count)?;
        verify_slab_circuit_transparent(&c, &io, &self.context(proof.count), TARGET, Destination::Offchain, &proof.pi)
            .map_err(|e| format!("loop proof: {e:?}"))?;
        let (mut tr, claim, eval) = self.claim(&io, proof.count, &proof.pi);
        let mut state = DeferredAccState::new();
        verify_gbf2_batch_fold(&mut tr, &mut state, &[claim], &proof.fold).map_err(|e| format!("fold: {e:?}"))?;
        // No free terminal evaluations. Reopen the public subcubes at
        // the reduced points and discharge before accepting any result.
        let desc = &self.artifact.desc;
        let global = desc.assemble_table(&[(0, &eval), (1, &self.structure)]).map_err(|_| "subcubes")?;
        let ob = state.pending_reduced.first().ok_or("missing fold")?;
        let e = desc.eval_subcube(&global, 0, &ob.r_eval_x).map_err(|_| "boundary")?;
        let s = desc.eval_subcube(&global, 1, &ob.r_struct_x).map_err(|_| "structure")?;
        state.discharge_next_reduced_fold(&[e], &[s]).map_err(|_| "terminal evaluation")?;
        if !state.decide_root_flush() || !state.is_flushed() { return Err("undecided fold".into()); }
        Ok(())
    }
}

pub(super) struct HotProof {
    pub count: u32,
    pub end: [u64; 32],
    pub pi: SlabCircuitTransparentProof,
    pub fold: Gbf2BatchFoldProof<BinExt>,
}
