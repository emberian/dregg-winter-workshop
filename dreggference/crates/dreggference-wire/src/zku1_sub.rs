// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The on-chain sub-verifiers of the hiding `ZKU1` opening that `Zku1SemVmVerifier.bin`
//! (`dreggference/lean/Dreggference/Evm/Zku1SemVmVerifier.lean`) runs, for no_std hosts and
//! Solana programs: the word duplex transcript (`dsig_field::Duplex`), `Keccak-p[1600, 12]`, and the
//! 48-byte addressed Merkle openings (`dsig_field::binmerkle`, which `dsig_binfield::merkle`
//! re-exports). Every function here composes those no_std primitives; none restates them.
//!
//! The wire conventions are the EVM entry points': duplex ops are `w < 2^64` (absorb `w`),
//! [`OP_DRAW`], [`OP_ALIGN`]; a leaf is its wire bytes (little-endian `u64` limbs), a path is its
//! 48-byte siblings from the leaf level up. A `ZKU1` receipt is not verified here: see the module
//! documentation of `Zku1SemVmVerifier.lean` for what the full verifier needs beyond these.

use dsig_field::binmerkle::{DigestWidth, bin_hash_leaf_words, bin_root_from_path};
use dsig_field::keccak::Digest48;
use dsig_field::Duplex;

pub use dsig_field::binmerkle::bin_hash_node;
pub use dsig_field::keccak::keccak_p12;

/// The op word that draws one word.
pub const OP_DRAW: u128 = 1 << 64;
/// The op word that aligns the transcript (`Duplex::align`).
pub const OP_ALIGN: u128 = (1 << 64) + 1;
/// Most ops one `duplexRun` call takes.
pub const MAX_OPS: usize = 4096;
/// Most little-endian words of one leaf (the address word is the 256th).
pub const MAX_LEAF_WORDS: usize = 255;
/// Most siblings of one path.
pub const MAX_PATH: usize = 56;

/// One step of a duplex schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DuplexOp {
    Absorb(u64),
    Draw,
    Align,
}

impl DuplexOp {
    /// The op of an op word; `None` above [`OP_ALIGN`].
    pub const fn from_word(w: u128) -> Option<Self> {
        if w < OP_DRAW {
            Some(Self::Absorb(w as u64))
        } else if w == OP_DRAW {
            Some(Self::Draw)
        } else if w == OP_ALIGN {
            Some(Self::Align)
        } else {
            None
        }
    }

    pub const fn word(self) -> u128 {
        match self {
            Self::Absorb(w) => w as u128,
            Self::Draw => OP_DRAW,
            Self::Align => OP_ALIGN,
        }
    }
}

/// Run `ops` on a fresh duplex, writing the drawn words to `out`; the number drawn, or `None` for
/// more than [`MAX_OPS`] ops or more draws than `out` holds.
pub fn duplex_run(ops: &[DuplexOp], out: &mut [u64]) -> Option<usize> {
    if ops.len() > MAX_OPS {
        return None;
    }
    let mut d = Duplex::new();
    let mut n = 0;
    for op in ops {
        match *op {
            DuplexOp::Absorb(w) => d.absorb(w),
            DuplexOp::Draw => {
                *out.get_mut(n)? = d.draw();
                n += 1;
            }
            DuplexOp::Align => d.align(),
        }
    }
    Some(n)
}

/// The leaf digest of wire bytes `leaf` (a multiple of 8 bytes, at most [`MAX_LEAF_WORDS`] words)
/// at `(tree, index)`.
pub fn bin_hash_leaf_wire(tree: u64, index: u64, leaf: &[u8]) -> Option<Digest48> {
    if tree >= 256 || index >= 1 << 56 || leaf.len() % 8 != 0 || leaf.len() / 8 > MAX_LEAF_WORDS {
        return None;
    }
    let mut words = [0u64; MAX_LEAF_WORDS];
    for (w, c) in words.iter_mut().zip(leaf.chunks_exact(8)) {
        *w = u64::from_le_bytes(c.try_into().ok()?);
    }
    Some(bin_hash_leaf_words(DigestWidth::W48, tree, index, &words[..leaf.len() / 8]))
}

/// The root a one-leaf opening climbs to (`binPathRoot`): `None` for a malformed leaf or path, or
/// an `index` outside a tree of height `path.len() / 48`.
pub fn bin_path_root(tree: u64, index: u64, leaf: &[u8], path: &[u8]) -> Option<Digest48> {
    if path.len() % 48 != 0 || path.len() / 48 > MAX_PATH {
        return None;
    }
    let leaf_digest = bin_hash_leaf_wire(tree, index, leaf)?;
    let mut sibs = [[0u8; 48]; MAX_PATH];
    for (s, c) in sibs.iter_mut().zip(path.chunks_exact(48)) {
        s.copy_from_slice(c);
    }
    bin_root_from_path(DigestWidth::W48, tree, index as usize, leaf_digest, &sibs[..path.len() / 48])
}

/// Whether a one-leaf opening reaches `root` (`binVerifyPath`).
pub fn bin_verify_path(tree: u64, index: u64, leaf: &[u8], path: &[u8], root: &Digest48) -> bool {
    bin_path_root(tree, index, leaf, path).is_some_and(|r| &r == root)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use dsig_binfield::merkle::{hash_leaf_ext, hash_leaf_gf64, BinMerkleTree};
    use dsig_binfield::{BinExt, BinTranscript, GF2_64};
    use std::string::String;
    use std::vec::Vec;
    use std::{format, vec};

    fn splitmix(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn hex(bs: &[u8]) -> String {
        bs.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn ext_words(e: &BinExt) -> [u64; 5] {
        core::array::from_fn(|i| e.0[i].0)
    }

    fn ext_of(w: [u64; 5]) -> BinExt {
        BinExt(core::array::from_fn(|i| GF2_64(w[i])))
    }

    fn ext_bytes(es: &[BinExt]) -> Vec<u8> {
        es.iter().flat_map(|e| ext_words(e).into_iter().flat_map(u64::to_le_bytes)).collect()
    }

    /// A schedule built from `BinTranscript` calls: the ops and the words the real transcript drew.
    fn transcript_schedule() -> (Vec<DuplexOp>, Vec<u64>) {
        let ctx = b"dreggference/zku1-sub/kat";
        let mut t = BinTranscript::new(ctx);
        let mut ops = vec![DuplexOp::Absorb(dsig_binfield::transcript::FORMAT_WORD), DuplexOp::Absorb(ctx.len() as u64)];
        for c in ctx.chunks(8) {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            ops.push(DuplexOp::Absorb(u64::from_le_bytes(w)));
        }
        let mut drawn = Vec::new();
        let mut s = 7u64;
        let e = ext_of(core::array::from_fn(|_| splitmix(&mut s)));
        t.absorb_ext(b"kat", &[e]);
        ops.extend(ext_words(&e).map(DuplexOp::Absorb));
        let r = t.challenge_ext();
        drawn.extend(ext_words(&r));
        ops.extend([DuplexOp::Draw; 5]);
        t.absorb_word(b"kat", 0xdead_beef);
        ops.push(DuplexOp::Absorb(0xdead_beef));
        t.align();
        ops.push(DuplexOp::Align);
        let digest: [u8; 48] = core::array::from_fn(|_| (splitmix(&mut s) & 0xff) as u8);
        t.absorb_digest(b"kat", &digest);
        ops.extend(digest.chunks_exact(8).map(|c| DuplexOp::Absorb(u64::from_le_bytes(c.try_into().unwrap()))));
        for _ in 0..20 {
            drawn.push(t.draw_word());
            ops.push(DuplexOp::Draw);
        }
        for _ in 0..33 {
            let w = splitmix(&mut s);
            t.absorb_word(b"kat", w);
            ops.push(DuplexOp::Absorb(w));
        }
        t.align();
        ops.push(DuplexOp::Align);
        t.align();
        ops.push(DuplexOp::Align);
        drawn.push(t.draw_word());
        ops.push(DuplexOp::Draw);
        (ops, drawn)
    }

    struct PathKat {
        tree: u64,
        index: u64,
        leaf: Vec<u8>,
        path: Vec<u8>,
        root: [u8; 48],
    }

    fn path_kats() -> Vec<PathKat> {
        let mut s = 99u64;
        // Stage 0: a height-5 tree of four-element `GF(2^64)` fibers.
        let fibers0: Vec<Vec<GF2_64>> = (0..32).map(|_| (0..4).map(|_| GF2_64(splitmix(&mut s))).collect()).collect();
        let t0 = BinMerkleTree::from_leaves(0, 32, |i| hash_leaf_gf64(0, i as u64, &fibers0[i]));
        // Stage 2: a height-3 tree of two-element `GF(2^320)` fibers.
        let fibers2: Vec<Vec<BinExt>> =
            (0..8).map(|_| (0..2).map(|_| ext_of(core::array::from_fn(|_| splitmix(&mut s)))).collect()).collect();
        let t2 = BinMerkleTree::from_leaves(2, 8, |i| hash_leaf_ext(2, i as u64, &fibers2[i]));
        let mut out = Vec::new();
        for idx in [11usize, 0, 31] {
            out.push(PathKat {
                tree: 0,
                index: idx as u64,
                leaf: fibers0[idx].iter().flat_map(|g| g.0.to_le_bytes()).collect(),
                path: t0.path(idx, 0).concat(),
                root: t0.root(),
            });
        }
        out.push(PathKat {
            tree: 2,
            index: 5,
            leaf: ext_bytes(&fibers2[5]),
            path: t2.path(5, 0).concat(),
            root: t2.root(),
        });
        out
    }

    fn json_words<I: IntoIterator<Item = u64>>(ws: I) -> String {
        let v: Vec<String> = ws.into_iter().map(|w| format!("\"0x{w:x}\"")).collect();
        format!("[{}]", v.join(","))
    }

    fn lean_words<I: IntoIterator<Item = u64>>(ws: I) -> String {
        let v: Vec<String> = ws.into_iter().map(|w| format!("0x{w:x}")).collect();
        format!("[{}]", v.join(", "))
    }

    /// The KAT files: `dreggference/evm/artifacts/kats/zku1_sub.json` (Foundry) and
    /// `Dreggference/Evm/Zku1SemVmVerifierKatData.lean` (Lean), from `dsig_field` / `dsig_binfield`.
    fn kat_files() -> (String, String) {
        let mut s = 0x5eed_u64;
        let mut j = Vec::<String>::new();
        let mut l = Vec::<String>::new();

        let st_in: [u64; 25] = core::array::from_fn(|_| splitmix(&mut s));
        let mut st_out = st_in;
        keccak_p12(&mut st_out);
        j.push(format!("\"keccak_in\":{}", json_words(st_in)));
        j.push(format!("\"keccak_out\":{}", json_words(st_out)));
        l.push(format!("def keccakIn : List Nat := {}", lean_words(st_in)));
        l.push(format!("def keccakOut : List Nat := {}", lean_words(st_out)));

        let (ops, drawn) = transcript_schedule();
        let mut buf = [0u64; 64];
        let n = duplex_run(&ops, &mut buf).unwrap();
        assert_eq!(&buf[..n], drawn.as_slice(), "duplex_run draws what BinTranscript drew");
        let op_words: Vec<String> = ops.iter().map(|o| format!("\"0x{:x}\"", o.word())).collect();
        j.push(format!("\"transcript_ops\":[{}]", op_words.join(",")));
        j.push(format!("\"transcript_drawn\":{}", json_words(drawn.iter().copied())));
        let lops: Vec<String> = ops.iter().map(|o| format!("0x{:x}", o.word())).collect();
        l.push(format!("def transcriptOps : List Nat := [{}]", lops.join(", ")));
        l.push(format!("def transcriptDrawn : List Nat := {}", lean_words(drawn.iter().copied())));

        let (ga, gb): (Vec<u64>, Vec<u64>) = (0..8).map(|_| (splitmix(&mut s), splitmix(&mut s))).unzip();
        let gc: Vec<u64> = ga.iter().zip(&gb).map(|(&a, &b)| (GF2_64(a) * GF2_64(b)).0).collect();
        j.push(format!("\"gf64\":{{\"a\":{},\"b\":{},\"c\":{}}}", json_words(ga.clone()), json_words(gb.clone()), json_words(gc.clone())));
        l.push(format!("def gf64A : List Nat := {}", lean_words(ga)));
        l.push(format!("def gf64B : List Nat := {}", lean_words(gb)));
        l.push(format!("def gf64C : List Nat := {}", lean_words(gc)));

        let mut ea = Vec::new();
        let mut eb = Vec::new();
        let mut ec = Vec::new();
        for _ in 0..4 {
            let a: [u64; 5] = core::array::from_fn(|_| splitmix(&mut s));
            let b: [u64; 5] = core::array::from_fn(|_| splitmix(&mut s));
            ea.extend(a);
            eb.extend(b);
            ec.extend(ext_words(&(ext_of(a) * ext_of(b))));
        }
        j.push(format!("\"ext\":{{\"a\":{},\"b\":{},\"c\":{}}}", json_words(ea.clone()), json_words(eb.clone()), json_words(ec.clone())));
        l.push(format!("def extA : List Nat := {}", lean_words(ea)));
        l.push(format!("def extB : List Nat := {}", lean_words(eb)));
        l.push(format!("def extC : List Nat := {}", lean_words(ec)));

        let left: [u8; 48] = core::array::from_fn(|_| splitmix(&mut s) as u8);
        let right: [u8; 48] = core::array::from_fn(|_| splitmix(&mut s) as u8);
        let node = bin_hash_node(DigestWidth::W48, 3, 7, 21, &left, &right);
        j.push(format!(
            "\"node\":{{\"tree\":3,\"level\":7,\"index\":21,\"children\":\"0x{}{}\",\"digest\":\"0x{}\"}}",
            hex(&left),
            hex(&right),
            hex(&node)
        ));
        l.push(format!("def nodeChildren : String := \"{}{}\"", hex(&left), hex(&right)));
        l.push(format!("def nodeDigest : String := \"{}\"", hex(&node)));

        let kats = path_kats();
        let mut jp = Vec::new();
        let mut lp = Vec::new();
        for k in &kats {
            jp.push(format!(
                "{{\"tree\":{},\"index\":{},\"leaf\":\"0x{}\",\"path\":\"0x{}\",\"root\":\"0x{}\"}}",
                k.tree,
                k.index,
                hex(&k.leaf),
                hex(&k.path),
                hex(&k.root)
            ));
            lp.push(format!("  ({}, {}, \"{}\", \"{}\", \"{}\")", k.tree, k.index, hex(&k.leaf), hex(&k.path), hex(&k.root)));
        }
        j.push(format!("\"paths\":[{}]", jp.join(",")));
        l.push(format!(
            "/-- `(tree, index, leaf wire bytes, siblings, root)`. -/\ndef pathKats : List (Nat × Nat × String × String × String) := [\n{}]",
            lp.join(",\n")
        ));

        let json = format!("{{{}}}\n", j.join(",\n"));
        let lean = format!(
            "/-\n# `Dreggference.Evm.Zku1SemVmVerifierKatData` — known answers for `Zku1SemVmVerifier`\n\n\
             Written by `dreggference-wire` `zku1_sub::tests::kat_files_are_current`\n\
             (`ZKU1_SUB_WRITE_KATS=1`) from `dsig_field` (`keccak_p12`, `Duplex`, `binmerkle`) and\n\
             `dsig_binfield` (`GF2_64`, `BinExt`, `BinTranscript`, `BinMerkleTree`); do not edit.\n-/\n\
             namespace Dreggference.Evm.Zku1.Kat\n\n{}\n\nend Dreggference.Evm.Zku1.Kat\n",
            l.join("\n\n")
        );
        (json, lean)
    }

    fn repo_path(rel: &str) -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
    }

    #[test]
    fn kat_files_are_current() {
        let (json, lean) = kat_files();
        let jp = repo_path("evm/artifacts/kats/zku1_sub.json");
        let lp = repo_path("lean/Dreggference/Evm/Zku1SemVmVerifierKatData.lean");
        if std::env::var_os("ZKU1_SUB_WRITE_KATS").is_some() {
            std::fs::write(&jp, &json).unwrap();
            std::fs::write(&lp, &lean).unwrap();
        }
        // `ZKU1_SUB_KAT_JSON=PATH` writes the Foundry file to PATH instead of comparing it
        // (scripts/emit-all, which compares the file itself).
        if let Some(out) = std::env::var_os("ZKU1_SUB_KAT_JSON") {
            std::fs::write(out, &json).unwrap();
        } else {
            assert_eq!(std::fs::read_to_string(&jp).unwrap(), json, "zku1_sub.json is stale");
        }
        assert_eq!(std::fs::read_to_string(&lp).unwrap(), lean, "Zku1SemVmVerifierKatData.lean is stale");
    }

    #[test]
    fn paths_verify_and_refuse_mutations() {
        for k in path_kats() {
            assert_eq!(bin_path_root(k.tree, k.index, &k.leaf, &k.path), Some(k.root));
            assert!(bin_verify_path(k.tree, k.index, &k.leaf, &k.path, &k.root));
            let mut sib = k.path.clone();
            sib[17] ^= 1;
            assert!(!bin_verify_path(k.tree, k.index, &k.leaf, &sib, &k.root), "mutated sibling");
            let mut root = k.root;
            root[0] ^= 0x80;
            assert!(!bin_verify_path(k.tree, k.index, &k.leaf, &k.path, &root), "mutated root");
            let mut leaf = k.leaf.clone();
            leaf[3] ^= 4;
            assert!(!bin_verify_path(k.tree, k.index, &leaf, &k.path, &k.root), "mutated leaf");
            assert!(!bin_verify_path(k.tree, k.index ^ 1, &k.leaf, &k.path, &k.root), "moved leaf");
            assert!(!bin_verify_path(k.tree + 1, k.index, &k.leaf, &k.path, &k.root), "other stage");
            let short = &k.path[..k.path.len() - 48];
            assert!(!bin_verify_path(k.tree, k.index, &k.leaf, short, &k.root), "short path");
            assert_eq!(bin_path_root(k.tree, k.index | (1 << 40), &k.leaf, &k.path), None, "index outside the tree");
        }
    }

    #[test]
    fn duplex_ops_round_trip_and_refuse_mutation() {
        let (ops, drawn) = transcript_schedule();
        for o in &ops {
            assert_eq!(DuplexOp::from_word(o.word()), Some(*o));
        }
        assert_eq!(DuplexOp::from_word(OP_ALIGN + 1), None);
        let mut ops2 = ops.clone();
        let i = ops2.iter().position(|o| matches!(o, DuplexOp::Absorb(_))).unwrap() + 3;
        if let DuplexOp::Absorb(w) = ops2[i] {
            ops2[i] = DuplexOp::Absorb(w ^ 1);
        }
        let mut buf = [0u64; 64];
        let n = duplex_run(&ops2, &mut buf).unwrap();
        assert_eq!(n, drawn.len());
        assert_ne!(&buf[..n], drawn.as_slice(), "a changed absorbed word changes every draw after it");
        assert_eq!(duplex_run(&ops, &mut [0u64; 3]), None, "out too short");
    }
}
