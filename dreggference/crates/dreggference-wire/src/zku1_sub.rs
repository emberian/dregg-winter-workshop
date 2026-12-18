// SPDX-License-Identifier: AGPL-3.0-or-later
//! The duplex schedule format of `Zku1SemVmVerifier.bin`
//! (`dreggference/lean/Dreggference/Evm/Zku1SemVmVerifier.lean`), for no_std hosts: the word
//! duplex transcript (`dsig_field::Duplex`) driven by op words `w < 2^64` (absorb `w`),
//! [`OP_DRAW`], [`OP_ALIGN`]. The tests write the contract's known answers (`kat_files`) from
//! `dsig_field` and `dsig_binfield`, the Merkle ones in the Keccak suite at 32-byte digests
//! (`BinMerkleHash::keccak(DigestWidth::W32)`), which the contract's Merkle entry points compute
//! with one native `KECCAK256` a node. A `ZKU1` receipt is not verified here: see the module
//! documentation of `Zku1SemVmVerifier.lean` for what the full verifier needs.

use dsig_field::Duplex;

pub use dsig_field::keccak::keccak_p12;

/// The op word that draws one word.
pub const OP_DRAW: u128 = 1 << 64;
/// The op word that aligns the transcript (`Duplex::align`).
pub const OP_ALIGN: u128 = (1 << 64) + 1;
/// Most ops one `duplexRun` call takes.
pub const MAX_OPS: usize = 4096;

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

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use dsig_binfield::merkle::{BinDigest, BinMerkleHash, BinMerkleTree, DigestWidth};
    use dsig_binfield::{BinExt, BinTranscript, GF2_64};

    /// The suite of the contract's Merkle entry points.
    const K32: BinMerkleHash = BinMerkleHash::keccak(DigestWidth::W32);

    fn d32(d: &BinDigest) -> [u8; 32] {
        d[..32].try_into().unwrap()
    }

    fn digest_of(b: &[u8]) -> BinDigest {
        let mut d = [0u8; 48];
        d[..32].copy_from_slice(b);
        d
    }

    fn uint256(n: usize) -> [u8; 32] {
        let mut b = [0u8; 32];
        b[24..].copy_from_slice(&(n as u64).to_be_bytes());
        b
    }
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
        root: [u8; 32],
    }

    fn path_kats() -> Vec<PathKat> {
        let mut s = 99u64;
        // Stage 0: a height-5 tree of four-element `GF(2^64)` fibers.
        let fibers0: Vec<Vec<GF2_64>> = (0..32).map(|_| (0..4).map(|_| GF2_64(splitmix(&mut s))).collect()).collect();
        let t0 = BinMerkleTree::from_leaves_with_hash(K32, 0, 32, |i| K32.hash_field_leaf(0, i as u64, &fibers0[i]));
        // Stage 2: a height-3 tree of two-element `GF(2^320)` fibers.
        let fibers2: Vec<Vec<BinExt>> =
            (0..8).map(|_| (0..2).map(|_| ext_of(core::array::from_fn(|_| splitmix(&mut s)))).collect()).collect();
        let t2 = BinMerkleTree::from_leaves_with_hash(K32, 2, 8, |i| K32.hash_field_leaf(2, i as u64, &fibers2[i]));
        let mut out = Vec::new();
        for idx in [11usize, 0, 31] {
            out.push(PathKat {
                tree: 0,
                index: idx as u64,
                leaf: fibers0[idx].iter().flat_map(|g| g.0.to_le_bytes()).collect(),
                path: t0.path(idx, 0).iter().flat_map(d32).collect(),
                root: d32(&t0.root()),
            });
        }
        out.push(PathKat {
            tree: 2,
            index: 5,
            leaf: ext_bytes(&fibers2[5]),
            path: t2.path(5, 0).iter().flat_map(d32).collect(),
            root: d32(&t2.root()),
        });
        for k in &out {
            // A field leaf's payload is its wire bytes.
            let fiber_leaf = if k.tree == 0 {
                K32.hash_field_leaf(0, k.index, &fibers0[k.index as usize])
            } else {
                K32.hash_field_leaf(2, k.index, &fibers2[k.index as usize])
            };
            assert_eq!(K32.hash_leaf(k.tree, k.index, &k.leaf), fiber_leaf);
        }
        out
    }

    /// Merged openings of tree 0 at height 17 over 512-byte leaves at `q` indices, in the format of
    /// `Jsp2Tree.binVerifyJsp2Tree`: the 32-byte root, the count as a big-endian word, the
    /// `(index word, leaf)` records in index order, the 32-byte siblings in `BinMerkleTree::open`
    /// order. The leaves away from the queries are arbitrary digests.
    fn jsp2_openings() -> Vec<(usize, Vec<u8>)> {
        let n = 1usize << 17;
        let mut s = 0x1517_u64;
        let mut out = Vec::new();
        for q in [1usize, 16, 58] {
            let span = n / q;
            let idx: Vec<usize> = (0..q).map(|k| k * span + (splitmix(&mut s) as usize) % span).collect();
            let leaves: Vec<Vec<u8>> = (0..q).map(|_| (0..512).map(|_| splitmix(&mut s) as u8).collect()).collect();
            let fill = splitmix(&mut s);
            let t = BinMerkleTree::from_leaves_with_hash(K32, 0, n, |i| match idx.binary_search(&i) {
                Ok(k) => K32.hash_leaf(0, i as u64, &leaves[k]),
                Err(_) => {
                    let mut st = fill ^ i as u64;
                    let w: [u8; 32] = core::array::from_fn(|_| splitmix(&mut st) as u8);
                    digest_of(&w)
                }
            });
            let sibs = t.open(&idx);
            let opened: Vec<(usize, BinDigest)> =
                idx.iter().zip(&leaves).map(|(&i, l)| (i, K32.hash_leaf(0, i as u64, l))).collect();
            assert_eq!(K32.root_from_opening(0, 17, &opened, &sibs), Some(t.root()));
            let mut o = d32(&t.root()).to_vec();
            o.extend_from_slice(&uint256(q));
            for (&i, l) in idx.iter().zip(&leaves) {
                o.extend_from_slice(&uint256(i));
                o.extend_from_slice(l);
            }
            for d in &sibs {
                o.extend_from_slice(&d[..32]);
            }
            out.push((q, o));
        }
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

        let left: [u8; 32] = core::array::from_fn(|_| splitmix(&mut s) as u8);
        let right: [u8; 32] = core::array::from_fn(|_| splitmix(&mut s) as u8);
        let node = d32(&K32.hash_node(3, 7, 21, &digest_of(&left), &digest_of(&right)));
        j.push(format!(
            "\"node\":{{\"tree\":3,\"level\":7,\"index\":21,\"left\":\"0x{}\",\"right\":\"0x{}\",\"digest\":\"0x{}\"}}",
            hex(&left),
            hex(&right),
            hex(&node)
        ));
        l.push(format!("def nodeLeft : String := \"{}\"", hex(&left)));
        l.push(format!("def nodeRight : String := \"{}\"", hex(&right)));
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
        let jsp2 = jsp2_openings();
        let jq: Vec<String> = jsp2.iter().map(|(q, o)| format!("\"q{q}\":\"0x{}\"", hex(o))).collect();
        j.push(format!("\"jsp2\":{{{}}}", jq.join(",")));
        let (_, q16) = jsp2.iter().find(|(q, _)| *q == 16).unwrap();
        l.push(format!(
            "/-- A merged opening of tree 0 at height 17, 16 queries, in `binVerifyJsp2Tree`'s format. -/\ndef jsp2Q16 : String := \"{}\"",
            hex(q16)
        ));
        l.push(format!(
            "/-- `(tree, index, leaf wire bytes, siblings, root)`. -/\ndef pathKats : List (Nat × Nat × String × String × String) := [\n{}]",
            lp.join(",\n")
        ));

        let json = format!("{{{}}}\n", j.join(",\n"));
        let lean = format!(
            "/-\n# `Dreggference.Evm.Zku1SemVmVerifierKatData` — known answers for `Zku1SemVmVerifier`\n\n\
             Written by `dreggference-wire` `zku1_sub::tests::kat_files_are_current`\n\
             (`ZKU1_SUB_WRITE_KATS=1`) from `dsig_field` (`keccak_p12`, `Duplex`) and `dsig_binfield`\n\
             (`GF2_64`, `BinExt`, `BinTranscript`, `BinMerkleTree` in the Keccak suite at 32 bytes); do not edit.\n-/\n\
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

    /// The root `binPathRoot` returns: the leaf of the wire bytes climbed over the 32-byte siblings.
    fn one_leaf_root(tree: u64, index: u64, leaf: &[u8], path: &[u8]) -> Option<[u8; 32]> {
        let sibs: Vec<BinDigest> = path.chunks_exact(32).map(digest_of).collect();
        let opened = [(index as usize, K32.hash_leaf(tree, index, leaf))];
        K32.root_from_opening(tree, sibs.len(), &opened, &sibs).map(|r| d32(&r))
    }

    #[test]
    fn keccak_paths_reach_their_roots_and_moved_inputs_do_not() {
        for k in path_kats() {
            assert_eq!(one_leaf_root(k.tree, k.index, &k.leaf, &k.path), Some(k.root));
            let mut sib = k.path.clone();
            sib[17] ^= 1;
            assert_ne!(one_leaf_root(k.tree, k.index, &k.leaf, &sib), Some(k.root), "changed sibling");
            let mut leaf = k.leaf.clone();
            leaf[3] ^= 4;
            assert_ne!(one_leaf_root(k.tree, k.index, &leaf, &k.path), Some(k.root), "changed leaf");
            assert_ne!(one_leaf_root(k.tree, k.index ^ 1, &k.leaf, &k.path), Some(k.root), "moved leaf");
            assert_ne!(one_leaf_root(k.tree + 1, k.index, &k.leaf, &k.path), Some(k.root), "other tree");
            let short = &k.path[..k.path.len() - 32];
            assert_ne!(one_leaf_root(k.tree, k.index, &k.leaf, short), Some(k.root), "short path");
            let height = k.path.len() / 32;
            assert_eq!(one_leaf_root(k.tree, k.index + (1 << height), &k.leaf, &k.path), None, "index outside the tree");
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
