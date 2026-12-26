// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bytes of an opening, read where the compiled parser says: `Dsig.Verifier.BinPcsBytesC`
//! (dsig-v2/lean/Dsig/Verifier/BinPcsBytesC.lean, compiled and linked by `build.rs`).
//!
//! [`OpeningBytes`] holds the bytes [`BinPcsProof::to_bytes`] writes and the table `bpb_parse` makes
//! of them, and is what the operations of [`crate::lean_arena`] that read the proof read. The Lean
//! proof (`Dsig.Verifier.BinPcsBytesCSound`) is about the instance whose operations are these, on a
//! table of a word a slot: `parse` accepts exactly the bytes `BinPcsVerify.decodeProof` decodes
//! (`parse_iff`), and the readers then give the decoded proof's words, and the places of its
//! elements, symbols and digests (`parse_reads`). So the proof the compiled verifier's theorems speak
//! of is `decodeProof` of these bytes, whoever made the [`BinPcsProof`] and however. The operations:
//!
//! * `bpb_len()`: the number of bytes; `bpb_word(w)`: the little-endian word of bytes
//!   `8 w .. 8 w + 8`, what is past the end read as zero;
//! * `bpb_out(t, s, v)`: writes `v` to slot `s` and returns `t`; `bpb_tab(t, s)`: slot `s`, zero before it is
//!   written. A write past the table's [`SLOTS`] marks the parse refused; the code makes none.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest};
use crate::{BinExt, BinPcsProof, GF2_64};

unsafe extern "C" {
    fn bpb_parse(cx: u64, dw: u64, t: u64) -> u64;
    fn bpb_pword_at(cx: u64, t: u64, k: u64, i: u64) -> u64;
    fn bpb_val_at(cx: u64, t: u64, k: u64, i: u64) -> u64;
    fn bpb_base_at(cx: u64, t: u64, s: u64, i: u64) -> u64;
    fn bpb_root_at(cx: u64, t: u64, i: u64) -> u64;
    fn bpb_sib_at(cx: u64, t: u64, s: u64, j: u64) -> u64;
}

/// The slots of the table: eight, then three for each of 64 openings.
const SLOTS: usize = 200;

/// The place that is none (`BinPcsBytesC.bad`).
const BAD: u64 = u64::MAX;

/// An opening's bytes by words, and the table of its parts.
pub(crate) struct OpeningBytes {
    words: Vec<u64>,
    len: u64,
    /// The words of a digest.
    dw: u64,
    tab: Vec<u64>,
    past: bool,
}

impl OpeningBytes {
    /// The bytes of `proof`, parsed; `None` when they are not an opening's.
    pub(crate) fn of(proof: &BinPcsProof) -> Option<Self> {
        Self::parse(&proof.to_bytes(), proof.digest_width.bytes())
    }

    /// `bytes` parsed as an opening whose digests are `db` bytes; `None` when they are not one's.
    pub(crate) fn parse(bytes: &[u8], db: usize) -> Option<Self> {
        let words = bytes
            .chunks(8)
            .map(|c| {
                let mut w = [0u8; 8];
                w[..c.len()].copy_from_slice(c);
                u64::from_le_bytes(w)
            })
            .collect();
        let mut o = Self { words, len: bytes.len() as u64, dw: db as u64 / 8, tab: vec![0; SLOTS], past: false };
        let cx = &raw mut o as usize as u64;
        // SAFETY: the compiled code reaches `o` only through the operations below, each given
        // `cx`; `o` is not otherwise used until the call returns.
        unsafe { bpb_parse(cx, o.dw, 0) };
        (o.tab[0] == 1 && !o.past).then_some(o)
    }

    /// Run the reader `f` on this opening's address.
    fn read(&self, f: impl FnOnce(u64) -> u64) -> u64 {
        f(&raw const *self as usize as u64)
    }

    fn word(&self, w: u64) -> u64 {
        usize::try_from(w).ok().and_then(|w| self.words.get(w)).copied().unwrap_or(0)
    }

    /// `BinPcsC`'s `pword k i`: a length, the nonce or a root's word (`BinPcsCModel.pwordM`).
    pub(crate) fn pword(&self, k: u64, i: u64) -> u64 {
        // SAFETY: the readers read this opening through `bpb_word` and `bpb_tab` alone, for the
        // duration of the call; so in the methods after this one.
        self.read(|cx| unsafe { bpb_pword_at(cx, 0, k, i) })
    }

    /// `BinPcsC`'s `pext k i`: an element, a base symbol at `k = 4`; zero past what the opening holds
    /// (`BinPcsCModel.pextM`).
    pub(crate) fn pext(&self, k: u64, i: u64) -> BinExt {
        // SAFETY: as in `pword`.
        match self.read(|cx| unsafe { bpb_val_at(cx, 0, k, i) }) {
            BAD => BinExt::ZERO,
            w if k == 4 => BinExt::from_gf64(GF2_64(self.word(w))),
            w => BinExt(core::array::from_fn(|j| GF2_64(self.word(w + j as u64)))),
        }
    }

    /// Base symbols `i .. i + n` of opening `tree`, those there are.
    pub(crate) fn base(&self, tree: u64, i: u64, n: u64) -> Vec<GF2_64> {
        let mut out = Vec::new();
        for j in i..i.saturating_add(n) {
            // SAFETY: as in `pword`.
            match self.read(|cx| unsafe { bpb_base_at(cx, 0, tree, j) }) {
                BAD => break,
                w => out.push(GF2_64(self.word(w))),
            }
        }
        out
    }

    /// Inner root `i`.
    pub(crate) fn root(&self, i: u64) -> Option<BinDigest> {
        // SAFETY: as in `pword`.
        self.digest(self.read(|cx| unsafe { bpb_root_at(cx, 0, i) }))
    }

    /// Sibling `j` of opening `s`.
    pub(crate) fn sibling(&self, s: u64, j: u64) -> Option<BinDigest> {
        // SAFETY: as in `pword`.
        self.digest(self.read(|cx| unsafe { bpb_sib_at(cx, 0, s, j) }))
    }

    /// The digest at word `w`, zero past its width.
    fn digest(&self, w: u64) -> Option<BinDigest> {
        (w != BAD).then(|| {
            let mut d = [0u8; BIN_DIGEST_BYTES];
            for (j, c) in d.chunks_exact_mut(8).take(self.dw as usize).enumerate() {
                c.copy_from_slice(&self.word(w + j as u64).to_le_bytes());
            }
            d
        })
    }
}

/// # Safety
/// `cx` is the address of the opening a method of [`OpeningBytes`] passed, for the duration of its
/// call into the compiled code.
unsafe fn opening<'b>(cx: u64) -> &'b OpeningBytes {
    unsafe { &*(cx as usize as *const OpeningBytes) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpb_len(cx: u64) -> u64 {
    unsafe { opening(cx) }.len
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpb_word(cx: u64, w: u64) -> u64 {
    unsafe { opening(cx) }.word(w)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpb_out(cx: u64, t: u64, s: u64, v: u64) -> u64 {
    // SAFETY: only `bpb_parse` writes, and `OpeningBytes::parse` gave it an address it may write.
    let o = unsafe { &mut *(cx as usize as *mut OpeningBytes) };
    match usize::try_from(s).ok().and_then(|s| o.tab.get_mut(s)) {
        Some(slot) => *slot = v,
        None => o.past = true,
    }
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpb_tab(cx: u64, _t: u64, s: u64) -> u64 {
    usize::try_from(s).ok().and_then(|s| unsafe { opening(cx) }.tab.get(s)).copied().unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merkle::DigestWidth;
    use crate::pcs::TreeOpening;
    use dsig_field::rng::SplitMix64;

    const WIDTHS: [DigestWidth; 3] = [DigestWidth::W32, DigestWidth::W40, DigestWidth::W48];

    fn ext(rng: &mut SplitMix64) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// A proof of random parts and random lengths, the limits' edges among them.
    fn random_proof(rng: &mut SplitMix64, width: DigestWidth) -> BinPcsProof {
        let mut n = |most: u64| (rng.next_u64() % (most + 1)) as usize;
        let (lanes, sc, terms, roots, fin, opens, cans) = (n(2), n(6), n(6), n(3), n(9), n(4), n(2));
        let sizes: Vec<[usize; 3]> = (0..opens).map(|_| [n(9), n(5), n(4)]).collect();
        let canopies: Vec<usize> = (0..cans).map(|_| 1 + n(3)).collect();
        let digest = |rng: &mut SplitMix64| {
            let mut d = [0u8; BIN_DIGEST_BYTES];
            d[..width.bytes()].fill_with(|| rng.next_u64() as u8);
            d
        };
        BinPcsProof {
            lane_evals: (0..lanes).map(|_| core::array::from_fn(|_| ext(rng))).collect(),
            sumcheck: (0..sc).map(|_| [ext(rng), ext(rng)]).collect(),
            fold_terms: (0..terms).map(|_| [ext(rng), ext(rng)]).collect(),
            inner_roots: (0..roots).map(|_| digest(rng)).collect(),
            final_coeffs: (0..fin).map(|_| ext(rng)).collect(),
            openings: sizes
                .iter()
                .map(|&[b, e, s]| TreeOpening {
                    base_fibers: (0..b).map(|_| GF2_64(rng.next_u64())).collect(),
                    ext_fibers: (0..e).map(|_| ext(rng)).collect(),
                    siblings: (0..s).map(|_| digest(rng)).collect(),
                })
                .collect(),
            pow_nonce: rng.next_u64(),
            canopies: canopies.iter().map(|&c| (0..c).map(|_| digest(rng)).collect()).collect(),
            digest_width: width,
        }
    }

    /// The compiled readers give every part of the proof the bytes were written from, and nothing
    /// one past any of them or at the largest index.
    #[test]
    fn compiled_readers_give_the_proof_that_was_written() {
        const M: u64 = u64::MAX;
        let mut rng = SplitMix64::new(71);
        for round in 0..60 {
            let p = random_proof(&mut rng, WIDTHS[round % 3]);
            let o = OpeningBytes::of(&p).expect("a written proof parses");
            let lens = [
                p.lane_evals.len(),
                p.sumcheck.len(),
                p.fold_terms.len(),
                p.inner_roots.len(),
                p.final_coeffs.len(),
                p.openings.len(),
                p.canopies.len(),
                0,
            ];
            for (i, &n) in lens.iter().enumerate() {
                assert_eq!(o.pword(0, i as u64), n as u64, "length {i}");
            }
            assert_eq!((o.pword(0, M), o.pword(1, 0), o.pword(6, 0), o.pword(M, M)), (0, p.pow_nonce, 0, 0));
            let elements = |k: u64, want: Vec<BinExt>| {
                for (i, &x) in want.iter().enumerate() {
                    assert_eq!(o.pext(k, i as u64), x, "element {i} of kind {k}");
                }
                assert_eq!((o.pext(k, want.len() as u64), o.pext(k, M)), (BinExt::ZERO, BinExt::ZERO), "past kind {k}");
            };
            elements(0, p.lane_evals.iter().flatten().copied().collect());
            elements(1, p.sumcheck.iter().flatten().copied().collect());
            elements(2, p.fold_terms.iter().flatten().copied().collect());
            elements(3, p.final_coeffs.clone());
            elements(4, p.openings.first().map_or(vec![], |t| t.base_fibers.iter().map(|&x| BinExt::from_gf64(x)).collect()));
            for (s, t) in p.openings.iter().enumerate() {
                let s = s as u64;
                if s > 0 {
                    elements(4 + s, t.ext_fibers.clone());
                }
                let lens = [t.siblings.len(), t.base_fibers.len(), t.ext_fibers.len()].map(|n| n as u64);
                assert_eq!([o.pword(3, s), o.pword(4, s), o.pword(5, s)], lens);
                assert_eq!(o.base(s, 0, M), t.base_fibers);
                assert_eq!(o.base(s, 1, 2), t.base_fibers.iter().skip(1).take(2).copied().collect::<Vec<_>>());
                assert_eq!(o.base(s, M, M), vec![]);
                assert_eq!((0..lens[0] + 1).map_while(|j| o.sibling(s, j)).collect::<Vec<_>>(), t.siblings);
                assert_eq!(o.sibling(s, M), None);
            }
            let s = p.openings.len() as u64;
            for s in [s, M] {
                assert_eq!((o.pword(3, s), o.pword(4, s), o.pword(5, s)), (0, 0, 0));
                assert_eq!((o.base(s, 0, 4), o.sibling(s, 0)), (vec![], None));
            }
            assert_eq!((o.pext(4 + s.max(1), 0), o.pext(M, 0)), (BinExt::ZERO, BinExt::ZERO));
            assert_eq!((0..5).map_while(|i| o.root(i)).collect::<Vec<_>>(), p.inner_roots);
            assert_eq!(o.root(M), None);
            for i in 0..8 * p.inner_roots.len() as u64 + 8 {
                let want = p.inner_roots.get(i as usize / 8).and_then(|d| d.get(8 * (i as usize % 8)..)?.first_chunk());
                assert_eq!(o.pword(2, i), want.map_or(0, |c| u64::from_le_bytes(*c)), "root word {i}");
            }
        }
    }

    /// The compiled parser and [`BinPcsProof::from_bytes`] accept the same bytes: a written proof, cut
    /// after any byte, with bytes after it, with any one word replaced by a count near a limit
    /// or one whose bytes wrap a 64-bit length, and at the other digest widths.
    #[test]
    fn the_compiled_parser_refuses_what_from_bytes_refuses() {
        let mut rng = SplitMix64::new(72);
        let (mut taken, mut refused) = (0, 0);
        let mut agree = |bytes: &[u8], width: DigestWidth, what: &str| {
            let want = <BinPcsProof>::from_bytes(bytes, width).is_some();
            assert_eq!(OpeningBytes::parse(bytes, width.bytes()).is_some(), want, "{what}");
            *if want { &mut taken } else { &mut refused } += 1;
        };
        for round in 0..12 {
            let width = WIDTHS[round % 3];
            let mut p = random_proof(&mut rng, width);
            p.lane_evals.truncate(round / 11);
            let bytes = p.to_bytes();
            for w in WIDTHS {
                agree(&bytes, w, "another width");
            }
            for cut in 0..bytes.len() {
                agree(&bytes[..cut], width, "cut");
            }
            for extra in 1..=17 {
                agree(&[&bytes[..], &vec![0; extra]].concat(), width, "bytes after the proof");
            }
            for w in 0..bytes.len() / 8 {
                let old = u64::from_le_bytes(*bytes[8 * w..].first_chunk().unwrap());
                let db = width.bytes() as u64;
                for new in [
                    0, 1, old.wrapping_add(1), old.wrapping_sub(1), 64, 65, 1024, 4097, 1 << 20, 1 << 32, 1 << 59, 1 << 61, 1 << 62,
                    (1 << 63) / 5, u64::MAX / db + 1, u64::MAX / 40 + 1, u64::MAX / 8 + 1, u64::MAX - 1, u64::MAX,
                ] {
                    let mut b = bytes.clone();
                    b[8 * w..8 * w + 8].copy_from_slice(&new.to_le_bytes());
                    agree(&b, width, "one word changed");
                }
            }
        }
        agree(&[], DigestWidth::W32, "no bytes");
        assert!(taken > 1000 && refused > 1000, "{taken} taken, {refused} refused");
    }
}
