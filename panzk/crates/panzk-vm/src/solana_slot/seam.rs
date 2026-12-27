// SPDX-License-Identifier: AGPL-3.0-or-later
//! The span seam: records a bank step reads instead of opening are records earlier steps of the
//! span wrote.
//!
//! In a span every bank step commits its own table. The step's ADDED records, one per image it
//! leaves live, and its READ records, which stand for old images it does not hash, lie in arrays of its
//! committed words: a record is a few windows, each at its own base and stride ([`RecordWindow`]), and
//! the words between them are the step's own. A READ record means nothing
//! by itself; the step's theorem asks that it be a record some step's opening bound
//! (`Solana.Carried.Good`). Each READ record therefore names its source ([`Pick`]), an ADDED record of
//! an earlier step, and this protocol proves the two equal word for word, for all of them at once.
//!
//! **Relation.** Every word of every READ record's windows is the word at the same place of its
//! source's windows.
//!
//! **Protocol.** Each word of a READ record gets a place of its own in one run: the records' windows
//! array by array, step by step, spaced as the reading step spaces them. The READ words put at their
//! places, and their sources put at the same places, are two runs of `n` words, zero elsewhere, and the
//! relation is that they are equal. After every step's commitment: absorb the commitments with their
//! opening parameters and layouts, the windows and the picks, and draw `r`. Two runs that differ agree
//! in `rlc(a, r) = Σ_i r^i a_i` on at most `n - 1` values of `r` (Lean `Dsig.Piop.SpanRlc`,
//! `rlc_roots_le_binExt320`). Step `t` holds some words of each run, so the sum of both is `Σ_t c_t`,
//! `c_t = Σ_y W_t(y) F_t(y)` over the words of table `t`, which the prover sends and the verifier adds to
//! zero. Each `c_t` goes through one table's sum-check of `dsig_slab::window` over the least aligned block
//! of words holding the step's windows, and leaves one claim on table `t` ([`ExtraClaims`]), opened by
//! step `t`'s bank proof in its one opening.
//!
//! **The weight.** Consecutive records read by consecutive records at one stride are one [`Band`]: `count`
//! windows of `len` words from `at`, `stride` apart, whose word `y` has the power `r^(y - at + place)`.
//! Its extension is a power of `r` times that of `r^y` on the band. For `stride = 2^e` and windows inside
//! aligned slots, `y = 2^e h + x` splits it into the low window's extension at the first `e` coordinates
//! times a window of `h` at the others with `r^(2^e)`; windows that touch are one window; both are
//! differences of prefix sums (`mle_window`). So the verifier pays a few products a band, whatever its
//! count. Every weight is multiplied by one more power of `r` that makes each exponent a natural number.
//!
//! **Error.** For fixed committed words, at most `(n + Σ_t 2 k_t) / 2^320`, `k_t` the variables of step
//! `t`'s block: a root of the run polynomial or `r = 0`, then a sum-check of degree 2. Below the Johnson
//! radius a commitment has a list of codewords near it, and the count is taken over every choice of one
//! per step: the product of the list sizes multiplies it.
//!
//! The regions and picks are public, and the claims' values are sent in the clear.

use dsig_binfield::pcs::BinCommitment;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_slab::slab_circuit::{ExtraClaims, PendingTransparentProof, TransparentTable};
use dsig_slab::window::{Block, Powers, SegProof, WindowPowers, prove_sum, verify_sum, weighted_sum, word_claim};

const LABEL: &[u8] = b"panzk-zkvm/solana-span-seam/v1";
const WIRE_TAG: &[u8; 8] = b"SPNSEAM1";

/// The source of a READ record: ADDED record `index` of the step `back ≥ 1` steps earlier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pick {
    pub back: usize,
    pub index: usize,
}

/// One array of a step's records: record `k` has the `len` witness words from `base + stride k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordWindow {
    pub base: usize,
    pub stride: usize,
    pub len: usize,
}

/// One step's records: `added` ADDED records over the arrays `add`, and one READ record for each pick
/// over the arrays `read` (empty when there are no picks). A record and its source have the same
/// windows, of the same lengths in the same order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeamStep<'a> {
    pub added: usize,
    pub add: &'a [RecordWindow],
    pub read: &'a [RecordWindow],
    pub picks: &'a [Pick],
}

/// What the verifier holds of one step: its bank proof's commitment and where that table keeps its
/// words.
#[derive(Clone, Copy, Debug)]
pub struct SeamTable<'a> {
    pub commitment: &'a BinCommitment,
    pub table: &'a TransparentTable,
}

/// The seam's proof: per step with a band, `c_t` and its sum-check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeamProof {
    pub sums: Vec<BinExt>,
    pub tables: Vec<SegProof>,
}

impl SeamProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(WIRE_TAG);
        w.count(self.sums.len());
        for (sum, sp) in self.sums.iter().zip(&self.tables) {
            w.ext(*sum);
            w.rounds(&sp.rounds);
            w.ext(sp.value);
        }
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(WIRE_TAG)?;
        let n = r.count_within(usize::MAX, 80)?;
        let (mut sums, mut tables) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for _ in 0..n {
            sums.push(r.ext()?);
            tables.push(SegProof { rounds: r.rounds()?, value: r.ext()? });
        }
        r.finish()?;
        Some(SeamProof { sums, tables })
    }
}

/// `count` windows of `len` words, `stride` apart, the first at word `at` of the step's block. Word `x`
/// of window `k` has the place `place + stride k + x` in the run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Band {
    at: usize,
    stride: usize,
    len: usize,
    count: usize,
    place: usize,
}

impl Band {
    /// Words from the first window's start to the last one's end.
    fn span(&self) -> usize {
        self.stride * (self.count - 1) + self.len
    }
}

/// One step's bands on the least block of words that holds them; `None` when it has none.
type Bands = Option<(Block, Vec<Band>)>;

/// Every step's bands: its READ arrays, one band each, and in the ADDED arrays later steps read, a band
/// for each run of neighbours read by neighbours.
fn bands(steps: &[SeamStep<'_>], tables: &[&TransparentTable]) -> Result<Vec<Bands>, String> {
    if steps.len() != tables.len() {
        return Err(format!("seam: {} steps, {} tables", steps.len(), tables.len()));
    }
    let mut at: Vec<Vec<Band>> = vec![Vec::new(); steps.len()];
    let mut place = 0usize;
    for (t, step) in steps.iter().enumerate() {
        let words = tables[t].layout.word_range(tables[t].words).len();
        let fits = |w: &RecordWindow, n: usize| {
            let end = n.checked_mul(w.stride).and_then(|n| n.checked_add(w.base));
            0 < w.len && w.len <= w.stride && end.is_some_and(|end| end <= words)
        };
        if !step.add.iter().all(|w| fits(w, step.added)) || !step.read.iter().all(|w| fits(w, step.picks.len())) {
            return Err(format!("seam: the records of step {t} pass its {words} words or overlap"));
        }
        // The picks as runs: `(first record, source step, first source record, records)`.
        let mut runs: Vec<(usize, usize, usize, usize)> = Vec::new();
        for (j, p) in step.picks.iter().enumerate() {
            let s = t.checked_sub(p.back).filter(|&s| s < t).ok_or_else(|| format!("seam: record {j} of step {t} is read {} steps back", p.back))?;
            if p.index >= steps[s].added {
                return Err(format!("seam: record {j} of step {t} reads record {} of {} of step {s}", p.index, steps[s].added));
            }
            match runs.last_mut() {
                Some((_, s0, i, n)) if *s0 == s && *i + *n == p.index => *n += 1,
                _ => runs.push((j, s, p.index, 1)),
            }
        }
        if let Some(&(_, s, ..)) = runs.iter().find(|&&(_, s, ..)| !steps[s].add.iter().map(|w| w.len).eq(step.read.iter().map(|w| w.len))) {
            return Err(format!("seam: step {t} reads records of other windows than step {s}'s"));
        }
        if step.picks.is_empty() {
            continue;
        }
        if step.read.is_empty() {
            return Err(format!("seam: step {t} reads records of no words"));
        }
        for (k, w) in step.read.iter().enumerate() {
            at[t].push(Band { at: w.base, stride: w.stride, len: w.len, count: step.picks.len(), place });
            for &(j, s, i, n) in &runs {
                let from = steps[s].add[k];
                let (at_, place) = (from.base + from.stride * i, place + w.stride * j);
                if from.stride == w.stride {
                    at[s].push(Band { at: at_, stride: w.stride, len: w.len, count: n, place });
                } else {
                    let one = |m: usize| Band { at: at_ + from.stride * m, stride: w.stride, len: w.len, count: 1, place: place + w.stride * m };
                    at[s].extend((0..n).map(one));
                }
            }
            place += w.stride * step.picks.len();
        }
    }
    Ok(at
        .into_iter()
        .map(|mut bands| {
            let (lo, hi) = (bands.iter().map(|b| b.at).min()?, bands.iter().map(|b| b.at + b.span()).max()?);
            let block = Block::around(lo, hi);
            bands.iter_mut().for_each(|b| b.at -= block.start());
            Some((block, bands))
        })
        .collect())
}

/// `W~(rho)` of a step's bands: for each, `r^(lift + place - at)` times the extension at `rho` of `r^y` on
/// its words.
fn weight_at(bands: &[Band], rho: &[BinExt], r: BinExt, lift: usize, pow: &Powers) -> BinExt {
    let whole = WindowPowers::new(rho, r);
    // For each stride `2^e` in use: `r^x` on the low `e` coordinates, `(r^(2^e))^h` on the others.
    let mut split: Vec<(usize, WindowPowers, WindowPowers)> = Vec::new();
    bands.iter().fold(BinExt::ZERO, |acc, b| {
        let low = b.at % b.stride;
        let sum = if b.count == 1 || b.len == b.stride {
            whole.window(b.at, b.span())
        } else if b.stride.is_power_of_two() && low + b.len <= b.stride {
            let e = b.stride.trailing_zeros() as usize;
            if !split.iter().any(|(s, ..)| *s == e) {
                let high = (0..e).fold(r, |r, _| r.square());
                split.push((e, WindowPowers::new(&rho[..e], r), WindowPowers::new(&rho[e..], high)));
            }
            let (_, x, h) = split.iter().find(|(s, ..)| *s == e).expect("pushed above");
            x.window(low, b.len) * h.window(b.at / b.stride, b.count)
        } else {
            (0..b.count).fold(BinExt::ZERO, |acc, k| acc ^ whole.window(b.at + b.stride * k, b.len))
        };
        acc ^ (pow.at(lift + b.place - b.at) * sum)
    })
}

/// The power of `r` every weight carries beyond its place, and the powers up to the largest exponent:
/// a band's coefficient is `r^(lift + place - at)`.
fn powers(bands: &[Bands], r: BinExt) -> (usize, Powers) {
    let all = || bands.iter().flatten();
    let lift = all().map(|(b, _)| b.words()).max().unwrap_or(1);
    let top = all().flat_map(|(_, bs)| bs).map(|b| lift + b.place + b.span()).max().unwrap_or(1);
    (lift, Powers::new(r, (usize::BITS - top.leading_zeros()) as usize))
}

/// Absorb the statement and draw `r`: the label, the number of steps, each step's root, opening
/// parameters, layout and words segment, then each step's records and picks.
fn bind(steps: &[SeamStep<'_>], tables: &[SeamTable<'_>]) -> (BinTranscript, BinExt) {
    let mut t = BinTranscript::new(LABEL);
    t.absorb_count(b"steps", steps.len());
    for s in tables {
        t.absorb_digest_at(b"root", &s.commitment.root, s.table.params.digest_width());
        t.absorb_words(b"pcs-params", &s.table.params.descriptor_words());
        t.absorb_words(b"layout", &s.table.layout.descriptor_words());
        t.absorb_count(b"words", s.table.words.0);
    }
    for s in steps {
        t.absorb_words(b"records", &[s.added, s.add.len(), s.picks.len(), s.read.len()].map(|n| n as u64));
        t.absorb_words(b"windows", &s.add.iter().chain(s.read).flat_map(|w| [w.base, w.stride, w.len].map(|n| n as u64)).collect::<Vec<_>>());
        t.absorb_words(b"picks", &s.picks.iter().flat_map(|p| [p.back as u64, p.index as u64]).collect::<Vec<_>>());
    }
    let r = t.challenge_ext();
    (t, r)
}

/// The claims per step: the one its sum-check left, or none, all bound to the transcript's end.
fn extra(claims: Vec<Option<dsig_slab::slab::Claim>>, t: &mut BinTranscript) -> Vec<ExtraClaims> {
    let bound = t.challenge_bytes32();
    claims.into_iter().map(|c| ExtraClaims { bound, claims: c.into_iter().collect() }).collect()
}

/// Prove the seam of a span's pending bank proofs, in step order. Step `t`'s proof is finished with
/// entry `t` of the claims. Refuses picks whose records differ.
pub fn prove_seam(steps: &[SeamStep<'_>], pending: &[PendingTransparentProof]) -> Result<(SeamProof, Vec<ExtraClaims>), String> {
    let tables: Vec<SeamTable<'_>> = pending.iter().map(|p| SeamTable { commitment: p.commitment(), table: p.table() }).collect();
    let words: Vec<&[u64]> = pending.iter().map(|p| p.words()).collect();
    prove_on(steps, &tables, &words)
}

fn prove_on(steps: &[SeamStep<'_>], tables: &[SeamTable<'_>], words: &[&[u64]]) -> Result<(SeamProof, Vec<ExtraClaims>), String> {
    let bs = bands(steps, &tables.iter().map(|t| t.table).collect::<Vec<_>>())?;
    for (t, step) in steps.iter().enumerate() {
        for (j, p) in step.picks.iter().enumerate() {
            let s = t - p.back;
            let part = |t: usize, w: &RecordWindow, k: usize| &words[t][w.base + w.stride * k..][..w.len];
            if steps[s].add.iter().zip(step.read).any(|(a, b)| part(s, a, p.index) != part(t, b, j)) {
                return Err(format!("seam: record {j} of step {t} is not record {} of step {s}", p.index));
            }
        }
    }
    Ok(prove_unchecked(steps, tables, words, &bs))
}

/// The prover on any words: a proof the verifier refuses when the records differ.
fn prove_unchecked(steps: &[SeamStep<'_>], tables: &[SeamTable<'_>], words: &[&[u64]], bands: &[Bands]) -> (SeamProof, Vec<ExtraClaims>) {
    let (mut t, r) = bind(steps, tables);
    let (lift, pow) = powers(bands, r);
    let weights: Vec<Option<Vec<BinExt>>> = par::map_range(bands.len(), 1, |s| {
        let (block, bs) = bands[s].as_ref()?;
        let mut w = vec![BinExt::ZERO; block.words()];
        for b in bs {
            for k in 0..b.count {
                let mut c = pow.at(lift + b.place + b.stride * k);
                for w in &mut w[b.at + b.stride * k..][..b.len] {
                    *w ^= c;
                    c *= r;
                }
            }
        }
        Some(w)
    });
    let part = |s: usize, b: &Block| &words[s][b.start()..b.start() + b.words()];
    let sums: Vec<BinExt> =
        bands.iter().zip(&weights).enumerate().filter_map(|(s, (b, w))| Some(weighted_sum(w.as_ref()?, part(s, &b.as_ref()?.0)))).collect();
    t.absorb_ext(b"sums", &sums);
    let mut proofs = Vec::with_capacity(sums.len());
    let claims = bands
        .iter()
        .zip(weights)
        .enumerate()
        .map(|(s, (b, w))| {
            let (block, _) = b.as_ref()?;
            let (sp, rho) = prove_sum(sums[proofs.len()], &w?, part(s, block), &mut t);
            let claim = word_claim(&tables[s].table.layout, tables[s].table.words, block.sub, &rho, sp.value);
            proofs.push(sp);
            Some(claim)
        })
        .collect();
    let claims = extra(claims, &mut t);
    (SeamProof { sums, tables: proofs }, claims)
}

/// Verify the seam on the steps' commitments. What it returns is not yet established: step `t`'s READ
/// records are the records its picks name once every bank proof of the span verifies with its
/// entry (`verify_slab_circuit_transparent_with_claims`).
pub fn verify_seam(steps: &[SeamStep<'_>], tables: &[SeamTable<'_>], proof: &SeamProof) -> Result<Vec<ExtraClaims>, String> {
    let bs = bands(steps, &tables.iter().map(|t| t.table).collect::<Vec<_>>())?;
    let live = bs.iter().flatten().count();
    if proof.sums.len() != live || proof.tables.len() != live {
        return Err(format!("seam: a proof of {} tables for {live}", proof.sums.len()));
    }
    let (mut t, r) = bind(steps, tables);
    let (lift, pow) = powers(&bs, r);
    t.absorb_ext(b"sums", &proof.sums);
    if proof.sums.iter().fold(BinExt::ZERO, |a, &b| a ^ b) != BinExt::ZERO {
        return Err("seam: the steps' sums do not add to zero".into());
    }
    let mut parts = proof.sums.iter().zip(&proof.tables);
    let mut claims = Vec::with_capacity(bs.len());
    for (s, b) in bs.iter().enumerate() {
        let Some((block, bands)) = b else {
            claims.push(None);
            continue;
        };
        let (&sum, sp) = parts.next().expect("a part per step with bands");
        let rho = verify_sum(block.vars, sum, sp, |rho| weight_at(bands, rho, r, lift, &pow), &mut t).map_err(|e| format!("seam: step {s}: {e:?}"))?;
        claims.push(Some(word_claim(&tables[s].table.layout, tables[s].table.words, block.sub, &rho, sp.value)));
    }
    Ok(extra(claims, &mut t))
}

#[cfg(test)]
mod tests;
