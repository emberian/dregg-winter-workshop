// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transparent whole-book proofs on one tiled Hotwire table.
//!
//! A registered SLBC runs on its logical lanes. Its SIMD claim splits into
//! claims on the direct tiles and reads of S[t] and S[t+1]. The cycle link
//! checks the permutation, tiers, aliases, flags and both public boundaries.
//! Wiring fixes the entire clock column, including interior states which
//! need not be constrained by the SLBC. Every resulting claim goes to the
//! same slab opening. No schedule or prover-selected layout is serialized.

use super::*;
use crate::cfg_slab::backend;
use crate::hotwire_link::RowProof;
use crate::{
    CoProver, CoVerifier, SimdWordAndCo, SimdWordAndProof, SlabOpening, SlabVerifier, Wiring, WiringProof,
};
use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;

const MAGIC: &[u8; 8] = b"SKWHOTP1";
const TAG: &[u8] = b"dsig-slab/skew-mosaic/hotwire-book/v1";
const DEST: Destination = Destination::Offchain;

fn inputs(book: &SkewMosaicBook, s: &Statement, active: &[usize], mode: SkewMode) -> Result<(BinTarget, usize)> {
    let SkewMode::Transparent(target) = mode else {
        return Err(Error::Proof);
    };
    let steps = usize::try_from(proof::checked_steps(book, s)?).map_err(|_| Error::Capacity)?;
    if active.len() != book.regions.len()
        || steps > 1 << 24
        || active.iter().try_fold(0usize, |n, &m| n.checked_add(m)) != Some(steps)
    {
        return Err(Error::Capacity);
    }
    for region in &book.regions {
        if !region.ports.is_empty() {
            return Err(Error::Port);
        }
        if !region.circuit.is_word_and_only() {
            return Err(Error::Shape);
        }
    }
    Ok((target, steps))
}

impl HotwirePlan {
    fn statement(&self, s: &Statement, target: BinTarget) -> Result<Vec<u8>> {
        // Keep the ordinary whole-book layout bound. The slab itself binds
        // the full tiling descriptor, PCS parameters and commitment.
        if self.layout.bit_vars() > 30 || self.blocks.is_some() {
            return Err(Error::Capacity);
        }
        let mut w = Writer::new();
        w.tag(MAGIC);
        w.part(&self.digest);
        w.flag(target.transcript_tag());
        indices(&mut w, &self.active);
        for &x in s.entry.iter().chain(&s.exit) {
            w.word(x);
        }
        for memory in [&s.initial, &s.final_memory] {
            w.count(memory.len());
            for (&address, &value) in memory {
                w.word(address);
                w.word(value);
            }
        }
        Ok(w.finish())
    }

    fn clocks(&self, book: &SkewMosaicBook, s: &Statement) -> Wiring {
        let mut wiring = Wiring::default();
        wiring.fix_word_slice(
            self.layout.segment(STATES).offset + 64 * book.clock,
            book.continuation_arity.next_power_of_two(),
            (s.entry[book.clock]..=s.exit[book.clock]).collect(),
        );
        wiring
    }

    fn live(&self) -> impl Iterator<Item = (usize, &VirtualLayout)> {
        self.regions
            .iter()
            .enumerate()
            .filter(|(i, _)| self.active[*i] != 0)
            .map(|(i, r)| (i, &r.split))
    }
}

fn rows<'a>(book: &'a SkewMosaicBook, i: usize, l: &VirtualLayout) -> Result<SimdWordAndCo<'a>> {
    // The registered digest is already bound by the opening statement.
    Ok(SimdWordAndCo::bound(
        l.logical(),
        "W",
        book.regions[i].circuit.word_system(),
        l.lanes().ilog2() as usize,
    )
    .map_err(backend)?)
}

fn table_claims(claims: HotwireClaims) -> Result<Vec<Claim>> {
    if !claims.owners.is_empty() {
        return Err(Error::Port);
    }
    Ok(claims.table)
}

fn part(w: &mut Writer, bytes: &[u8]) {
    w.count(bytes.len());
    w.part(bytes);
}

fn frame<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let n = r.count()?;
    r.part(n)
}

// There is one split per live regional SIMD claim. Bindings are the two
// flags of each live region and the aliases in registered order. Access
// and state widths are checked by CycleLink against the reconstructed reads.
fn write_links(w: &mut Writer, proof: &HotwireProof) -> Result<()> {
    if proof.blocks.is_some() {
        return Err(Error::Port);
    }
    for values in &proof.values {
        w.exts(values);
    }
    w.exts(&proof.bindings);
    let cycles = &proof.cycles;
    w.rounds(&cycles.rounds);
    w.count(cycles.access.len());
    w.exts(&cycles.access);
    for state in &cycles.state {
        w.count(state.len());
        w.exts(state);
    }
    w.rounds(&cycles.rows.rounds);
    w.exts(&cycles.rows.bits);
    Ok(())
}

fn read_links(r: &mut Reader<'_>, plan: &HotwirePlan) -> Option<HotwireProof> {
    let values = plan
        .live()
        .map(|(_, l)| r.exts(l.segments().len()))
        .collect::<Option<Vec<_>>>()?;
    let bindings = r.exts(2 * values.len() + plan.aliases.len())?;
    let rounds = r.rounds()?;
    let count = r.count()?;
    let access = r.exts(count)?;
    let state = (0..count)
        .map(|_| {
            let n = r.count()?;
            r.exts(n)
        })
        .collect::<Option<Vec<_>>>()?;
    // The cycle pointer occupies exactly one word per live step.
    let rows = RowProof {
        rounds: r.rounds()?,
        bits: r.exts(64)?,
    };
    Some(HotwireProof {
        values,
        bindings,
        cycles: CycleProof {
            rounds,
            access,
            state,
            rows,
        },
        blocks: None,
    })
}

/// Prove a **public** execution of a direct word-AND book without ports.
/// The witness, including intermediate states and the schedule, must be
/// public. This proof provides no confidentiality. Supply one exact public
/// count per region, including zeros. For private
/// runs use [`prove_skew_mosaic_book`] with a preselected hiding cover.
pub fn prove_public_hotwire_book(
    book: &SkewMosaicBook,
    statement: &Statement,
    public_witness: &[u8],
    active: &[usize],
    mode: SkewMode,
    rng: &mut XofRng,
) -> Result<Vec<u8>> {
    let (target, steps) = inputs(book, statement, active, mode)?;
    let hot = book.prepare_hotwire(statement, public_witness, steps)?;
    if hot.plan.active != active {
        return Err(Error::Capacity);
    }
    prove_prepared(book, statement, hot, target, rng)
}

fn prove_prepared(
    book: &SkewMosaicBook,
    s: &Statement,
    hot: HotwireBook,
    target: BinTarget,
    rng: &mut XofRng,
) -> Result<Vec<u8>> {
    let HotwireBook {
        plan, words, logical, ..
    } = hot;
    let (mut p, mut t) = SkewMode::Transparent(target).commit_public_table(
        TAG, plan.layout.clone(), words, &plan.statement(s, target)?,
    )?;
    let mut body = Writer::new();
    let mut regional = Vec::new();
    for (i, l) in plan.live() {
        let table = Bits {
            layout: l.logical(),
            words: &logical[i],
        };
        let (proof, claims) = rows(book, i, l)?.prove(&table, rng, &mut t).map_err(backend)?;
        part(&mut body, &proof.to_bytes());
        let [claim]: [Claim; 1] = claims.try_into().map_err(|_| Error::Shape)?;
        regional.push((i, claim));
    }
    let (links, claims) = plan.prove_links_on(p.words(), &logical, &regional, &[], &mut t)?;
    write_links(&mut body, &links)?;
    p.push_claims(table_claims(claims)?, &mut t).map_err(backend)?;
    let clocks = p.run(&plan.clocks(book, s), rng, &mut t).map_err(backend)?;
    part(&mut body, &clocks.to_bytes());
    let opening = p.open(&mut t).map_err(backend)?;
    let mut out = Writer::new();
    out.tag(MAGIC);
    part(&mut out, &opening.to_bytes());
    out.part(&body.finish());
    Ok(out.finish())
}

/// Verify under the receiver's registered book, statement, exact public
/// counts and transparent target. The wire contains no execution records.
pub fn verify_hotwire_book(
    book: &SkewMosaicBook,
    statement: &Statement,
    active: &[usize],
    mode: SkewMode,
    proof: &[u8],
) -> Result<()> {
    let (target, steps) = inputs(book, statement, active, mode)?;
    let plan = book.hotwire_plan(statement, steps, active)?;
    let mut r = Reader::new(proof);
    r.tag(MAGIC).ok_or(Error::Proof)?;
    let opening = frame(&mut r).and_then(SlabOpening::from_bytes).ok_or(Error::Proof)?;
    let mut t = BinTranscript::new(TAG);
    let mut v = SlabVerifier::new(
        plan.layout.clone(),
        &opening.commitment,
        target,
        DEST,
        &plan.statement(statement, target)?,
        &mut t,
    )
    .map_err(backend)?;
    let mut regional = Vec::new();
    for (i, l) in plan.live() {
        let row = frame(&mut r)
            .and_then(SimdWordAndProof::from_bytes)
            .ok_or(Error::Proof)?;
        let claims = rows(book, i, l)?.verify(l.logical(), &row, &mut t).map_err(backend)?;
        let [claim]: [Claim; 1] = claims.try_into().map_err(|_| Error::Shape)?;
        regional.push((i, claim));
    }
    let links = read_links(&mut r, &plan).ok_or(Error::Proof)?;
    let claims = plan.verify_links(&regional, &[], &links, &mut t)?;
    v.push_claims(table_claims(claims)?, &mut t).map_err(backend)?;
    let clocks = frame(&mut r).and_then(WiringProof::from_bytes).ok_or(Error::Proof)?;
    r.finish().ok_or(Error::Proof)?;
    v.run(&plan.clocks(book, statement), &clocks, &mut t).map_err(backend)?;
    Ok(v.finish(&opening, &mut t).map_err(backend)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODE: SkewMode = SkewMode::Transparent(BinTarget::Everyday80);
    const COUNTS: [usize; 3] = [2, 1, 1];

    // The step masks the incoming value with a direct word. Its two data
    // coordinates alias one wire. The clock is unconstrained by the SLBC.
    fn region(tier: Tier) -> Region {
        let mut bytes = b"SLBC".to_vec();
        for n in [1u32, 16, 0, 1, 0, 0, 0] {
            bytes.extend(n.to_le_bytes());
        }
        for i in [4u32, 8, 7] {
            bytes.extend(0u64.to_le_bytes());
            bytes.extend(1u32.to_le_bytes());
            bytes.extend(i.to_le_bytes());
            bytes.extend([0, 0]);
        }
        Region {
            tier,
            circuit: LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap(),
            segments: vec![Segment {
                words: 16,
                owner: Owner::Direct,
            }],
            active: 0,
            continues: 1,
            entry: vec![2, 3, 4, 4],
            exit: vec![5, 6, 7, 7],
            ports: vec![],
        }
    }

    #[test]
    fn receiver_checks_prepared_rows_links_and_interior_clocks() {
        let book = SkewMosaicBook {
            continuation_arity: 4,
            pc: 0,
            clock: 1,
            text: vec![],
            rodata: vec![],
            regions: vec![region(Tier::Fast), region(Tier::Fast), region(Tier::Fallback)],
        };
        let first = u64::MAX - 4;
        let s = Statement {
            entry: vec![0, first, 7, 7],
            exit: vec![4, u64::MAX, 7, 7],
            initial: Memory::from([(8, 21)]),
            final_memory: Memory::from([(8, 21)]),
            tape: vec![],
        };
        let steps = [0, 1, 0, 2]
            .into_iter()
            .enumerate()
            .map(|(i, region)| {
                let i = i as u64;
                let mut direct = vec![1, u64::from(i < 3), i, first + i, 7, i + 1, first + i + 1, 7, 7];
                direct.resize(16, 0);
                Step { region, direct }
            })
            .collect::<Vec<_>>();
        let witness = book.witness_bytes(&steps).unwrap();
        let check = |change: fn(&mut HotwireBook)| {
            let mut data = book.prepare_hotwire(&s, &witness, 4).unwrap();
            change(&mut data);
            let mut rng = XofRng::from_seed([8; 32]);
            // Require an actual proof wire even for the negative controls.
            let bytes = prove_prepared(&book, &s, data, BinTarget::Everyday80, &mut rng).unwrap();
            verify_hotwire_book(&book, &s, &COUNTS, MODE, &bytes)
        };
        check(|_| {}).unwrap();
        // Both adjacent lanes and the committed table agree on the wrong clock.
        assert!(
            check(|hot| {
                let base = hot.plan.layout.word_range(STATES).start;
                hot.words[base + 4 + 1] = 0;
                hot.logical[0][6] = 0;
                hot.logical[1][3] = 0;
            })
            .is_err()
        );
        // Only the second coordinate of an aliased pair disagrees.
        assert!(
            check(|hot| {
                let base = hot.plan.layout.word_range(STATES).start;
                hot.words[base + 4 + 3] ^= 1;
            })
            .is_err()
        );
        // A bad AND with a matching physical mask, then a good logical row
        // whose mask differs from the one the PCS opens.
        for bad_row in [true, false] {
            let mut hot = book.prepare_hotwire(&s, &witness, 4).unwrap();
            let part = hot.plan.regions[0].parts.iter().find(|p| p.start == 8).unwrap();
            let Source::Direct(id) = part.source else { panic!() };
            hot.words[hot.plan.layout.word_range(id).start] ^= 1;
            if bad_row {
                hot.logical[0][8] ^= 1;
            }
            let mut rng = XofRng::from_seed([8; 32]);
            let bytes = prove_prepared(&book, &s, hot, BinTarget::Everyday80, &mut rng).unwrap();
            assert!(verify_hotwire_book(&book, &s, &COUNTS, MODE, &bytes).is_err());
        }
    }
}
