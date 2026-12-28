//! A registered cycle key ([`Key`]): its layout, equations, coprocessors
//! and opening parameters, and how it proves, closes, bundles and verifies
//! its receipts.
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinDigest;
use dsig_slab::{KeccakCo, Layout, PointerLinkCo, SlabOpening};

/// Fixed wiring for one schedule. Supply the pins from the enclosing
/// transcript, never from an untrusted assignment.
pub struct Key {
    pub(in crate::transition) layout: Layout,
    pub(in crate::transition) spec: UnifiedStepSpec,
    pub(in crate::transition) keccak: Vec<KeccakCo>,
    pub(in crate::transition) lookup: PointerLinkCo,
    pub(in crate::transition) pcs: dsig_binfield::BinPcsParams,
}

pub(in crate::transition) fn empty() -> UnifiedStepSpec {
    UnifiedStepSpec {
        word_regions: vec![],
        binext_regions: vec![],
        link_ranges: vec![],
        link_triples: vec![],
        dynamic_positions: vec![],
        min_link_dims: [0; 3],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        transcript: None,
        squeeze: None,
    }
}

use crate::unified::{UnifiedStepCo, UnifiedStepProof};
use dsig_binfield::{
    BinCommitment, BinPcsParams, BinTranscript,
    pcs::forest::{self, ForestProof},
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_slab::claim_batch::ClaimBatchProof;
use dsig_slab::slab::{PhaseTimer, trace_enabled};
use dsig_slab::{Deferred, PointerLinkProof, SlabProver, SlabVerifier, keccak::GkrProof};

const BAD: &str = "invalid verifier proof packet";
/// The last part of a held packet: its root and claim batch.
const HELD: &[u8; 4] = b"SPD1";
/// The transcript of one opening of several nodes' tables: of a bundle,
/// and of the children of a shared-opening Join.
pub(in crate::transition) const BUNDLE: &[u8] = b"dsig-sheetpan/cycle/bundle/v1";

fn part<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let n = r.count()?;
    r.part(n)
}

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

/// A proof without its opening ([`Key::prove_held`]): the coprocessor
/// proofs, the committed table with its claim batch and the claims left for
/// an opening, and the transcript where that opening starts. It is not
/// `Clone`: a root is opened once, with all its claims ([`forest`]), so
/// closing it or opening it in a bundle consumes it.
pub(in crate::transition) struct Held {
    parts: Vec<Vec<u8>>,
    deferred: Deferred,
    tx: BinTranscript,
}

impl Held {
    /// The coprocessor proofs, in the order of a packet's parts, and the
    /// root of the committed table.
    pub(in crate::transition) fn evidence(&self) -> (&[Vec<u8>], [u8; 48]) {
        (&self.parts, self.deferred.state.commitment().root)
    }

    /// Whether an opening of the table proves exactly one claim, with no
    /// claim batch before it: the shape a cycle key's in-circuit verifier
    /// takes.
    pub(in crate::transition) fn single(&self) -> bool {
        self.deferred.batch.is_none() && self.deferred.claims.len() == 1
    }
}

/// A held packet as a receiver replays it ([`Key::replay_held`]).
pub(in crate::transition) struct Replayed {
    root: BinCommitment,
    claims: Vec<dsig_slab::Claim>,
    /// The transcript state where the node's own opening would start.
    end: [u64; 25],
}

/// The packet parts before the opening.
struct Parts<'p> {
    keccak: Vec<&'p [u8]>,
    queries: PointerLinkProof,
    unified: UnifiedStepProof,
    last: &'p [u8],
}

// The bundle's transcript starts from every node's last state, in order, so
// its challenges come after every node's root, statement, coprocessor
// proofs and claim batch: each state is a function of them, as the state
// an opening inside a proof starts from is. The opening therefore absorbs
// no statement of its own (`bound = true`), and a circuit that verifies it
// absorbs the states it already holds linked to its Keccak rows.
fn bundle_transcript<'e>(ends: impl Iterator<Item = &'e [u64; 25]>) -> BinTranscript {
    let mut t = BinTranscript::new(BUNDLE);
    for end in ends {
        t.absorb_words(b"dsig-sheetpan/cycle/bundle/node", end);
    }
    t
}

/// One opening of the tables of `2^k` held proofs under the one parameter
/// set `params`, on the transcript that starts from every node's last
/// state.
pub(in crate::transition) fn open_bundle(
    params: &BinPcsParams,
    nodes: &[Held],
) -> Result<ForestProof, String> {
    let states: Vec<_> = nodes.iter().map(|n| &n.deferred.state).collect();
    let claims: Vec<&forest::Claims> = nodes.iter().map(|n| &n.deferred.claims[..]).collect();
    let mut t = bundle_transcript(nodes.iter().map(|n| n.tx.state()));
    forest::open(params, &states, &claims, true, &mut t).map_err(reason)
}

/// The receiver's check of [`open_bundle`] over the replayed nodes, in the
/// order the prover opened them.
pub(in crate::transition) fn verify_bundle(
    params: &BinPcsParams,
    nodes: &[Replayed],
    proof: &ForestProof,
) -> Result<(), String> {
    let roots: Vec<_> = nodes.iter().map(|n| n.root.clone()).collect();
    let claims: Vec<&forest::Claims> = nodes.iter().map(|n| &n.claims[..]).collect();
    let mut t = bundle_transcript(nodes.iter().map(|n| &n.end));
    forest::verify(params, &roots, &claims, proof, true, &mut t).map_err(reason)
}

impl Key {
    pub(in crate::transition) fn same_registration(&self, other: &Self) -> bool {
        self.tag() == other.tag()
            && self.layout.descriptor_words() == other.layout.descriptor_words()
            && self.keccak == other.keccak
            && self.lookup == other.lookup
            && self.pcs == other.pcs
            && self.spec.spec_digest() == other.spec.spec_digest()
    }

    pub(in crate::transition) fn dummy() -> (SlabOpening, [Vec<BinDigest>; 2]) {
        use dsig_binfield::{BinCommitment, BinExt, BinPcsProof, GF2_64, pcs::TreeOpening};
        let zero = BinExt::ZERO;
        let op = SlabOpening {
            commitment: BinCommitment { root: [0; 48] },
            batch: None,
            pcs: BinPcsProof {
                lane_evals: vec![[zero; 64]],
                sumcheck: vec![[zero; 2]; 23],
                fold_terms: vec![[zero; 2]; 11],
                inner_roots: vec![[0; 48]],
                final_coeffs: vec![zero; 4097],
                openings: vec![
                    TreeOpening {
                        base_fibers: vec![GF2_64::ZERO; 128],
                        ext_fibers: vec![],
                        siblings: vec![[0; 48]; 19],
                    },
                    TreeOpening {
                        base_fibers: vec![],
                        ext_fibers: vec![zero; 15],
                        siblings: vec![[0; 48]; 15],
                    },
                ],
                pow_nonce: 0,
                canopies: vec![],
                digest_width: dsig_binfield::merkle::DigestWidth::W48,
            },
        };
        let trees = core::array::from_fn(|_| vec![[0; 48]; 256]);
        (op, trees)
    }

    fn tag(&self) -> &'static [u8; 4] {
        b"SFP1"
    }
    pub(in crate::transition) fn label(&self) -> &'static [u8] {
        b"dsig-sheetpan/projected-successor/v1"
    }

    /// Statement and circuit are fixed before the table commitment.
    pub(in crate::transition) fn statement(&self, values: &[u64]) -> Vec<u8> {
        self.statement_for(&self.spec.spec_digest(), values)
    }

    pub(in crate::transition) fn statement_for(
        &self,
        digest: &[u8; 50],
        values: &[u64],
    ) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(self.tag());
        w.part(digest);
        for &v in values {
            w.word(v);
        }
        w.finish()
    }

    /// Prove without the opening: commit the table, run every coprocessor,
    /// batch their claims and hold the committed table with the transcript
    /// where its opening starts. [`Self::close`] opens it alone;
    /// [`open_bundle`] opens it with other held tables of the same shape.
    pub(in crate::transition) fn prove_held(
        &self,
        values: &[u64],
        words: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<Held, String> {
        let mut tx = BinTranscript::new(self.label());
        let mut rng = XofRng::from_seed(seed);
        let mut sp = SlabProver::commit_with_params(
            self.layout.clone(),
            words,
            self.pcs.clone(),
            &self.statement(values),
            &mut tx,
        )
        .map_err(reason)?;
        let mut parts = vec![];
        for k in &self.keccak {
            parts.push(sp.run(k, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        }
        parts.push(
            sp.run(&self.lookup, &mut rng, &mut tx)
                .map_err(reason)?
                .to_bytes(),
        );
        let prior = sp.take_claims();
        let uni = UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.spec.spec_digest(),
            dynamic_values: values,
            prior_claims: &prior,
            bound: true,
        };
        parts.push(sp.run(&uni, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        let deferred = sp.defer(&mut tx).map_err(reason)?;
        Ok(Held {
            parts,
            deferred,
            tx,
        })
    }

    /// The packet of a held proof closed by its own opening, the packet
    /// [`Self::verify_values`] decides.
    pub(in crate::transition) fn close(&self, held: Held) -> Result<Vec<u8>, String> {
        let Held {
            parts,
            deferred,
            mut tx,
        } = held;
        let opening = deferred.open(&mut tx).map_err(reason)?;
        Ok(self.packet(&parts, &opening.to_bytes()))
    }

    /// The packet of a held proof inside a bundle: its parts, then in place
    /// of an opening its root and claim batch ([`Self::replay_held`]).
    pub(in crate::transition) fn held_packet(&self, held: &Held) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(HELD);
        w.digest(&held.deferred.state.commitment().root);
        let batch = held.deferred.batch.as_ref();
        w.count(batch.map_or(0, |b| b.rounds.len()));
        if let Some(b) = batch {
            b.write_to(&mut w);
        }
        self.packet(&held.parts, &w.finish())
    }

    fn packet(&self, parts: &[Vec<u8>], last: &[u8]) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(self.tag());
        for bytes in parts.iter().map(|p| &p[..]).chain([last]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        w.finish()
    }

    fn parts<'p>(&self, packet: &'p [u8]) -> Result<Parts<'p>, String> {
        let mut r = Reader::new(packet);
        r.tag(self.tag()).ok_or(BAD)?;
        let keccak = (0..self.keccak.len())
            .map(|_| part(&mut r).ok_or(BAD))
            .collect::<Result<Vec<_>, _>>()?;
        let queries = PointerLinkProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let unified = UnifiedStepProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let last = part(&mut r).ok_or(BAD)?;
        r.finish().ok_or(BAD)?;
        Ok(Parts {
            keccak,
            queries,
            unified,
            last,
        })
    }

    // Replay the coprocessors of `parts` on `tx` bound to the statement and
    // `root`; the verifier then holds their claims.
    fn replay(
        &self,
        values: &[u64],
        root: &BinCommitment,
        parts: &Parts<'_>,
        tx: &mut BinTranscript,
    ) -> Result<SlabVerifier, String> {
        let mut phase = PhaseTimer::start();
        let mut sv = SlabVerifier::new_with_params(
            self.layout.clone(),
            root,
            self.pcs.clone(),
            &self.statement(values),
            tx,
        )
        .map_err(reason)?;
        phase.lap("cycle/verify: statement and root");
        for (k, &wire) in self.keccak.iter().zip(&parts.keccak) {
            sv.run(k, &GkrProof::from_bytes(wire).ok_or(BAD)?, tx)
                .map_err(reason)?;
        }
        phase.lap("cycle/verify: Keccak argument");
        sv.run(&self.lookup, &parts.queries, tx).map_err(reason)?;
        phase.lap("cycle/verify: lookup");
        let prior = sv.take_claims();
        let uni = UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.spec.spec_digest(),
            dynamic_values: values,
            prior_claims: &prior,
            bound: true,
        };
        sv.run(&uni, &parts.unified, tx).map_err(reason)?;
        phase.lap("cycle/verify: unified argument including linear query");
        Ok(sv)
    }

    pub(in crate::transition) fn verify_values(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<(), String> {
        let parts = self.parts(packet)?;
        let opening = SlabOpening::from_bytes(parts.last).ok_or(BAD)?;
        let mut tx = BinTranscript::new(self.label());
        let sv = self.replay(values, &opening.commitment, &parts, &mut tx)?;
        let before = trace_enabled().then(dsig_field::duplex::duplex_tap_cursor);
        let mut phase = PhaseTimer::start();
        sv.finish(&opening, &mut tx).map_err(reason)?;
        phase.lap("cycle/verify: opening");
        if let Some((_, _, calls)) = before {
            let total = dsig_field::duplex::duplex_tap_cursor().2;
            if total > calls {
                eprintln!("[cycle] duplex: {calls} before opening, {} in opening", total - calls);
            }
            trace_opening(&self.pcs, &opening, parts.last.len());
        }
        Ok(())
    }

    /// What a receiver computes from a held packet ([`Self::held_packet`])
    /// under the statement `values`: its root, the claims an opening of that
    /// root must prove, and the transcript state where that opening starts.
    pub(in crate::transition) fn replay_held(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<Replayed, String> {
        let parts = self.parts(packet)?;
        let mut r = Reader::new(parts.last);
        r.tag(HELD).ok_or(BAD)?;
        let root = BinCommitment {
            root: r.digest().ok_or(BAD)?,
        };
        let batch = match r.count().ok_or(BAD)? {
            0 => None,
            // A table has at most 40 variables (`Layout`).
            rounds @ 1..=40 => Some(ClaimBatchProof::read_from(&mut r, rounds).ok_or(BAD)?),
            _ => return Err(BAD.into()),
        };
        r.finish().ok_or(BAD)?;
        let mut tx = BinTranscript::new(self.label());
        let sv = self.replay(values, &root, &parts, &mut tx)?;
        let claims = sv.deferred_claims(batch.as_ref(), &mut tx).map_err(reason)?;
        Ok(Replayed {
            root,
            claims,
            end: *tx.state(),
        })
    }
}

// An accepted merged multiproof authenticates each distinct fiber once. Its full
// binary tree has (opened leaves + frontier siblings - 1) parents. In contrast,
// pathdata::fill expands a child into one entire path per draw in the Step table.
// These are permutations, not rows in a compiled Solana program.
fn trace_opening(p: &BinPcsParams, opening: &SlabOpening, bytes: usize) {
    use dsig_binfield::pcs::{OpenedCounts, OpeningEncoding};
    let proof = &opening.pcs;
    eprintln!(
        "[cycle] opening {bytes} bytes, {:?} {:?}, {} draws, {} claims, {} sumcheck, {} folds, {} final coefficients",
        p.encoding, p.merkle_hash(), p.queries, proof.lane_evals.len(),
        proof.sumcheck.len(), proof.fold_terms.len(), proof.final_coeffs.len(),
    );
    if p.encoding != OpeningEncoding::Merged || p.uses_keccak_merkle() {
        return;
    }
    let counts = OpenedCounts::of(p, proof);
    for (stage, (count, height)) in counts.iter().zip(p.stage_leaf_bits()).enumerate() {
        let words = (if stage == 0 { 1 } else { 5 }) << p.fold_schedule[stage];
        // The addressed leaf appends one word. Two digests and an address fit in one call.
        let leaf = dsig_field::keccak::permutations(8 * (words + 1));
        let parents = count.fibers + count.siblings - 1;
        eprintln!(
            "[cycle] stage {stage}: {} fibers x {leaf} calls, {} siblings, {parents} parents, {} merged vs {} expanded Keccak-p12",
            count.fibers, count.siblings, count.fibers * leaf + parents, p.queries * (leaf + height),
        );
    }
}
