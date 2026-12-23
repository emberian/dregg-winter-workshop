// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bridge screen: ERC-8551 claims about queued withdrawals, established by one receipt for a window of them.
//!
//! The policy turns the gate's snapshot of a withdrawal into a row of activations ([`features`]) and the
//! network's larger output into the ruling. The claim's fields are those of the 24-layer screen
//! (`dreggference_qwen_verify::claim`), and so is the way a receipt is bound to its use: the context the
//! proof absorbs is the hash of every claim's fixed fields, in the order of the window.
//!
//! [`demonstration`] is a network written by hand, small enough to read. Whoever holds its weights can run
//! it for less than a receipt costs to check; it is there to exercise the gate, not to screen a bridge.

use std::borrow::Cow;

use dreggference_qwen_verify::claim::{keccak, InferenceClaim, Ruling, Withdrawal, Word};
use dsig_projection::mxfp4::{self, Mxfp4, BIAS};
use dsig_projection::release::{BlockSource, MatrixId, MatrixShape, DENSE};
use dsig_projection::{SumcheckVerifyError, WeightFormat};

use crate::net::{choices, Shape, Tables, DOWN, GATE, HEAD, PLACES, ROUTER, UP};
use crate::receipt::{verify, Grouping, Groups, Prover, Receipt, Release, Root, Run, MAX_WINDOW};

/// Of every reading, one is set: the constant, the recipient (new, old), the amount at least a tenth of the
/// free balance or not, at least half of it or not.
const READINGS: usize = 7;
const HEADS: usize = 2;

/// The withdrawal as the network reads it.
pub fn features(w: &Withdrawal, d: usize) -> Vec<i16> {
    let part = |n: u128| w.amount >= w.free_balance.div_ceil(n);
    let (tenth, half) = (part(10), part(2));
    let set = [true, w.new_recipient, !w.new_recipient, tenth, !tenth, half, !half];
    let mut x = vec![0; d];
    x.iter_mut().zip(set).for_each(|(x, on)| *x = i16::from(on) << PLACES);
    x
}

/// The screening service a gate pins: one release under one policy.
pub struct MoeScreen {
    release: Release,
    tables: Tables,
    model: Word,
    policy: Word,
}

impl MoeScreen {
    /// `release` is one whose receipts need no weights to check, with an output for each ruling.
    pub fn new(release: Release) -> Result<Self, String> {
        release.shape.check()?;
        if release.shape.outputs != HEADS || !matches!(release.root, Root::Groups(..)) {
            return Err("not a screen's release".into());
        }
        let tables = Tables::default();
        let model = keccak(&[b"dreggference/moe-screen/model/v1", &release.to_bytes(), &keccak(&[&tables.bytes().collect::<Vec<_>>()])]);
        let policy = keccak(&[b"dreggference/moe-screen/policy/v1;constant,new,old,tenth,-tenth,half,-half;argmax;least-index;0=clean;1=suspicious"]);
        Ok(MoeScreen { release, tables, model, policy })
    }

    pub fn model_commitment(&self) -> Word {
        self.model
    }

    pub fn policy_commitment(&self) -> Word {
        self.policy
    }

    pub fn claim(&self, w: &Withdrawal, ruling: Ruling) -> InferenceClaim {
        InferenceClaim {
            model: self.model,
            input: w.input_commitment(),
            output: keccak(&[&ruling.output()]),
            policy: self.policy,
            context: w.context(),
        }
    }

    /// What a receipt for this window absorbs.
    fn context(&self, window: &[Withdrawal]) -> Word {
        let mut b = Vec::with_capacity(64 * window.len());
        for w in window {
            b.extend(w.input_commitment());
            b.extend(w.context());
        }
        keccak(&[b"dreggference/moe-screen/window/v1", &self.model, &self.policy, &b])
    }

    fn requests(&self, window: &[Withdrawal]) -> Result<Vec<i16>, String> {
        if window.is_empty() || window.len() > MAX_WINDOW {
            return Err("a window's length".into());
        }
        Ok(window.iter().flat_map(|w| features(w, self.release.shape.d)).collect())
    }

    fn rulings(&self, outputs: &[i64]) -> Vec<Ruling> {
        choices(&self.release.shape, outputs).into_iter().map(|c| if c == 0 { Ruling::Clean } else { Ruling::Suspicious }).collect()
    }

    /// One receipt for the whole window.
    pub fn prove<S: BlockSource<Format = Mxfp4>>(&self, groups: &Groups, source: &S, window: &[Withdrawal]) -> Result<(Vec<Ruling>, Vec<u8>), String> {
        if groups.root() != self.release.root {
            return Err("the commitments are of another release".into());
        }
        let (shape, x) = (&self.release.shape, self.requests(window)?);
        let run = Run::new(shape, &self.tables, source, &x, LOG_CELLS)?;
        let rulings = self.rulings(&run.outputs);
        let r = run.prove(shape, &self.tables, Prover::Groups(groups), source, &self.context(window), &x)?;
        Ok((rulings, r.to_bytes().expect("an opened receipt")))
    }

    /// The ruling on each withdrawal of the window, if `evidence` is a receipt for this window.
    pub fn rule(&self, window: &[Withdrawal], evidence: &[u8]) -> Result<Vec<Ruling>, String> {
        let x = self.requests(window)?;
        let receipt = Receipt::from_bytes(evidence)?;
        let outputs = verify(&self.release, &self.tables, None::<&Weights>, &self.context(window), &x, &receipt)?;
        Ok(self.rulings(&outputs))
    }
}

/// Tiles of the demonstration.
const LOG_CELLS: usize = 16;

/// Weights in memory, a matrix's blocks row by row.
pub struct Weights(std::collections::BTreeMap<MatrixId, Vec<u8>>);

impl BlockSource for Weights {
    type Format = Mxfp4;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        let row = Mxfp4::block_bytes(1, m.cols);
        let all = self.0.get(&m.id).and_then(|b| b.get(start * row..(start + rows) * row));
        all.map(Cow::Borrowed).ok_or_else(|| SumcheckVerifyError::InvalidShape(format!("no rows {start}.. of {:?}", m.id)))
    }
}

impl Weights {
    /// Matrices of zeros but for `cells`: a matrix, a row, a column and an `MXFP4` element's code, scaled by 1.
    pub fn sparse(shape: &Shape, cells: &[(MatrixId, usize, usize, u8)]) -> Self {
        let of = |m: MatrixShape| {
            let mut b = [[0; mxfp4::BYTES - 1].as_slice(), &[127]].concat().repeat(m.rows * m.cols / mxfp4::ELEMS);
            for &(_, r, c, code) in cells.iter().filter(|w| w.0 == m.id) {
                let at = (r * m.cols + c) / mxfp4::ELEMS * mxfp4::BYTES + c % mxfp4::ELEMS / 2;
                b[at] |= code << (4 * (c % 2));
            }
            (m.id, b)
        };
        Weights(shape.matrices(LOG_CELLS).into_iter().map(of).collect())
    }

    /// Exchange one byte of a matrix: for tests.
    pub fn byte_mut(&mut self, id: MatrixId, at: usize) -> Option<&mut u8> {
        self.0.get_mut(&id)?.get_mut(at)
    }
}

const _: () = assert!(BIAS < 127);

/// One block of four experts, one to a request. Requests for old recipients go to expert 0, which flags half
/// the free balance; those for new ones to expert 1, which flags a tenth.
pub fn demonstration() -> (Shape, Weights) {
    let shape = Shape { d: 32, h: 32, layers: 1, experts: 4, k: 1, shared: false, outputs: HEADS, memory: None };
    let of = |slot, expert| MatrixId { layer: 0, slot, expert };
    const TWO: u8 = 4;
    const ONE: u8 = 2;
    const FLAG: usize = READINGS;
    let mut cells = vec![(of(ROUTER, DENSE), 0, 2, TWO), (of(ROUTER, DENSE), 1, 1, TWO)];
    for (expert, reading) in [(0, 5), (1, 3)] {
        cells.extend([(of(GATE, expert), 0, reading, TWO), (of(UP, expert), 0, 0, TWO), (of(DOWN, expert), FLAG, 0, ONE)]);
    }
    let head = MatrixId { layer: 1, slot: HEAD, expert: DENSE };
    cells.extend([(head, 0, 0, TWO), (head, 1, FLAG, ONE)]);
    (shape, Weights::sparse(&shape, &cells))
}

/// The demonstration's prover state and its screen.
pub fn demonstration_screen() -> Result<(MoeScreen, Groups, Weights), String> {
    let (shape, weights) = demonstration();
    let groups = Groups::build(&shape, Grouping::Whole, &weights, LOG_CELLS)?;
    Ok((MoeScreen::new(Release { shape, root: groups.root() })?, groups, weights))
}
