// SPDX-License-Identifier: AGPL-3.0-or-later
//! Publication and openings shared by sealed and executed batches.
use super::{Digest, Refused, digest50};
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_binfield::zoda::{ZodaProverState, commit_zoda_owned, open_zoda_mle, verify_zoda_mle};
use dsig_binfield::{BinExt, BinTranscript, GF2_64, TensorZodaPlan, ZodaCommitment, ZodaSampleProof, ZodaSecurityTarget};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BatchError {
    /// The witness is not of the state the batch should start from.
    State,
    /// The action with this number, and why its proof was refused where that is the reason.
    Refused(usize, Refused, Option<String>),
    /// The deposits given are not the ones taken.
    Deposits,
    /// The messages are not the actions'.
    Message(String),
    /// The exits an action makes are not the ones its message asks for.
    Exits,
    /// The accounts given are not the ones the batch leaves.
    After,
    /// The images are not of the accounts written.
    Images,
    /// The header is not this batch's.
    Header(&'static str),
    /// The published data's opening.
    Availability,
    /// The stripped legs' signatures are not proved: no aggregate, one where no leg is stripped, or
    /// one that does not verify.
    Signatures(String),
}

/// Matrix size includes the length word, even for an empty or word-aligned payload.
fn matrix_vars(byte_len: usize) -> usize {
    (1 + byte_len.div_ceil(8)).next_power_of_two().ilog2().max(8) as usize
}

/// The bytes as words, their length first, filled up to a matrix.
fn matrix(bytes: &[u8]) -> Vec<GF2_64> {
    let size = 1 << matrix_vars(bytes.len());
    let mut words = Vec::with_capacity(size);
    words.push(GF2_64(bytes.len() as u64));
    words.extend(bytes.chunks(8).map(|c| {
        let mut w = [0; 8];
        w[..c.len()].copy_from_slice(c);
        GF2_64(u64::from_le_bytes(w))
    }));
    words.resize(size, GF2_64(0));
    words
}

/// The bytes of a matrix [`matrix`] made.
pub fn unmatrix(words: &[GF2_64]) -> Option<Vec<u8>> {
    let (n, rest) = words.split_first()?;
    let bytes: Vec<u8> = rest.iter().flat_map(|w| w.0.to_le_bytes()).collect();
    bytes.get(..usize::try_from(n.0).ok()?).map(<[u8]>::to_vec)
}

/// A sampled opening of a batch's published data.
#[derive(Clone, Debug)]
pub struct Availability {
    pub word_vars: u8,
    /// The digest of the published bytes.
    pub published: Digest,
    pub sample: ZodaSampleProof,
}

fn plan(word_vars: usize) -> Option<TensorZodaPlan> {
    TensorZodaPlan::for_word_table(word_vars, 2, ZodaSecurityTarget::Das128).ok()
}

/// The point of the opening, drawn after `bound`, which has the commitment, and the bytes' digest.
fn point(plan: &TensorZodaPlan, bound: &[u8], published: &Digest) -> (BinTranscript, Vec<BinExt>, Vec<BinExt>) {
    let mut t = BinTranscript::new(b"solana-squared/availability/v1");
    t.absorb_header(b"header", bound);
    t.absorb_header(b"published", published);
    let col = (0..plan.col_vars).map(|_| t.challenge_ext()).collect();
    let row = (0..plan.row_vars).map(|_| t.challenge_ext()).collect();
    (t, row, col)
}

/// Commit to published bytes.
pub fn publish(bytes: &[u8]) -> Result<([u8; 144], ZodaProverState), BatchError> {
    let plan = plan(matrix_vars(bytes.len())).ok_or(BatchError::Availability)?;
    let (com, state) = commit_zoda_owned(&plan, matrix(bytes)).map_err(|_| BatchError::Availability)?;
    Ok((com.to_bytes(), state))
}

/// The root of what is published under the commitment `zoda` ([`publish`]), as the members of a committee sign it in the seal of a batch's inputs before anything of them is opened.
pub fn data_root(zoda: &[u8; 144]) -> [u8; 32] {
    HostKeccak256.keccak256(zoda)
}

impl Availability {
    pub fn open(header: &Header, bytes: &[u8], state: &ZodaProverState) -> Result<Self, BatchError> {
        Self::open_under(&header.to_bytes(), bytes, state)
    }

    /// Open what is committed for whoever reads `bound`: the bytes that name the commitment and what it is for.
    pub fn open_under(bound: &[u8], bytes: &[u8], state: &ZodaProverState) -> Result<Self, BatchError> {
        let published = digest50(b"solana-squared.published/v1", &[bytes]);
        let (mut t, row, col) = point(state.plan(), bound, &published);
        let (sample, _) = open_zoda_mle(state, &row, &col, &mut t).map_err(|_| BatchError::Availability)?;
        Ok(Availability { word_vars: matrix_vars(bytes.len()) as u8, published, sample })
    }

    /// The samples open under the header's commitment: the evaluation they show, and its point.
    fn evaluation(&self, bound: &[u8], zoda: &[u8; 144]) -> Option<(BinExt, Vec<BinExt>)> {
        let plan = plan(self.word_vars as usize)?;
        let (mut t, row, col) = point(&plan, bound, &self.published);
        let com = ZodaCommitment::from_bytes(zoda);
        let v = verify_zoda_mle(&plan, &com, &row, &col, &self.sample, &mut t).ok()?;
        Some((v, [col, row].concat()))
    }

    /// The light client's check.
    pub fn sample_ok(&self, header: &Header) -> bool {
        self.sample_ok_under(&header.to_bytes(), &header.zoda)
    }

    /// [`Self::sample_ok`] for [`Self::open_under`].
    pub fn sample_ok_under(&self, bound: &[u8], zoda: &[u8; 144]) -> bool {
        self.evaluation(bound, zoda).is_some()
    }

    /// The header commits to `bytes`.
    pub fn binds(&self, header: &Header, bytes: &[u8]) -> bool {
        self.binds_under(&header.to_bytes(), &header.zoda, bytes)
    }

    /// [`Self::binds`] for [`Self::open_under`].
    pub fn binds_under(&self, bound: &[u8], zoda: &[u8; 144], bytes: &[u8]) -> bool {
        matrix_vars(bytes.len()) == self.word_vars as usize
            && self.published == digest50(b"solana-squared.published/v1", &[bytes])
            && self.evaluation(bound, zoda).is_some_and(|(v, at)| v == dsig_binfield::poly::mle_eval_gf64(&matrix(bytes), &at))
    }
}

#[test]
fn availability_matches_borrowed_publication_at_size_boundaries() {
    use dsig_binfield::zoda::commit_zoda;
    for (len, vars) in [(0, 8), (1, 8), (8, 8), (2040, 8), (2041, 9), (4088, 9), (4089, 10)] {
        let bytes: Vec<_> = (0..len).map(|i| (i * 37 + 13) as u8).collect();
        let mut frame = (len as u64).to_le_bytes().to_vec();
        frame.extend_from_slice(&bytes);
        frame.resize(8 << vars, 0);
        let words: Vec<_> = frame.chunks_exact(8).map(|w| GF2_64(u64::from_le_bytes(w.try_into().unwrap()))).collect();
        let (expected, reference) = commit_zoda(&plan(vars).unwrap(), &words).unwrap();
        let (root, state) = publish(&bytes).unwrap();
        assert_eq!(state.data(), words);
        assert_eq!(root, expected.to_bytes());
        let got = Availability::open_under(&root, &bytes, &state).unwrap();
        assert_eq!(got.word_vars as usize, vars);
        let digest = digest50(b"solana-squared.published/v1", &[&bytes]);
        assert_eq!(got.published, digest);
        let (mut t, row, col) = point(reference.plan(), &root, &digest);
        let (sample, _) = open_zoda_mle(&reference, &row, &col, &mut t).unwrap();
        assert_eq!(got.sample.to_bytes(), sample.to_bytes());
        assert!(got.binds_under(&root, &root, &bytes));
        assert!(!got.binds_under(b"other", &root, &bytes));
    }
    assert_eq!(matrix_vars((16 << 20) - 8), 21);
    assert_eq!(matrix_vars(16 << 20), 22);
}

/// As many rows of the coded matrix as it has rows of data, whichever they are, make the bytes again, and the root says whether they are those. One fewer make nothing, and a changed one makes other bytes, or none.
#[test]
fn any_k_rows_make_the_published_bytes_again() {
    use dsig_binfield::zoda::reconstruct_from_rows;
    let data: Vec<u8> = (0..20_000u32).map(|i| (i * 37 + i / 251) as u8).collect();
    let (zoda, state) = publish(&data).unwrap();
    let plan = state.plan();
    let (k, n) = (plan.rows(), plan.encoded_rows());
    assert!(3 * k < n, "{k} of {n}: the rows of a third of the seats are enough");
    let again = |rows: &[(usize, Vec<GF2_64>)]| -> Option<Vec<u8>> {
        let bytes = unmatrix(&reconstruct_from_rows(plan, rows).ok()?)?;
        (data_root(&publish(&bytes).ok()?.0) == data_root(&zoda)).then_some(bytes)
    };
    let rows = |of: &mut dyn Iterator<Item = usize>| of.map(|i| (i, state.x_row(i).to_vec())).collect::<Vec<_>>();
    // The first, the last, every third, and some out of order.
    let good = [rows(&mut (0..k)), rows(&mut (n - k..n)), rows(&mut (0..k).map(|i| 3 * i + 1)), rows(&mut (0..k).map(|i| (n - 1 - i * 5 % n) % n))];
    for r in &good {
        assert_eq!(again(r).as_ref(), Some(&data));
        assert_eq!(again(&r[1..]), None);
    }
    for (row, word) in [(0, 0), (k / 2, plan.cols() - 1), (k - 1, 1)] {
        let mut bad = good[1].clone();
        bad[row].1[word].0 ^= 1;
        assert_eq!(again(&bad), None);
    }
}
