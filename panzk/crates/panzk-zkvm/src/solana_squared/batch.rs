// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of an instance: its proof, its receiver, its published data and what a light client checks.
//!
//! A [`BatchProof`] carries the part of the state its actions touch, the actions with their proofs, and
//! the accounts they leave. [`receive`] runs the kernel on that part: the state's commitment before and
//! after is all a receiver holds of the rest. This kernel is executed, not proved, so receiving a batch
//! takes time in the number of its actions, and a child's batch is received inside its parent's. A child
//! whose accounts are all under keys can be an instance of [`step`](super::step) instead: its batch is one
//! proof, and its parent runs none of it.
//!
//! **Published data** ([`published`]): every action without its proofs and signatures, every account
//! the batch wrote, and the same of each child batch settled in it. The bytes, as a matrix of 64-bit
//! words, are committed under one 144-byte ZODA header ([`publish`]). One sampled opening of that
//! header does two things. To a light client it shows that whoever made the batch had data of that
//! shape ([`Availability::sample_ok`]). Its places are drawn from the header and the bytes' digest, so
//! one opening serves every reader, and none learns from it that the data can still be had: for that
//! each client has to draw places of its own and ask somebody who did not make the batch.
//! To a receiver of the whole batch it is the evaluation of the committed matrix at a point drawn after
//! the header and the published bytes' digest, which must be the evaluation of the bytes it received
//! ([`Availability::binds`]): the committed matrix is that one, without encoding it again.

#[path = "stripes.rs"]
pub mod stripes;
pub use stripes::reconstruct_escape_from_zoda_stripes;

use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{Crossing, bytes};
use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::zoda::{ZodaProverState, commit_zoda_owned, open_zoda_mle, verify_zoda_mle};
use dsig_binfield::{BinExt, BinTranscript, GF2_64, TensorZodaPlan, ZodaCommitment, ZodaSampleProof, ZodaSecurityTarget};
use dsig_solana_wire::bridge_vault::{self as l1, EXIT_DEPTH, EXIT_V3_DEPTH, ExitV3, Handoff, Header, MAX_EXITS, MAX_EXITS_V3, cert_message};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::samasika::Tip;

use super::evidence::{Address, Chain, Exit, Proof, SolanaProof, Stripped, Verifier, World, exits_of, handover_tx, home, ledger_accounts, tx_digest};
use super::operator::{Certificate, Step, certified, follow};
use super::pq_wallet::{Aggregate, SigClaim};
use super::tree::{Trie, value_hash};
use super::{Account, Action, Delta, Deposit, Digest, Evidence, Exec, Key, Leg, LegStatement, Refused, Rules, State, StateHeader, solana_key};
use crate::bushel_host::digest50;
use crate::solana_slot::account_proof::AccountInfoSnapshot;

/// The accounts, transactions and registered keys that `acts` from `s` and `deposits` touch.
fn keys_of(chain: &Chain, s: &State, acts: &[Action<Proof>], deposits: &[Deposit]) -> (BTreeSet<Key>, BTreeSet<Digest>, BTreeSet<Digest>) {
    let (mut keys, mut txs, mut vks) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    // Updates of each account so far: the digest of a change of key has the account's nonce.
    let mut updates = BTreeMap::<Key, u64>::new();
    keys.extend(deposits.iter().map(|d| d.to));
    for a in acts {
        match a {
            Action::Exec(e) => {
                txs.insert(e.tx);
                keys.extend(e.writes.iter().map(|w| w.0).chain(e.legs.iter().map(|g| g.key)));
                e.legs.iter().for_each(|g| *updates.entry(g.key).or_default() += 1);
            }
            Action::Register(vk) => {
                vks.insert(*vk);
            }
            Action::Create { vk, floor, commitment, number, .. } => {
                keys.insert(home(vk, floor.as_ref(), commitment, *number));
                vks.insert(*vk);
            }
            Action::Upgrade { key, vk, .. } => {
                let was = s.accounts.get(key).ok().flatten().and_then(Account::as_vk).map_or(0, |v| v.nonce);
                let n = updates.entry(*key).or_default();
                txs.insert(handover_tx(&chain.digest(), key, was + *n, vk));
                *n += 1;
                keys.insert(*key);
                vks.insert(*vk);
            }
            Action::Deposit | Action::Refund(_) | Action::Tick => {}
        }
    }
    (keys, txs, vks)
}

/// The part of `s` that `acts` and `deposits` touch.
pub fn witness(chain: &Chain, s: &State, acts: &[Action<Proof>], deposits: &[Deposit]) -> State {
    let (keys, txs, vks) = keys_of(chain, s, acts, deposits);
    State {
        accounts: s.accounts.witness(&keys),
        registry: s.registry.prune(&vks),
        done: s.done.prune(&txs),
        vault: s.vault.clone(),
        fees: s.fees,
        inbox: s.inbox,
        bond_pool: s.bond_pool,
        slot: s.slot,
    }
}

#[test]
fn a_sparse_witness_preserves_the_state_header() {
    use crate::sbpf_zk_exec::cpi::{Programs, Reserved, RENT};
    let chain = Chain {
        id: [4; 50], assets: BTreeMap::new(), bridged: BTreeSet::new(),
        programs: Programs { deployed: Vec::new(), token: [1; 32], reserved: Reserved::runtime(), rent: RENT },
        profile: dsig_binfield::BinZkProfile::Everyday80,
    };
    let mut state = State { vault: vec![(3, 20)], fees: 11, inbox: 12, slot: 13, bond_pool: 14, ..State::default() };
    for i in 1..=64 {
        state.accounts.put([i; 50], Account::Svm { lamports: i as u64, token: None, data: [i; 50] }).unwrap();
    }
    state.registry.put(&[1; 50], [3; 32]).unwrap();
    state.done.put(&[2; 50], [4; 32]).unwrap();
    let partial = witness(&chain, &state, &[Action::Tick], &[Deposit::value(5, [7; 50])]);
    assert_eq!(partial.header(), state.header());
    assert_eq!(partial.accounts.iter().count(), 1);
    assert_eq!(partial.accounts.get(&[7; 50]), state.accounts.get(&[7; 50]));
}

#[derive(Clone, Debug)]
pub struct BatchProof {
    /// The state before, where the batch touches it.
    pub pre: State,
    pub actions: Vec<Action<Proof>>,
    /// The message of each [`Action::Exec`], in order.
    pub messages: Vec<Vec<u8>>,
    /// The deposits the batch takes in.
    pub deposits: Vec<Deposit>,
    /// Every account the batch touched, as it leaves it.
    pub after: BTreeMap<Key, Account>,
    /// The Solana accounts among them.
    pub images: Vec<AccountInfoSnapshot>,
    /// One proof of the signatures the batch's stripped legs do not carry
    /// ([`Proof::PqStripped`]); `None` when it has no such leg.
    pub pq: Option<Aggregate>,
}

impl BatchProof {
    /// The state the kernel leaves, and what its stripped legs claim.
    fn run(&self, world: &World, chain: &Chain) -> Result<(State, Vec<SigClaim>), BatchError> {
        let (bridged, asset_of) = (|a| chain.is_bridged(a), |k: &Key| chain.asset_of(k));
        let named: BTreeMap<Digest, Vec<Key>> = self
            .messages
            .iter()
            .filter_map(|m| Some((tx_digest(m), ledger_accounts(chain, m, &[]).ok()?.iter().map(solana_key).collect())))
            .collect();
        let cfg = Rules {
            bridged: &bridged,
            asset_of: &asset_of,
            first: self.pre.inbox,
            deposits: &self.deposits,
            empty: chain.empty_account(),
            place: None,
            names: &|tx| named.get(tx).cloned(),
            handover_tx: &|key, nonce, next| handover_tx(&chain.digest(), key, nonce, next),
            home: &home,
        };
        // Stripped legs are accepted for what they claim: `receive` checks the aggregate of the claims.
        let be = Verifier::collecting(world, chain);
        let post = self.pre.apply_all(&cfg, &be, &self.actions).map_err(|(i, e)| BatchError::Refused(i, e, be.why.take()))?;
        let Stripped::Collect(claims) = be.stripped else { unreachable!("a collecting verifier") };
        Ok((post, claims.into_inner()))
    }

    /// The signatures the batch's stripped legs leave to its aggregate, in the kernel's order.
    pub fn claims(&self, world: &World, chain: &Chain) -> Result<Vec<SigClaim>, BatchError> {
        self.run(world, chain).map(|r| r.1)
    }
}

/// The accounts of the batch's part of the state, as `post` has them.
fn touched(chain: &Chain, b: &BatchProof, post: &State) -> BTreeMap<Key, Account> {
    keys_of(chain, &b.pre, &b.actions, &b.deposits).0.into_iter().filter_map(|k| Some((k, post.accounts.get(&k).ok()??.clone()))).collect()
}

/// A received batch.
#[derive(Clone, Debug)]
pub struct Received {
    pub post: State,
    pub exits: Vec<Exit>,
}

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

/// Run the kernel on a batch of `chain` that starts from the state `pre`.
pub fn receive(world: &World, chain: &Chain, b: &BatchProof, pre: &Digest) -> Result<Received, BatchError> {
    if b.pre.commitment() != *pre {
        return Err(BatchError::State);
    }
    let (post, claims) = b.run(world, chain)?;
    match (&b.pq, claims.is_empty()) {
        (None, true) => {}
        (Some(aggregate), false) => aggregate.verify(&world.devices, &claims).map_err(BatchError::Signatures)?,
        (None, false) => return Err(BatchError::Signatures("stripped legs and no aggregate".into())),
        (Some(_), true) => return Err(BatchError::Signatures("an aggregate of no leg".into())),
    }
    if touched(chain, b, &post) != b.after {
        return Err(BatchError::After);
    }
    if post.inbox - b.pre.inbox != b.deposits.len() as u64 {
        return Err(BatchError::Deposits);
    }
    // Lean's exits are amounts; who gets them is the messages', which every leg and signature names.
    let mut messages = b.messages.iter();
    let (mut exits, mut taken) = (Vec::new(), b.pre.inbox);
    let mut written = BTreeSet::new();
    for a in &b.actions {
        if let Action::Refund(d) = a {
            // An entry nobody could take, or a call that is not run, goes back to whom it names. Lamports alone leave this way.
            if d.asset != super::NATIVE {
                return Err(BatchError::Exits);
            }
            exits.push(Exit::of(&Crossing::given_back(dg(&d.back), d.amount, taken)));
        }
        taken += matches!(a, Action::Refund(_) | Action::Deposit) as u64;
        let Action::Exec(e) = a else { continue };
        let m = messages.next().filter(|m| tx_digest(m) == e.tx).ok_or(BatchError::Message("missing".into()))?;
        if !chain.names(m) {
            return Err(BatchError::Message("of another instance".into()));
        }
        let asked = exits_of(m).map_err(BatchError::Message)?;
        if !asked.iter().map(|x| (super::NATIVE, x.amount)).eq(e.exits.iter().copied()) {
            return Err(BatchError::Exits);
        }
        exits.extend(asked);
        written.extend(e.writes.iter().map(|w| w.0));
    }
    if messages.next().is_some() {
        return Err(BatchError::Message("one too many".into()));
    }
    if exits.len() > MAX_EXITS {
        return Err(BatchError::Exits);
    }
    let images: BTreeMap<Key, &AccountInfoSnapshot> = b.images.iter().map(|i| (solana_key(&i.pubkey), i)).collect();
    if images.len() != b.images.len() || !images.keys().eq(written.iter()) {
        return Err(BatchError::Images);
    }
    for (k, image) in images {
        if post.accounts.get(&k).ok().flatten() != chain.account_of(image).ok().as_ref() {
            return Err(BatchError::Images);
        }
    }
    Ok(Received { post, exits })
}

// --- Published data ---

fn put(out: &mut Vec<u8>, b: &[u8]) {
    out.extend((b.len() as u32).to_le_bytes());
    out.extend(b);
}

/// The batch's data without its proofs, and the accounts it leaves.
pub fn published(b: &BatchProof) -> Vec<u8> {
    let mut out = Vec::new();
    let mut messages = b.messages.iter();
    let deltas = |out: &mut Vec<u8>, ds: &[Delta]| {
        out.push(ds.len() as u8);
        ds.iter().for_each(|d| {
            out.extend(d.asset.to_le_bytes());
            out.extend(d.delta.to_le_bytes());
        });
    };
    out.extend((b.actions.len() as u32).to_le_bytes());
    for a in &b.actions {
        match a {
            Action::Exec(e) => {
                out.push(match e.evidence {
                    None => 0,
                    Some(Evidence::Builtin(_)) => 1,
                    Some(Evidence::Bytecode(_)) => 2,
                });
                put(&mut out, messages.next().map_or(&[], |m| m));
                out.push(e.legs.len() as u8);
                for g in &e.legs {
                    out.extend(g.key);
                    out.extend(g.commitment);
                    deltas(&mut out, &g.deltas);
                    // A child's data is its parent's to publish.
                    if let Proof::Instance(p) = &g.proof {
                        put(&mut out, &published(&p.batch));
                    }
                }
            }
            Action::Register(vk) => {
                out.push(3);
                out.extend(vk);
            }
            Action::Create { vk, floor, commitment, number, .. } => {
                out.push(4);
                out.extend(number.to_le_bytes());
                out.extend(vk);
                put(&mut out, floor.as_ref().map_or(&[], |f| f));
                out.extend(commitment);
            }
            Action::Upgrade { key, vk, .. } => {
                out.push(5);
                [key, vk].into_iter().for_each(|d| out.extend(d));
            }
            Action::Deposit => out.push(6),
            Action::Tick => out.push(7),
            Action::Refund(_) => out.push(8),
        }
    }
    for d in &b.deposits {
        out.extend(d.asset.to_le_bytes());
        out.extend(d.amount.to_le_bytes());
        out.extend(d.to);
    }
    out.extend((b.after.len() as u32).to_le_bytes());
    for (k, a) in &b.after {
        out.extend(k);
        put(&mut out, &a.to_bytes());
    }
    out.extend((b.images.len() as u32).to_le_bytes());
    for i in &b.images {
        out.extend(i.pubkey);
        out.extend(i.owner);
        out.extend(i.lamports.to_le_bytes());
        put(&mut out, &i.data);
    }
    out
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

// --- Settlement on L1 ---

/// Where a batch settles: what the L1 vault holds before it.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub instance: [u8; 32],
    pub epoch: u64,
    pub seq: u64,
    pub inbox_chain: [u8; 32],
    /// The chain's tip after the batch's blocks.
    pub tip: Tip,
    /// The batches before it ([`Header::trail`]).
    pub trail: [u8; 32],
}

/// The data of L1's `CLAIM` of exit `i` of those that `vault` settled at once from batch `first` on, `exits`, which `INVOKE`'s begins with too.
pub fn claim_data(vault: &[u8; 32], first: u64, exits: &[Exit], i: usize) -> Vec<u8> {
    claim_data_with_path(first, &exits[i], i, &exit_tree(vault, first, exits).1[i])
}

/// Encode a claim using the path already computed by [`exit_tree`] for this batch and index.
pub fn claim_data_with_path(first: u64, x: &Exit, i: usize, path: &[[u8; 32]; EXIT_DEPTH]) -> Vec<u8> {
    [&first.to_le_bytes()[..], &(i as u32).to_le_bytes(), &x.amount.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data), path.as_flattened()].concat()
}

/// The root of the exits that `vault` settles at once from batch `first` on, most often that one's alone, and the path of each.
pub fn exit_tree(vault: &[u8; 32], first: u64, exits: &[Exit]) -> ([u8; 32], Vec<[[u8; 32]; EXIT_DEPTH]>) {
    assert!(exits.len() <= MAX_EXITS, "a settlement records at most {MAX_EXITS} exits");
    let h = HostKeccak256;
    let mut level = vec![[0; 32]; MAX_EXITS];
    for (i, (slot, e)) in level.iter_mut().zip(exits).enumerate() {
        *slot = l1::exit_leaf(&h, vault, first, i as u32, &e.crossing());
    }
    let mut paths = vec![[[0; 32]; EXIT_DEPTH]; exits.len()];
    for d in 0..EXIT_DEPTH {
        paths.iter_mut().enumerate().for_each(|(i, p)| p[d] = level[(i >> d) ^ 1]);
        level = level.chunks(2).map(|c| l1::exit_node(&h, &c[0], &c[1])).collect();
    }
    (level[0], paths)
}

#[test]
fn legacy_payout_paths_encode_each_exit_at_its_own_index() {
    let vault = [9; 32];
    let exits: Vec<_> = (0..MAX_EXITS).map(|i| Exit::pay([i as u8; 32], i as u64 + 1)).collect();
    let (root, paths) = exit_tree(&vault, 17, &exits);
    for (i, x) in exits.iter().enumerate() {
        let claim = claim_data_with_path(17, x, i, &paths[i]);
        assert_eq!(claim.len(), l1::CLAIM_DATA);
        assert_eq!(claim, claim_data(&vault, 17, &exits, i));
        assert_eq!(claim[8..12], (i as u32).to_le_bytes());
        assert_eq!(claim[12..20], x.amount.to_le_bytes());
        let leaf = l1::exit_leaf(&HostKeccak256, &vault, 17, i as u32, &x.crossing());
        assert_eq!(l1::exit_root_of_path(&HostKeccak256, leaf, i as u32, &paths[i]), root);
    }
}

/// A host payout retains the batch's immutable leaves and hashes. Node 1 is
/// the root, and slots `MAX_EXITS_V3..2 * MAX_EXITS_V3` are the padded leaves.
pub struct ExitTreeV3<'a> {
    vault: Address,
    batch_seq: u64,
    exits: std::borrow::Cow<'a, [ExitV3]>,
    nodes: Vec<Address>,
}

impl<'a> ExitTreeV3<'a> {
    /// Borrow an existing slice, or take ownership of a freshly converted batch.
    pub fn new(vault: &Address, batch_seq: u64, exits: impl Into<std::borrow::Cow<'a, [ExitV3]>>) -> Option<Self> {
        Self::build(&HostKeccak256, vault, batch_seq, exits.into())
    }

    fn build(
        h: &impl Keccak256Oracle,
        vault: &Address,
        batch_seq: u64,
        exits: std::borrow::Cow<'a, [ExitV3]>,
    ) -> Option<Self> {
        if exits.len() > MAX_EXITS_V3 {
            return None;
        }
        // The empty outbox commits to zero, not the root of a fully padded tree.
        let mut nodes = vec![[0; 32]; if exits.is_empty() { 2 } else { 2 * MAX_EXITS_V3 }];
        for (i, exit) in exits.iter().enumerate() {
            nodes[MAX_EXITS_V3 + i] = l1::exit_v3_leaf(h, vault, i as u64, exit);
        }
        for i in (1..nodes.len() / 2).rev() {
            nodes[i] = l1::exit_v3_node(h, &nodes[2 * i], &nodes[2 * i + 1]);
        }
        Some(Self { vault: *vault, batch_seq, exits, nodes })
    }

    pub fn vault(&self) -> &Address {
        &self.vault
    }

    /// The destination outbox and claim name this batch. The Merkle leaves are independent of its number.
    pub fn batch_seq(&self) -> u64 {
        self.batch_seq
    }

    pub fn exits(&self) -> &[ExitV3] {
        &self.exits
    }

    pub fn root(&self) -> Address {
        self.nodes[1]
    }

    /// Exactly eleven sibling reads, in the order used by [`l1::exit_v3_root_of_path`].
    pub fn path(&self, index: usize) -> Option<[Address; EXIT_V3_DEPTH]> {
        self.exits.get(index)?;
        let at = MAX_EXITS_V3 + index;
        Some(core::array::from_fn(|level| self.nodes[(at >> level) ^ 1]))
    }
}

#[test]
fn exit_tree_v3_every_path_matches_the_wire_proof() {
    use core::cell::Cell;
    use dsig_solana_wire::keccak::HostKeccak256 as H;
    struct Count(Cell<usize>);
    impl Keccak256Oracle for Count {
        fn keccak256(&self, data: &[u8]) -> Address {
            self.0.set(self.0.get() + 1);
            H.keccak256(data)
        }
        fn keccak256_slices(&self, slices: &[&[u8]]) -> Address {
            self.0.set(self.0.get() + 1);
            H.keccak256_slices(slices)
        }
    }
    let vault = [8; 32];
    let exits: Vec<_> = (0..=MAX_EXITS_V3).map(|i| ExitV3 {
        mint: [0; 32], amount: 1 + i as u64, decimals: 0, recipient: [i as u8; 32], call_hash: [0; 32],
    }).collect();
    assert!(ExitTreeV3::new(&vault, 13, exits.as_slice()).is_none());
    for count in [0, 1, 3, 17, MAX_EXITS_V3] {
        let h = Count(Cell::new(0));
        let xs = &exits[..count];
        let tree = ExitTreeV3::build(&h, &vault, 13, xs.into()).unwrap();
        assert_eq!(tree.root(), l1::exit_v3_root(&H, &vault, xs));
        assert!(tree.path(count).is_none());
        assert!(tree.path(usize::MAX).is_none());
        if xs.is_empty() {
            assert_eq!(h.0.get(), 0);
            continue;
        }

        // Use the existing wire implementation as an independent oracle even
        // for the last leaf of a full outbox. Only the oracle rehashes.
        for i in 0..count {
            assert_eq!((tree.root(), tree.path(i).unwrap()), l1::exit_v3_proof(&H, &vault, xs, i));
        }
        assert_eq!(h.0.get(), count + MAX_EXITS_V3 - 1);
    }
}

/// The header L1 takes for a received batch whose published data is under `zoda`.
pub fn header_of(at: &Place, b: &BatchProof, got: &Received, zoda: [u8; 144]) -> Result<Header, BatchError> {
    let mut chain = at.inbox_chain;
    for (i, d) in b.deposits.iter().enumerate() {
        if d.asset != super::NATIVE {
            return Err(BatchError::Deposits);
        }
        chain = l1::deposit_link(&HostKeccak256, &chain, b.pre.inbox + i as u64, d.amount, &d.to, d.kind, &bytes(&d.data()));
    }
    if got.exits.len() > MAX_EXITS {
        return Err(BatchError::Exits);
    }
    let total = got.exits.iter().try_fold(0u64, |s, e| s.checked_add(e.amount)).ok_or(BatchError::Exits)?;
    Ok(Header {
        instance: at.instance,
        epoch: at.epoch,
        seq: at.seq,
        prev_state: b.pre.commitment(),
        post_state: got.post.commitment(),
        zoda,
        inbox: got.post.inbox,
        inbox_chain: chain,
        exits_root: exit_tree(&at.instance, at.seq, &got.exits).0,
        exits_total: total,
        tip: at.tip,
        trail: at.trail,
    })
}

/// A batch as its proposer hands it on.
#[derive(Clone, Debug)]
pub struct Settled {
    pub header: Header,
    pub batch: BatchProof,
    pub availability: Availability,
}

impl Settled {
    /// Receive one's own batch, publish its data and make its header.
    pub fn new(world: &World, chain: &Chain, at: &Place, batch: BatchProof) -> Result<(Self, Received), BatchError> {
        let got = receive(world, chain, &batch, &batch.pre.commitment())?;
        let bytes = published(&batch);
        let (zoda, state) = publish(&bytes)?;
        let header = header_of(at, &batch, &got, zoda)?;
        let availability = Availability::open(&header, &bytes, &state)?;
        Ok((Settled { header, batch, availability }, got))
    }

    /// What a member of the committee checks before it signs [`cert_message`] of the header's digest:
    /// the whole batch from the state `pre`, and that the header is its.
    pub fn verify(&self, world: &World, chain: &Chain, at: &Place, pre: &Digest) -> Result<Received, BatchError> {
        let got = receive(world, chain, &self.batch, pre)?;
        if header_of(at, &self.batch, &got, self.header.zoda)? != self.header {
            return Err(BatchError::Header("not of this batch"));
        }
        if !self.availability.binds(&self.header, &published(&self.batch)) {
            return Err(BatchError::Availability);
        }
        Ok(got)
    }
}

// --- The light client ---

/// What shows a light client an account: hand-offs from its anchor, a certified header, a sampled
/// opening of the batch's data, and the account under the header's state.
#[derive(Clone, Debug)]
pub struct LightProof {
    pub walk: Vec<Step>,
    pub header: Header,
    pub cert: Certificate,
    pub availability: Availability,
    pub state: StateHeader,
    /// The account tree's part for the account ([`Trie::to_bytes`]).
    pub path: Vec<u8>,
}

/// A header a light client takes: of the roster that hand-offs from `anchor` lead to, signed by its quorum, its data sampled.
pub(super) fn light_header(
    anchor: &Handoff, walk: &[Step], header: &Header, cert: &Certificate, availability: &Availability,
) -> Result<(), BatchError> {
    let no = |why| Err(BatchError::Header(why));
    let Some(roster) = follow(anchor, walk) else { return no("hand-offs") };
    if header.instance != anchor.instance || header.epoch != roster.epoch {
        return no("another instance or epoch");
    }
    if !certified(&roster, &cert_message(&header.digest(&HostKeccak256)), cert) {
        return no("certificate");
    }
    if availability.sample_ok(header) { Ok(()) } else { Err(BatchError::Availability) }
}

/// The account at `key` after the batch, `None` where there is none. The batch's execution is the
/// committee's word: a light client checks none of its proofs.
pub fn light_verify(anchor: &Handoff, p: &LightProof, key: &Key, claimed: Option<&Account>) -> Result<(), BatchError> {
    let no = |why| Err(BatchError::Header(why));
    light_header(anchor, &p.walk, &p.header, &p.cert, &p.availability)?;
    if p.state.digest() != p.header.post_state {
        return no("state");
    }
    let part = Trie::from_bytes(&p.path).filter(|t| t.root() == p.state.accounts);
    match part.and_then(|t| t.get(key)) {
        Some(v) if v == claimed.map(|a| value_hash(&a.to_bytes())) => Ok(()),
        _ => no("account"),
    }
}

// --- The proposer ---

/// An instance as its proposer runs it: the state, and the Solana accounts whose digests it holds.
#[derive(Clone, Debug)]
pub struct Node {
    /// The instance's configuration, by its digest in a [`World`].
    pub chain: Digest,
    pub state: State,
    pub images: BTreeMap<Address, AccountInfoSnapshot>,
}

impl Node {
    /// An instance with no accounts but `images`.
    pub fn new(world: &World, chain: Digest, images: Vec<AccountInfoSnapshot>) -> Result<Self, String> {
        let config = &world.chains[&chain];
        let mut state = State::default();
        for i in &images {
            state.accounts.put(solana_key(&i.pubkey), config.account_of(i)?).map_err(|e| format!("{e:?}"))?;
        }
        Ok(Node { chain, state, images: images.into_iter().map(|i| (i.pubkey, i)).collect() })
    }

    /// Start a batch that may take in `deposits`, the next ones of the queue above.
    pub fn propose<'a>(&'a mut self, world: &'a World, deposits: Vec<Deposit>) -> Proposer<'a> {
        let start = self.clone();
        Proposer { world, start, node: self, deposits, actions: Vec::new(), messages: Vec::new(), written: BTreeSet::new() }
    }
}

/// A batch being made. The node follows it action by action.
pub struct Proposer<'a> {
    world: &'a World,
    start: Node,
    node: &'a mut Node,
    deposits: Vec<Deposit>,
    actions: Vec<Action<Proof>>,
    messages: Vec<Vec<u8>>,
    written: BTreeSet<Address>,
}

impl Proposer<'_> {
    pub fn chain(&self) -> &Chain {
        &self.world.chains[&self.node.chain]
    }

    pub fn state(&self) -> &State {
        &self.node.state
    }

    /// What a leg of `key` in the transaction `message` must prove, as the state now is.
    pub fn leg_statement(&self, message: &[u8], key: Key, after: Digest, deltas: Vec<Delta>) -> Option<LegStatement> {
        let v = self.state().accounts.get(&key).ok()??.as_vk()?;
        let g = Leg { skip: 0, key, commitment: after, deltas, proof: () };
        Some(v.states(tx_digest(message), self.state().slot, &g))
    }

    /// Run one action that is not a transaction, or say why the kernel refuses it and change nothing.
    pub fn act(&mut self, a: Action<Proof>) -> Result<(), BatchError> {
        self.act_with(a, None)
    }

    /// Run one action, an execution with its transaction's message.
    pub fn act_with(&mut self, a: Action<Proof>, message: Option<Vec<u8>>) -> Result<(), BatchError> {
        let first = self.start.state.inbox;
        let next: Vec<Deposit> = match a {
            Action::Deposit | Action::Refund(_) => self.deposits.get((self.state().inbox - first) as usize).cloned().into_iter().collect(),
            _ => Vec::new(),
        };
        let mut b = BatchProof {
            pre: witness(self.chain(), self.state(), std::slice::from_ref(&a), &next),
            actions: vec![a],
            messages: message.into_iter().collect(),
            deposits: next,
            after: BTreeMap::new(),
            images: Vec::new(),
            pq: None,
        };
        // A stripped leg's claims are proved when the batch is closed ([`BatchProof::claims`]).
        let (post, _) = b.run(self.world, self.chain())?;
        let (keys, txs, vks) = keys_of(self.chain(), &b.pre, &b.actions, &b.deposits);
        let s = &mut self.node.state;
        let whole = "a node holds all of its state";
        for k in keys {
            if let Some(v) = post.accounts.get(&k).expect(whole) {
                s.accounts.put(k, v.clone()).expect(whole);
            }
        }
        txs.iter().for_each(|t| s.done.put(t, post.done.get(t).expect(whole).expect("a transaction just done")).expect(whole));
        vks.iter().for_each(|v| s.registry.put(v, post.registry.get(v).expect(whole).expect("a registered key")).expect(whole));
        (s.vault, s.fees, s.inbox, s.slot) = (post.vault, post.fees, post.inbox, post.slot);
        // A deposit is in the image too: the lamports, or the token account's balance.
        for d in &b.deposits {
            if let Some(Account::Svm { lamports, token, .. }) = post.accounts.get(&d.to).expect(whole) {
                // An address of more than 32 bytes is no Solana address: no message can name it.
                let Some(k) = d.to.first_chunk::<32>().filter(|k| solana_key(k) == d.to) else { continue };
                let new = AccountInfoSnapshot { pubkey: *k, lamports: 0, owner: [0; 32], executable: false, data: Vec::new() };
                let image = self.node.images.entry(*k).or_insert(new);
                image.lamports = *lamports;
                if let Some((_, n)) = token {
                    image.data[64..72].copy_from_slice(&n.to_le_bytes());
                }
            }
        }
        self.actions.append(&mut b.actions);
        self.messages.append(&mut b.messages);
        Ok(())
    }

    /// Run the transaction `message` with the legs it asks for.
    pub fn transaction(&mut self, message: Vec<u8>, signatures: Vec<[u8; 64]>, legs: Vec<Leg<Proof>>, seed: [u8; 32]) -> Result<(), BatchError> {
        let called: Vec<Key> = legs.iter().map(|g| g.key).collect();
        let named = ledger_accounts(self.chain(), &message, &called).map_err(BatchError::Message)?;
        let exits = exits_of(&message).map_err(BatchError::Message)?.iter().map(|e| (super::NATIVE, e.amount)).collect();
        let mut e = Exec { tx: tx_digest(&message), writes: Vec::new(), evidence: None, legs, exits, fee: 0 };
        let mut left = Vec::new();
        // With no Solana account named, the legs' proofs are the transaction's authority.
        if !named.is_empty() {
            let before = named.iter().filter_map(|k| self.node.images.get(k).cloned()).collect();
            let calls: Vec<(Key, Vec<Delta>)> = e.legs.iter().map(|g| (g.key, g.deltas.clone())).collect();
            let (p, w) = SolanaProof::prove(self.chain(), message.clone(), signatures, &named, before, &Default::default(), &calls, seed).map_err(BatchError::Message)?;
            e.fee = w.fee;
            for i in &w.after {
                e.writes.push((solana_key(&i.pubkey), self.chain().account_of(i).map_err(BatchError::Message)?));
            }
            let builtin = p.runs.is_empty();
            let p = Proof::Solana(Box::new(p));
            e.evidence = Some(if builtin { Evidence::Builtin(p) } else { Evidence::Bytecode(p) });
            left = w.after;
        }
        self.act_with(Action::Exec(e), Some(message))?;
        for i in left {
            self.written.insert(i.pubkey);
            self.node.images.insert(i.pubkey, i);
        }
        Ok(())
    }

    /// Close the batch.
    pub fn finish(self) -> BatchProof {
        let taken = (self.node.state.inbox - self.start.state.inbox) as usize;
        let images = self.written.iter().map(|k| self.node.images[k].clone()).collect();
        let deposits = self.deposits[..taken].to_vec();
        let pre = witness(self.chain(), &self.start.state, &self.actions, &deposits);
        let chain = &self.world.chains[&self.node.chain];
        let mut b = BatchProof { pre, actions: self.actions, messages: self.messages, deposits, after: BTreeMap::new(), images, pq: None };
        b.after = touched(chain, &b, &self.node.state);
        b
    }

    /// Give the batch up: the node is as it was before it.
    pub fn abandon(self) {
        *self.node = self.start;
    }
}

#[test]
fn authenticated_stripes_survive_erasures() {
    use stripes::*;
    let data: Vec<_> = (0..2051).map(|i| (i * 17) as u8).collect();
    let (zoda, state) = publish(&data).unwrap();
    let (k, n) = (state.plan().rows(), state.plan().encoded_rows());
    for weights in [vec![1, 1, 1, 1, 1], vec![30, 1, 2, 8, 4, 5], vec![1, 33, 1, 34, 32]] {
        let mut primary = vec![];
        let mut assigned_rows = vec![];
        for seat in 0..weights.len() {
            let (p, s) = assigned(n, &weights, seat).unwrap();
            primary.extend(p.clone());
            let rows: Vec<_> = p.chain(s).collect();
            assert!(keeps(&zoda, &pack(&state, rows.iter().copied()).unwrap(), &weights, seat));
            assigned_rows.push(rows);
        }
        assert_eq!(primary, (0..n).collect::<Vec<_>>());
        for mask in 0..1usize << weights.len() {
            let inside = |i: &usize| mask & (1usize << *i) != 0;
            if 3 * (0..weights.len()).filter(inside).map(|i| weights[i]).sum::<u64>() > weights.iter().sum::<u64>() {
                let seen: BTreeSet<_> = (0..weights.len()).filter(inside).flat_map(|i| &assigned_rows[i]).collect();
                assert!(seen.len() > k);
            }
        }
    }
    let mut bad = pack(&state, 0..1).unwrap();
    bad[13] ^= 1;
    let enough = pack(&state, (0..k).map(|i| i * 3)).unwrap();
    let few = pack(&state, (1..k).map(|i| i * 3)).unwrap();
    let recover = |x: &Vec<u8>| reconstruct_escape_from_zoda_stripes(&zoda, [bad.as_slice(), &few, &few, x]);
    assert_eq!(recover(&few), Err(RecoveryError::InsufficientStripes { have: k - 1, need: k }));
    assert_eq!(recover(&enough), Ok(data));
    let mut corrupt = enough;
    *corrupt.last_mut().unwrap() ^= 1;
    assert_eq!(reconstruct_escape_from_zoda_stripes(&zoda, [corrupt.as_slice()]), Err(RecoveryError::InsufficientStripes { have: k - 1, need: k }));
}
