// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inputs to the D12 waiting leg (Lean `Pool5FlowClear`).
//!
//! The caller selects the ordered items of the locked public part and supplies
//! the installed pre-rotation deal and the market from that same ledger. Check
//! the actual admissions and opening shares here, including when called from a
//! deferred verification pass. The order subproof authenticates the spend
//! chain. It does not discharge the aggregate, account or custody claims.

use super::*;
use crate::sem_vm::{
    SemExecution, SemOutcome, SemPlainTable, SemProveInput, SemProveOptions, SemTileCounts,
    SemVmProgram, StateAbi,
};
use crate::solana_squared::{
    flow_admit::{AdmitStatement, FlowAdmissionProof},
    flow_curve::{FLOW_U_COMPRESSED_BYTES, FLOW_W_COMPRESSED_BYTES, FlowBatchShare, FlowEpochKey,
                 FlowOrderCiphertext, reconstruct_excess_demand},
    flow_share_proof::{FlowShareKeys, FlowShareProof, verify_flow_share},
    global_nullifiers::{MAX_DEPTH, START_DEPTH},
    shielded_note::{FlowOrderCrowd, PENDING_DEPTH, flow_order_digest, pending_root},
    step::{Auth, Batch, Moves, StepLeg, Transaction, ZERO, chain, claims::Claim, closing::Place,
           last_wire::{LastOpening, LastWireProof, hiding}},
};
use crate::verifier_machine::Descriptor;
use dsig_field::keccak::digest50_to_words;
use panzk_orders::solana_squared::step::{FUEL, chain_from};

mod parent;
pub use parent::{OrderParent, ParentInputs};

mod public;
pub use public::PublicEvidence;

#[cfg(any(test, feature = "deterministic-testing"))]
pub mod fixture;
#[cfg(test)]
mod tests;

pub type Admission = (FlowOrderCiphertext, FlowOrderCrowd, FlowAdmissionProof);

/// One opening proof per signed share, in the same order. `installed` is
/// taken from the predecessor and is independent of the responding seats.
#[derive(Clone, Copy)]
pub struct OpeningInputs<'a> {
    pub seq: u64,
    pub epoch: u64,
    pub installed: Hash,
    pub key: &'a FlowEpochKey,
    pub checks: &'a FlowShareKeys,
    pub terms: AdmitStatement,
    pub profile: BinZkProfile,
    pub orders: &'a [Admission],
    pub shares: &'a [FlowBatchShare],
    pub proofs: &'a [FlowShareProof],
}

impl OpeningInputs<'_> {
    fn open(&self, notes: &Shielded, batch: &FlowBatch) -> Result<OpenedFlow, String> {
        let n = self.orders.len();
        if !(2..=48).contains(&n) || !batch.orders.is_empty() || batch.waiting.len() != n
            || self.terms.venue != flow_venue(&notes.key) || self.terms.money != note_asset(NATIVE)
            || self.terms.goods != note_asset(notes.key.asset)
        {
            return Err("expected the selected waiting orders of this market".into());
        }
        if self.orders.iter().any(|a| a.1 == FlowOrderCrowd::Private)
            && self.orders.iter().filter(|a| a.1 != FlowOrderCrowd::PublicMaker).count() < 3
        {
            return Err("the private crowd needs three non-public orders".into());
        }
        self.key.check_shape().map_err(|e| format!("Flow key: {e:?}"))?;
        if self.checks.keys.len() != self.key.num_seats() || self.checks.slots > 1 << 20
            || self.checks.first.checked_add(u64::from(self.checks.slots)).is_none()
            || !self.checks.covers(self.seq) || self.installed == [0; 32]
            || self.checks.epoch_ref(self.epoch, self.key) != self.installed
        {
            return Err("Flow deal does not open the installed epoch at this sequence".into());
        }
        if self.shares.len() != self.proofs.len() || self.shares.len() > self.key.num_seats()
            || self.shares.len() < self.key.threshold_weight as usize
            || self.shares.iter().any(|s| s.log_seq != self.seq || s.venue_id != self.terms.venue)
        {
            return Err("missing or misplaced Flow opening shares".into());
        }
        let mut admitted = AdmittedFlow::new(self.terms, self.key);
        for ((ct, crowd, proof), row) in self.orders.iter().zip(&batch.waiting) {
            let [escrow, _, fee] = row.spend.made;
            if ct.u_compressed.len() != FLOW_U_COMPRESSED_BYTES || ct.w_compressed.len() != FLOW_W_COMPRESSED_BYTES
                || ct.escrow_note_cm != escrow || proof.fee_cm != fee
                || flow_order_digest(&ct.to_bytes(), *crowd) != row.ciphertext
            {
                return Err("wrong escrow, fee or crowd-bound ciphertext in waiting order".into());
            }
            checked::here(|| admitted.push(escrow, ct, *crowd, proof, self.profile))?;
        }

        // Consume the accumulator once. Both the slot proofs and the signed
        // reconstruction must refer to precisely the sum just admitted.
        let AdmittedFlow { sum, orders, notes: escrows, .. } = admitted;
        let aggregate = sum.finish(n as u32).map_err(|e| format!("Flow sum: {e:?}"))?;
        for (share, proof) in self.shares.iter().zip(self.proofs) {
            if !verify_flow_share(self.checks, &aggregate, share, proof) {
                return Err("Flow share proof does not open this sum".into());
            }
        }
        let demand = reconstruct_excess_demand(self.key, &aggregate, self.seq, self.shares)
            .map_err(|e| format!("Flow share reconstruction: {e:?}"))?;
        Ok(OpenedFlow {
            scope: notes.scope(), seq: self.seq, terms: self.terms, orders, notes: escrows,
            data: OpenedFlowData::FullCurve(demand),
        })
    }
}

/// Checked, staged state. The public transaction and the venue still have
/// to match before the order proof can be built.
pub struct Prepared {
    evidence: std::sync::Arc<PublicEvidence>,
    made: Made,
    digest: Root,
    opened: OpenedFlow,
    slot: u64,
    epoch: u64,
    installed: Root,
}

pub fn prepare(notes: &Shielded, batch: FlowBatch, slot: u64, input: OpeningInputs<'_>) -> Result<Prepared, String> {
    let view = notes.view();
    let nf = &view.nullifiers;
    let n = batch.waiting.len();
    if !(2..=48).contains(&n) || notes.key.asset == NATIVE || notes.key.is_masp() || notes.key.on_l1()
        || notes.key.floor == 0 || notes.key.floor >= LIMIT || !(1..=ANCHORS).contains(&view.anchors.len())
        || nf.start_depth() != START_DEPTH || nf.max_depth() != MAX_DEPTH
        || !(START_DEPTH..=MAX_DEPTH).contains(&nf.depth()) || !(1..=1u64 << nf.depth()).contains(&nf.next())
        || view.pending.len() + n >= 1 << PENDING_DEPTH
        || view.pending.iter().any(|(cm, c)| *cm == [0; 32] || !c.well_formed())
        || view.pending_leaves().contains(&[0; 50])
        || u64::from(notes.notes()) + n as u64 >= 1 << (2 * POOL5_QUAD_DEPTH)
    {
        return Err("not a D12 waiting predecessor with capacity".into());
    }
    let opened = input.open(notes, &batch)?;
    let (_, moved, reserve) = batch.moves(&notes.key, view.reserve, Some(&opened))?;
    let (made, digest) = notes.prepare_waiting(batch, slot, input.seq, &opened)?;
    if made.moved != moved || made.after.reserve() != reserve
        || made.after.view().pending_leaves().contains(&[0; 50])
    {
        return Err("waiting replay differs from the authenticated payment".into());
    }
    let evidence = input.evidence(notes.scope())?;
    Ok(Prepared { evidence, made, digest, opened, slot, epoch: input.epoch, installed: words(&input.installed) })
}

impl Prepared {
    /// The same verified Chain transcripts and signed replies in admission order.
    pub fn public_evidence(&self) -> &PublicEvidence { self.evidence.as_ref() }

    pub fn made(&self) -> &Made { &self.made }
    pub fn digest(&self) -> Root { self.digest }
    pub fn opened(&self) -> &OpenedFlow { &self.opened }
    pub fn into_made(self) -> Made { self.made }

    /// Re-run the public pool route, including both clearing candidates and
    /// the reserve policy. Use the step's own claims to bind both sides to
    /// one transaction. Other venues have their own proofs.
    fn place(&self, ledger: &Ledger, tx: &Transaction, amm: &PoolKey, pool: &Pool) -> Result<Place, String> {
        let after = &self.made.after;
        let key = &after.key;
        let pool_id = short(&key.pool);
        let before = &self.made.leg.before;
        let account = ledger.get(&after.address).and_then(|a| a.as_vk()).ok_or("missing Flow account")?;
        let venue = ledger.get(&pool_id).and_then(|a| a.as_vk()).ok_or("missing Flow pool")?;
        let fee = self.opened.fee(key)?;
        if ledger.slot != self.slot || after.address == pool_id || amm.asset != key.asset
            || !pool.ok() || amm.terms.fee.parts > fission::PARTS || amm.terms.transfer.parts > fission::PARTS
            || venue.vk != wide(&short(&amm.digest())) || venue.commitment != wide(&pool.commitment())
            || account.vk != wide(&short(&key.digest())) || account.commitment != wide(&before.commitment())
            || tx.salt != [self.opened.seq(), u64::from_le_bytes(*b"ssq-flow"), 0, 0]
            || !tx.writes.is_empty() || !tx.exits.is_empty() || tx.fee != fee
            || !tx.legs.iter().all(|l| matches!(l.auth, Auth::Claimed))
        {
            return Err("Flow transaction differs from the current accounts, sequence or fee".into());
        }
        let Op::Flow(batch) = &self.made.leg.op else { return Err("missing waiting orders".into()) };
        let lends = self.opened.lends(key, before.reserve)?;
        let top = self.opened.terms.ladder.price(127).ok_or("Flow ladder overflow")?;
        let (clear, crossing) = flow_route_opened(&self.opened.candidates(false), &self.opened, lends, top, |x| {
            let (o, _) = fission::run(amm, pool, &[x.ask]).ok()?;
            let paid = *o.paid.first()?;
            (paid >= x.ask.least).then_some((paid, o))
        }).ok_or("no funded public pool route")?;
        if clear != batch.paid.clear || batch.paid.pool_paid != crossing.as_ref().map(|x| x.1) {
            return Err("wrong Flow clearing candidate or payment".into());
        }

        let id = tx.digest();
        let moves = |[lamports, amount]: [i64; 2]| Moves { lamports, asset: if amount == 0 { NATIVE } else { key.asset }, amount };
        let mut expected = vec![Claim::Leg {
            tx: id, key: after.address, commitment: after.commitment(), moves: moves(self.made.moved),
            before: before.commitment(), vk: short(&key.digest()), nonce: account.nonce, slot: self.slot,
        }];
        if let Some((_, _, o)) = crossing {
            expected.push(Claim::Leg {
                tx: id, key: pool_id, commitment: o.after.commitment(), moves: moves(o.gained),
                before: pool.commitment(), vk: short(&amm.digest()), nonce: venue.nonce, slot: self.slot,
            });
        }
        let mut step = Batch::new(after.inst, ledger);
        step.transaction(tx).map_err(|e| format!("Flow step: {e:?}"))?;
        if step.claims() != expected || tx.legs.len() != expected.len() {
            return Err("Flow gains or commitments differ from the same transaction".into());
        }
        step.run().map_err(|e| format!("Flow step book: {e:?}"))?;
        Place::of(&after.inst, &step.claims()[0]).ok_or_else(|| "missing Flow claim".into())
    }
}

// Cell offsets (two u64s each) shared with Pool5FlowClear.ordersProg.
const FRONT: usize = 40;
const POST: usize = 166;
const ANCHORS_AT: usize = 292;
const ORDERS: usize = ANCHORS_AT + 2 * (ANCHORS + 1);
const EDIT: usize = 10 + 8 * MAX_DEPTH;
const ORDER: usize = 6 + 2 * EDIT;
const PENDING: usize = 5;
const _: () = assert!(ORDERS == 806 && ORDER == 666);

fn put(arena: &mut [u64], cell: usize, data: &[u64]) {
    arena[2 * cell..2 * cell + data.len()].copy_from_slice(data);
}

pub(crate) fn frontier(arena: &mut [u64], cell: usize, view: &View) -> u64 {
    let (next, packed) = view.notes.shape();
    for (i, cm) in packed.as_chunks::<32>().0.iter().enumerate() {
        put(arena, cell + 2 * i, &words(cm));
    }
    u64::from(next)
}

// The ledger already applied this edit. Cut and append have independent
// 40-sibling slots even when the running tree has fewer levels.
fn edit(arena: &mut [u64], p: usize, r: &Routed) -> Result<(), String> {
    let [gap] = r.insert.runs.as_slice() else { return Err("expected a single gap".into()) };
    if r.insert.updates.len() != 2 {
        return Err("expected cut and append paths".into());
    }
    put(arena, p, &[gap.slot]);
    put(arena, p + 2, &digest50_to_words(&gap.pre_leaf.lo));
    put(arena, p + 6, &digest50_to_words(&gap.pre_leaf.hi));
    for (i, update) in r.insert.updates.iter().enumerate() {
        if !(START_DEPTH..=MAX_DEPTH).contains(&update.siblings.len()) {
            return Err("invalid Flow gap depth".into());
        }
        for (j, sibling) in update.siblings.iter().enumerate() {
            put(arena, p + 10 + 4 * (i * MAX_DEPTH + j), &digest50_to_words(sibling));
        }
    }
    Ok(())
}

/// Inputs at the actual step immediately before the Flow transaction.
/// The span must separately authenticate this ledger root and inbox,
/// the instance, ladder, sequence and pre-rotation joint opening.
#[derive(Clone, Debug)]
pub struct Prior {
    pub pre: Root,
    pub terms: Root,
    pub place: Place,
    pub vk: Root,
    pub venue: Root,
    pub asset: u64,
    pub seq: u64,
    pub epoch: u64,
    pub epoch_ref: Root,
    pub fee: u64,
    pub ladder: Root,
    pub pool_before: Root,
    pub pool_vk: Root,
    pub rates: Root,
    pub pool_nonce: u64,
    pub ledger_root: Root,
    pub inbox: u64,
    pub account_opening: Vec<u8>,
    pub pool_opening: Vec<u8>,
}

/// Read the common Flow suffix of a joint statement independently of
/// ledger replay. The caller must verify that span and the installed deal.
pub fn joint_fields(
    inst: Root, epoch: u64, seq: u64, epoch_ref: Root, input: &[u8], public: &[u64; 36],
) -> Result<[u64; 43], String> {
    let opening = dsig_solana_wire::kept::joint::Opening::read(input).ok_or("bad joint opening")?;
    if opening.public_words(&HostKeccak256) != *public {
        return Err("different joint statement".into());
    }
    let mut fields = [0; 43];
    for (dst, w) in fields[..39].iter_mut().zip(opening.context().as_chunks::<8>().0) {
        *dst = u64::from_le_bytes(*w);
    }
    fields[39..].copy_from_slice(&words(opening.records_digest()));
    if !(fields[1]..fields[2]).contains(&seq)
        || fields[20..24] != inst || fields[24] != epoch
        || !matches!(fields[34], 1 | 2) || fields[35..39] != epoch_ref
    {
        return Err("wrong installed Flow instance, epoch, sequence or deal".into());
    }
    Ok(fields)
}

impl Prior {
    /// Extract exactly the 43 words consumed by the parent. The caller
    /// supplies the verified span's public statement independently. This
    /// checks agreement with it, never authorizes a span from private bytes.
    pub fn joint(&self, input: &[u8], public: &[u64; 36]) -> Result<[u64; 43], String> {
        joint_fields(self.place.inst, self.epoch, self.seq, self.epoch_ref, input, public)
    }

    /// Reopen both records against the same independently supplied root.
    /// Recompute pool key and balances even for an exact internal match.
    pub fn check_accounts(&self, root: Root, inbox: u64, pool_data: Root) -> Result<(), String> {
        let open = |raw: &[u8], address, vk, nonce, commitment| {
            let mut r = claim_run::Reader(raw);
            let row = dsig_solana_wire::wind_out::account(&wide(&root), inbox, &mut r)
                .map_err(|_| "bad account path")?;
            if !r.0.is_empty() || row[0] != address || row[1] != vk
                || !matches!(row[2][0], 5 | 6) || row[2][1] != nonce || row[4] != commitment
                || raw.get(80..88) != Some(&self.place.slot.to_le_bytes()[..])
            {
                return Err("wrong Flow account, slot or nonce");
            }
            Ok(row[5])
        };
        let [parts, cap, transfer, limit] = self.rates;
        let amm = PoolKey { asset: self.asset, terms: fission::Terms {
            fee: fission::Rate { parts, cap }, transfer: fission::Rate { parts: transfer, cap: limit },
        } };
        let [lamports, tokens, fees, withheld] = pool_data;
        let pool = Pool { lamports, tokens, fees, withheld };
        let [cash, stock] = pool.holds();
        if self.ledger_root != root || self.inbox != inbox || self.place.key == self.venue || self.asset == NATIVE
            || self.pool_vk != short(&amm.digest()) || parts > fission::PARTS || transfer > fission::PARTS
            || self.pool_before != pool.commitment() || !pool.ok()
        {
            return Err("different Flow ledger, pool or rates".into());
        }
        open(&self.account_opening, self.place.key, self.vk, self.place.nonce, self.pre)?;
        let port = open(&self.pool_opening, self.venue, self.pool_vk, self.pool_nonce, self.pool_before)?;
        if port != [2, cash, self.asset, stock] && !(stock == 0 && port == [1, cash, 0, 0]) {
            return Err("the pool does not hold its recorded reserves and fees".into());
        }
        Ok(())
    }
}

fn put_pending(arena: &mut [u64], pending: usize, old: &View) {
    arena[63] = old.pending.len() as u64;
    if let Some(root) = pending_root(&old.pending_leaves()) {
        put(arena, 32, &digest50_to_words(&root));
    }
    for (i, (cm, c)) in old.pending.iter().enumerate() {
        let p = pending + PENDING * i;
        put(arena, p, &words(cm));
        put(arena, p + 2, &[u64::from(c.tick), c.price, c.size, c.k_buy, c.k_sell]);
    }
}

/// Advice for the order subproof and proposed clearing outputs. Only the
/// predecessor, terms and ordered digest are public in that subproof.
pub struct Witness {
    evidence: std::sync::Arc<PublicEvidence>,
    pub prior: Prior,
    pub pool_data: Root,
    pub arena: Vec<u64>,
    pub before: Root,
    pub terms: Root,
    pub digest: Root,
    pub after: Root,
    pub outs: [u64; 21],
}

impl Prepared {
    /// `small` and `settlement` are the trusted registration's emitted
    /// `pool5` and `flow_self_settle` descriptors, never part of an order.
    pub fn witness(
        &self, ledger: &Ledger, tx: &Transaction, amm: &PoolKey, pool: &Pool,
        small: &Descriptor, settlement: &Descriptor,
    ) -> Result<Witness, String> {
        let place = self.place(ledger, tx, amm, pool)?;
        let leg = &self.made.leg;
        let Op::Flow(batch) = &leg.op else { return Err("missing waiting orders".into()) };
        let old = &leg.before;
        let new = self.made.after.view();
        let nf = &old.nullifiers;
        let n = batch.waiting.len();
        if leg.routed.len() != 2 * n {
            return Err("missing Flow nullifier edits".into());
        }
        let pending = ORDERS + ORDER * n;
        let mut arena = vec![0; 2 * (pending + PENDING * old.pending.len())];
        let venue = self.opened.terms.venue;
        let orders = OrderKey::new(&leg.key, small, settlement)?;
        let desc = small.digest();
        let terms = orders.terms();
        put(&mut arena, 0, &place.tx);
        put(&mut arena, 2, &place.key);
        put(&mut arena, 4, &place.inst);
        put(&mut arena, 6, &[place.nonce, place.slot, n as u64, leg.key.asset]);
        put(&mut arena, 8, orders.fields().as_flattened());
        let next = frontier(&mut arena, FRONT, old);
        frontier(&mut arena, POST, new);
        put(&mut arena, 18, &[next, old.anchors.len() as u64, nf.depth() as u64, nf.next()]);
        put(&mut arena, 20, &digest50_to_words(nf.root()));
        put(&mut arena, 24, &old.reserve);
        put(&mut arena, 25, &[self.epoch, self.opened.seq()]);
        put(&mut arena, 26, &self.installed);
        let l = self.opened.terms.ladder;
        put(&mut arena, 28, &[l.base, l.step, l.size, self.opened.terms.most]);
        let idx = self.opened.candidates(false).iter().position(|c| *c == batch.paid.clear).ok_or("missing Flow candidate")?;
        let paid = batch.paid.pool_paid;
        put(&mut arena, 30, &[idx as u64, u64::from(paid.is_some()), paid.unwrap_or(0)]);
        put_pending(&mut arena, pending, old);
        for (i, cm) in old.anchors.iter().chain(new.anchors.last()).enumerate() {
            put(&mut arena, ANCHORS_AT + 2 * i, &words(cm));
        }
        let pool_id = short(&leg.key.pool);
        let venue_account = ledger.get(&pool_id).and_then(|a| a.as_vk()).ok_or("no pool")?;
        let pool_data = pool.words();
        let prior = Prior {
            pre: old.commitment(), terms, place, vk: short(&leg.key.digest()),
            venue: words(&venue), asset: leg.key.asset, seq: self.opened.seq(),
            epoch: self.epoch, epoch_ref: self.installed, fee: tx.fee,
            ladder: [l.base, l.step, l.size, self.opened.terms.most],
            pool_before: pool.commitment(), pool_vk: short(&amm.digest()),
            rates: amm.terms.words(), pool_nonce: venue_account.nonce,
            ledger_root: ledger.root(), inbox: ledger.inbox,
            account_opening: ledger.account_opening(&place.key).ok_or("no notes opening")?,
            pool_opening: ledger.account_opening(&pool_id).ok_or("no pool opening")?,
        };
        prior.check_accounts(ledger.root(), ledger.inbox, pool_data)?;

        let scope = self.opened.scope;
        let mut digest = ZERO;
        for (i, row) in batch.waiting.iter().enumerate() {
            let p = ORDERS + i * ORDER;
            let spend = &row.spend;
            let anchor = old.anchors.iter().position(|a| *a == spend.anchor).ok_or("missing Flow anchor")?;
            let binding = flow_order_binding_of(&scope, &venue, row.until, &row.ciphertext);
            let Proven::Machine(proof) = &spend.proof else { return Err("expected a D12 machine proof".into()) };
            let public = spend.words(&scope, 0, &binding);
            let streams = hiding::streams(spend_circuit(), &public, &binding, proof).map_err(|e| format!("Flow spend: {e:?}"))?;
            let base = small.append_main_block(&mut arena, &streams).map_err(|e| format!("Flow child: {e:?}"))?;
            // Pool5FlowClear.window uses the cell offset in the high half
            // of childBase+4. Read the verifier's actual out record.
            let out = 2 * (base as usize + arena[2 * base as usize + 9] as usize);
            let record = arena.get(out..out + 45).ok_or("missing Flow spend record")?;
            if record[..4] != desc || record[4..41] != public || record[41..] != words(&binding) {
                return Err("D12 spend differs from its 37 public and 4 context words".into());
            }
            let ct = words(&row.ciphertext);
            digest = chain_from(digest, &[words(&spend.made[0]), ct, words(&spend.made[2])]);
            put(&mut arena, p, &[base, row.until, anchor as u64, 0]);
            put(&mut arena, p + 2, &ct);
            put(&mut arena, p + 4, &digest);
            edit(&mut arena, p + 6, &leg.routed[2 * i])?;
            edit(&mut arena, p + 6 + EDIT, &leg.routed[2 * i + 1])?;
        }
        if self.digest != digest {
            return Err("different order chain".into());
        }
        let [money, goods] = self.made.moved;
        let mut outs = [0; 21];
        outs[..3].copy_from_slice(&[4, money as u64, goods as u64]);
        outs[3..17].copy_from_slice(&place.outs());
        outs[17..].copy_from_slice(&self.installed);
        Ok(Witness {
            evidence: self.evidence.clone(), prior, pool_data, arena, before: old.commitment(),
            terms, digest, after: new.commitment(), outs,
        })
    }
}

/// The ordered spend child's key, derived by the receiver from the D12
/// registration. It has no account signing key or closing lane of its own.
pub struct OrderKey {
    asset: u64,
    fields: [Root; 5],
}

impl OrderKey {
    pub fn new(key: &ShieldedKey, small: &Descriptor, settlement: &Descriptor) -> Result<Self, String> {
        let spend = small.digest();
        let collect = settlement.digest();
        if key.asset == NATIVE || key.on_l1() || key.is_masp() || key.floor == 0 || key.floor >= LIMIT
            || spend == ZERO || collect == ZERO || spend == collect
        {
            return Err("expected D12 terms and distinct spend and collection descriptors".into());
        }
        Ok(Self {
            asset: key.asset,
            fields: [short(&key.digest()), spend, ZERO, words(&flow_venue(key)), collect],
        })
    }

    /// In order, the account, D12 spend, absent wide spend, venue and collection digests.
    pub(crate) fn fields(&self) -> [Root; 5] { self.fields }

    pub fn terms(&self) -> Root {
        let mut blocks = [[0; 4]; 6];
        blocks[0] = [0x53535150354c4547, self.asset, START_DEPTH as u64, MAX_DEPTH as u64];
        blocks[1..].copy_from_slice(&self.fields);
        chain(&blocks)
    }

    /// Check the proof against this child's book, the assigned room, and
    /// independently supplied predecessor and admission chain. No settlement
    /// root or gains are vouched for here.
    pub fn verify(
        &self, book: OrderBook, room: &SemTileCounts, before: Root, digest: Root, proof: &LastWireProof,
    ) -> Result<(), String> {
        let s = &proof.statement;
        if !std::ptr::eq(proof.program, book.0) || proof.opening != LastOpening::ROOM
            || s.entry_region != 10 || s.arg0 != 0 || s.arg1 != 0 || s.fuel_limit != FUEL
            || s.pre_root != before || s.args != self.terms() || s.settled_root != digest
            || s.outcome != SemOutcome::Ok || !s.outs.is_empty()
            || proof.proof.trace_shape.tiles.as_ref() != Some(room)
            || proof.proof.trace_shape != book.0.shape_in_room(room)
        {
            return Err("wrong Flow order statement or proof room".into());
        }
        proof.verify().map_err(|e| format!("Flow order verification: {e:?}"))
    }
}

/// Only the emitted state book can construct this handle. Loading at run
/// time avoids making all ledger-dependent emitters wait on this book.
#[derive(Clone, Copy)]
pub struct OrderBook(&'static SemVmProgram);

impl OrderBook {
    /// Statement identity of the emitted `pool5_flow_orders.semstate` (SVS1).
    pub const DIGEST: [u8; 48] = [
        0xa7, 0xef, 0xda, 0xae, 0xe5, 0x06, 0x62, 0x28, 0x94, 0xe4, 0x71, 0xb1,
        0x93, 0x7d, 0x87, 0xe4, 0x1b, 0x85, 0xfb, 0xc3, 0x22, 0xd1, 0x77, 0x1c,
        0x39, 0x4d, 0x4e, 0xb0, 0xa4, 0xc5, 0xda, 0x38, 0x06, 0x66, 0x39, 0xe2,
        0xe1, 0x6b, 0xb2, 0x80, 0x2c, 0x94, 0x77, 0x83, 0x6a, 0xdb, 0xf0, 0xc7,
    ];

    pub fn load(bytes: &[u8]) -> Result<Self, String> {
        use dsig_field::keccak::{DOMAIN_SEM_BOOK, turboshake256};
        if bytes.len() != 544972 {
            return Err("wrong Flow order book size".into());
        }
        let mut digest = [0; 48];
        turboshake256(bytes, DOMAIN_SEM_BOOK, &mut digest);
        if digest != Self::DIGEST {
            return Err("different Flow order book".into());
        }
        static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
        if let Some(book) = BOOK.get() { return Ok(Self(book)); }
        let book = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|e| format!("Flow order book: {e:?}"))?;
        if book.book_digest() != &Self::DIGEST || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 0 }) {
            return Err("wrong Flow order book ABI".into());
        }
        Ok(Self(BOOK.get_or_init(|| book)))
    }
}

impl Witness {
    /// The same verified Chain transcripts and signed replies in admission order.
    pub fn public_evidence(&self) -> &PublicEvidence { self.evidence.as_ref() }

    /// Bind a first collection to the precise cleared account and next nonce.
    /// The caller must still verify the payment with the selected receiver.
    pub(crate) fn collection_place(
        &self, key: &OrderKey, notes: &Shielded, ledger: &Ledger, salt: Root,
    ) -> Result<Place, String> {
        let place = self.prior.place;
        let account = ledger.get(&place.key).and_then(|a| a.as_vk()).ok_or("missing Flow account")?;
        if key.terms() != self.terms || self.terms != self.prior.terms || key.fields[0] != self.prior.vk
            || notes.address != place.key || notes.inst != place.inst || notes.commitment() != self.after
            || account.commitment != wide(&self.after) || ledger.slot < place.slot
            || account.vk != wide(&self.prior.vk) || self.prior.vk != short(&notes.key.digest())
            || place.nonce.checked_add(1) != Some(account.nonce)
            || salt != [account.nonce, u64::from_le_bytes(*b"ssq-self"), 0, 0]
        {
            return Err("collection does not start at the cleared account".into());
        }
        let tx = crate::solana_squared::step::tx_of(&salt, &[], std::iter::once(place.key));
        Ok(Place { tx, nonce: account.nonce, slot: ledger.slot, ..place })
    }

    /// Stage a first owner collection at this exact successor. Use the
    /// account's ordinary proof receiver, including its refusal of Machine.
    /// This returns a proposed transaction and never changes a live ledger.
    pub fn collection(
        &self, key: &OrderKey, notes: &Shielded, ledger: &Ledger, payment: FlowSelfSettle, profile: BinZkProfile,
    ) -> Result<(Transaction, Made), String> {
        let place = self.collection_place(key, notes, ledger, payment.salt)?;
        let salt = payment.salt;
        let made = notes.self_settled(payment, ledger.slot)?;
        let tx = Transaction {
            salt,
            legs: vec![StepLeg { key: place.key, commitment: made.after.commitment(),
                moves: Moves::lamports(0), auth: Auth::Claimed }],
            ..Transaction::default()
        };
        if tx.digest() != place.tx {
            return Err("different collection transaction".into());
        }
        let st = notes.statement(ledger, &place.tx, &made.after.commitment(), [0, 0])
            .ok_or("missing collection statement")?;
        checked::here(|| notes.verify_and_follow(&made.leg, &st, &Book::default(), profile))?;
        Ok((tx, made))
    }

    /// The result is the order digest, never the new account root.
    pub fn execute_orders(&self, book: OrderBook) -> Result<SemExecution, String> {
        let exec = book.0.execute_with_args(10, 0, 0, &self.terms, FUEL, self.before, self.arena.clone())
            .map_err(|e| format!("Flow order execution: {e:?}"))?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != self.digest {
            return Err("Flow order verifier refused the spend chain".into());
        }
        Ok(exec)
    }

    /// Prove only that order statement, within the caller's fixed room.
    /// A closing must still verify the aggregate and the full transition.
    pub fn prove_orders(
        &self, book: OrderBook, room: &SemTileCounts, seed: Hash,
    ) -> Result<LastWireProof, String> {
        self.prove_orders_with(book, room, seed, |_, _| Ok(()))
    }

    /// Let a parent inspect the exact execution heap and compiled lanes that
    /// go into this proof, without re-running the VM or copying a large table.
    /// The inspection is local. Its result is not in the order statement.
    pub fn prove_orders_with(
        &self, book: OrderBook, room: &SemTileCounts, seed: Hash,
        inspect: impl FnOnce(&SemExecution, &SemPlainTable) -> Result<(), String>,
    ) -> Result<LastWireProof, String> {
        let program = book.0;
        let (statement, table) = {
            let exec = self.execute_orders(book)?;
            let table = program.assemble_with_room(&exec, room)
                .map_err(|e| format!("Flow order table: {e:?}"))?;
            inspect(&exec, &table)?;
            (exec.statement, table)
        };
        let opening = LastOpening::ROOM;
        let proof = program.prove(
            SemProveInput::PlainTable { statement: &statement, table },
            &SemProveOptions::new(opening.policy(), seed),
        ).map_err(|e| format!("Flow order proof: {e:?}"))?;
        Ok(LastWireProof { program, statement, proof, opening })
    }
}
