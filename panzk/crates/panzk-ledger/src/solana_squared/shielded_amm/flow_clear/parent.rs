// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local parent for the charged, two-order D12 room. The child proves the
//! order digest. The larger projection is advice from that same invocation.
//! It is never accepted from a peer as a proof of a clearing or a span.

use super::*;
use crate::sem_vm::SemVmStatement;
use std::io::{self, Write};

/// The caller supplies the intermediate ledger, the installed market and
/// descriptors, the selected orders and the span's public words. Checking
/// the joint preimage here does not verify the span that supplies those words.
#[derive(Clone, Copy)]
pub struct ParentInputs<'a> {
    pub notes: &'a Shielded,
    pub ledger: &'a Ledger,
    pub tx: &'a Transaction,
    pub amm: &'a PoolKey,
    pub pool: &'a Pool,
    pub small: &'a Descriptor,
    pub settlement: &'a Descriptor,
    pub opening: OpeningInputs<'a>,
    pub joint: &'a [u8],
    pub public: &'a [u64; 36],
}

// Fixed independently of the offered execution. Other rooms require their
// own layout and reader. All positions below are logical u64 words, before
// the slab cuts, exactly as read by Pool5FlowClear.
fn room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![2, 36120, 314, 1962, 4, 13790, 271534, 958, 6, 2, 1, 2],
        arena_words: 2_901_678,
        hash_ops: 12,
    }
}

const ARENA: (&str, usize, usize) = ("arena", 159383552, 4194304);
const SEGMENTS: [(&str, usize, usize); 17] = [
    ("entry", 168476800, 32),
    ("r0", 168475648, 256),
    ("r9", 168472576, 1024),
    ("r10", 168427520, 16384),
    ("r11", 168476160, 256),
    ("keccak", 168476416, 256),
    ("p_entry", 168476904, 4),
    ("p0", 168476832, 16),
    ("p9", 168476672, 128),
    ("p10", 168474624, 1024),
    ("p11", 168476864, 16),
    ("q9", 168476880, 8),
    ("q10", 168476888, 8),
    ("c9", 168476920, 2),
    ("c26_10", 168476928, 1),
    ("c26_11", 168476922, 2),
    ("c34_11", 168476926, 2),
];

struct Projection {
    statement: SemVmStatement,
    arena: Vec<u64>,
    segments: Vec<Vec<u64>>,
}

fn segment<'a>(table: &'a SemPlainTable, (name, start, len): (&str, usize, usize)) -> Result<&'a [u64], String> {
    let id = table.layout.id(name).ok_or_else(|| format!("missing Flow segment {name}"))?;
    let range = table.layout.word_range(id);
    if range.start != start || range.len() != len {
        return Err(format!("wrong Flow segment position for {name}"));
    }
    table.words.get(range).ok_or_else(|| format!("short Flow segment {name}"))
}

impl Projection {
    fn observe(book: OrderBook, w: &Witness, exec: &SemExecution, table: &SemPlainTable) -> Result<Self, String> {
        let counts = room();
        let shape = book.0.shape_in_room(&counts);
        if SemTileCounts::of(exec) != counts || table.shape != shape || table.words.len() != 1 << 28
            || table.layout.words() != table.words.len()
            || table.layout != book.0.build_plain_layout(&shape).map_err(|e| format!("Flow layout: {e:?}"))?
        {
            return Err("different D12 order room or layout".into());
        }
        #[cfg(test)]
        {
            eprintln!("Flow trace {:?} in {} logical words", table.shape, table.layout.words());
            for seg in table.layout.segments() {
                let range = table.layout.word_range(table.layout.id(&seg.name).unwrap());
                eprintln!("Flow segment {} start {} length {}", seg.name, range.start, range.len());
            }
            for (name, start, len) in [ARENA].into_iter().chain(SEGMENTS) {
                assert!(segment(table, (name, start+1, len)).is_err());
                assert!(segment(table, (name, start, len-1)).is_err());
            }
        }
        let arena = segment(table, ARENA)?;
        if exec.post_root != w.digest || !exec.arena_words.starts_with(&w.arena)
            || !arena.starts_with(&exec.arena_words) || arena[exec.arena_words.len()..].iter().any(|&x| x != 0)
        {
            return Err("Flow proof heap differs from the clearing replay".into());
        }
        let segments = SEGMENTS.into_iter().map(|s| segment(table, s).map(<[u64]>::to_vec))
            .collect::<Result<Vec<_>, _>>()?;
        // These four regions have no inactive lanes in this room. Check
        // the complete rows against the execution inputs, including the
        // spend returns and carried order arguments. No VM run is repeated.
        for (part, k) in [0, 9, 10, 11].into_iter().enumerate() {
            let region = &book.0.regions()[k];
            let stride = region.jit.lane_stride();
            let lanes = &exec.region_lane_inputs[k];
            let rows = &segments[1 + part];
            if table.region_seg(k) != table.layout.id(SEGMENTS[1 + part].0)
                || lanes.len() != counts.activations[k] || rows.len() != stride * lanes.len()
            {
                return Err(format!("different Flow lanes in r{k}"));
            }
            for (lane, inputs) in rows.chunks_exact(stride).zip(lanes) {
                let values = region.jit.eval_1_vec(inputs);
                if !lane.starts_with(&values) || lane[values.len()..].iter().any(|&x| x != 0) {
                    return Err(format!("different Flow record in r{k}"));
                }
            }
        }
        let kind = book.0.hash_kind();
        for (i, slot) in segments[5].chunks_exact(16).enumerate() {
            let (msg, hash) = exec.hash_ops.get(i).copied().unwrap_or_else(|| ([0; 8], kind.hash64([0; 8])));
            if slot[..8] != msg || slot[8..12] != hash || hash != kind.hash64(msg) || slot[12..] != [0; 4] {
                return Err("different Flow sponge row".into());
            }
        }
        let projection = Self { statement: exec.statement.clone(), arena: arena.to_vec(), segments };
        projection.bind(book, w, &exec.statement)?;
        Ok(projection)
    }

    // Packed pointers are not integers. For enabled reads, check both the
    // encoded index and every returned word at that index. A disabled port
    // encodes index zero, whereas unused slots are raw zero words.
    fn links(&self, book: OrderBook) -> Result<(), String> {
        use dsig_slab::{LinkPort, PointerLinkCo};
        let cells = PointerLinkCo::chunk_widths(21).ok_or("bad Flow cell width")?;
        let hashes = PointerLinkCo::chunk_widths(4).ok_or("bad Flow hash width")?;
        let calls = PointerLinkCo::chunk_widths(1).ok_or("bad Flow call width")?;
        let spends = PointerLinkCo::chunk_widths(17).ok_or("bad Flow spend width")?;
        let encode = PointerLinkCo::encode_pointer;
        let s = &self.segments;
        let entry = &s[0];
        if s[6] != [encode(&cells, entry[5] as usize), encode(&cells, entry[28] as usize),
            encode(&cells, entry[29] as usize), 0]
        {
            return Err("wrong Flow entry pointer".into());
        }
        let check = |part: usize, host: usize, region: usize, ports: &[LinkPort],
                     widths: &[usize], first: usize, target: &[u64], stride: usize, columns: &[usize]| {
            let slots = ports.len().next_power_of_two();
            let rows = s[host].chunks_exact(book.0.regions()[region].jit.lane_stride());
            if s[part].len() != rows.len() * slots { return false; }
            for (lane, pointers) in rows.zip(s[part].chunks_exact(slots)) {
                if pointers[ports.len()..].iter().any(|&x| x != 0) { return false; }
                for (port, &pointer) in ports.iter().zip(pointers) {
                    if lane[port.en_word] & 1 == 0 {
                        if pointer != encode(widths, 0) { return false; }
                        continue;
                    }
                    let matches = |i: usize| {
                        i < target.len() / stride && encode(widths, first + i) == pointer
                            && columns.iter().map(|&c| target[i * stride + c])
                                .eq(port.val_words.iter().map(|&v| lane[v]))
                    };
                    let ok = match port.addr_word {
                        Some(a) => usize::try_from(lane[a]).is_ok_and(matches),
                        None => (0..target.len() / stride).any(matches),
                    };
                    if !ok { return false; }
                }
            }
            true
        };
        let r = book.0.regions();
        for (i, k) in [0, 9, 10, 11].into_iter().enumerate() {
            if !check(7+i, 1+i, k, &r[k].arena_ports, &cells, 0, &self.arena, 2, &[0, 1]) {
                return Err(format!("wrong Flow arena link in r{k}"));
            }
        }
        for (i, k) in [9, 10].into_iter().enumerate() {
            if !check(11+i, 2+i, k, &r[k].hash_ports, &hashes, 0, &s[5], 16, &std::array::from_fn::<_, 12, _>(|x| x)) {
                return Err(format!("wrong Flow hash link in r{k}"));
            }
        }
        // Only r0 has width 8 and only r11 has width 26. Both have two
        // records. Calls to r9 (width 34) use the other link segments.
        for (i, (k, dest, part)) in [(9, 0, 1), (10, 11, 4), (11, 11, 4)].into_iter().enumerate() {
            let cols = &r[dest].record;
            let ports: Vec<_> = r[k].exec_ports.iter().filter(|p| p.val_words.len() == cols.len()).cloned().collect();
            if !r.iter().enumerate().filter(|(_, x)| x.record.len() == cols.len()).map(|(n, _)| n).eq([dest])
                || !check(13+i, 2+i, k, &ports, &calls, 0, &s[part], r[dest].jit.lane_stride(), cols)
            {
                return Err(format!("wrong Flow call link in r{k}"));
            }
        }
        // The width-34 target puts the 2^16 verifier_digest rows
        // first. Both walk calls must land in the two r9 rows after them.
        let ports: Vec<_> = r[11].exec_ports.iter().filter(|p| p.val_words.len() == 34).cloned().collect();
        if !r.iter().enumerate().filter(|(_, x)| x.record.len() == 34).map(|(n, _)| n).eq([1, 9])
            || !check(16, 4, 11, &ports, &spends, 1 << 16, &s[2], r[9].jit.lane_stride(), &r[9].record)
        {
            return Err("wrong Flow spend pointer".into());
        }
        Ok(())
    }

    // SemVmState.stateEntryRecord, the root call in ordersRegion and
    // ordersProg's return cell pointing at the second row's running digest.
    fn bind(&self, book: OrderBook, w: &Witness, s: &SemVmStatement) -> Result<(), String> {
        let entry = &self.segments[0];
        let root = &self.segments[3];
        let ptr = (ORDERS + ORDER + 4) as u64;
        let record = &book.0.regions()[10].record;
        if &self.statement != s || s.entry_region != 10 || s.arg0 != 0 || s.arg1 != 0
            || s.fuel_limit != FUEL || s.outcome != SemOutcome::Ok || !s.outs.is_empty()
            || s.pre_root != w.before || s.args != w.terms || s.settled_root != w.digest
            || entry[..8] != [u64::MAX, 10, 0, 0, FUEL, s.ret0, s.fuel_out, 0]
            || entry[8..12] != w.before || entry[12..16] != w.digest || entry[16..20] != w.digest
            || entry[24..28] != w.terms || entry[28..31] != [ptr, ptr ^ 1, 0]
            || !record.iter().map(|&i| root[i]).eq(entry[..12].iter().chain(&entry[24..28]).copied())
            || !self.arena.starts_with(&w.arena) || self.arena[2 * ptr as usize..][..4] != w.digest
            || s.ret0 >= (room().arena_words / 2) as u64 || self.arena[2 * s.ret0 as usize..][..2] != [ptr, 0]
        {
            return Err("Flow state entry, return or ordered digest differs from the proof".into());
        }
        self.links(book)
    }
}

/// Evidence for a local parent. The prior keeps both complete account paths.
/// Only the order proof is transferable as a verified child. The retained
/// slices omit the inner machine lanes and cannot establish a full trace.
pub struct OrderParent {
    proof: LastWireProof,
    projection: Projection,
    prior: Prior,
    pool_data: Root,
    after: Root,
    outs: [u64; 21],
    evidence: std::sync::Arc<PublicEvidence>,
    opened: OpenedFlow,
    joint: [u64; 43],
}

impl Prepared {
    /// Check the caller's independently supplied public part against the
    /// retained recordings and the actual pending edits before assembling.
    pub(super) fn parent_inputs(&self, p: ParentInputs<'_>) -> Result<(Witness, OpenedFlow, [u64; 43]), String> {
        let leg = &self.made.leg;
        let Op::Flow(batch) = &leg.op else { return Err("missing waiting orders".into()) };
        let notes = p.notes;
        if batch.waiting.len() != 2 || p.ledger.slot != self.slot || notes.key != leg.key
            || notes.inst != self.made.after.inst || notes.address != self.made.after.address
            || notes.view().to_bytes() != leg.before.to_bytes() || p.opening.seq != self.opened.seq
            || p.opening.epoch != self.epoch || words(&p.opening.installed) != self.installed
        {
            return Err("different Flow pair, predecessor or epoch".into());
        }
        let opened = self.public_evidence().reopen(notes, batch, p.opening)?;
        let (_, moved, reserve) = batch.moves(&notes.key, notes.reserve(), Some(&opened))?;
        let replay = notes.follow(&leg.op, &leg.routed, self.slot)?;
        if opened.demand_opt().is_none() || opened.demand_opt() != self.opened.demand_opt()
            || opened.terms != self.opened.terms || opened.orders != self.opened.orders || opened.notes != self.opened.notes
            || moved != self.made.moved || replay.reserve() != reserve
            || replay.view().to_bytes() != self.made.after.view().to_bytes()
        {
            return Err("opened demand, payment or pending transition differs".into());
        }
        // Reconstruct the exact canonical heap here. Never take a mutable
        // Witness's proposed outputs or edits as the parent's expectation.
        let w = self.witness(p.ledger, p.tx, p.amm, p.pool, p.small, p.settlement)?;
        let joint = w.prior.joint(p.joint, p.public)?;
        Ok((w, opened, joint))
    }

    /// Prove once, looking at the immutable table just before the prover
    /// consumes it. Release the projection only after the receiver checks
    /// the same book, room, predecessor, terms and entire public statement.
    pub fn prove_parent(&self, p: ParentInputs<'_>, book: OrderBook, seed: Hash) -> Result<OrderParent, String> {
        let (w, opened, joint) = self.parent_inputs(p)?;
        let key = OrderKey::new(&p.notes.key, p.small, p.settlement)?;
        let counts = room();
        let mut seen = None;
        let proof = w.prove_orders_with(book, &counts, seed, |exec, table| {
            seen = Some(Projection::observe(book, &w, exec, table)?);
            Ok(())
        })?;
        let projection = seen.ok_or("missing Flow order table")?;
        projection.bind(book, &w, &proof.statement)?;
        key.verify(book, &counts, p.notes.commitment(), self.digest, &proof)?;
        Ok(OrderParent {
            proof, projection, prior: w.prior, pool_data: w.pool_data, after: w.after, outs: w.outs,
            evidence: w.evidence, opened, joint,
        })
    }
}

impl OrderParent {
    pub fn prior(&self) -> &Prior { &self.prior }
    pub fn joint(&self) -> &[u64; 43] { &self.joint }
    pub fn proof(&self) -> &LastWireProof { &self.proof }
    pub fn public_evidence(&self) -> &PublicEvidence { &self.evidence }

    /// Write the local Lean reader's orders.bin, table.bin and statement.bin
    /// streams, in that order. The header is the verifier's own absorption
    /// input, obtained by replaying the receiver without a second proof.
    /// The heap contains witness material. Keep the streams private.
    pub fn write_projection(
        &self, orders: &mut impl Write, table: &mut impl Write, statement: &mut impl Write,
    ) -> io::Result<()> {
        let proof = &self.proof;
        let s = &proof.statement;
        let (_, _, header) = proof.program.record_binpcs_header(
            s, &proof.opening.policy(), &proof.proof, |_, _, bytes| bytes.to_vec(),
        ).map_err(|e| io::Error::other(format!("Flow statement: {e:?}")))?;
        if header.len() != 59 * 8 || !header.starts_with(&OrderBook::DIGEST)
            || header[8*8..27*8] != s.to_bytes() || !proof.program.channels().is_empty()
        {
            return Err(io::Error::other("different D12 state header"));
        }
        let p = &self.prior;
        let demand = self.opened.demand_opt().ok_or_else(|| io::Error::other("missing Flow demand"))?;
        let arena = &self.projection.arena;
        orders.write_all(&(arena.len() as u64).to_le_bytes())?;
        for xs in [arena.as_slice(), &p.pre, &self.after, &p.terms, &s.settled_root, &self.outs,
            &self.pool_data, &p.rates, &p.pool_before, &p.pool_vk, &[p.fee, p.pool_nonce],
            &demand.buy_demand_by_tick, &demand.sell_supply_by_tick]
        {
            for n in xs { orders.write_all(&n.to_le_bytes())?; }
        }
        orders.write_all(fission::book().book_digest())?;
        orders.write_all(&bytes(&p.ledger_root))?;
        orders.write_all(&p.inbox.to_le_bytes())?;
        for path in [&p.account_opening, &p.pool_opening] {
            orders.write_all(&(path.len() as u64).to_le_bytes())?;
            orders.write_all(path)?;
        }
        for n in [p.seq, p.epoch, p.asset].into_iter().chain(p.ladder) {
            orders.write_all(&n.to_le_bytes())?;
        }
        for part in &self.projection.segments {
            for n in part { table.write_all(&n.to_le_bytes())?; }
        }
        statement.write_all(&header)
    }
}

#[cfg(test)]
pub(super) fn check_projection(result: &mut OrderParent, w: &Witness) {
    let book = OrderBook(result.proof.program);
    let s = &result.proof.statement;
    let projection = &mut result.projection;
    projection.bind(book, w, s).unwrap();
    // Changing the projection after inspection must be detected without
    // editing the original proof or cloning the 2 GiB witness.
    for (part, word) in [(0, 5), (0, 6), (0, 12), (0, 24), (0, 28), (3, book.0.regions()[10].ret0_word)] {
        projection.segments[part][word] ^= 1;
        assert!(projection.bind(book, w, s).is_err());
        projection.segments[part][word] ^= 1;
    }
    for part in 6..SEGMENTS.len() {
        projection.segments[part][0] ^= 1;
        assert!(projection.bind(book, w, s).is_err(), "accepted changed {}", SEGMENTS[part].0);
        projection.segments[part][0] ^= 1;
    }
    for word in [60, 2 * (ORDERS + 2), 2 * (ORDERS + ORDER + 6), 2 * s.ret0 as usize] {
        projection.arena[word] ^= 1;
        assert!(projection.bind(book, w, s).is_err());
        projection.arena[word] ^= 1;
    }
    let mut changed = s.clone();
    changed.fuel_out ^= 1;
    assert!(projection.bind(book, w, &changed).is_err());
    let mut changed = s.clone();
    changed.ret0 ^= 1;
    assert!(projection.bind(book, w, &changed).is_err());
    projection.bind(book, w, s).unwrap();
}
