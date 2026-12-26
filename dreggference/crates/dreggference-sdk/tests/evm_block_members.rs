//! Every template instance of recorded mainnet block 26651203 whose witness satisfies its
//! template's key, proved as batch members: one member per template, its instances side by side
//! (Lean `Dreggference.Evm.SegStack.stack` after `trimTemplate`). The stack shares one AND
//! row block and shifts multiplication rows per instance. By `stack_trim_sat` the original
//! template has a witness for each instance's public words. Each batch holds at most
//! `SlabBatchProof::MAX_WIRE_MEMBERS` members per batch.
//!
//! `emit-evm-tx --segs consensus/ethcap/mainnet/26651203 all --out <dir>`
//! (`dreggference/lean/Dreggference/Evm/TxSegs.lean`) replays the block with Jaune, cuts every
//! frame that runs code along the regions of its code (past absorbed guards, over forks whose arms
//! meet, through a dispatcher: `Seg.region`; with `--basic`, into its executed basic blocks; what each
//! costs is in `docs/notes/evm-superblock-forks.md`), solves each instance's witness from its
//! public words against its template's key, checks the hand-offs and the composed run against
//! Jaune's, and writes `m<id>.slbc` (the stacked path circuit, Keccak-f as AND rows: a batch member
//! runs no call blocks), `m<id>.pub`, `m<id>.wit` per template and `templates.tsv` (per template:
//! original and emitted rows, words, instances, satisfied, member, stack depths and memory routes).
//! The links between instances (handed-in words, jump
//! targets) and the memory table are emitted in stages.tsv. The test reads
//! the exact public slice for every lane and replays checked frames. These
//! are frame checks. The additional premises of BlockFlat remain separate.
//!
//! The test checks every member's witness, then proves and verifies the members in batches,
//! largest templates spread over the batches, and prints `EVM_BLOCK_BATCH` per batch and
//! `EVM_BLOCK_TOTAL`. `EVM_BLOCK_MEMBERS=<n>` proves only the first `n` members (a quick run).

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    prove_slab_circuit_batch, verify_slab_circuit_batch, LoadedSlabCircuit, SlabBatchItem, SlabBatchMemberProof,
    SlabBatchProof,
};
use panzk_zkvm::bundle::BinZkProfile;
use sha2::{Digest, Sha256};

const BLOCK: u64 = 26651203;

fn crate_dir() -> String {
    std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR names the dreggference-sdk directory")
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    assert_eq!(bytes.len() % 8, 0);
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

struct Member {
    id: usize,
    instances: usize,
    circuit: LoadedSlabCircuit,
    pub_io: Vec<u64>,
    witness: Vec<u64>,
    context: Vec<u8>,
}

type Word = [u64; 4];

fn number(s: &str) -> usize {
    s.parse().expect("natural number")
}

fn entries(s: &str) -> impl Iterator<Item = &str> {
    s.split(',').filter(move |_| !s.is_empty())
}

fn word(pub_io: &[u64], index: usize) -> Word {
    let start = index.checked_mul(4).expect("word index");
    pub_io[start..][..4].try_into().unwrap()
}

struct Template {
    pc: usize,
    width: usize,
    empty: bool,
    remaining: usize,
    next_lane: usize,
    depth: usize,
    cut_stack: Option<usize>,
    memory: String,
}

fn source(route: &str, stack: &[Word], public: &[u64]) -> Word {
    let (kind, value) = route.split_at(1);
    match kind {
        "l" => value.split(':').map(|x| x.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap(),
        "p" => word(public, number(value)),
        "s" => stack[number(value)],
        _ => panic!("bad route {route}"),
    }
}

fn decimal_word(s: &str) -> Word {
    assert!(s == "0" || (!s.is_empty() && !s.starts_with('0')));
    let mut v = [0u64; 4];
    for digit in s.bytes() {
        assert!(digit.is_ascii_digit());
        let mut carry = u128::from(digit - b'0');
        for limb in &mut v {
            carry += u128::from(*limb) * 10;
            *limb = carry as u64;
            carry >>= 64;
        }
        assert_eq!(carry, 0, "word wider than 256 bits");
    }
    v
}

fn big_endian(v: Word) -> [u8; 32] {
    let mut bytes = [0; 32];
    for (dst, limb) in bytes.chunks_exact_mut(8).zip(v.iter().rev()) {
        dst.copy_from_slice(&limb.to_be_bytes());
    }
    bytes
}

#[derive(Default)]
struct Memory {
    table: HashMap<Word, (usize, Word)>,
    time: usize,
    reads: usize,
    writes: usize,
}

impl Memory {
    /// Derive the operations from the template and this lane's words. Only
    /// the old words of writes and range reads are supplied by the table.
    fn replay(&mut self, plan: &str, log: &str, stack: &[Word], public: &[u64]) {
        let mut records = entries(log);
        for step in plan.split('|') {
            let mut access = |key: Word, write: Option<Word>| {
                let row: Vec<_> = records.next().expect("missing access").split(':').collect();
                let [tick, address, before, after] = row[..] else { panic!("bad record") };
                let time = self.time + if write.is_some() { 2 } else { 1 };
                assert_eq!(number(tick), time);
                assert_eq!(decimal_word(address), key);
                let (last, old) = self.table.get(&key).copied().unwrap_or_default();
                assert!(last < time, "duplicate access in one operation");
                assert_eq!(old, decimal_word(before));
                let new = write.unwrap_or(old);
                assert_eq!(new, decimal_word(after), "template write mismatch");
                self.table.insert(key, (time, new));
                if write.is_some() { self.writes += 1 } else { self.reads += 1 }
                old
            };
            let (kind, args) = step.split_at(1);
            let at = |index: &str| word(public, number(index));
            match kind {
                "e" => assert!(args.is_empty()),
                "r" => {
                    let (address, value) = args.split_once(':').unwrap();
                    assert_eq!(access(at(address), None), at(value));
                }
                "w" => {
                    for pair in entries(args) {
                        let (address, value) = pair.split_once('/').unwrap();
                        access(source(address, stack, public), Some(source(value, stack, public)));
                    }
                }
                "k" => {
                    let indices: Vec<_> = args.split(':').collect();
                    let [start, len, answer] = indices[..] else { panic!("bad request") };
                    let [len, 0, 0, 0] = at(len) else { panic!("oversized request") };
                    let mut addr = at(start);
                    let skip = (addr[0] % 32) as usize;
                    let end = skip.checked_add(usize::try_from(len).unwrap()).unwrap();
                    addr[0] &= !31;
                    let mut bytes = Vec::new();
                    for i in 0..end.div_ceil(32) {
                        if i > 0 {
                            let mut add = 32;
                            for limb in &mut addr {
                                let (sum, overflow) = limb.overflowing_add(add);
                                *limb = sum;
                                add = u64::from(overflow);
                            }
                            assert_eq!(add, 0);
                        }
                        bytes.extend_from_slice(&big_endian(access(addr, None)));
                    }
                    assert_eq!(dsig_field::keccak::keccak256(&bytes[skip..end]), big_endian(at(answer)));
                }
                _ => panic!("bad memory operation"),
            }
            self.time += 2;
        }
        assert!(records.next().is_none(), "unexpected memory record");
    }
}

#[test]
fn block_instances_prove_as_template_members_memory_routes() {
    let mut public = vec![0, 0, 0, 0, 9, 0, 0, 0, 31, 0, 0, 0, 2, 0, 0, 0];
    let digest = dsig_field::keccak::keccak256(&[9, 0]);
    public.extend(digest.rchunks_exact(8).map(|b| u64::from_be_bytes(b.try_into().unwrap())));
    Memory::default().replay("e|wp0/p1|r0:1|k2:3:4", "4:0:0:9,5:0:9:9,7:0:9:9,7:32:0:0", &[], &public);
}

#[test]
#[should_panic(expected = "template write mismatch")]
fn block_instances_prove_as_template_members_refuses_changed_write() {
    Memory::default().replay("e|wp0/p1", "4:0:0:8", &[], &[0, 0, 0, 0, 9, 0, 0, 0]);
}

/// Replay the checked frames' hand-offs, starting with the empty stack.
/// The code and memory snapshots are checked by Lean during replay.
fn handoff(tag: &str, cut: &str, routes: &str, stack: &mut Vec<Word>, public: &[u64]) -> usize {
    let mut words = entries(routes).map(|route| source(route, stack, public));
    let pc = match tag {
        "fall" => number(cut),
        "jump" | "taken" => {
            let [target, 0, 0, 0] = words.next().expect("jump target") else {
                panic!("wide jump target");
            };
            if tag == "taken" {
                assert_ne!(words.next().expect("condition"), [0; 4]);
            }
            usize::try_from(target).unwrap()
        }
        "skip" => {
            words.next().expect("jump operand");
            assert_eq!(words.next().expect("condition"), [0; 4]);
            number(cut).checked_add(1).unwrap()
        }
        _ => panic!("bad cut {tag}"),
    };
    *stack = words.collect();
    pc
}

/// Cross-check every member's exact public slices against the stage map, even
/// in incomplete frames. Only a complete frame can exercise the stack and
/// memory conclusions. An absent template never counts as an empty one.
fn check_stage_map(tsv: &str, templates: &mut HashMap<usize, Template>, members: &[Member]) {
    let by_id: HashMap<_, _> = members.iter().map(|m| (m.id, m)).collect();
    let mut lines = tsv.lines();
    assert_eq!(lines.next(), Some("tx\tframe\tstage\tcount\tchecked\tpc\tdepth\ttemplate\tlane\tpublic\thand\tcut\troutes\tatoms\tmemory\treads\twrites"));
    let mut frames = HashSet::new();
    let (mut checked, mut links, mut records) = (0, 0, 0);
    while let Some(first) = lines.next() {
        let header: Vec<_> = first.split('\t').collect();
        let count = number(header[3]);
        assert!(count > 0 && frames.insert((number(header[0]), number(header[1]))));
        let complete = header[4].parse::<bool>().unwrap();
        let (mut pc, mut stack) = (0, Vec::new());
        let mut memory = Memory::default();
        for i in 0..count {
            let line = if i == 0 { first } else { lines.next().expect("missing stage") };
            let cols: Vec<_> = line.split('\t').collect();
            assert_eq!(cols.len(), 17);
            assert_eq!((&cols[..2], &cols[3..5], &cols[15..]), (&header[..2], &header[3..5], &header[15..]));
            assert_eq!(number(cols[2]), i);
            let public: Vec<u64> = entries(cols[9]).map(|s| s.parse().unwrap()).collect();
            if cols[7] == "-" {
                assert!(!complete && cols[8] == "-" && public.is_empty());
                continue;
            }
            let id = number(cols[7]);
            let tmpl = templates.get_mut(&id).expect("unknown template");
            tmpl.remaining = tmpl.remaining.checked_sub(1).expect("extra stage");
            assert_eq!(number(cols[5]), tmpl.pc);
            assert_eq!(public.len(), tmpl.width);
            if cols[8] == "-" {
                assert!(!complete || tmpl.empty, "unproved stage in a checked frame");
            } else {
                let m = by_id[&id];
                let lane = number(cols[8]);
                assert!(lane == tmpl.next_lane && lane < m.instances);
                let base = lane.checked_mul(tmpl.width).unwrap();
                assert_eq!(&m.pub_io[base..][..tmpl.width], public, "member {id} lane {lane}");
                tmpl.next_lane += 1;
            }
            if !complete {
                continue;
            }
            assert_eq!(pc, tmpl.pc);
            assert_eq!(stack.len(), number(cols[6]));
            for atom in entries(cols[13]) {
                let (slot, index) = atom.split_once(':').unwrap();
                assert_eq!(stack[number(slot)], word(&public, number(index)));
            }
            assert!(tmpl.depth <= stack.len());
            memory.replay(&tmpl.memory, cols[14], &stack, &public);
            if i + 1 == count {
                assert_eq!(tmpl.cut_stack, None);
                assert_eq!(&cols[10..13], ["end", "-", ""]);
            } else {
                let cut_len = tmpl.cut_stack.expect("missing cut") + (stack.len() - tmpl.depth);
                assert_eq!(entries(cols[12]).count(), cut_len, "cut depth mismatch");
                pc = handoff(cols[10], cols[11], cols[12], &mut stack, &public);
                links += 1;
            }
        }
        if complete {
            assert_eq!((memory.reads, memory.writes), (number(header[15]), number(header[16])));
            checked += 1;
            records += memory.reads + memory.writes;
        }
    }
    assert!(templates.values().all(|t| t.remaining == 0));
    for m in members {
        assert_eq!(templates[&m.id].next_lane, m.instances);
    }
    // The registered default replay of this fixed recording has 1,642
    // code frames. Moving a complete frame to the unchecked group must
    // not silently turn the test into a check of just one small frame.
    assert_eq!(frames.len(), 1642);
    assert!(checked >= 559 && links > 0 && records > 0);
    println!("EVM_STAGE_MAP {checked}/{} frames, {links} hand-offs, {records} memory records", frames.len());
}

/// How many instances with rows of their own have no witness that satisfies their template's key, and so no proof. A count that has gone down is written here; one that goes up is
/// a lowering that lost something it had.
const UNPROVED: usize = 13;

/// Every member the emitter wrote (`templates.tsv`'s `member` column), in template order. A template without rows says nothing that is to be proved and has none. Every other
/// instance is in a member or counts against [`UNPROVED`].
fn members() -> Vec<Member> {
    let dir = format!("{}/artifacts/evm/block{BLOCK}", crate_dir());
    let hint = "(run scripts/emit-all dregg/evm-block26651203)";
    let read = |path: String| std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} {hint}"));
    let tsv = String::from_utf8(read(format!("{dir}/templates.tsv"))).expect("UTF-8");
    let stages = String::from_utf8(read(format!("{dir}/stages.tsv"))).expect("UTF-8");
    // Keep the same frame map in every proof batch, even when the members
    // are redistributed by cost. Include the full template table in the binding.
    let mut manifest = Sha256::new();
    manifest.update(b"evm-frame-map-v1");
    for table in [&tsv, &stages] {
        manifest.update((table.len() as u64).to_le_bytes());
        manifest.update(table.as_bytes());
    }
    let manifest = manifest.finalize();
    let mut lines = tsv.lines().map(|l| l.split('\t').collect::<Vec<&str>>());
    let head = lines.next().expect("the table's header");
    let column = |name: &str| head.iter().position(|c| *c == name).unwrap_or_else(|| panic!("no column {name} in templates.tsv {hint}"));
    let (id_at, satisfied, member) = (column("id"), column("satisfied"), column("member"));
    let (all, and_rows, mul_rows) = (column("instances"), column("AND rows"), column("mul rows"));
    let (kept_and, kept_mul) = (column("emitted AND rows"), column("emitted mul rows"));
    let (words, public) = (column("words"), column("public words"));
    let (mut out, mut total, mut unproved) = (Vec::new(), 0, 0);
    let mut templates = HashMap::new();
    let pc = column("start pc");
    let (depth, cut, routes) = (column("template depth"), column("cut stack"), column("memory routes"));
    for cols in lines {
        assert_eq!(cols.len(), head.len(), "a row of templates.tsv");
        let number = |at: usize| cols[at].parse::<usize>().unwrap_or_else(|e| panic!("{}: {e}", cols[at]));
        let id = number(id_at);
        assert!(templates.insert(id, Template {
            pc: number(pc),
            width: number(public),
            empty: [words, public, and_rows, mul_rows].iter().all(|&i| number(i) == 0),
            remaining: number(all),
            next_lane: 0,
            depth: number(depth),
            cut_stack: (cols[cut] != "-").then(|| number(cut)),
            memory: cols[routes].to_owned(),
        }).is_none());
        let instances = if cols[member] == "-" { 0 } else { number(satisfied) };
        if number(and_rows) + number(mul_rows) > 0 {
            total += number(all);
            if instances < number(all) {
                unproved += number(all) - instances;
                println!("EVM_BLOCK_UNPROVED template {id}: {} of {} instances ({})", number(all) - instances, number(all), cols[..id_at + 5].join(" "));
            }
        }
        if cols[member] == "-" {
            continue;
        }
        assert_eq!(cols[member], format!("m{id}"));
        let base = format!("{dir}/{}", cols[member]);
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&read(format!("{base}.slbc"))).expect("Lean-emitted SLBC loads");
        // Count coverage above on the original circuit, even if trimming removes every row.
        // These are Lean row counts, before Rust adds projection words for multiplications.
        assert!(number(kept_and) <= number(and_rows) && number(kept_mul) <= number(mul_rows));
        assert_eq!(circuit.mosaic_cost_counts(), (
            instances * number(words), instances * number(kept_and), instances * number(kept_mul), 0, 0,
        ), "template {id}");
        assert_eq!(circuit.pub_io_len(), instances * number(public), "template {id}");
        out.push(Member {
            id,
            instances,
            circuit,
            pub_io: le_words(&read(format!("{base}.pub"))),
            witness: le_words(&read(format!("{base}.wit"))),
            context: [format!("evm-block-{BLOCK}-template-{id}:").as_bytes(), &manifest[..]].concat(),
        });
    }
    check_stage_map(&stages, &mut templates, &out);
    println!("EVM_BLOCK_UNPROVED {unproved} of {total} instances with rows");
    assert!(unproved <= UNPROVED, "{unproved} instances of the block are proved by nothing, where it was {UNPROVED}");
    out
}

#[test]
fn block_instances_prove_as_template_members() {
    let mut members = members();
    assert!(!members.is_empty(), "the emitter wrote members");
    for m in &members {
        assert_eq!(m.circuit.pub_io_len(), m.pub_io.len(), "template {}", m.id);
        assert_eq!(m.circuit.num_words(), m.witness.len(), "template {}", m.id);
        m.circuit.check_witness(&m.pub_io, &m.witness).unwrap_or_else(|e| panic!("template {}: {e:?}", m.id));
    }
    if let Some(n) = std::env::var("EVM_BLOCK_MEMBERS").ok().and_then(|s| s.parse::<usize>().ok()) {
        assert!(n > 0, "a quick run must prove at least one member");
        members.truncate(n);
    }
    let cap = SlabBatchProof::MAX_WIRE_MEMBERS;
    let batches = members.len().div_ceil(cap);
    // Deal the members out round-robin by size, so the batches carry similar rows.
    members.sort_by_key(|m| std::cmp::Reverse(m.circuit.word_system().num_rows()));
    let mut groups: Vec<Vec<&Member>> = (0..batches).map(|_| Vec::new()).collect();
    for (i, m) in members.iter().enumerate() {
        groups[i % batches].push(m);
    }

    let (mut tot_bytes, mut tot_prove, mut tot_verify, mut tot_rows, mut tot_words, mut tot_inst) = (0usize, 0f64, 0f64, 0usize, 0usize, 0usize);
    for (b, group) in groups.iter().enumerate() {
        let items: Vec<SlabBatchItem<'_>> = group
            .iter()
            .map(|m| SlabBatchItem { circuit: &m.circuit, pub_io: &m.pub_io, context: &m.context })
            .collect();
        let witnesses: Vec<&[u64]> = group.iter().map(|m| m.witness.as_slice()).collect();
        let t = Instant::now();
        let proof = prove_slab_circuit_batch(&items, &witnesses, BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([0x5f; 32]))
        .expect("prove");
        let prove_time = t.elapsed().as_secs_f64();
        let t = Instant::now();
        verify_slab_circuit_batch(&items, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
        let verify_time = t.elapsed().as_secs_f64();

        let mut other_map = group[0].context.clone();
        *other_map.last_mut().unwrap() ^= 1;
        let mut changed = items.clone();
        changed[0].context = &other_map;
        assert!(verify_slab_circuit_batch(&changed, BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain, &proof).is_err());

        // Another first public word of a member that has public words is refused.
        if let Some(j) = (0..group.len()).find(|&j| !group[j].pub_io.is_empty()) {
            let mut other = group[j].pub_io.clone();
            other[0] ^= 1;
            let mut changed = items.clone();
            changed[j].pub_io = &other;
            assert!(verify_slab_circuit_batch(&changed, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());
        }

        let rows: usize = group.iter().map(|m| m.circuit.word_system().num_rows()).sum();
        let words: usize = group.iter().map(|m| m.circuit.num_words()).sum();
        let inst: usize = group.iter().map(|m| m.instances).sum();
        let member_bytes: usize = proof.members.iter().map(SlabBatchMemberProof::byte_len).sum();
        let opening_bytes = proof.opening.byte_len();
        let rss = dreggference_node::dsketch::peak_rss_bytes();
        eprintln!(
            "EVM_BLOCK_BATCH block {BLOCK} batch {b} | {} members, {inst} instances, {rows} rows, {words} words | proof {} B (members {member_bytes}, opening {opening_bytes}, wiring and arx {}) | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
            group.len(),
            proof.byte_len(),
            proof.byte_len() - member_bytes - opening_bytes,
            prove_time * 1e3,
            verify_time * 1e3,
            rss as f64 / 1048576.0,
        );
        tot_bytes += proof.byte_len();
        tot_prove += prove_time;
        tot_verify += verify_time;
        tot_rows += rows;
        tot_words += words;
        tot_inst += inst;
    }
    eprintln!(
        "EVM_BLOCK_TOTAL block {BLOCK} | {} members in {batches} batches, {tot_inst} instances, {tot_rows} rows, {tot_words} words | proofs {tot_bytes} B | prove {:.1} s | verify {:.1} s",
        members.len(),
        tot_prove,
        tot_verify,
    );
}
