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
//! original and emitted rows, words, instances, satisfied, member). The links between instances (handed-in words, jump
//! targets) and the memory table are the receiver's and the table's, outside these members.
//!
//! The test checks every member's witness, then proves and verifies the members in batches,
//! largest templates spread over the batches, and prints `EVM_BLOCK_BATCH` per batch and
//! `EVM_BLOCK_TOTAL`. `EVM_BLOCK_MEMBERS=<n>` proves only the first `n` members (a quick run).

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    prove_slab_circuit_batch, verify_slab_circuit_batch, LoadedSlabCircuit, SlabBatchItem, SlabBatchMemberProof,
    SlabBatchProof,
};
use panzk_zkvm::bundle::BinZkProfile;

const BLOCK: u64 = 26651203;

fn crate_dir() -> String {
    std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR names the dreggference-sdk directory")
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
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
    let mut lines = tsv.lines().map(|l| l.split('\t').collect::<Vec<&str>>());
    let head = lines.next().expect("the table's header");
    let column = |name: &str| head.iter().position(|c| *c == name).unwrap_or_else(|| panic!("no column {name} in templates.tsv {hint}"));
    let (id_at, satisfied, member) = (column("id"), column("satisfied"), column("member"));
    let (all, and_rows, mul_rows) = (column("instances"), column("AND rows"), column("mul rows"));
    let (kept_and, kept_mul) = (column("emitted AND rows"), column("emitted mul rows"));
    let (words, public) = (column("words"), column("public words"));
    let (mut out, mut total, mut unproved) = (Vec::new(), 0, 0);
    for cols in lines {
        assert_eq!(cols.len(), head.len(), "a row of templates.tsv");
        let number = |at: usize| cols[at].parse::<usize>().unwrap_or_else(|e| panic!("{}: {e}", cols[at]));
        let id = number(id_at);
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
            context: format!("evm-block-{BLOCK}-template-{id}").into_bytes(),
        });
    }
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
