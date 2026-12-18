//! Application census over public fixtures; see docs/notes/guest-portfolio.md.
//! `cargo run --locked -p panzk-zkvm --example guest_portfolio -- [DIR]` prints
//! the census as TSV. With an existing empty DIR it also saves each case's
//! proof, book and statement there.
use HashSpongeKind::{Keccak256, TurboShake12};
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_slab::zk::resolve_uniform_plan;
use panzk_zkvm::{defeasible_intent::*, sem_vm::*};
const PROFILE: BinZkProfile = BinZkProfile::Qrom148;
type Digest = [u64; 4];

fn measure(name: &str, p: &SemVmProgram, e: SemExecution) {
    let s = &e.statement;
    assert_eq!(s.outcome, SemOutcome::Ok);
    let layout = p.zk_layout(&e).unwrap();
    let costs = p.zk_mask_slots(&e).unwrap();
    let cop = costs.iter().map(|x| x.slots).sum::<usize>();
    let (plan, _) = resolve_uniform_plan(&layout, cop, BinTarget::Qrom148, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain)).unwrap();
    let q = plan.params.bit_vars;
    let words = layout.committed_data_bits() / 64;
    let slots = cop + 2 * q;
    let free = plan.data_words() - words - (5 * slots).next_multiple_of(1 << plan.pad_bits);
    eprintln!("{name} {words} words q{q} {slots} slots");
    // Reopen the serialized proof with the caller's statement, including a
    // one-bit mutation. The shape and run recipe come from this checked proof.
    let bytes = p.prove(&e, &SemProveOptions::new(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0; 32])).unwrap().to_bytes();
    let proof = SemVmZkProof::from_bytes(&bytes).unwrap();
    p.verify(s, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    let mut bad = s.clone();
    bad.settled_root[0] ^= 1;
    assert!(p.verify(&bad, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).is_err());
    if let Some(out) = std::env::args_os().nth(1) {
        use std::io::Write;
        let raw: &[u8] = match name {
            "admit" => DEFEASIBLE_POLICY_SEMBOOK,
            "lookup32" => LAZY_MERKLE_LOOP_SEMBOOK,
            "carry32" => LAZY_MERKLE_CARRIED_SEMBOOK,
            "chacha1KiB" => CHACHA20_BLOCK_SEMBOOK,
            _ if name.starts_with("pay") => {
                include_bytes!("../tests/sem_payment/payment.sembook")
            }
            _ => unreachable!(),
        };
        let original = SemVmProgram::from_lean_book_bytes(raw).unwrap();
        assert_eq!(p.book_digest(), original.book_digest());
        if original.hash_kind() != p.hash_kind() {
            assert!(original.verify(s, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).is_err());
        }
        let write = |ext: &str, data: &[u8]| {
            let path = std::path::Path::new(&out).join(format!("{name}.{ext}"));
            std::fs::File::create_new(path)
                .unwrap()
                .write_all(data)
                .unwrap();
        };
        let mut words = vec![s.entry_region, s.arg0, s.arg1, s.fuel_limit];
        words.extend(s.pre_root);
        words.extend([s.ret0, s.fuel_out, s.outcome as u64]);
        words.extend(s.settled_root);
        write(
            "stmt",
            &words
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>(),
        );
        write("sembook", raw);
        write("kind", format!("{:?}", p.hash_kind()).as_bytes());
        write("svz", &bytes);
    }
    println!(
        "plan\t{name}\t{q}\t{}\t{:?}",
        plan.params.queries,
        plan.params.descriptor_words()
    );
    let runs = p.zk_query_ordinals(s, &proof.trace_shape).unwrap();
    assert_eq!(costs.len(), runs.len());
    for (m, r) in costs.iter().zip(&runs) {
        assert_eq!((m.family, m.slots), (r.family, r.slots.len()));
    }
    let last = runs.last().unwrap();
    let book = p
        .book_digest()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    println!(
        "case\t{name}\t{book}\t{:?}\t{}\t{}\t{}\t{:?}\t{}\t{}\t{words}\t{q}\t{slots}\t{free}\t{}\t{}\t{}\t{}",
        p.hash_kind(),
        s.entry_region,
        s.arg0,
        s.arg1,
        e.activation_counts,
        e.arena_words.len(),
        e.hash_ops.len(),
        runs.len(),
        last.claims.end,
        last.queries.end,
        bytes.len()
    );
    for r in runs {
        println!(
            "run\t{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.family,
            r.tag,
            r.sends,
            r.products,
            r.claims.len(),
            r.queries.len() - 2 * r.products,
            r.slots.start,
            r.claims.start,
            r.queries.start
        );
    }
}

fn join(h: HashSpongeKind, a: Digest, b: Digest) -> Digest {
    h.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

fn payment() {
    let raw = include_bytes!("../tests/sem_payment/payment.sembook");
    for h in [Keccak256, TurboShake12] {
        let p = SemVmProgram::from_lean_book_bytes(raw)
            .unwrap()
            .with_hash_kind(h);
        let root = |a, b, c| h.hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29]);
        let before = root(100, 0, 0);
        let run = |i, a, b| {
            p.execute(i, a, b, 2, before, vec![100, 0, 0, 0, 17, 19, 23, 29])
                .unwrap()
        };
        assert_eq!(run(0, 0, 0).statement.outcome, SemOutcome::Trap);
        assert_eq!(run(1, 17, 82).statement.outcome, SemOutcome::Trap);
        for (i, b, after) in [(0, 0, root(82, 17, 1)), (1, 23, root(58, 40, 2))] {
            let e = run(i, 17, b);
            assert_eq!(e.statement.settled_root, join(h, before, after));
            assert_eq!(
                e.statement.settled_root == join(TurboShake12, before, after),
                h == TurboShake12
            );
            measure(&format!("pay{}-{h:?}", i + 1), &p, e);
        }
    }
}

fn policy() {
    let facts = PolicyFactInput {
        base_facts: 0x83,
        observed_slippage_bps: 30,
        max_slippage_bps: 50,
        now_slot_low: 100,
    };
    let win = PolicyWindowInput {
        expiry_slot_low: 200,
        fill_amount: 100,
        max_fill_amount: 500,
    };
    let (a, b) = (facts.pack(), win.pack());
    let salt = [11, 22, 33, 44];
    let run = |a| execute_raw_defeasible_policy(a, b, salt, [0; 4]).unwrap();
    assert_eq!(
        run(a | (1 << ATOM_HALT_SIGNAL)).statement.outcome,
        SemOutcome::Trap
    );
    let e = run(a);
    let (t, u) = wf_bits(&policy_program(a, b));
    assert_eq!(
        e.statement.settled_root,
        bus_port_commit_256(SCHEMA_DEFEASIBLE_POLICY_V1, [a, b, t, u], salt)
    );
    measure("admit", pinned_defeasible_policy_program().unwrap(), e);
}

fn merkle() {
    let mut arena = vec![0, 0, 0, 0, 1, 2, 3, 4];
    let mut head = 0;
    let mut root = [1, 2, 3, 4];
    let sib = |d| [100 + d, 200 + d, 300 + d, 400 + d];
    for d in (0..32).rev() {
        let at = arena.len() as u64 / 2;
        arena.extend(sib(d));
        arena.extend([d & 1, at, at + 2, head]);
        head = at + 3;
    }
    for d in 0..32 {
        root = if d & 1 == 1 {
            join(TurboShake12, sib(d), root)
        } else {
            join(TurboShake12, root, sib(d))
        };
    }
    for (label, p) in [
        (
            "lookup32",
            SemVmProgram::embedded_lazy_merkle_loop(TurboShake12),
        ),
        (
            "carry32",
            SemVmProgram::embedded_lazy_merkle_carried(TurboShake12),
        ),
    ] {
        let p = p.unwrap();
        let e = p
            .execute(0, 2, head, 1 << 20, [0; 4], arena.clone())
            .unwrap();
        assert_eq!(e.statement.settled_root, root);
        measure(label, &p, e);
    }
}

fn stream() {
    let p = SemVmProgram::embedded_chacha20_block().unwrap();
    let key = std::array::from_fn(|i| i as u8);
    let nonce = [0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0];
    let mut arena = vec![0, 0];
    let words = |bytes: &[u8]| {
        bytes
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .collect::<Vec<_>>()
    };
    for ctr in 1..=16 {
        arena.extend(words(&key));
        arena.extend([ctr as u64 | 9 << 56, 0x4a000000]);
        let pt = [ctr as u64; 8];
        arena.extend(pt);
        let ks = panzk_zktls::aead::chacha20_block(&key, ctr, &nonce);
        arena.extend(words(&ks).iter().zip(pt).map(|(k, x)| k ^ x));
    }
    let run = |v| p.execute(0, 1, 16, 1 << 20, [0; 4], v).unwrap();
    let e = run(arena.clone());
    *arena.last_mut().unwrap() ^= 1;
    assert_eq!(run(arena).statement.outcome, SemOutcome::Trap);
    measure("chacha1KiB", &p, e);
}

fn main() {
    payment();
    policy();
    merkle();
    stream();
}
