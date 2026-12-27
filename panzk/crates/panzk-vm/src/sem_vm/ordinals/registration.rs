// Included in sem_vm::ordinals::tests for the registered guest differential.
// Invoked after the real hidden recorder and structural schedule agree.
fn registered_guest(
    prog: &SemVmProgram,
    stmt: &SemVmStatement,
    proof: &SemVmZkProof,
    runs: &[RunOrdinal],
    lambda: BinExt,
    coefficients: &[BinExt],
) {
    use std::io::Write;
    let dir = std::path::PathBuf::from(std::env::var_os("DWW_ORDINAL_DIR").unwrap());
    let ZkSlabOpening::Uniform(opening) = &proof.opening;
    let (trace, tap) = dsig_field::duplex::with_duplex_tap(|| {
        prog.record_zk_child(stmt, opening.profile, proof, None)
    });
    let trace = trace.unwrap();
    let last = runs.last().unwrap();
    let bits = trace.uniform_plan.params.bit_vars;
    let words = |x: BinExt| x.0.map(|v| v.0);
    let s = prog.statement_bytes(stmt, &proof.trace_shape);
    let statement: Vec<_> = s
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let at = trace.a_stmt_hdr_off + 1;
    assert_eq!(statement, tap.absorbed[at..at + statement.len()]);
    assert_eq!(trace.coprocessors.len(), runs.len());
    let schedule = dir.join("schedule");
    let mut text = Vec::new();
    writeln!(
        text,
        "{} {} {} {} {}",
        bits, trace.a_uniform_off, trace.a_params_off, trace.a_stmt_hdr_off, trace.a_cb_start
    )
    .unwrap();
    // Book digest + hash kind and rounds, then skip the execution's
    // 15 public words, then bind the entire shape and channel topology.
    assert_eq!(prog.book_digest().len(), 48);
    assert_eq!(stmt.to_bytes().len(), 15 * 8);
    for v in statement[..8].iter().chain(&statement[23..]) {
        write!(text, "{v} ").unwrap();
    }
    writeln!(text).unwrap();
    let mut descriptors = vec![];
    for (i, (run, cop)) in runs.iter().zip(&trace.coprocessors).enumerate() {
        assert_eq!(
            (run.tag, run.sends, run.products),
            (cop.family_tag as usize, cop.sends, cop.products)
        );
        writeln!(
            text,
            "{} {} {} {} {} {} {} {}",
            run.tag,
            run.sends,
            run.products,
            run.claims.len(),
            run.queries.len() - 2 * run.products,
            cop.a_run_off,
            cop.a_cross_off,
            cop.seal_squeeze
        )
        .unwrap();
        descriptors.extend([
            u64::from(i == 0),
            u64::from(i + 1 == runs.len()),
            cop.family_tag,
            cop.sends as u64,
            cop.products as u64,
            cop.a_run_off as u64,
            cop.a_cross_off as u64,
            cop.seal_squeeze as u64,
            trace.a_uniform_off as u64 + 2,
            trace.a_params_off as u64 + 1,
        ]);
    }
    if std::env::var_os("DWW_REGISTER").is_some() {
        std::fs::File::create_new(schedule)
            .unwrap()
            .write_all(&text)
            .unwrap();
        return;
    }
    let book =
        SemVmProgram::from_lean_book_bytes(&std::fs::read(dir.join("check.sembook")).unwrap())
            .unwrap();
    let mut arena = vec![
        bits as u64,
        coefficients.len() as u64,
        runs.len() as u64,
        last.claims.end as u64,
        trace.a_cb_start as u64,
        trace.a_stmt_hdr_off as u64,
        statement.len() as u64,
        trace.a_uniform_off as u64,
    ];
    arena.extend(words(lambda));
    arena.push(0);
    arena.extend(descriptors);
    let transcript = arena.len();
    arena.extend(&tap.absorbed[..at + statement.len()]);
    if arena.len() % 2 != 0 {
        arena.push(0);
    }
    let bank = arena.len();
    arena.extend(coefficients.iter().flat_map(|x| words(*x)));
    if arena.len() % 2 != 0 {
        arena.push(0);
    }
    let run = |a| {
        book.execute(0, transcript as u64, (bank / 2) as u64, 1 << 30, [0; 4], a)
            .unwrap()
            .statement
            .outcome
    };
    if std::env::var_os("DWW_OTHER_SCHEDULE").is_some() {
        assert_eq!(run(arena), SemOutcome::Trap);
        return;
    }
    assert_eq!(std::fs::read(schedule).unwrap(), text);
    assert_eq!(run(arena.clone()), SemOutcome::Ok);
    for index in [
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        14 + 10 * (runs.len() / 2) + 3,
        transcript + at,
        transcript + at + 24,
        bank + 5 * (coefficients.len() - 2),
    ] {
        let mut bad = arena.clone();
        bad[index] ^= 1;
        assert_eq!(run(bad), SemOutcome::Trap, "word {index}");
    }
    let slots = last.slots.end;
    let mut changed = coefficients.to_vec();
    for c in &mut changed[slots - 2..] {
        *c *= lambda;
    }
    assert_eq!(changed[slots - 2] * lambda, changed[slots - 1]);
    assert_eq!(changed[slots - 1] * lambda, changed[changed.len() - 2]);
    assert_ne!(changed[changed.len() - 2], coefficients[changed.len() - 2]);
    let mut bad = arena.clone();
    for (i, c) in changed.iter().enumerate().skip(slots - 2) {
        bad[bank + 5 * i..bank + 5 * i + 5].copy_from_slice(&words(*c));
    }
    assert_eq!(run(bad), SemOutcome::Trap);
    // Exercise the division-free branch on a synthetic bank.
    arena[8..13].fill(0);
    arena[bank..].fill(0);
    assert_eq!(run(arena.clone()), SemOutcome::Ok);
    arena[bank + 5 * (slots - 2)] = 1;
    assert_eq!(run(arena), SemOutcome::Trap);
    eprintln!("registered guest q{bits} accepted, controls passed");
}
