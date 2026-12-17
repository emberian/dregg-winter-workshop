"""Compare ordinary, free-only and compact evidence on real OpenTheory articles."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "dreggference/scripts"))
from math_sharing import CRATE, NAMES, source


def probe():
    # Reuse the actual parser and slice reconstruction. Each producer gets
    # its own builder. Every slice starts from the ordinary unmerged DAG.
    example = (CRATE / "examples/hol_library.rs").read_text()
    slicer = example[example.index("fn rebuild_with("):example.index("fn pp(w:")]
    prefix, _ = source().split("    let d = b.finish();", 1)
    return prefix.replace("fn main() {", "fn replay() -> (Builder,Vec<u32>,usize) {") + """
    (b, exports, hits)
}
fn verify(original: &Dag, d: &Dag) {
    check_dag(d).unwrap();
    let mut c = CheckedDag::new(d.w.clone(), d.axs.clone()).unwrap();
    for chunk in d.steps.chunks(4096) { c.append_pair(chunk).unwrap(); }
    assert_eq!(c.dag(), d);
    assert_eq!(original.w.ar, d.w.ar);
    assert_eq!(original.w.tb, d.w.tb);
    assert_eq!(original.axs, d.axs);
    assert_eq!(original.steps.len(), d.steps.len());
    for (a,b) in original.steps.iter().zip(&d.steps) {
        assert_eq!((a.rule,a.p0,a.p1,a.hyps,a.concl), (b.rule,b.p0,b.p1,b.hyps,b.concl));
        if !matches!(a.rule, R_INST | R_SUBST) { assert_eq!(a.aux,b.aux); }
    }
}
fn main() {
    let mut plain = None;
    let mut goals = None;
    let builders = [
        ("ordinary", Builder::finish as fn(Builder) -> Dag),
        ("free", Builder::finish_shared),
        ("compact", Builder::finish_compact),
    ];
    for (name, finish) in builders {
        let (b, exports, hits) = replay();
        assert_eq!(goals.get_or_insert_with(||exports.clone()), &exports);
        let start = Instant::now();
        let d = finish(b);
        let elapsed = start.elapsed();
        verify(plain.as_ref().unwrap_or(&d), &d);
        let n = |kind| d.w.memo.iter().filter(|m|m.kind == kind).count();
        let types = &d.w.ty_envs;
        let free = &d.w.fv_envs;
        let tm = d.w.memo.iter().filter(|m|m.kind == K_MAPSUB && m.cut == 1).count();
        println!("{name} steps/arena/memo={:?} exports={} imports={} reuses={hits} finish={elapsed:?} check_ms={:.3}",
            counts(&d), exports.len(), d.axs.len(), median(|| check_dag(black_box(&d)).is_ok(), 7));
        println!("  CLOSE={} FSUB={} TYINST={} TMINST={} type MAPSUB={tm} envs/bindings type={}/{} free={}/{}",
            n(K_CLOSE),n(K_FSUB),n(K_TYINST),n(K_TMINST),types.len(),types.iter().map(Vec::len).sum::<usize>(),
            free.len(),free.iter().map(Vec::len).sum::<usize>());
        if plain.is_none() { plain = Some(d); }
    }
    let plain = plain.unwrap();
    let mut totals = [0;3];
    let mut changed = 0;
    let mut depth_drops = [0;2];
    for k in goals.unwrap() {
        let dags = builders.map(|(_,f)| rebuild_with(&plain,k,None,f));
        changed += usize::from(dags[1] != dags[2]);
        // Same depth calculation as zolean::tree_depth for nonempty arrays.
        // This is only the memo axis, not a complete proof budget.
        let cap = |i:usize| dags[i].w.memo.len().next_power_of_two();
        for i in 0..2 { depth_drops[i] += usize::from(cap(i+1) < cap(i)); }
        for (i,d) in dags.iter().enumerate() {
            verify(&dags[0],d);
            totals[i] += d.w.memo.len();
        }
        assert!(dags[2].w.memo.len() <= dags[1].w.memo.len());
    }
    println!("separate memo totals {totals:?}; changed from free only {changed}; memo depth drops {depth_drops:?}");
}
""" + slicer


if __name__ == "__main__":
    base = Path.home() / "dev/opentheory/data/theories"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "compaction.rs"
        path.write_text(probe())
        exe = path.with_suffix("")
        run(["rustc", "--edition=2024", "-Aunused-imports", "-O",
             "-Ccodegen-units=2", str(path), "-o", str(exe)], check=True)
        for names in [NAMES, ["prime"]]:
            run([exe, *(base / f"natural-{n}-thm/natural-{n}-thm.art" for n in names)], check=True)
