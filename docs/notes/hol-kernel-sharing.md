# Sharing free substitutions in the existing HOL kernel

[Builder::finish_shared](../../panzk/crates/panzk-zkvm/src/zkhol/sharing.rs)
removed **12,476 of 250,491 memo rows** (5.0%) from the seven
[OpenTheory articles](math-hol.md). The original HOL checker and
`CheckedDag::append_pair` accepted both outputs relative to the same imports.
Every one of the 66,220 steps kept its rule, premises and sequent. All 221
export indices, 111,674 arena nodes, name tables, type environments and
539 imports agreed exactly.

| Workload | Free environments | Free bindings | FSUB | Free MAPSUB | All memos |
|---|---:|---:|---:|---:|---:|
| Seven articles, ordinary | 9,098 | 16,096 | 94,692 | 14,830 | 250,491 |
| Seven articles, packed | 3,129 | 15,707 | 85,669 | 11,377 | 238,015 |
| Prime alone, ordinary | 1,267 | 2,304 | 12,693 | 2,146 | 31,781 |
| Prime alone, packed | 489 | 2,247 | 11,501 | 1,743 | 30,186 |

Rebuilding each export from its own premises reduced the total across 221
separate certificates from 3,783,773 to 3,582,839 memos. The 13 prime
slices went from 88,259 to 83,748. The [article producer](../../panzk/crates/panzk-zkvm/examples/hol_library.rs)
packs the combined article when no slices are needed. When slicing, it
retains the ordinary source and packs only the final rebuilt DAGs, including
those sent to the prover. Otherwise the slicer could copy irrelevant terms
from a different proof via a merged environment. Builder callers that rely
on stable memo numbers or the original binding lists should retain `finish`.

## What the checker allows

The [standalone experiment](hol-support.md) skipped unchanged subtrees
and changed environments at child edges. Here the kernel requires the
same environment ID on all edges of each substitution. In the seven
articles no substitution was identity on the entire premise. Projecting
each request onto its whole premise in a census saved just 108 FSUB rows.

Instead, combine **whole environments** whose actual lookup requirements
agree. For example, substitutions of x by y and y by z can share one map
when the first premise reads only x and the second reads only y. Free
substitution is simultaneous. Looking up x still produces y. If the first
premise also reads y in a hypothesis and leaves it alone, the merge fails.

1. Scan the builder's FSUB rows for each environment. The builder visits
   every free leaf, including under binders and through MAPSUB. Recover
   first-match lookup from the original lists. Typed variables have unique
   arena handles. Keep missing and identity lookups as explicit requirements.
2. Consider the last 32 groups, with a combined limit of 32 requirements
   before deduplication. Larger inputs remain separate. Require exact
   agreement on common keys. Rank compatible groups by overlap of 128-bit
   source sketches, one bit per source handle modulo 128. A collision can
   affect packing quality only. Remove identity requirements after grouping.
3. Rewrite free environment handles, then walk memo rows in dependency order.
   Merge only identical FSUB or free MAPSUB rows, including destinations
   and all remapped child pointers. Update all step obligations. Type
   substitutions, beta and the remaining rules keep their original meanings.

Agreement at leaves preserves outputs by induction through applications
and abstractions. The original checker still checks every edge and result.
Invalid environment tables bypass packing so shadowed invalid bindings
still fail admission. Tests cover simultaneous substitution, same names
with different types, shadowing, misses in hypotheses, forged pointers
and altered bindings. No checker, Lean relation or SemVM book changed.

This is a producer pass over an already built witness. It costs a temporary
memo index and renumbering table. A sample local seven-article run spent
15 ms in packed finalization versus 1.6 ms ordinary. The host checker can
also spend longer scanning larger binding lists. These are row savings,
with no demonstrated reduction in peak memory, cryptographic proof size
or proving time. Large combined articles were checked as host DAGs only.
Use public fixtures for these diagnostics.

## Reproduce

From the repository root with the local OpenTheory checkout at
`7a51b621eacd1bfa75600dac3827f1a1f6a89978`, use the existing
[standalone article reader](../../dreggference/scripts/math_sharing.py)
and the example's actual slice routine. Each rebuilt slice checks its
goal, hypotheses and full derivation.

```sh
DSIG_THREADS=2 PYTHONPATH=dreggference/scripts python3 -B - <<'PY'
from math_sharing import CRATE, NAMES, source
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
example = (CRATE / 'examples/hol_library.rs').read_text()
probe = source().split('    let d = b.finish();')[0].replace(
    'fn main() {', 'fn replay(shared: bool) -> (Dag, Vec<u32>) {')
probe += '''
    (if shared { b.finish_shared() } else { b.finish() }, exports)
}
fn main() {
    let (plain, goals) = replay(false);
    let (shared, same) = replay(true);
    assert_eq!(goals, same);
    assert_eq!(plain.w.ar, shared.w.ar);
    assert_eq!(plain.w.tb, shared.w.tb);
    assert_eq!(plain.w.ty_envs, shared.w.ty_envs);
    assert_eq!(plain.axs, shared.axs);
    assert_eq!(plain.steps.len(), shared.steps.len());
    for (a,b) in plain.steps.iter().zip(&shared.steps) {
        assert_eq!((a.rule,a.p0,a.p1,a.hyps,a.concl),(b.rule,b.p0,b.p1,b.hyps,b.concl));
        if a.rule != R_SUBST { assert_eq!(a.aux,b.aux); }
    }
    for d in [&plain,&shared] {
        check_dag(d).unwrap();
        let mut c = CheckedDag::new(d.w.clone(), d.axs.clone()).unwrap();
        for chunk in d.steps.chunks(4096) { c.append_pair(chunk).unwrap(); }
        assert_eq!(c.dag(), d);
        let n = |k| d.w.memo.iter().filter(|m| m.kind == k && m.cut == 0).count();
        println!("{} exports {:?} FSUB={} MAPSUB={} free envs={} bindings={}",
            goals.len(), counts(d), n(K_FSUB), n(K_MAPSUB), d.w.fv_envs.len(),
            d.w.fv_envs.iter().map(Vec::len).sum::<usize>());
    }
    let mut totals = [0,0];
    for k in goals {
        totals[0] += rebuild(&plain,&[k]).w.memo.len();
        totals[1] += slice(&plain,k).w.memo.len();
    }
    println!("individual slice totals {totals:?}");
}
'''
probe += example[example.index('fn slice(d: &Dag'):example.index('fn pp(w:')]
probe = probe.replace('fn rebuild(d: &Dag, k:', 'fn slice_dag(d: &Dag, k:').replace(
    'rebuild(d, k, None)', 'slice_dag(d, k, None)')
with TemporaryDirectory() as tmp:
    path = Path(tmp) / 'shared.rs'
    path.write_text(probe)
    run(['rustc','--edition=2024','-Aunused','-O','-Ccodegen-units=2',str(path),'-o',str(path.with_suffix(''))],check=True)
    base = Path.home()/'dev/opentheory/data/theories'
    for names in (NAMES,['prime']):
        run([path.with_suffix(''),*(base/f'natural-{n}-thm/natural-{n}-thm.art' for n in names)],check=True)
PY
```
