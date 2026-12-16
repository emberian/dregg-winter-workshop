"""Differential replay of real OpenTheory inputs with the in-tree HOL reader."""
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "dreggference/scripts"))
from math_sharing import NAMES, source


def probe():
    # Reuse the existing translator. The only change to its article loop
    # is the dispatch at "subst". Both paths build their own arena.
    sample = source()
    head = sample[:sample.index("    let d = b.finish();")]
    assert head.count("p = b.subst(") == 1
    head = head.replace("fn main() {", """
fn replay(mut subst: impl FnMut(&mut Builder,u32,&[(u32,u32)])->u32)
    -> (Builder,Vec<u32>,usize) {""").replace("p = b.subst(", "p = subst(&mut b,")
    return head + """
    (b,exports,hits)
}

fn main() {
    let start=Instant::now();
    let (b,goals,hits)=replay(Builder::subst);
    let d=b.finish();
    let ordinary=start.elapsed();
    let start=Instant::now();
    let mut plan=relations::DirectSubst::default();
    let (b,same,reused)=replay(|b,k,t|plan.subst(b,k,t));
    let mut direct=plan.finish(b);
    let build=start.elapsed();
    check_dag(&d).unwrap();
    let work=direct.check().unwrap();
    let alt=&direct.dag;
    assert_eq!((goals.as_slice(),hits),(same.as_slice(),reused));
    assert_eq!(d.axs,alt.axs);
    assert_eq!(d.w.tb,alt.w.tb);
    assert_eq!(d.w.ar,alt.w.ar);
    assert_eq!(d.w.ty_envs,alt.w.ty_envs);
    assert_eq!(d.w.fv_envs,alt.w.fv_envs);
    assert_eq!(d.steps.len(),alt.steps.len());
    for (a,b) in d.steps.iter().zip(&alt.steps) {
        assert_eq!((a.rule,a.p0,a.p1,a.aux,a.hyps,a.concl),
                   (b.rule,b.p0,b.p1,b.aux,b.hyps,b.concl));
    }
    assert!(alt.w.memo.iter().all(|m|m.kind!=K_FSUB && !(m.kind==K_MAPSUB && m.cut==0)));
    let saved=(d.w.memo.len() as i64-alt.w.memo.len() as i64)*size_of::<MRow>() as i64
        - direct.images.len() as i64*4;
    println!("exports={} imports={} hits={hits} rows {:?} -> {:?} images={} saved={saved} cache={}",
        goals.len(),d.axs.len(),counts(&d),counts(alt),direct.images.len(),alt.w.ar.len()*8);
    println!("{work:?} build={ordinary:?} -> {build:?} check_ms={:.3} -> {:.3}",
        median(||check_dag(black_box(&d)).is_ok(),7),
        median(||black_box(&direct).check().is_ok(),7));

    // The ordinary checker must not silently accept the other encoding.
    if let Some(i)=alt.steps.iter().position(|s|s.rule==R_SUBST &&
            alt.steps[s.p0 as usize].concl!=s.concl) {
        assert!(check_dag(alt).is_err());
        let s=direct.dag.steps[i];
        direct.dag.steps[i].concl=direct.dag.steps[s.p0 as usize].concl;
        assert!(direct.check().is_err());
        direct.dag.steps[i]=s;
        direct.dag.steps[i].p0=i as u32;
        assert!(direct.check().is_err());
        direct.dag.steps[i]=s;
    }
    if let Some(last)=direct.images.pop() {
        assert!(direct.check().is_err());
        direct.images.push(u32::MAX);
        assert!(direct.check().is_err());
        *direct.images.last_mut().unwrap()=last;
    }
    direct.check().unwrap();
    direct.images.push(0);
    assert!(direct.check().is_err());
}
"""


if __name__ == "__main__":
    base = Path.home() / "dev/opentheory/data/theories"
    files = sys.argv[1:] or [base / f"natural-{n}-thm/natural-{n}-thm.art" for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "relations.rs"
        path.write_text(probe())
        exe = path.with_suffix("")
        subprocess.run(["rustc", "--edition=2024", "-Aunused-imports", "-O",
                        "-Ccodegen-units=2", str(path), "-o", str(exe)], check=True)
        subprocess.run([exe, *files], check=True)
