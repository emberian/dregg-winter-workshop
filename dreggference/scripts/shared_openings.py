"""Scoped WHIR differential. No shared Cargo output or live application changes.

Run from the workshop root with DSIG_THREADS=2 python3 -B dreggference/scripts/shared_openings.py.
Uses a temporary copy of dsig-whir and a warm dsig-field rlib. Every fixture is synthetic.
"""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
CRATE = ROOT/'dsig-v2/crates/dsig-whir/src'
START = "    let selectors = selector::Selectors::prepare(coeffs, k0, claims);"
STOP = "    drop(selectors);"


def instrument(path):
    src = path.read_text()
    assert src.count(START)==1 and src.count(STOP)==1
    enable = """    let now = std::time::Instant::now();
    let selectors = if crate::OPT.load(std::sync::atomic::Ordering::Relaxed) {
        selector::Selectors::prepare(coeffs, k0, claims)
    } else {
        None
    };
    crate::USED.store(selectors.is_some(),std::sync::atomic::Ordering::Relaxed);"""
    timing = """    drop(selectors);
    crate::MICROS.store(now.elapsed().as_micros() as usize, std::sync::atomic::Ordering::Relaxed);"""
    path.write_text(src.replace(START,enable).replace(STOP,timing))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rlib',type=Path,help='compatible warm dsig_field rlib')
    p.add_argument('--vars',type=int,choices=range(14,21),default=16)
    args=p.parse_args()
    env=dict(os.environ,DSIG_THREADS='2')
    dep=args.rlib or max((ROOT/'target/release/deps').glob('libdsig_field-*.rlib'),key=lambda f:f.stat().st_mtime)
    dep=dep.resolve(strict=True)
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'src'
        shutil.copytree(CRATE,src)
        instrument(src/'prover.rs')
        with (src/'lib.rs').open('a') as dst:
            dst.write('\n'+Path(__file__).with_suffix('.rs.in').read_text())
        exe=Path(tmp)/'compare'
        subprocess.run(['rustc','--edition=2024','--crate-name','sharing_check','-C','codegen-units=1',
                        '-O','-C','lto=fat',str(src/'lib.rs'),'-L',f'dependency={dep.parent}',
                        '--extern',f'dsig_field={dep}','-o',str(exe)],check=True,env=env)
        subprocess.run([str(exe),str(args.vars)],check=True,env=env)


if __name__=='__main__':
    main()
