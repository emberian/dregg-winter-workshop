"""Run the opt-in local browser + Osaka tests with isolated warm helper builds.

Provide a matching dsig-binfield rlib for the algebraic variants. Playwright,
WASM and ROW_TEST_BINARY resolution are the same as evm-check.mjs --settle.
"""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import row_accumulate
import row_layer_check

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=['layers','stream','service','direct'])
    cli.add_argument('--rlib',type=Path)
    cli.add_argument('--join',action='store_true',help='verify the last five terms early, share Y in the last call')
    cli.add_argument('--resident',action='store_true')
    cli.add_argument('--tower',type=Path)
    cli.add_argument('--reduce',action='store_true')
    cli.add_argument('--phi',action='store_true')
    cli.add_argument('--rfq',action='store_true')
    cli.add_argument('--standard128',action='store_true')
    cli.add_argument('--byte-dir',type=Path)
    args=cli.parse_args()
    if args.join and not args.phi:
        cli.error('--join requires --phi')
    if (args.rfq or args.phi or args.reduce or args.tower or args.resident) and args.mode=='service':
        cli.error('the conditional service requires the normal solo verifier')
    if (args.phi or args.mode in ('layers','stream')) and not args.rlib:
        cli.error('provide --rlib with the warm binary field implementation')
    env=dict(os.environ,DSIG_THREADS='2',CARGO_BUILD_JOBS='2',LEAN_NUM_THREADS='2')
    # Do not let a previous shell experiment change the selected route.
    for key in ('ROW_JOIN_PHI','ROW_RESIDENT','ROW_TOWER','ROW_REDUCE','ROW_BYTE_DIR',
                'ROW_PHI_PROVER','ROW_LAYER_PROVER','ROW_PAIR_PROVER'):
        env.pop(key,None)
    if args.join:
        env['ROW_JOIN_PHI']='1'
    if args.resident:
        env['ROW_RESIDENT']='1'
    if args.tower:
        env['ROW_TOWER']=str(args.tower.resolve())
    if args.reduce:
        env['ROW_REDUCE']='1'
    if args.byte_dir:
        env['ROW_BYTE_DIR']=str(args.byte_dir.resolve())
    with TemporaryDirectory() as directory:
        root=Path(directory)
        if args.phi:
            import row_phi
            env['ROW_PHI_PROVER']=str(row_phi.compile_prover(root,args.rlib.resolve()))
        if args.mode in ('layers','stream'):
            env['ROW_LAYER_PROVER']=str(row_layer_check.compile_prover(root,args.rlib.resolve()))
        if args.mode=='stream':
            env['ROW_PAIR_PROVER']=str(row_accumulate.compile_prover(root,args.rlib.resolve()))
        cmd=['node','scripts/evm-check.mjs','--rfq' if args.rfq else '--settle']
        if args.mode!='direct':
            cmd.append('--'+args.mode)
        if args.standard128:
            cmd.append('--standard128')
        subprocess.run(cmd,cwd=Path(__file__).resolve().parents[1]/'web',env=env,check=True)
