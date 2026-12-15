"""Compare the same native proof with direct and single-curve public map checks.

Only local replay contracts are deployed. This test has no vault authority.
Use --negative to exercise altered claims and recomputed quotients.
"""
import argparse
import json
from pathlib import Path
from shutil import copy
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

import row_program as ir
from row_layers import Layers, HERE
from row_quotient import EVM, SCHEDULES, code, make_hint
from row_osaka import Relay, calldata, continuation, local_verifier, verifier_front


def build(root,profile,model):
    test = root/'test'
    test.mkdir(parents=True)
    (root/'src').mkdir()
    copy(EVM/'foundry.toml',root)
    copy(HERE/'RowContractions.sol.in',test/'RowContractions.sol')
    transcript=(HERE/'RowTranscript.sol.in').read_text()
    (test/'RowTranscript.sol').write_text(transcript.replace('@ROW_DRAWS@',str(SCHEDULES[profile])))
    (test/'RowQuotient.sol').write_text(code())
    if model:
        chain,blocks=model.emit(root)
    else:
        chain=None
        blocks=ir.compile_stages(HERE,root)
    subprocess.run(['forge','build','--offline','--use','0.8.30','-j2','--silent'],cwd=root,check=True)
    products = sum(sum(p[40+i*5]>>7 for i in range(int.from_bytes(p[34:36],'big'))) for p in blocks)
    print('live products, pages, program bytes:', products,len(blocks),sum(map(len,blocks)),flush=True)
    return chain,blocks


def replay(verifier,model,blocks,child,prefix,advice,negative=False):
    rpc,send,target,arithmetic,deploy=verifier
    relay=Relay(rpc,send,target)
    def load(name):
        return (child/f'row-{name}.bin').read_bytes()

    if model:
        first=calldata('prepareLayers(bytes,bytes,bytes)',prefix,blocks[0],advice)
    else:
        first=calldata('prepare(bytes,bytes)',prefix,blocks[0])
    state=continuation(relay.advance(first))
    for i,page in enumerate(blocks[1:],1):
        data=calldata('step(bytes,bytes)',state,page)
        if negative and i==len(blocks)-1:
            try:
                rpc('eth_call', {'to':target,'data':'0x'+data.hex()},'latest')
            except ValueError as err:
                if 'layer polynomial' in str(err):
                    return
                raise
            raise AssertionError('polynomial mismatch not refused')
        state=continuation(relay.advance(data))
    assert not negative
    pending=load('bind')
    slots=b''.join(pending[i+8:i+48] for i in range(1032,len(pending)-2560,240))
    compact=pending[:1032]+slots+pending[-2560:]
    tree=load('tree')
    # The relay compares all 578 native weights, the residual, and the suffix
    # transcript before checking the full ordinary terminal on the EVM.
    hint=make_hint(tree,load('y'),load('claims'))
    relay.finish(arithmetic,state,load('proof'),tree,load,compact,hint)
    print(json.dumps(dict(input=child.name,curve=bool(model),verified=True,settled=False,
                          gas=relay.gas,calldata=relay.sizes,totalGas=sum(relay.gas),
                          totalBytes=sum(relay.sizes),deployment=deploy)),flush=True)
    return relay.gas


def dependency_dir(lib):
    # Accept target/<profile>/*.rlib and target/<profile>/deps/*-hash.rlib.
    return lib.parent if lib.parent.name == 'deps' else lib.parent / 'deps'


def compile_prover(root,lib):
    exe=root/'layers'
    deps=dependency_dir(lib)
    subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1','-L',f'dependency={deps}',
                    '--extern',f'dsig_binfield={lib}',HERE/'row_layer_prover.rs','-o',exe],check=True)
    return exe


def run(root,exe,profile,fixtures,negative):
    for child in fixtures:
        tag=(child/'row-proof.bin').read_bytes()[:8]
        verifier_front(profile, tag)
    baseline=[]
    for mode in ('direct','curve'):
        directory = root/mode
        model=Layers.new() if mode=='curve' else None
        chain,blocks=build(directory,profile,model)
        with local_verifier(directory,EVM,profile) as verifier:
            for j,child in enumerate(fixtures):
                if not model:
                    prefix=(child/'row-statement.bin').read_bytes()[89:441]+(child/'row-proof.bin').read_bytes()[:23392]
                    baseline.append(replay(verifier,model,blocks,child,prefix,None))
                    continue
                t0=perf_counter()
                prefix,adv,first,extra=model.prove(exe,chain,child)
                print('degrees, advice bytes, base ns, additional ns, full helper ms:',
                      model.degrees,len(adv),first,extra,round((perf_counter()-t0)*1000,2),flush=True)
                gas=replay(verifier,model,blocks,child,prefix,adv)
                print('savings',sum(baseline[j])-sum(gas),'gas',flush=True)
                if negative and j==0:
                    _,fake,_,_=model.prove(exe,chain,child,forged=True)
                    for bad in (bytes([adv[0]^1])+adv[1:],adv[:-1]+bytes([adv[-1]^1]),fake):
                        replay(verifier,model,blocks,child,prefix,bad,True)
                    print('Refused changed answer, changed quotient and false answer with fresh quotient',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures',type=Path,nargs='+')
    parser.add_argument('--profile',choices=SCHEDULES,default='Everyday80')
    parser.add_argument('--rlib',type=Path,required=True)
    parser.add_argument('--negative',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        run(root,compile_prover(root,args.rlib.resolve()),args.profile,args.fixtures,args.negative)


if __name__=='__main__':
    main()
