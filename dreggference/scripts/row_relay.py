"""Build verifier from the public circuit, or expand one browser proof for relay."""
import json
import os
import subprocess
import sys
from pathlib import Path
from shutil import copy
from tempfile import TemporaryDirectory

import row_program
from row_program import compile_stages
from row_quotient import code, make_hint, EVM, SCHEDULES


def stage_sources(root, tier, layers=None):
    scripts = Path(__file__).parent
    test = root/'test'
    test.mkdir()
    (root/'src').mkdir()
    copy(EVM/'foundry.toml', root)
    copy(scripts/'RowContractions.sol.in', test/'RowContractions.sol')
    transcript = (scripts/'RowTranscript.sol.in').read_text()
    (test/'RowTranscript.sol').write_text(transcript.replace('@ROW_DRAWS@', str(SCHEDULES[tier])))
    (test/'RowQuotient.sol').write_text(code())
    if layers is not None:
        return layers.emit(root)[1]
    return compile_stages(scripts, root)


def deployment(root, tier, layers=None, service=False):
    blocks = stage_sources(root, tier, layers)
    if os.environ.get('ROW_PHI_PROVER'):
        assert not service
        from row_phi import emit
        emit(root)
    if os.environ.get('ROW_TOWER'):
        assert not service
        path=root/'test/RowStages.sol'
        src=path.read_text().replace('    address immutable page;', '    address immutable page;\n    address immutable tower;')
        src=src.replace('address pool, RowPhi p) {','address pool, RowPhi p, address fast) {\n        tower=fast;')
        src=src.replace('address pool) {','address pool, address fast) {\n        tower=fast;')
        src=src.replace('page.staticcall(abi.encodePacked(\n            bytes4(keccak256("rowPage()"))',
                        'tower.staticcall(abi.encodePacked(\n            bytes4(keccak256("rowPage()"))')
        assert src.count('tower.staticcall')>=1 and src.count('tower=fast;')==1
        path.write_text(src)
    if os.environ.get('ROW_RESIDENT'):
        assert not service
        path=root/'test/RowStages.sol'
        src=path.read_text()
        k=src.index('    function runPage(')
        src=src[:k]+Path(__file__).with_name('RowResident.sol.in').read_text()+src[k:]
        k=src.index('        require(keccak256(blockData)==expected')
        src=src[:k]+"""        (bytes32 successor,bytes memory tape)=resident(blockData,expected);
"""+src[src.index('        (bool ok,bytes memory out)',k):]
        src=src.replace('blockData[32:],registers','tape,registers').replace(
            'uint16(bytes2(blockData[36:38]))*uint256(40)','uint16(uint256(bytes32(tape))>>208)*uint256(40)')
        path.write_text(src)
    if os.environ.get('ROW_P3_DRIVER'):
        assert not service and not hasattr(layers,'append_key')
        from p3_dot import instrument
        instrument(root/'test/RowStages.sol')
    if service:
        from row_judge import write_judge
        write_judge(root)
        path=root/'test/RowStages.sol'
        pre,body=(Path(__file__).parent/'RowService.sol.in').read_text().split('// ROUTER')
        s=path.read_text().replace('contract RowStages {',pre+'contract RowStages {\n'+body)
        s=s.replace('address pool) {','address pool,address template) {\n        serviceTemplate=template;')
        path.write_text(s)
    subprocess.run(['forge','build','--offline','--use','0.8.30','-j2'], cwd=root,
                   check=True, stdout=sys.stderr)

    def creation(name):
        return json.loads((root/f'out/RowStages.sol/{name}.json').read_text())['bytecode']['object']
    result = dict(opening=creation('RowOpening'), stages=creation('RowStages'),
                  blocks=[b.hex() for b in blocks])
    if os.environ.get('ROW_PHI_PROVER'):
        result['phi']=json.loads((root/'out/RowPhi.sol/RowPhi.json').read_text())['bytecode']['object']
    if service:
        result['judge']=json.loads((root/'out/RowJudge.sol/RowJudge.json').read_text())['bytecode']['object']
    if hasattr(layers,'append_key'):
        result.update(appendKey=layers.append_key.hex(),appendPage=layers.page.hex(),
                      soloKey=layers.solo_key.hex(),soloBlocks=[p.hex() for p in layers.solo_pages])
    return result


def expand(root, tier, layers=None):
    envelope = root/'envelope'
    raw=sys.stdin.buffer.read()
    stream=hasattr(layers,'advice')
    if stream:
        n=int.from_bytes(raw[:4],'big')
        assert n in (0,11680)
        prev,raw=raw[4:4+n],raw[4+n:]
    envelope.write_bytes(raw)
    env = dict(os.environ, ROW_BROWSER_ENVELOPE=str(envelope), ROW_FIXTURES=str(root),
               DREGG_ROW_TIER=tier, DSIG_THREADS='2')
    if 'ROW_TEST_BINARY' in env:
        command = [env['ROW_TEST_BINARY']]
    else:
        command = ['cargo','test','--offline','--locked','-j2','-p','dreggference-wire',
                   '--features','row-lab','--lib','--']
    subprocess.run(command+['evm_joinsplit::tests::browser_row_replay','--ignored','--exact'],
                   cwd=EVM.parents[1], env=env, check=True, stdout=sys.stderr)
    def load(name):
        return (root/f'row-{name}.bin').read_bytes()
    tree = load('tree')
    hint = make_hint(tree,load('y'),load('claims'))
    result = dict(tree=tree.hex(), hint=hint.hex(),fs=load('fs').hex())
    if os.environ.get('ROW_PHI_PROVER'):
        from row_phi import prove
        result['phi']=prove(root,os.environ['ROW_PHI_PROVER']).hex()
    if os.environ.get('ROW_P3_DRIVER'):
        from p3_dot import certificate
        result['dot']=certificate(root)
        if os.getenv('ROW_P3_SWAP'):
            result['swapped']=certificate(root,True)
    if stream:
        layers.chain=bytes.fromhex(sys.argv[3].removeprefix('0x'))
        layers.append_key=bytes.fromhex(sys.argv[4])
        assert len(layers.chain)==len(layers.append_key)==32
        _,y,q,claim=layers.advice(prev,root)
        carry=claim.wire()[:8][::-1]+claim.wire()[8:]
        result.update(answers=y.hex(),quotient=q.hex(),carry=carry.hex())
        if sys.argv[5]=='last':
            point=layers.f.full(claim.x)
            _,adv,_,_=layers.layers.on_point(layers.exe,layers.chain,carry,point)
            result['advice']=adv.hex()
    elif layers is not None:
        chain = bytes.fromhex(sys.argv[3].removeprefix('0x'))
        assert len(chain)==32
        _,advice,initial,extra = layers.prove(os.environ['ROW_LAYER_PROVER'],chain,root)
        result.update(advice=advice.hex(),answerNanos=initial,quotientNanos=extra)
    return result


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        cmd = sys.argv[1]
        if os.environ.get('ROW_TOWER'):
            from functools import partial
            row_program.program_blocks=partial(row_program.program_blocks,tower=True)
        if os.environ.get('ROW_REDUCE'):
            import row_pointer_opt
            import row_word_opt
            row_program.pointer=lambda:row_pointer_opt.pointer(row_program)
            row_program.word=row_word_opt.word
        layers = None
        if cmd=='build-service':
            print(json.dumps(deployment(root=Path(directory),tier=sys.argv[2],service=True)))
            sys.exit(0)
        if cmd.endswith('-stream'):
            from row_stream import Stream
            layers = Stream.browser(os.environ['ROW_LAYER_PROVER'],os.environ['ROW_PAIR_PROVER'])
            cmd = cmd.removesuffix('-stream')
        elif cmd.endswith('-layers'):
            from row_layers import Layers
            layers = Layers.new()
            cmd = cmd.removesuffix('-layers')
        action = {'build':deployment, 'expand':expand}[cmd]
        print(json.dumps(action(Path(directory),sys.argv[2],layers)))
