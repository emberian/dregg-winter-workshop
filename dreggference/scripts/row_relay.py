"""Build verifier from the public circuit, or expand one browser proof for relay."""
import json
import os
import subprocess
import sys
from pathlib import Path
from shutil import copy
from tempfile import TemporaryDirectory

from row_program import compile_stages
from row_quotient import code, make_hint, EVM, SCHEDULES


def stage_sources(root, tier):
    scripts = Path(__file__).parent
    test = root/'test'
    test.mkdir()
    (root/'src').mkdir()
    copy(EVM/'foundry.toml', root)
    copy(scripts/'RowContractions.sol.in', test/'RowContractions.sol')
    transcript = (scripts/'RowTranscript.sol.in').read_text()
    (test/'RowTranscript.sol').write_text(transcript.replace('@ROW_DRAWS@', str(SCHEDULES[tier])))
    (test/'RowQuotient.sol').write_text(code())
    return compile_stages(scripts, root)


def deployment(root, tier):
    blocks = stage_sources(root, tier)
    subprocess.run(['forge','build','--offline','--use','0.8.30','-j2'], cwd=root,
                   check=True, stdout=sys.stderr)

    def creation(name):
        return json.loads((root/f'out/RowStages.sol/{name}.json').read_text())['bytecode']['object']
    return dict(opening=creation('RowOpening'), stages=creation('RowStages'),
                blocks=[b.hex() for b in blocks])


def expand(root, tier):
    envelope = root/'envelope'
    envelope.write_bytes(sys.stdin.buffer.read())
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
    return dict(tree=tree.hex(), hint=hint.hex())


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        action = {'build':deployment, 'expand':expand}[sys.argv[1]]
        print(json.dumps(action(Path(directory),sys.argv[2])))
