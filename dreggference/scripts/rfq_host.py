"""Atomic host tests with an optional generated PCS vector and an actual Lean vault.

Pass --opening-fixtures DIR to exercise stageLeg with a real opening. The
upstream projection is still primed, so this does not prove the quote.

Run the two-wallet browser exercise for cryptographic proof acceptance.
"""
import argparse
from pathlib import Path
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory

from row_relay import EVM, stage_sources


def opening_sources(root, fixtures):
    from row_quotient import make_hint

    output = root/'test/fixtures'
    output.mkdir()
    vector = {name: (fixtures/f'row-{name}.bin').read_bytes()
              for name in ('tree', 'y', 'fs', 'weights', 'claims')}
    hint = make_hint(vector['tree'], vector['y'], vector['claims'])
    for name in ('tree', 'y', 'fs', 'weights'):
        (output/f'row-{name}.bin').write_bytes(vector[name])
    (output/'row-hint.bin').write_bytes(hint)
    for name in ('RowTree', 'RowFold'):
        copy(EVM/f'artifacts/{name}.bin', root/'artifacts')
    copy(Path(__file__).with_name('RfqOpening.t.sol.in'), root/'test/RfqOpening.t.sol')


def check_host(fixtures=None, profile='Everyday80'):
    if fixtures is not None:
        tag = {'Everyday80': b'JSPER42', 'Standard128': b'JSPQR56'}[profile]
        with (fixtures/'row-proof.bin').open('rb') as proof:
            if proof.read(len(tag)) != tag:
                raise ValueError(f'Expected {profile} vector in {fixtures}')
    with TemporaryDirectory() as directory:
        root = Path(directory)
        stage_sources(root, profile)
        (root/'artifacts').mkdir()
        copy(EVM/'artifacts/DreggFiVault.bin',root/'artifacts')
        copy(EVM/'src/DreggFiTypes.sol',root/'src')
        source = (root/'test/RowStages.sol').read_text()
        program = source.split('bytes32 constant program = 0x',1)[1].split(';',1)[0]
        template = Path(__file__).with_name('RfqHost.t.sol.in').read_text()
        (root/'test/RfqHost.t.sol').write_text(template.replace('@PROGRAM@',program))
        if fixtures is not None:
            opening_sources(root, fixtures)
        run(['forge','test','--offline','--use','0.8.30','-j2',
             '--match-contract','^Rfq(Host|Opening)Test$','-vv'],check=True,cwd=root)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--opening-fixtures', type=Path)
    parser.add_argument('--profile', choices=['Everyday80', 'Standard128'], default='Everyday80')
    args = parser.parse_args()
    check_host(args.opening_fixtures, args.profile)
