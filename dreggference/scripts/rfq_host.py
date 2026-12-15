"""Atomic host tests only. Test-only predecessor and opening, actual Lean vault.

Run the two-wallet browser exercise for cryptographic proof acceptance.
"""
from pathlib import Path
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory

from row_relay import EVM, stage_sources


def check_host():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        stage_sources(root, 'Everyday80')
        (root/'artifacts').mkdir()
        copy(EVM/'artifacts/DreggFiVault.bin',root/'artifacts')
        copy(EVM/'src/DreggFiTypes.sol',root/'src')
        source = (root/'test/RowStages.sol').read_text()
        program = source.split('bytes32 constant program = 0x',1)[1].split(';',1)[0]
        template = Path(__file__).with_name('RfqHost.t.sol.in').read_text()
        (root/'test/RfqHost.t.sol').write_text(template.replace('@PROGRAM@',program))
        run(['forge','test','--offline','--use','0.8.30','-j2',
             '--match-contract','RfqHostTest','-vv'],check=True,cwd=root)


if __name__ == '__main__':
    check_host()
