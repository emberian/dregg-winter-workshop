"""Build the included transitive Lean closure from source in a temporary directory."""
from pathlib import Path
import os
import subprocess
import tempfile

def check(directory):
    root=Path(directory).resolve()
    tool=(root/'lean-toolchain').read_text().strip()
    with tempfile.TemporaryDirectory(prefix="syndropil-lean-") as stage:
        env=dict(os.environ,LEAN_PATH=stage)
        for mod in (root/'order.txt').read_text().splitlines():
            file=Path(*mod.split('.'))
            out=Path(stage)/file.with_suffix('.olean')
            out.parent.mkdir(parents=True,exist_ok=True)
            print('checking',mod,flush=True)
            subprocess.run(['lean','+'+tool,'-j2','-o',str(out),str(file.with_suffix('.lean'))],
                           cwd=root,env=env,check=True)

if __name__=='__main__':
    check(Path(__file__).resolve().parents[3]/'lean')
