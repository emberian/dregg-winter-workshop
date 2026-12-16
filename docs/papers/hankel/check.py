"""Standalone reproduction, from the root of the extracted source archive."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

def main():
    root = Path(__file__).resolve().parent
    lean = root / "lean"
    with TemporaryDirectory(prefix="hankel-artifact-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1", DSIG_THREADS="2")
        for name in (root / "modules.txt").read_text().splitlines():
            print("Checking", name, flush=True)
            output = work / (name + ".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            cmd = ["lean", "-j1"]
            if name.startswith("Dsig/Crypto/SmallWood"):
                cmd.append("-DwarningAsError=true")
            subprocess.run(cmd+["-o", output, name + ".lean"], cwd=lean, env=env, check=True)
        vectors = work / "vectors"
        with vectors.open("wb") as stream:
            subprocess.run(["lean","-j1","-DwarningAsError=true","--run","SmallWoodVectors.lean"],
                           cwd=lean, env=env, stdout=stream, check=True)
        subprocess.run([sys.executable,"-B","exit_smallwood.py","--team","--vectors",vectors],
                       cwd=root, check=True, env=env)
        subprocess.run([sys.executable,"-B","hankel_schedule.py"], cwd=root, check=True, env=env)

if __name__ == "__main__":
    main()
