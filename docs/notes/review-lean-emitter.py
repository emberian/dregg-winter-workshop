#!/usr/bin/env python3
"""Exercise FpPcsEmit.sh publication and cleanup with private fake tools and cache."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parents[2] / "panzk/lean/PanZk/Zkvm/FpPcsEmit.sh"

with TemporaryDirectory(prefix="fp pcs ") as tmp:
    root = Path(tmp)
    script = root / "PanZk/Zkvm/FpPcsEmit.sh"
    script.parent.mkdir(parents=True)
    shutil.copyfile(source, script)
    cache = root / ".lake/build"
    (cache / "bin").mkdir(parents=True)
    (cache / "bin/panzk-zkvm-emit.rsp").write_text('"/cache/ZkvmEmit.c.o.export"\n')
    warm = cache / "lib/lean/PanZk/Zkvm/Unrelated.olean"
    warm.parent.mkdir(parents=True)
    warm.write_bytes(b"warm")
    tools = root / "bin"
    tools.mkdir()

    def stub(name, body):
        exe = tools / name
        exe.write_text("#!/bin/bash\nset -eu\n" + body)
        exe.chmod(0o700)

    stub("lean", 'echo "$FAKE_ROOT"\n')
    stub("lake", '[ "$CASE" != compile ] || exit 7\n')
    stub("clang", """
        [ "$1" = -o ]
        echo complete > "$2"
        chmod +x "$2"
        case "$CASE" in
          link) exit 8 ;;
          interrupt) kill -TERM "$PPID" ;;
        esac
    """)
    dest = root / "out"
    other = dest / "build.other"
    other.mkdir(parents=True)
    emitter = dest / "emit-fp-pcs"
    emitter.write_bytes(b"prior")
    # An existing open reader must still see the old inode after publication.
    with emitter.open("rb") as reader:
        for case, status in [("compile", 7), ("link", 8), ("interrupt", 143), ("success", 0)]:
            env = dict(os.environ, CASE=case, FAKE_ROOT=tmp, PATH=f"{tools}:/usr/bin:/bin")
            result = subprocess.run(["bash", script, dest], env=env, timeout=10)
            assert result.returncode == status, (case, result.returncode)
            assert set(dest.iterdir()) == {emitter, other} and other.is_dir()
            assert warm.read_bytes() == b"warm"
            assert emitter.read_bytes() == (b"prior" if status else b"complete\n")
            print(case, "passed")
        assert reader.read() == b"prior"
        assert os.access(emitter, os.X_OK)
