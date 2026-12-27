#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rebuild the naming theorem inventory from source and audit its axioms.

Run python3 check.py --bundle names.zip to also save a standalone archive.
Inside the unpacked archive, run python3 check.py. Requires the pinned Lean
toolchain, Lake, Python 3 and git (hash-object needs no checkout).
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE / "lean-toolchain").exists() else HERE.parents[2]
PROJECTS = {"Dsig": "dsig-v2/lean", "PanZk": "panzk/lean", "Dreggference": "dreggference/lean"}
EXTRACT = "ExtractTheorems.lean"


def imports(source):
    # Only parse the import header. Skip nested doc comments, including code samples.
    text = source.decode("utf-8-sig")
    while text:
        text = text.lstrip()
        if text.startswith("/-"):
            depth = 1
            for m in re.finditer(r"/-|-/", text[2:]):
                depth += 1 if m.group() == "/-" else -1
                if not depth:
                    text = text[2 + m.end():]
                    break
            else:
                raise ValueError("unterminated Lean comment")
            continue
        line, _, text = text.partition("\n")
        line = line.split("--")[0].strip()
        if not line or line in ("prelude", "module"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?(\S+)", line)
        if not match:
            if "import " in line:
                raise ValueError(f"unexpected import {line}")
            return
        mod = match[1]
        if mod.split(".")[0] not in {"Init", "Std", "Lean", "Lake"}:
            yield mod


def sources():
    files = {name: (HERE / name).read_bytes() for name in ("check.py", EXTRACT)}
    files["lean-toolchain"] = (ROOT / PROJECTS["Dreggference"] / "lean-toolchain").read_bytes()
    for lib, project in PROJECTS.items():
        config = f'name = "{lib.lower()}"\n\n[[lean_lib]]\nname = "{lib}"\n'
        for dep, path in PROJECTS.items():
            if dep == lib:
                break
            config += f'\n[[require]]\nname = "{dep.lower()}"\npath = "../../{path}"\n'
        files[project + "/lakefile.toml"] = config.encode()
        files[project + "/lean-toolchain"] = files["lean-toolchain"]
    work = list(imports(files[EXTRACT]))
    while work:
        mod = work.pop()
        prefix = PROJECTS[mod.split(".")[0]]
        name = prefix + "/" + mod.replace(".", "/") + ".lean"
        if name in files:
            continue
        files[name] = (ROOT / name).read_bytes()
        work.extend(imports(files[name]))
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                                   for name, data in sorted(files.items())).encode()
    if ROOT == HERE and files["SHA256SUMS"] != (HERE / "SHA256SUMS").read_bytes():
        raise ValueError("bundle differs from its source manifest")
    return files


def verify(directory):
    env = {k: v for k, v in os.environ.items() if k not in
           {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "LAKE_PACKAGES_DIR", "ELAN_TOOLCHAIN"}}
    cwd = directory / PROJECTS["Dreggference"]
    source = (directory / EXTRACT).read_bytes()
    modules = list(imports(source))
    labels = re.findall(r'^  \("(\w+)",', source.decode(), re.M)
    if len(labels) != 83 or len(set(labels)) != len(labels):
        raise ValueError(f"unexpected inventory of {len(labels)} boxes")
    subprocess.run(["lake", "build", *modules], cwd=cwd, env=env, check=True)
    run = subprocess.run(["lake", "env", "lean", "../../" + EXTRACT], cwd=cwd, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = run.stdout
    if (run.returncode or "%%%END" not in out
            or re.findall(r"^% declaration (\w+) ", out, re.M) != labels
            or re.findall(r"^% axioms (\w+) ", out, re.M) != labels
            or f"% boxes {len(labels)} of {len(labels)}" not in out):
        print(out)
        raise SystemExit("theorem extraction failed")
    print(out)
    print(f"Verified {len(labels)} boxes with standard axioms from a clean source build.")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--bundle", type=Path, nargs="?", const=Path("names.zip"))
    options = arg.parse_args()
    files = sources()
    print(f"Collected {len(files)} files including transitive imports", flush=True)
    with tempfile.TemporaryDirectory(prefix="naming-") as tmp:
        dest = Path(tmp)
        archive = dest / "source.zip"
        with zipfile.ZipFile(archive, "w") as out:
            for name, data in sorted(files.items()):
                out.writestr(zipfile.ZipInfo(name), data, zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(archive) as inp:
            inp.extractall(dest / "empty")
        verify(dest / "empty")
        if options.bundle:
            options.bundle.write_bytes(archive.read_bytes())
            print(f"Wrote {options.bundle}")


if __name__ == "__main__":
    main()
