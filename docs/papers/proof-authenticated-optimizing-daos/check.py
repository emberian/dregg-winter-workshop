#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rebuild the PrAOD theorem boxes from source in an empty Lake project.

Run python3 check.py --bundle praod.zip to create a standalone source archive.
Unzip into an empty directory and run python3 check.py there. Requires Python
3.10+, git (hash-object only in the archive) and the pinned Lean toolchain.
Use --deposited in a Git checkout for the original 39 boxes and their sources.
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
DEPOSIT = "06de34318e1054635698cc4879d0959962901ca6"
EXTRACTOR = "ExtractTheorems.lean"
EXPECTED = "theorems.txt"
INVENTORY = "SHA256SUMS"
IMPORT = re.compile(r"^(?:(?:public|meta|private|all)\s+)*import\s+([\w.']+)", re.M)
TARGET = re.compile(r'\("([A-Za-z]+)",\s*`([\w.]+),\s*`([\w.\']+)\)')


def require(ok, why):
    if not ok:
        raise ValueError(why)


def imports(data):
    # Stop at the end of the header. A module mentioned inside a docstring
    # must not pull unrelated projects into the archive.
    depth = 0
    for line in data.decode().splitlines():
        code = ""
        while line:
            if depth:
                match = re.search(r"/-|-/", line)
                if not match:
                    break
                depth += 1 if match.group() == "/-" else -1
                line = line[match.end():]
            else:
                match = re.search(r"/-|--", line)
                if not match:
                    code += line
                    break
                code += line[:match.start()]
                if match.group() == "--":
                    break
                depth = 1
                line = line[match.end():]
        code = code.strip()
        if not code or code in ("module", "prelude"):
            continue
        match = IMPORT.match(code)
        if not match:
            break
        mod = match[1]
        if mod.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}:
            yield mod


def collect(deposited):
    """Read only the import closure. An unpacked archive never consults a checkout."""
    if (HERE / INVENTORY).exists():
        require(not deposited, "The archive already pins its source version")
        files = {}
        for line in (HERE / INVENTORY).read_text().splitlines():
            digest, name = line.split("  ", 1)
            require(not Path(name).is_absolute() and ".." not in Path(name).parts and name not in files, name)
            data = (HERE / name).read_bytes()
            require(hashlib.sha256(data).hexdigest() == digest, f"Changed file {name}")
            files[name] = data
        require(EXPECTED in files and EXTRACTOR in files, "Incomplete archive")
        return files

    root = HERE.parents[2]
    pq = root / "panzk/lean/.lake/packages/pqtlsn"
    bases = {"PanZk": "panzk/lean", "Solana": "panzk/lean", "Dsig": "dsig-v2/lean"}

    def read(path, rev=None):
        if rev or deposited:
            return subprocess.check_output(["git", "show", f"{rev or DEPOSIT}:{path}"], cwd=root)
        return (root / path).read_bytes()

    src = read(HERE.relative_to(root) / EXTRACTOR, "184050c60a" if deposited else None)
    files = {EXTRACTOR: src, "lean-toolchain": read("panzk/lean/lean-toolchain"),
             "check.py": Path(__file__).read_bytes(), "LICENSE": read("LICENSE")}
    if deposited:
        files[EXPECTED] = (HERE / "zolean-theorems.tex").read_bytes()
    todo = list(imports(src))
    libs = set()
    while todo:
        mod = todo.pop()
        lib = mod.split(".")[0]
        name = mod.replace(".", "/") + ".lean"
        if name in files:
            continue
        if lib == "PqTlsn":
            data = (pq / "lean" / name).read_bytes()
        else:
            require(lib in bases, f"Unmapped Lean import {mod}")
            data = read(Path(bases[lib]) / name)
        libs.add(lib)
        files[name] = data
        todo.extend(imports(data))
    if "PqTlsn" in libs:
        for license_name in ("LICENSE-APACHE", "LICENSE-MIT"):
            files["PqTlsn/" + license_name] = (pq / license_name).read_bytes()
    config = 'name = "praod"\n'
    for lib in sorted(libs | {"ExtractTheorems"}):
        config += f'\n[[lean_lib]]\nname = "{lib}"\n'
    files["lakefile.toml"] = config.encode()
    return files


def verify(files, output):
    targets = TARGET.findall(files[EXTRACTOR].decode())
    decls = re.findall(r"^% declaration (\w+) (\S+) (\S+)$", output, re.M)
    labels = [label for label, _, _ in decls]
    require(decls == targets and len(set(labels)) == len(labels) >= 39, "Missing, repeated or changed declaration")
    require(re.findall(r"^\\newcommand\{\\Lean(\w+)\}", output, re.M) == labels, "Invalid box list")
    axioms = re.findall(r"^% axioms (\w+) \[(.*)\]$", output, re.M)
    require([label for label, _ in axioms] == labels, "Missing axiom inventory")
    for label, used in axioms:
        require(set(used.split(", ")) <= {"", "propext", "Classical.choice", "Quot.sound"}, label)
    modules = list(dict.fromkeys(mod for _, mod, _ in decls))
    sources = re.findall(r"^% source panzk/lean/(\S+) ([0-9a-f]{40})$", output, re.M)
    require([p for p, _ in sources] == [m.replace(".", "/") + ".lean" for m in modules], "Wrong source list")
    for path, blob in sources:
        data = files[path]
        require(hashlib.sha1(f"blob {len(data)}\0".encode() + data, usedforsecurity=False).hexdigest() == blob, path)
    require(output.rstrip().endswith(f"% boxes {len(labels)} of {len(labels)} from {len(modules)} modules"), "Incomplete replay")
    if EXPECTED in files:
        require(output.encode() == files[EXPECTED], "Rebuilt theorem boxes differ from the pinned text")
    print(output.splitlines()[-1], flush=True)


def rebuild(files):
    with tempfile.TemporaryDirectory(prefix="praod-") as tmp:
        work = Path(tmp)
        for name, data in files.items():
            if name.endswith(".lean") or name in {"lakefile.toml", "lean-toolchain"}:
                path = work / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_BUILD_DIR", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        env.setdefault("LEAN_NUM_THREADS", "4")
        roots = list(imports(files[EXTRACTOR]))
        print(f"Clean build of {len(files) - 1 - sum(not n.endswith('.lean') for n in files)} Lean imports", flush=True)
        subprocess.run(["lake", "build", *roots], cwd=work, env=env, check=True)
        result = subprocess.run(["lake", "env", "lean", EXTRACTOR], cwd=work, env=env, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout.decode(errors="replace"))
            result.check_returncode()
        output = result.stdout.decode()
        verify(files, output)
        return output.encode()


def bundle(files, path):
    sums = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items()))
    with zipfile.ZipFile(path, "w") as archive:
        for name, data in sorted({**files, INVENTORY: sums.encode()}.items()):
            archive.writestr(zipfile.ZipInfo(name), data, zipfile.ZIP_DEFLATED)
    print(f"Wrote {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", nargs="?", type=Path, const=Path("praod.zip"), metavar="ZIP")
    parser.add_argument("--deposited", action="store_true", help="replay the historical appendix at 06de34318")
    args = parser.parse_args()
    files = collect(args.deposited)
    files[EXPECTED] = rebuild(files)
    if args.bundle:
        bundle(files, args.bundle)


if __name__ == "__main__":
    main()
