#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Compare local packages and their direct dependencies with tracked Cargo locks in Git.

By default every active lock is strict. --root-only isolates the workspace.
--pre-push always checks the root strictly and distinguishes new standalone
errors from inherited ones using the first parent. A shallow mirror without
that object reports standalone errors as "parent unavailable" warnings.

This is a consistency check, not a resolver. It follows local paths and their
features across workspace boundaries. It cannot check registry manifests,
patch resolution, checksums or the contents of an external checkout.
"""
import argparse
from collections import defaultdict
from fnmatch import fnmatchcase
from io import BytesIO
import os
import posixpath as path
import re
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:
    sys.exit("lockcheck: Python 3.11 or newer with tomllib is required")


def git(*args, data=None):
    # Even a partial clone must not fetch a missing object on demand.
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
    if data is None:
        return subprocess.check_output(["git", *args], env=env)
    # This file also runs alone under python -I in a bare checkout. As in
    # registries.batch_blobs, never pipe a list of IDs against a pipe of blobs.
    with tempfile.TemporaryFile() as request:
        request.write(data)
        request.seek(0)
        return subprocess.check_output(["git", *args], stdin=request, env=env)


def files(rev, root_only):
    """One tree walk and a batch of blobs, also from a subdirectory or a bare repo."""
    paths = {}
    for row in git("ls-tree", "--full-tree", "-rz", rev).split(b"\0"):
        if row:
            meta, name = row.split(b"\t", 1)
            name = os.fsdecode(name)
            base = path.basename(name)
            if base == "Cargo.toml" or (base == "Cargo.lock" and (not root_only or name == base)):
                paths[name] = meta.split()[2]
    stream = BytesIO(git("cat-file", "--batch", data=b"".join(i + b"\n" for i in paths.values())))
    for name, oid in paths.items():
        head = stream.readline().split()
        if len(head) != 3 or head[:2] != [oid, b"blob"]:
            raise ValueError(f"{name}: cannot read blob {oid.decode()}")
        blob = stream.read(int(head[2]))
        if stream.read(1) != b"\n":
            raise ValueError(f"{name}: incomplete blob")
        yield name, blob


def satisfies(version, requirement):
    """Cargo comparators. A plain 1.2.3 is ^1.2.3. Only =1.2.3 pins all three."""
    def parts(v):
        core, _, pre = v.split("+")[0].partition("-")
        # Numeric prerelease fields sort before text, releases after both.
        suffix = tuple((0, int(s)) if s.isdigit() else (1, s) for s in pre.split(".")) if pre else ((2,),)
        return tuple(int(n) for n in core.split(".") if n not in ("x", "X", "*")), suffix

    actual, suffix = parts(version)
    allow_pre = suffix == ((2,),)
    for clause in requirement.split(","):
        match = re.fullmatch(r"\s*(>=|<=|[=~^<>]?)\s*(\S+)\s*", clause)
        if not match:
            raise ValueError(f"invalid Cargo requirement {requirement!r}")
        op, text = match.groups()
        base, pre = parts(text)
        n = len(base)
        if not n:
            continue
        if pre != ((2,),) and base == actual:
            allow_pre = True
        if not op:
            op = "=" if text.endswith(("*", "x", "X")) and n < 3 else "^"
        left, right = (actual[:n], suffix), (base, pre)
        if op in ("^", "~"):
            # Caret fixes through the first nonzero component, tilde through minor.
            fixed = min(2, n) if op == "~" else next((i + 1 for i, x in enumerate(base) if x), n)
            if actual[:fixed] != base[:fixed] or left < right:
                return False
        elif not {"=": left == right, "<": left < right, "<=": left <= right,
                  ">": left > right, ">=": left >= right}[op]:
            return False
    return allow_pre


def at(directory, name):
    return path.normpath(path.join(directory, name))


def matches(directory, root, patterns):
    # Cargo's * in a member path cannot span directories.
    components = path.relpath(directory, root).split("/")
    for pattern in patterns:
        parts = path.normpath(pattern).split("/")
        if len(parts) == len(components) and all(fnmatchcase(d, p) for d, p in zip(components, parts)):
            return True
    return False


def owner(directory, manifests):
    explicit = manifests[directory].get("package", {}).get("workspace")
    if explicit:
        return at(directory, explicit)
    parent = directory
    while True:
        if "workspace" in manifests.get(parent, {}):
            ws = manifests[parent]["workspace"]
            return directory if matches(directory, parent, ws.get("exclude", [])) else parent
        if parent == ".":
            return directory
        parent = path.dirname(parent) or "."


def dependencies(directory, manifests, member):
    t = manifests[directory]
    for section in (t, *t.get("target", {}).values()):
        for kind in ("dependencies", "build-dependencies", "dev-dependencies"):
            if kind == "dev-dependencies" and not member:
                continue
            for alias, spec in section.get(kind, {}).items():
                base = directory
                extra = {}
                if isinstance(spec, dict) and spec.get("workspace"):
                    base, extra = owner(directory, manifests), spec
                    spec = manifests[base]["workspace"]["dependencies"][alias]
                dep = {"version": spec} if isinstance(spec, str) else dict(spec)
                if "path" in dep:
                    dep["path"] = at(base, dep["path"])
                dep["features"] = set(dep.get("features", [])) | set(extra.get("features", []))
                if extra.get("default-features", dep.get("default-features", True)):
                    dep["features"].add("default")
                dep["optional"] = extra.get("optional", dep.get("optional", False))
                yield alias, dep


def features(t, requested):
    """Expand local features, including weak forwarding (a?/b does not enable a)."""
    enabled, forward = set(), defaultdict(set)
    todo = list(requested)
    while todo:
        item = todo.pop()
        if "/" in item:
            alias, feature = item.split("/", 1)
            forward[alias.rstrip("?")].add(feature)
            if not alias.endswith("?"):
                todo.append("dep:" + alias)
        elif item not in enabled:
            enabled.add(item)
            todo.extend(t.get("features", {}).get(item, []))
    return enabled, forward


def graph(root, manifests, notes, errors):
    """Members resolve all features. Other packages resolve features requested by incoming paths."""
    ws = manifests[root].get("workspace", {})
    members = {root} if "package" in manifests[root] else set()
    for pattern in ws.get("members", []):
        found = {d for d in manifests if matches(d, root, [pattern])}
        if not found:
            errors.add(f"no manifest for workspace member {pattern}")
        members.update(d for d in found if not matches(d, root, ws.get("exclude", [])))
    requested, edges = defaultdict(set), {}
    todo = set(members)
    while todo:
        d = todo.pop()
        member = d in members
        t = manifests[d]
        enabled, forward = features(t, t.get("features", {}) if member else requested[d])
        edges[d] = []
        for alias, dep in dependencies(d, manifests, member):
            if dep["optional"] and not member and alias not in enabled and "dep:" + alias not in enabled:
                continue
            name = dep.get("package", alias)
            edges[d].append((name, dep))
            if "path" not in dep:
                continue
            child = dep["path"]
            if child not in manifests:
                # docs/notes/faest-applications.md gives the separate checkout.
                if (d == "dreggference/research/faest" and name == "faest"
                        and child == at(d, "adaptor-faest/faest-rs")
                        and "adaptor-faest/faest-rs" in t["workspace"].get("exclude", [])):
                    notes.add(f"{child}: external manifest not looked at")
                    continue
                errors.add(f"{d}: {name} missing {at(child, 'Cargo.toml')}")
                continue
            if manifests[child]["package"]["name"] != name:
                errors.add(f"{d}: expected {name} at {child}")
                continue
            if owner(child, manifests) == root and child not in members:
                members.add(child)  # automatic in-workspace path member
                todo.add(child)
            needed = dep["features"] | forward[alias]
            if child not in edges or not needed <= requested[child]:
                requested[child].update(needed)
                todo.add(child)
    return edges


def package_version(d, manifests):
    version = manifests[d]["package"].get("version", "0.0.0")
    if isinstance(version, dict) and version.get("workspace"):
        return manifests[owner(d, manifests)]["workspace"]["package"]["version"]
    return version


def accepts(p, dep, manifests):
    if "path" in dep:
        child = dep["path"]
        if "source" in p or child in manifests and p["version"] != package_version(child, manifests):
            return False
    if "git" in dep and re.fullmatch("[0-9a-f]{40}", dep.get("rev", "")):
        if not p.get("source", "").endswith("#" + dep["rev"]):
            return False
    return "version" not in dep or satisfies(p["version"], dep["version"])


def check_lock(root, manifests, lock, notes):
    packages = defaultdict(list)
    for p in lock["package"]:
        packages[p["name"]].append(p)
    errors = set()
    edges = graph(root, manifests, notes, errors)
    yield from errors
    local = set()
    for d, deps in edges.items():
        name = manifests[d]["package"]["name"]
        version = package_version(d, manifests)
        local.add((name, version))
        where = f"{name} ({at(d, 'Cargo.toml')})"
        entries = [p for p in packages[name] if "source" not in p]
        exact = [p for p in entries if p["version"] == version]
        if len(exact) != 1:
            yield f"{where}: expected one local {version}, locked {[p['version'] for p in entries]}"
            continue

        # Resolve each edge against *its own* lock reference. An unrelated copy
        # of the right version elsewhere in the lock does not satisfy it.
        have = defaultdict(dict)
        for ref in exact[0].get("dependencies", []):
            key, *fields = ref.split(" ", 2)
            found = [p for p in packages[key] if (not fields or fields[0] == p["version"])
                     and (len(fields) < 2 or fields[1] == "(" + p.get("source", "").split("#")[0] + ")")]
            if len(found) != 1:
                yield f"{where}: unresolved or ambiguous lock reference {ref}"
            else:
                have[key][ref] = found[0]
        used = set()
        for key, dep in deps:
            if not have[key]:
                yield f"{where}: missing in lock: {key}"
                continue
            matching = {ref for ref, p in have[key].items() if accepts(p, dep, manifests)}
            if not matching:
                want = dep.get("version") or dep.get("rev") or dep.get("path")
                yield f"{where}: {key} requires {want}, locked {[p['version'] for p in have[key].values()]}"
            used.update(matching)
            if "path" in dep and dep["path"] not in manifests:
                # A separate checkout still needs an unambiguous path entry.
                local.update((key, have[key][ref]["version"]) for ref in matching)
        for key, entries in have.items():
            for ref in entries.keys() - used:
                yield f"{where}: unexpected in lock: {ref}"

    for group in packages.values():
        for p in group:
            if "source" not in p and (p["name"], p["version"]) not in local:
                yield f"unexpected local package {p['name']} {p['version']}"


def inspect(rev, root_only=False):
    manifests, locks, notes = {}, {}, set()
    for name, blob in files(rev, root_only):
        d = path.dirname(name) or "."
        if name.endswith(".toml"):
            try:
                manifests[d] = tomllib.loads(blob.decode())
            except ValueError as e:
                raise ValueError(f"{name}: {e}") from e
        else:
            locks[d] = blob
    if "." not in manifests or "." not in locks:
        raise ValueError("expected Cargo.toml and Cargo.lock at the root")

    faults, active, inactive = set(), [], []
    for d, blob in locks.items():
        lock = at(d, "Cargo.lock")
        if d not in manifests or owner(d, manifests) != d:
            inactive.append(lock)
            continue
        active.append(lock)
        try:
            data = tomllib.loads(blob.decode())
            faults.update((lock, error) for error in check_lock(d, manifests, data, notes))
        except (ValueError, KeyError, TypeError, AttributeError) as e:
            faults.add((lock, f"invalid manifest or lock: {e}"))
    if not root_only:
        for d, t in manifests.items():
            if "workspace" in t and d not in locks:
                notes.add(f"{d}: no tracked standalone Cargo.lock")
    if inactive:
        notes.add("inactive (no sibling manifest or owned by another workspace): " + ", ".join(inactive))
    return faults, active, notes


def check(rev, args):
    oid = git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").decode().strip()
    faults, active, notes = inspect(oid, args.root_only)
    errors = faults.copy()
    standalone = {f for f in faults if f[0] != "Cargo.lock"}
    if args.pre_push and standalone:
        header = git("cat-file", "commit", oid).split(b"\n\n", 1)[0]
        parent = re.search(rb"^parent ([0-9a-f]+)$", header, re.M)
        if parent:
            first = parent[1].decode()
            if git("cat-file", "--batch-check", data=parent[1] + b"\n").endswith(b" missing\n"):
                reason, known = "parent unavailable", standalone
            else:
                reason, known = "inherited", standalone & inspect(first)[0]
            for lock, error in known:
                notes.add(f"{reason} ({first[:12]}): {lock}: {error}")
                errors.remove((lock, error))

    for lock, error in sorted(errors):
        print(f"{lock}: {error}")
    for note in sorted(notes):
        print(f"lockcheck: {note}")
    if args.verbose:
        for lock in active:
            print(f"lockcheck: checked {lock}")
    print(f"lockcheck {oid[:12]}: {len(active)} active locks, {len(faults)} findings, {len(errors)} blocking")
    return bool(errors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--root-only", action="store_true")
    mode.add_argument("--pre-push", action="store_true")
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("commits", nargs="*", default=["HEAD"])
    args = parser.parse_args()
    failed = False
    for rev in args.commits:
        try:
            failed |= check(rev, args)
        except (OSError, ValueError, subprocess.CalledProcessError) as e:
            print(f"lockcheck: cannot check {rev}: {e}", file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
