#!/usr/bin/env python3
"""Spec-lock, Lean anti-cheat and protected-constructions gate.

    python3 scripts/check_lean_spec_lock.py --check              # the source gates; needs no build
    python3 scripts/check_lean_spec_lock.py --known              # of those, only the files of known findings and their ceilings
    python3 scripts/check_lean_spec_lock.py --lock <relpath>...  # record/refresh a spec hash
    python3 scripts/check_lean_spec_lock.py --built <pkg>        # every gate below that names this package (built tree)
    python3 scripts/check_lean_spec_lock.py --axioms [<root>...] # #print-axioms gate (built trees)
    python3 scripts/check_lean_spec_lock.py --artifacts [<pkg>.] # MetaM kernel-type artifact->semantics gate (built trees)
    python3 scripts/check_lean_spec_lock.py --self-test          # negative-probe self-test of MetaM ArtifactGate
    python3 scripts/check_lean_spec_lock.py --kats [<exe>...]    # compiled known-answer checks
    python3 scripts/check_lean_spec_lock.py --statements [<pkg>...]  # hollow-statement audit (built trees)
    python3 scripts/check_lean_spec_lock.py --tighten            # drop baseline slack that vanished
    python3 scripts/check_lean_spec_lock.py --assumptions-table  # print what Solana² assumes
    python3 scripts/check_lean_spec_lock.py --write-assumptions-table  # write it to docs/mainnet-evaluation/what-solana-squared-assumes.md
    python3 scripts/check_lean_spec_lock.py --trust-table        # print what compiled Lean trusts of Rust
    python3 scripts/check_lean_spec_lock.py --write-trust-table  # write it to docs/notes/compiled-lean-trust.md

State lives in scripts/lean_spec_locks.json:

* ``spec_locks``: relpath -> SHA-256 of a Lean spec file. A spec is the statement the proofs and the
  Rust are held to; changing it is a decision, so the check fails until someone re-runs ``--lock``
  for that file on purpose.
* ``anticheat``: the proof directories scanned, the forbidden tokens, and the baseline exceptions
  as ``{file, token, max, reason}``. A file may hold at most ``max`` occurrences of ``token``; any
  other occurrence anywhere fails. Comments and string literals are stripped first, so prose that
  says "no sorry" is not a hit. ``admit`` is counted where a tactic stands, since it is also a good name
  for a rule or a hypothesis. Exceptions are added by hand with a reason, never by this script;
  ``--tighten`` only lowers ``max`` (or drops an entry) when occurrences went away.
  ``@[extern]`` is counted (against ``max``) only on a declaration with a Lean body, where the proofs
  see the body and compiled code runs the C, and for ``attribute [extern ...]``.
* ``extern_interfaces``: per compiled module (Lean code that ``lean-c-link`` compiles to C and Rust
  calls), the exact list of the operations Rust supplies to it, each ``{lean, symbol, rust, member,
  model, meaning}``: the bodiless ``opaque``, its C symbol, the ``#[no_mangle]`` Rust function that
  supplies it (``<repo path>::<fn>``, ``null`` while no crate links the module), the class member it
  implements, the model instance whose member gives its meaning (the theorems are proved there,
  ``null`` if none) and one line of what it must compute. An ``@[extern "s"] opaque n`` with no
  ``:=`` passes iff ``(n, s)`` is listed for its file; there are no counts. ``--check`` also fails
  on a stale entry, a Rust function, build script, class member or model instance that is not where
  the entry says, a ``leaves_to_rust`` quotation no longer in its source, and a trust table on disk
  that differs from the one these lists generate (``--write-trust-table``).
* ``protected_constructions``: research constructions that must stay on disk (review 2026-12-08
  section 7). Each entry is a non-empty file and, for a Rust module, is declared with ``mod`` in its
  crate root, so a file that is present but no longer compiled also fails. An entry may carry
  ``module_declaration: "pending"`` only while a restored module awaits its crate-root wiring lane;
  that explicit marker degrades the check to file existence/non-emptiness for that one file.
* ``axiom_roots``: Lean packages and root modules for ``--axioms`` (``X.+`` is every module under ``X``,
  for a library without a module that imports the rest). A public root with a matching statement
  glob also checks that entire library, including modules outside the public imports. That mode needs built
  ``.olean`` files, so it is separate from ``--check``; it runs
  ``scripts/lean_axiom_gate/AxiomGate.lean`` and fails if any theorem under the root depends on an
  axiom outside ``propext``, ``Classical.choice``, ``Quot.sound``.
* ``statement_roots``: Lean packages, the arguments ``olean-audit`` (dsig-v2/lean/OleanAudit.lean)
  gets there, and the file of known findings. ``--statements`` runs the auditor's self-test, then
  fails on a finding whose rule and declaration are not in that file: a theorem that restates its
  premise, allows "or some collision exists", assumes a predicate nothing establishes, and so on.
  A line of the file is the rule, the declaration, and why it is there, which begins with a word of ``WHYS``: whoever
  adds one has read the statement and says what it is. ``--check`` holds the lines to that, counts them by that word, and
  holds five of the counts to the entry's numbers (``CEILINGS``): ``unread``, those from before there was a third column;
  ``max_to_prove``, premises that a theorem of ours has to give; ``max_vacuous``; and ``max_trust`` and ``max_cited``, what is assumed. More is red, and so is less until
  ``--tighten``, which only lowers, has written the smaller number. ``--known`` asks this alone, in a moment. ``--statements --write-known`` rewrites the files and keeps the reasons; a new line is ``unread``, which is red until somebody read it.
* ``named_assumptions``: what Solana² assumes, by ID: ``{kind, title, says, behind}`` and, where something other than a premise
  of a theorem carries it, ``also``. A ``trust`` or ``cited`` line of a file of known findings names the ones it needs,
  ``trust [<ID>]: <what>`` or ``trust [<ID>, <ID>]: <what>``, and counts against ``max_trust`` or ``max_cited``.
* ``premise_structures``: the structures in which the statements about the vault keep what they take for granted. Each field has
  its reason in the words of ``WHYS``; a field that the source has and the list has not is red, for it is a new assumption.
* ``unreported_premises``: predicates that a theorem assumes and the audit does not report, because some other theorem concludes
  them under premises that do not hold of the real thing: the declaration, the file that defines it, and its reason. A reader found each.
  These lists generate ``docs/mainnet-evaluation/what-solana-squared-assumes.md``, which ``--check`` and ``--known`` compare. After taking out a line run
  ``--tighten``: it lowers the ceilings, drops a name that nothing uses any more, and writes the page.
* ``kat_exes``: Lean executables that run the known-answer and falsifier checks compiled (they are
  not theorems; as ``#guard`` they cost the build minutes of interpreter time). ``--kats`` runs
  ``lake exe <exe>`` in each package and fails on a nonzero exit.
* ``artifact_theorems``: theorems whose type must speak of the emitted artifact and of its specification;
  ``--artifacts`` reads the type in the built package (``scripts/lean_artifact_gate/ArtifactGate.lean``).

``--built <pkg>`` runs all of these but the known answers (more than half an hour) for one package. It is the step
``read:<pkg>`` of ``scripts/hbox_verdict.sh``, which a whole-tree verdict and the follower of ``scripts/check.py`` run
after the project's build. A gate that finds nothing to read fails there. ``--check`` only looks whether the lists name packages and modules that exist, and says so.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
STATE = REPO / "scripts" / "lean_spec_locks.json"
AXIOM_GATE = REPO / "scripts" / "lean_axiom_gate" / "AxiomGate.lean"
ARTIFACT_GATE = REPO / "scripts" / "lean_artifact_gate" / "ArtifactGate.lean"
SKIP_DIRS = {".lake", "build", "lake-packages", ".git"}


def find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    return None


def load_state() -> dict:
    with STATE.open(encoding="utf-8") as f:
        return json.load(f)


def save_state(state: dict) -> None:
    """Indented JSON, each `extern_interfaces` operation on one line (adding one is a one-line edit)."""
    one_line: dict[str, str] = {}
    shaped = json.loads(json.dumps(state))
    for mod in shaped.get("extern_interfaces", {}).values():
        for k, op in enumerate(mod["ops"]):
            key = f"@op{len(one_line)}@"
            one_line[f'"{key}"'] = json.dumps(op)
            mod["ops"][k] = key
    text = json.dumps(shaped, indent=2, sort_keys=False)
    for key, op in one_line.items():
        text = text.replace(key, op, 1)
    STATE.write_text(text + "\n", encoding="utf-8")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel(path: Path) -> str:
    return path.resolve().relative_to(REPO).as_posix()


# ---------------------------------------------------------------- spec locks


def check_spec_locks(state: dict) -> list[str]:
    errors = []
    for relpath, want in sorted(state["spec_locks"].items()):
        p = REPO / relpath
        if not p.is_file():
            errors.append(f"spec-lock: {relpath} is locked but missing")
            continue
        have = sha256_of(p)
        if have != want:
            errors.append(
                f"spec-lock: {relpath} changed (locked {want[:16]}..., now {have[:16]}...); "
                f"if the spec change is intended, re-lock it: --lock {relpath}"
            )
    return errors


def do_lock(state: dict, paths: list[str]) -> int:
    for raw in paths:
        p = (Path.cwd() / raw) if not Path(raw).is_absolute() else Path(raw)
        if not p.is_file():
            p = REPO / raw
        if not p.is_file() or p.suffix != ".lean":
            print(f"--lock: {raw} is not a Lean file", file=sys.stderr)
            return 2
        r = rel(p)
        old = state["spec_locks"].get(r)
        new = sha256_of(p)
        state["spec_locks"][r] = new
        print(f"locked {r} {new}" + ("" if old in (None, new) else f" (was {old})"))
    state["spec_locks"] = dict(sorted(state["spec_locks"].items()))
    save_state(state)
    return 0


# ---------------------------------------------------------------- anti-cheat scan


def strip_lean(src: str) -> str:
    """Blank out comments (``--``, nested ``/- -/`` incl. doc comments) and string literals,
    keeping newlines so line numbers survive."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        c = src[i]
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\\":
                    j += 1
                if j < n and src[j] == "\n":
                    out.append("\n")
                j += 1
            out.append('""')
            i = j + 1
            continue
        if c == "'" and i + 2 < n and src[i + 2] == "'":  # char literal such as '"'
            out.append("' '")
            i += 3
            continue
        out.append(c)
        i += 1
    return "".join(out)


def token_regex(tokens: list[str]) -> re.Pattern[str]:
    words = [re.escape(t) for t in tokens if not t.startswith("@[")]
    attrs = [re.escape(t[2:].rstrip("]")) for t in tokens if t.startswith("@[")]
    parts = []
    if words:
        parts.append(r"(?<![\w.'])(?P<w>" + "|".join(words) + r")(?![\w'])")
    if attrs:
        # `@[extern "x"]`, `@[inline, extern "x"]`, ...
        parts.append(r"@\[[^\]]*?(?<![\w.])(?P<a>" + "|".join(attrs) + r")(?![\w'])")
    return re.compile("|".join(parts))


DECL_RX = re.compile(
    r"\s*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(opaque|def|theorem|lemma|abbrev|instance|axiom|structure|inductive|class|example)\b\s*([^\s:({\[]*)"
)
EXTERN_SYM_RX = re.compile(r'@\[[^\]]*?(?<![\w.])extern\b[^"\]]*"([^"]*)"')
ATTRIBUTE_EXTERN_RX = re.compile(r"(?<![\w.])attribute\s*\[[^\]]*?(?<![\w.])extern(?![\w'])")


def line_of(text: str, i: int) -> int:
    return text.count("\n", 0, i) + 1


def block_end(text: str, i: int) -> int:
    """The end of the command that continues at ``i``: the next line starting in column 0."""
    m = re.compile(r"\n(?=\S)").search(text, i)
    return m.start() if m else len(text)


def attr_end(text: str, i: int) -> int:
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "[":
            depth += 1
        elif text[j] == "]":
            depth -= 1
            if depth == 0:
                return j + 1
    return len(text)


def extern_site(raw: str, text: str, at: int) -> dict:
    """The `@[... extern "s" ...]` whose `@[` is at ``at`` in the stripped ``text``: its line, its
    symbol (read from ``raw``, where string literals survive) and the declaration it attributes."""
    line = line_of(text, at)
    raw_from = sum(len(s) for s in raw.splitlines(keepends=True)[: line - 1])
    sm = EXTERN_SYM_RX.search(raw, raw_from, raw_from + 2000)
    j = attr_end(text, at)
    while True:
        k = len(text) - len(text[j:].lstrip())
        if text.startswith("@[", k):
            j = attr_end(text, k)
            continue
        break
    dm = DECL_RX.match(text, j)
    keyword, name = (dm.group(1), dm.group(2)) if dm else ("?", "?")
    body = text[dm.end() : block_end(text, dm.end())] if dm else ""
    return {
        "line": line,
        "symbol": sm.group(1) if sm else None,
        "keyword": keyword,
        "name": name,
        "interface": keyword == "opaque" and ":=" not in body and sm is not None,
    }


# `admit` as a tactic: it ends a step, and stands at the start of one or after a word that takes a tactic. After any other word, or a closed term, it is
# an argument (`admitTxn_ok admit`), and after a dot a declaration's name. A constructor or a pattern is followed by what it takes, a field by `:`.
ADMIT_AFTER_RX = re.compile(r"[ \t]*(?:$|[;)\]}|]|<;>|else\b)", re.M)
ADMIT_ARGUMENT_RX = re.compile(r"(?:([^\s;·(){}\[\]|<>=,⟨⟩]+)|[)\]}⟩])[ \t]*$")
TAKES_A_TACTIC = {"by", "try", "all_goals", "any_goals", "repeat", "repeat'", "repeat1", "repeat1'", "focus", "first", "then", "else", "do", "fail_if_success", "success_if_fail_with_msg", "stop"}
# What the rule has to say of each: `--check` asks.
ADMIT_FORMS = {
    True: ["  admit", "by admit", "first | simp | admit", "first | admit | simp", "try admit", "all_goals admit", "any_goals admit", "case h => skip; { admit }", "simp <;> admit", "· admit", "(admit)",
           "iterate 3 admit", "| zero => admit", "if h : a then admit else admit"],
    False: ["  | admit (s : State) (o : Order)", "  | admit s o t =>", "  admit : AdmitOk p", "  refine { admit := h, used := u }", "  have hA := ok.admit", "def admit (o : Offer) : Nat :=", "obtain ⟨a, b⟩ := admitTxn_ok admit",
            "  simp only [verdict, admit, facts] at a", "  unfold admit at h", "if admit then [first] else []"],
}


def is_admit_tactic(text: str, start: int, end: int) -> bool:
    if text[start - 1 : start] == "." or not ADMIT_AFTER_RX.match(text, end):
        return False
    before = ADMIT_ARGUMENT_RX.search(text[text.rfind("\n", 0, start) + 1 : start])
    return before is None or before[1] is not None and (before[1] in TAKES_A_TACTIC or before[1].isdigit())


def check_admit_forms() -> list[str]:
    errors = []
    for tactic, lines in ADMIT_FORMS.items():
        for line in lines:
            m = re.search(r"\badmit\b", line)
            if is_admit_tactic(line, m.start(), m.end()) != tactic:
                errors.append(f"anticheat: {line.strip()!r} is {'a' if tactic else 'no'} tactic, and the rule for `admit` says otherwise")
    return errors


def scan(state: dict) -> tuple[Counter, list[dict]]:
    """Token hits per (file, token), and every `@[extern]` site. An `@[extern "s"]` on a bodiless
    `opaque` is an interface operation, checked against `extern_interfaces` and never counted; one on
    a declaration with a body, and `attribute [extern ...]`, count as the token `@[extern]`."""
    ac = state["anticheat"]
    rx = token_regex(ac["tokens"])
    hits: Counter = Counter()
    sites: list[dict] = []
    for root in ac["roots"]:
        base = REPO / root
        if not base.is_dir():
            hits[(root, "<missing root>")] += 1
            continue
        for dp, dn, fn in os.walk(base):
            dn[:] = sorted(d for d in dn if d not in SKIP_DIRS)
            for f in fn:
                if not f.endswith(".lean"):
                    continue
                p = Path(dp) / f
                raw = p.read_text(encoding="utf-8")
                if not rx.search(raw) and "extern" not in raw:  # stripping only removes hits
                    continue
                text = strip_lean(raw)
                for m in rx.finditer(text):
                    tok = m.group("w") if m.groupdict().get("w") else f"@[{m.group('a')}]"
                    if tok == "admit" and not is_admit_tactic(text, m.start(), m.end()):
                        continue
                    if tok == "@[extern]":
                        site = extern_site(raw, text, m.start())
                        site["file"] = rel(p)
                        sites.append(site)
                        if site["interface"]:
                            continue
                    hits[(rel(p), tok)] += 1
                for m in ATTRIBUTE_EXTERN_RX.finditer(text):
                    sites.append({"file": rel(p), "line": line_of(text, m.start()), "symbol": None,
                                  "keyword": "attribute", "name": "?", "interface": False})
                    hits[(rel(p), "@[extern]")] += 1
    return hits, sites


def check_anticheat(state: dict, hits: Counter, sites: list[dict]) -> tuple[list[str], list[str]]:
    allowed = {(e["file"], e["token"]): e["max"] for e in state["anticheat"]["exceptions"]}
    errors, slack = [], []
    for (f, tok), count in sorted(hits.items()):
        if tok == "<missing root>":
            errors.append(f"anticheat: proof root {f} does not exist")
            continue
        cap = allowed.get((f, tok), 0)
        if count > cap and tok == "@[extern]":
            for s in sites:
                if s["file"] == f and not s["interface"]:
                    what = (f'`attribute [extern ...]` (put `@[extern "<symbol>"]` on a bodiless `opaque` instead)'
                            if s["keyword"] == "attribute" else
                            f'`@[extern "{s["symbol"]}"]` on `{s["keyword"]} {s["name"]}`, which has a Lean body '
                            "(the proofs see the body, compiled code runs the C): make it a bodiless `opaque` "
                            "listed in `extern_interfaces`")
                    errors.append(f"anticheat: {f}:{s['line']}: {what} (baseline allows {cap} in this file)")
        elif count > cap:
            errors.append(f"anticheat: {f}: {count} x `{tok}` (baseline allows {cap})")
    for (f, tok), cap in sorted(allowed.items()):
        have = hits.get((f, tok), 0)
        if have < cap:
            slack.append(f"anticheat: baseline {f} `{tok}` allows {cap}, tree has {have}; run --tighten")
    return errors, slack


def do_tighten(state: dict) -> int:
    hits, _ = scan(state)
    kept = []
    for e in state["anticheat"]["exceptions"]:
        have = hits.get((e["file"], e["token"]), 0)
        if have == 0:
            print(f"dropped {e['file']} `{e['token']}`")
            continue
        if have < e["max"]:
            print(f"lowered {e['file']} `{e['token']}` {e['max']} -> {have}")
            e["max"] = have
        kept.append(e)
    state["anticheat"]["exceptions"] = kept
    for e in state["statement_roots"]:
        lines = (REPO / e["known"]).read_text(encoding="utf-8").splitlines()
        for key, (word, _) in CEILINGS.items():
            have = sum(finding_word(line)[0] == word for line in lines)
            if have < e[key]:
                print(f"lowered {e['known']} {key} {e[key]} -> {have}")
                e[key] = have
    tighten_assumptions(state)
    save_state(state)
    write_assumptions_table(state)
    return 0


# ---------------------------------------------------------------- extern interfaces (what compiled Lean trusts)


TRUST_TABLE = REPO / "docs" / "notes" / "compiled-lean-trust.md"
CLASS_REF_RX = re.compile(r"(?<![\w])(?:\w+\.)*(\w+)\b")
RUST_FN_RX = (
    r"#\[(?:unsafe\(no_mangle\)|no_mangle)\]\s*(?:(?://[^\n]*|#\[[^\]]*\])\s*)*"
    r"(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?extern\s+\"C\"\s+fn\s+{name}\s*\("
)


def split_top(s: str) -> list[str]:
    """``s`` split at the commas outside brackets."""
    out, depth, cur = [], 0, []
    for c in s:
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        if c == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
    if "".join(cur).strip():
        out.append("".join(cur).strip())
    return out


def lean_classes(text: str) -> dict[str, tuple[list[str], bool]]:
    """Each class of a module: its own fields in order, and whether it extends another."""
    out = {}
    for m in re.finditer(r"^class\s+(\w+)\b([^\n]*)", text, re.M):
        body = text[m.end() : block_end(text, m.end())]
        out[m.group(1)] = (re.findall(r"^  ([A-Za-z_][\w']*)\s*:", body, re.M), "extends" in m.group(2))
    return out


def lean_instance(text: str, short: str, classes: dict) -> tuple[str, dict[str, str]] | None:
    """The class an instance is of and the value it gives each field it defines (named in a `where`
    block or a `{ .. with }`, or positional in `⟨..⟩`)."""
    m = re.search(rf"^(?:noncomputable\s+)?instance\s+{re.escape(short)}\b", text, re.M)
    if m is None:
        return None
    block = text[m.end() : block_end(text, m.end())]
    head = re.split(r":=|\bwhere\b", block, maxsplit=1)[0]
    cls = next((c.group(1) for c in CLASS_REF_RX.finditer(head.split(":", 1)[-1]) if c.group(1) in classes), None)
    if cls is None:
        return None
    rest = block[len(head) :]
    fields: dict[str, str] = {}
    if rest.startswith("where"):
        for f in re.finditer(r"^  ([A-Za-z_][\w']*)\b([^\n]*?):=\s*([^\n]*)", rest, re.M):
            fields[f.group(1)] = f.group(3).strip()
    else:
        val = rest[2:].strip()
        if val.startswith("⟨") and val.endswith("⟩") and not classes[cls][1]:
            fields = dict(zip(classes[cls][0], split_top(val[1:-1])))
        elif val.startswith("{") and val.endswith("}"):
            for part in split_top(re.split(r"\swith\s", val[1:-1], maxsplit=1)[-1]):
                if ":=" in part:
                    k, v = part.split(":=", 1)
                    fields[k.strip()] = v.strip()
    return cls, fields


def prose(text: str) -> str:
    """Text with comment markers dropped and whitespace collapsed, to find a quotation in a source."""
    return " ".join(" ".join(re.sub(r"^\s*(?://[!/]?)", "", ln) for ln in text.splitlines()).split())


def lean_subpath(relpath: str) -> str:
    """The module's path inside its Lake project, as a build script names it."""
    parts = relpath.split("/")
    return "/".join(parts[parts.index("lean") + 1 :])


def check_extern_interfaces(state: dict, sites: list[dict]) -> list[str]:
    ifaces = state.get("extern_interfaces", {})
    errors: list[str] = []
    seen: set[tuple[str, str, str]] = set()
    for s in sites:
        if not s["interface"]:
            continue
        f = s["file"]
        listed = {o["lean"]: o["symbol"] for o in ifaces.get(f, {}).get("ops", [])}
        if listed.get(s["name"]) == s["symbol"]:
            seen.add((f, s["name"], s["symbol"]))
        elif s["name"] in listed:
            errors.append(
                f"extern-interface: {f}:{s['line']}: `{s['name']}` is `@[extern \"{s['symbol']}\"]` but "
                f"extern_interfaces lists it as `{listed[s['name']]}`: correct the entry (Rust function and "
                "model operation with it) in the same commit as the operation"
            )
        else:
            errors.append(
                f"extern-interface: {f}:{s['line']}: `@[extern \"{s['symbol']}\"] opaque {s['name']}` is not in "
                f"the module's list: add {{lean, symbol, rust, member, model, meaning}} for it under "
                f"extern_interfaces[\"{f}\"] in scripts/lean_spec_locks.json, naming the Rust function that "
                "supplies it and the model operation it must equal, in the same commit as the operation, "
                "then run --write-trust-table"
            )
    build_scripts = sorted(rel(p) for p in REPO.glob("*/crates/*/build.rs"))
    for f, mod in sorted(ifaces.items()):
        p = REPO / f
        if not p.is_file():
            errors.append(f"extern-interface: {f} is listed but missing")
            continue
        text = strip_lean(p.read_text(encoding="utf-8"))
        ns = mod["namespace"]
        if not re.search(rf"^namespace\s+{re.escape(ns)}\s*$", text, re.M):
            errors.append(f"extern-interface: {f} has no `namespace {ns}`")
        sub = f'"{lean_subpath(f)}"'
        linkers = [b for b in build_scripts if sub in (REPO / b).read_text(encoding="utf-8")]
        want = [mod["linked_by"]] if mod["linked_by"] else []
        if linkers != want:
            errors.append(f"extern-interface: {f}: linked_by is {mod['linked_by']}, but {linkers or 'no build script'} links it")
        classes = lean_classes(text)
        supplied: dict[str, set[str]] = {}  # class field -> opaques an instance of this module gives it
        for im in re.finditer(r"^instance\s+(\w+)", text, re.M):
            inst = lean_instance(text, im.group(1), classes)
            if inst:
                for k, v in inst[1].items():
                    supplied.setdefault(k, set()).add(v.split()[0] if v.split() else "")
        models: dict[str, tuple[str, dict] | None] = {}
        for o in mod["ops"]:
            where = f"extern-interface: {f}: `{o['lean']}` (`{o['symbol']}`)"
            if (f, o["lean"], o["symbol"]) not in seen:
                errors.append(f"{where} is listed but no bodiless `@[extern \"{o['symbol']}\"] opaque {o['lean']}` "
                              "is declared there: remove or correct the entry")
            if (o["rust"] is None) != (mod["linked_by"] is None):
                errors.append(f"{where}: rust is {o['rust']} while linked_by is {mod['linked_by']}")
            if o["rust"]:
                rpath, _, fn = o["rust"].rpartition("::")
                rp = REPO / rpath
                if fn != o["symbol"]:
                    errors.append(f"{where}: a #[no_mangle] function's symbol is its name, and {o['rust']} is not `{o['symbol']}`")
                elif not rp.is_file():
                    errors.append(f"{where}: {rpath} does not exist")
                elif not re.search(RUST_FN_RX.format(name=re.escape(fn)), rp.read_text(encoding="utf-8")):
                    errors.append(f"{where}: {rpath} has no `#[unsafe(no_mangle)] ... extern \"C\" fn {fn}(`")
            mns, _, field = o["member"].rpartition(".")
            mns, _, cls = mns.rpartition(".")
            if mns != ns or cls not in classes or field not in classes[cls][0]:
                errors.append(f"{where}: member {o['member']} is not a field of a class of {ns}")
            elif o["lean"] not in supplied.get(field, set()):
                errors.append(f"{where}: no instance of {ns} gives `{field}` the operation `{o['lean']}`")
            if o["model"] is None:
                continue
            if o["model"] not in models:
                mns2, _, short = o["model"].rpartition(".")
                models[o["model"]] = None
                for mf in mod["model_files"]:
                    mt = strip_lean((REPO / mf).read_text(encoding="utf-8")) if (REPO / mf).is_file() else ""
                    if re.search(rf"^namespace\s+{re.escape(mns2)}\s*$", mt, re.M):
                        found = lean_instance(mt, short, classes)
                        if found:
                            models[o["model"]] = found
                            break
                if models[o["model"]] is None:
                    errors.append(f"{where}: model instance {o['model']} is not an instance of a class of {ns} in {mod['model_files']}")
            got = models[o["model"]]
            if got is not None and field not in got[1]:
                errors.append(f"{where}: model instance {o['model']} does not define `{field}`")
        for q in mod["leaves_to_rust"]:
            src = REPO / q["source"]
            if not src.is_file() or prose(q["text"]) not in prose(src.read_text(encoding="utf-8")):
                errors.append(f"extern-interface: {f}: the leaves_to_rust quotation from {q['source']} is no longer "
                              f"there (starts `{q['text'][:60]}`): quote the source as it now reads")
    return errors


def md_cell(s: str | None) -> str:
    return "none" if s is None else s.replace("|", "\\|")


def trust_table(state: dict, sites: list[dict]) -> str:
    ifaces = state.get("extern_interfaces", {})
    n = sum(len(m["ops"]) for m in ifaces.values())
    out = [
        "# What compiled Lean takes from Rust on trust",
        "",
        "Generated by `python3 scripts/check_lean_spec_lock.py --write-trust-table` from `extern_interfaces` in",
        "`scripts/lean_spec_locks.json`; the fast gate's `--check` fails when this file differs from what the",
        "lists generate. Edit the lists, not this file.",
        "",
        f"This is the complete list of what compiled Lean takes from Rust on trust: the {n} operations of the "
        f"{len(ifaces)} Lean modules that `lean-c-link` compiles to C, each a bodiless "
        "`@[extern \"<symbol>\", never_extract] opaque` that a `#[no_mangle]` Rust function supplies. The gate "
        "accepts an `@[extern]` in the Lean projects only on such an operation and only when it is listed here "
        "by name and symbol (no counts). It refuses `@[extern]` on a declaration with a Lean body, and "
        "`implemented_by`, outside the exceptions that `anticheat` names one by one with a reason. Adding an operation is a reviewed edit of the module's list, with the "
        "Rust function and the model operation it must equal, in the commit that adds it.",
        "",
        "Every theorem named `*_model`, `receive_sound` or `*_mle` about these modules (and every other theorem "
        "about their compiled definitions) is proved at a model instance named below, whose operations are "
        "Lean functions (the model column names the instance member), and is silent on these rows: that the Rust "
        "function behind each symbol computes its model operation on the values its handles name is assumed, "
        "not proved. Below each table, quoted from the module documentation, is what else the theorems leave "
        "to the Rust that calls the module.",
    ]
    for f, mod in sorted(ifaces.items(), key=lambda kv: kv[1]["namespace"]):
        ops = mod["ops"]
        models = sorted({o["model"] for o in ops if o["model"]})
        rust_files = sorted({o["rust"].rpartition("::")[0] for o in ops if o["rust"]})
        out += [
            "",
            f"## `{mod['namespace']}`",
            "",
            f"`{f}`; linked by {('`' + mod['linked_by'] + '`') if mod['linked_by'] else 'no crate yet'}; "
            f"Rust: {', '.join('`' + r + '`' for r in rust_files) or 'none'}; "
            f"model: {', '.join('`' + m + '`' for m in models) or 'none'}.",
            "",
            mod["models"],
            "",
            "| Lean | C symbol | Rust function | model operation | meaning |",
            "|---|---|---|---|---|",
        ]
        for o in ops:
            member = o["member"][len(mod["namespace"]) + 1 :]
            model = member if o["model"] else None
            if o["model"] and len(models) > 1:
                model = f"{member} of {o['model']}"
            rust = o["rust"].rpartition("::")[2] if o["rust"] else None
            out.append(f"| `{o['lean']}` | `{o['symbol']}` | {md_cell(rust and '`' + rust + '`')} | "
                       f"{md_cell(model and '`' + model + '`')} | {md_cell(o['meaning'])} |")
        if mod["leaves_to_rust"]:
            out += ["", "What else the theorems leave to Rust:", ""]
            for q in mod["leaves_to_rust"]:
                out.append(f"* {q['text']} (`{q['source']}`)")
    bodied = [e for e in state["anticheat"]["exceptions"] if e["token"] == "@[extern]"]
    if bodied:
        out += [
            "",
            "## Lean definitions that run as C",
            "",
            "Declarations with a Lean body and an `@[extern]`: the proofs see the body, compiled code runs the C, "
            "so that the C agrees with the body is assumed. Each file is a baseline exception of the anticheat "
            "list, with its reason.",
            "",
            "| file | Lean | C symbol | reason |",
            "|---|---|---|---|",
        ]
        for e in bodied:
            for st in (x for x in sites if x["file"] == e["file"] and not x["interface"]):
                out.append(f"| `{e['file']}` | `{st['name']}` | {md_cell(st['symbol'] and '`' + st['symbol'] + '`')} | "
                           f"{md_cell(e['reason'])} |")
    return "\n".join(out) + "\n"


def check_trust_table(state: dict, sites: list[dict]) -> list[str]:
    if not TRUST_TABLE.is_file() or TRUST_TABLE.read_text(encoding="utf-8") != trust_table(state, sites):
        return [f"extern-interface: {rel(TRUST_TABLE)} differs from extern_interfaces: run --write-trust-table"]
    return []


# ---------------------------------------------------------------- protected constructions


def crate_root_for(p: Path) -> Path | None:
    for parent in p.parents:
        if parent.name == "src":
            for root in ("lib.rs", "main.rs"):
                if (parent / root).is_file():
                    return parent / root
            return None
        if parent == REPO:
            return None
    return None


def check_constructions(state: dict) -> list[str]:
    errors = []
    for entry in state["protected_constructions"]:
        relpath = entry["path"]
        p = REPO / relpath
        if not p.is_file():
            errors.append(f"construction: {relpath} ({entry['name']}) is missing; recover from git, do not drop it")
            continue
        if p.stat().st_size == 0 or not p.read_text(encoding="utf-8", errors="replace").strip():
            errors.append(f"construction: {relpath} ({entry['name']}) is empty")
            continue
        if p.suffix == ".rs" and p.name not in ("lib.rs", "main.rs", "mod.rs"):
            root = crate_root_for(p)
            if root is None or root.parent != p.parent:
                continue  # nested module: declared by its parent module, not the crate root
            mod = p.stem
            decl = re.compile(rf"^\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+{re.escape(mod)}\s*;", re.M)
            if not decl.search(root.read_text(encoding="utf-8")):
                if entry.get("module_declaration") == "pending":
                    continue
                errors.append(f"construction: {relpath} is on disk but `mod {mod};` is gone from {rel(root)}")
    return errors


# ---------------------------------------------------------------- named assumptions (what Solana² assumes)

ASSUMPTIONS_TABLE = REPO / "docs" / "mainnet-evaluation" / "what-solana-squared-assumes.md"
ASSUMPTION_KINDS = {
    "cryptography": "Cryptography",
    "paper": "Bounds that papers prove",
    "people": "People and their keys",
    "chain": "Solana and other chains",
    "engineering": "What we measure, test or build with, and have not proved",
}
NAMED = ("trust", "cited")  # the words of WHYS whose line says which named assumption it is
WHY_RX = re.compile(r"(?P<word>[a-z]+(?: [a-z]+)*)(?: \[(?P<ids>[^\]]*)\])?(?::\s*(?P<what>.*))?")
FIELD_RX = re.compile(r"^  (?!\s)((?:[A-Za-z_][\w']*[ \t]+)*[A-Za-z_][\w']*)[ \t]*(?=[({\[:])", re.M)


def read_why(why: str) -> tuple[str, list[str], str]:
    """The word a reason begins with, the named assumptions in its brackets, and what it says."""
    m = WHY_RX.fullmatch(why)
    if m is None:
        return "", [], why
    return m["word"], [i.strip() for i in m["ids"].split(",")] if m["ids"] is not None else [], (m["what"] or "").strip()


def check_why(why: str, names: dict) -> str | None:
    """What is wrong with a reason, if anything is."""
    word, ids, what = read_why(why)
    if word not in WHYS or word in NAMED and not what:
        return f"why it is known is one of: {', '.join(WHYS)} (`trust [<ID>]: <what>` and `cited [<ID>]: <paper>` name it)"
    if word not in NAMED:
        return f"`{word}` takes no [<ID>]: only {' and '.join(NAMED)} do" if ids else None
    if not ids:
        return f"`{word}` has to name its assumption, `{word} [<ID>]: ...`, with an ID of named_assumptions in {rel(STATE)}: {', '.join(names)}"
    unknown = [i for i in ids if i not in names]
    return f"no named assumption {', '.join(map(repr, unknown))} in {rel(STATE)}: {', '.join(names)}" if unknown else None


def structure_fields(text: str, name: str) -> list[str] | None:
    """The fields of a structure of a module, in order; None when it has no such structure."""
    text = strip_lean(text)
    m = re.search(rf"^structure\s+(?:\w+\.)*{re.escape(name)}(?![\w.'])", text, re.M)
    if m is None:
        return None
    body = re.split(r"\bwhere\b", text[m.end() : block_end(text, m.end())], maxsplit=1)
    return [f for g in FIELD_RX.finditer(body[1]) for f in g[1].split()] if len(body) == 2 else []


def known_rows(state: dict) -> list[tuple[str, str, str]]:
    """Each line of the files of known findings: the file, the declaration, and why it is known."""
    out = []
    for e in state["statement_roots"]:
        for line in (REPO / e["known"]).read_text(encoding="utf-8").splitlines():
            parts = line.split("\t")
            if len(parts) == 3:
                out.append((e["known"], parts[1], parts[2]))
    return out


def assumption_uses(state: dict) -> tuple[dict[str, list[tuple[str, str]]], list[tuple[str, str]]]:
    """Where each named assumption enters, and what a theorem of ours still owes: (declaration, what), sorted."""
    uses: dict[str, set] = {i: set() for i in state["named_assumptions"]}
    owed = set()
    rows = [(d, w) for _, d, w in known_rows(state)]
    rows += [(f"{s['name']}.{f}", w) for s in state["premise_structures"] for f, w in s["fields"].items()]
    rows += [(d, p["why"]) for d, p in state["unreported_premises"].items()]
    for d, w in rows:
        word, ids, what = read_why(w)
        if word == "to prove":
            owed.add((d, what))
        for i in ids:
            uses.get(i, set()).add((d, what))
    return {i: sorted(u) for i, u in uses.items()}, sorted(owed)


def check_assumptions(state: dict) -> list[str]:
    """The registry, the fields of the premise structures, and the page that both generate."""
    errors, names = [], state["named_assumptions"]
    where = rel(STATE)
    for i, a in names.items():
        if not re.fullmatch(r"[A-Z][A-Z0-9]*(?:-[A-Z0-9]+)*", i):
            errors.append(f"assumptions: {where}: {i!r} is no ID (capitals, digits and hyphens)")
        if a.get("kind") not in ASSUMPTION_KINDS or not a.get("title") or not a.get("says") or not a.get("behind"):
            errors.append(f"assumptions: {where}: {i} needs `kind` (one of {', '.join(ASSUMPTION_KINDS)}), `title`, `says` and `behind`")
        for q in a.get("also", []):
            if not (REPO / q["path"]).is_file():
                errors.append(f"assumptions: {where}: {i} is said to enter at {q['path']}, which does not exist")
    for s in state["premise_structures"]:
        p = REPO / s["file"]
        short = s["name"].rpartition(".")[2]
        have = structure_fields(p.read_text(encoding="utf-8"), short) if p.is_file() else None
        if not have:
            errors.append(f"assumptions: {s['file']} has no structure {short} with fields, which premise_structures names")
            continue
        for f in have:
            if f not in s["fields"]:
                errors.append(f"assumptions: {s['file']}: the field `{f}` of {short} is a premise that premise_structures does not have: say there what it takes for granted")
        for f, why in s["fields"].items():
            if f not in have:
                errors.append(f"assumptions: {short} has no field `{f}` any more: --tighten")
            elif wrong := check_why(why, names):
                errors.append(f"assumptions: {where}: {short}.{f}: {wrong}")
    reported = {d for _, d, _ in known_rows(state)}
    for d, q in state["unreported_premises"].items():
        p = REPO / q["file"]
        name = rf"^(?:def|abbrev|structure|inductive|class)\s+(?:[\w.]+\.)?{re.escape(d.rpartition('.')[2])}(?![\w.'])"
        if not p.is_file() or not re.search(name, strip_lean(p.read_text(encoding="utf-8")), re.M):
            errors.append(f"assumptions: {q['file']} does not define {d}, which unreported_premises has: take it out, or say where it is")
        elif d in reported:
            errors.append(f"assumptions: the audit reports {d} now, and its line has the reason: take it out of unreported_premises")
        elif wrong := check_why(q["why"], names):
            errors.append(f"assumptions: {where}: {d}: {wrong}")
    if errors:
        return errors
    uses, _ = assumption_uses(state)
    errors += [f"assumptions: nothing names {i} any more: --tighten" for i in names if not uses[i] and not names[i].get("also")]
    if not ASSUMPTIONS_TABLE.is_file() or ASSUMPTIONS_TABLE.read_text(encoding="utf-8") != assumptions_table(state):
        errors.append(f"assumptions: {rel(ASSUMPTIONS_TABLE)} differs from what the lists generate: run --tighten (or --write-assumptions-table)")
    return errors


def assumptions_table(state: dict) -> str:
    """The page. It has no totals: two lanes that each drop a line would merge into a wrong one."""
    names = state["named_assumptions"]
    uses, owed = assumption_uses(state)
    link = lambda p: os.path.relpath(REPO / p, ASSUMPTIONS_TABLE.parent)  # noqa: E731
    out = [
        "# What Solana² assumes",
        "",
        f"Generated by `python3 scripts/check_lean_spec_lock.py --write-assumptions-table` from `{rel(STATE)}` and",
        "`scripts/lean_known_findings/*.tsv`; `--check` fails when this file differs from them. Edit those, not this file.",
        "",
        "What is proved of Solana² is proved under premises. This page has those that are about something no theorem here gives, by name: what each says, what stands "
        "behind it, and the declarations through which it enters. A declaration under two names needs both. It is not every premise of every theorem: "
        "[the last section](#what-this-list-does-not-see) says which ones it cannot see.",
        "",
        "| Name | It says |",
        "|---|---|",
    ]
    out += [f"| [`{i}`](#{i.lower()}) | {md_cell(a['title'])} |" for k in ASSUMPTION_KINDS for i, a in names.items() if a["kind"] == k]
    out.append("| [Owed](#owed) | What a theorem of ours has to give, and none does yet |")
    for kind, heading in ASSUMPTION_KINDS.items():
        mine = [(i, a) for i, a in names.items() if a["kind"] == kind]
        if not mine:
            continue
        out += ["", f"## {heading}"]
        for i, a in mine:
            out += ["", f"### {i}", "", f"**{a['title']}.** {a['says']}", "", f"*What stands behind it.* {a['behind']}"]
            if a.get("also"):
                out.append("")
                out += [f"* {q['what']}: [`{q['path']}`]({link(q['path'])})" for q in a["also"]]
            if uses[i]:
                out += ["", "| Where it enters | What is taken there |", "|---|---|"]
                out += [f"| `{d}` | {md_cell(w)} |" for d, w in uses[i]]
    out += [
        "",
        "## Owed",
        "",
        "These are no assumptions that are meant to stay. Until a theorem gives them, whoever relies on a statement that has one as a premise assumes it.",
        "",
        "| Premise | What is missing |",
        "|---|---|",
        *[f"| `{d}` | {md_cell(w)} |" for d, w in owed],
        "",
        "## What this list does not see",
        "",
        "Three things fill it. The statement audit (`olean-audit`) reports each predicate of ours that some theorem has as a premise and that no theorem concludes, "
        "in the Lean projects " + ", ".join(f"`{e['package']}`" for e in state["statement_roots"]) + "; a person has read each and written the reason. The gate reads the fields of "
        + ", ".join(f"`{s['name']}`" for s in state["premise_structures"]) + " from the source, so that a new field fails until it is here. "
        "The third is `unreported_premises`: predicates that the audit does not report, each found by a reader. It follows that:",
        "",
        "* a premise that is written out in a theorem (`c.Sat pub w`, an inequality, a bound on an abstract function) and is no predicate of ours is not reported. Read the statement;",
        "* the audit takes a premise for met once any theorem concludes it, whatever that theorem assumes. Lines are therefore taken out by hand, and only where nothing outside is left; and an assumption that a general lemma concludes is here only if somebody found it;",
        "* a premise that each run, receiver or caller has of its own is in the files as `run`, and is not repeated here;",
        "* the other Lean projects of the repository are not audited for premises, and Rust, TypeScript and the operation of a network are outside of all of this.",
    ]
    return "\n".join(out) + "\n"


def tighten_assumptions(state: dict) -> None:
    """Drop the fields that are gone and the names that nothing uses."""
    for s in state["premise_structures"]:
        have = structure_fields((REPO / s["file"]).read_text(encoding="utf-8"), s["name"].rpartition(".")[2]) or []
        for f in [f for f in s["fields"] if have and f not in have]:
            print(f"dropped the premise {s['name']}.{f}")
            del s["fields"][f]
    uses, _ = assumption_uses(state)
    for i in [i for i, a in state["named_assumptions"].items() if not uses[i] and not a.get("also")]:
        print(f"dropped the assumption {i}, which nothing names any more")
        del state["named_assumptions"][i]


def write_assumptions_table(state: dict) -> None:
    ASSUMPTIONS_TABLE.parent.mkdir(parents=True, exist_ok=True)
    ASSUMPTIONS_TABLE.write_text(assumptions_table(state), encoding="utf-8")
    print(f"wrote {rel(ASSUMPTIONS_TABLE)}")


# ---------------------------------------------------------------- axioms & artifact gate (built trees)

# Every Lean process this script starts gets this memory cap (megabytes): past it Lean exits with
# an error instead of growing. The gates import built modules and inspect them; importing panzk's
# modules maps about 1.4 GB of .olean files, and Mathlib's more than 4 GB.
LEAN_MEM_CAP = ["-M", "8000"]
# What a gate prints when it ended before it looked: a module that is not built, or the cap above.
DIED = re.compile(r"uncaught exception:|excessive memory consumption|object file .* does not exist")


def verdict(out: str, rc: int, said: str) -> str:
    """``said``, or that the gate did not come to a verdict."""
    return "NO VERDICT, the gate ended before it had looked at everything (see above)" if DIED.search(out) else f"{said} (rc={rc})"


def run_axioms(state: dict, only: list[str]) -> list[str]:
    lake_bin = find_lake() or "lake"
    errors = []
    roots = state["axiom_roots"]
    if only:
        roots = [r for r in roots if r["package"] in only or r["module"] in only]
        if not roots:
            return [f"axioms: no axiom_roots entry matches {only}"]
    for r in roots:
        pkg = REPO / r["package"]
        mods = [r["module"]]
        if r["module"].endswith(".+"):
            top = r["module"][:-2]
            files = sorted((pkg / Path(*top.split("."))).rglob("*.lean"))
            mods = [".".join(f.relative_to(pkg).with_suffix("").parts) for f in files]
            if not mods:
                errors.append(f"axioms: {r['package']} has no module under {top}")
                continue
        elif any(e["package"] == r["package"] and r["module"] + ".+" in e["args"]
                 for e in state.get("statement_roots", [])):
            # Use the same import set as the statement gate. Compiled module
            # metadata identifies programs whose main declarations conflict.
            glob = r["module"] + ".+"
            proc = subprocess.run([lake_bin, "exe", "olean-audit", "--library-imports", glob],
                                  cwd=pkg, capture_output=True, text=True)
            try:
                mods = json.loads(proc.stdout.strip().splitlines()[-1])
                if proc.returncode or not isinstance(mods, list) or r["module"] not in mods:
                    raise ValueError("the public root must still be checked")
            except (ValueError, IndexError) as e:
                errors.append(f"axioms: cannot generate imports for {glob}: {e}: {proc.stderr[-500:]}")
                continue
        cmd = [lake_bin, "env", "lean", *LEAN_MEM_CAP, "--run", str(AXIOM_GATE), ",".join(mods), *r.get("prefixes", [])]
        proc = subprocess.run(cmd, cwd=pkg, capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        print(out)
        if proc.returncode != 0:
            errors.append(f"axioms: {r['package']} {r['module']}: {verdict(out, proc.returncode, 'disallowed axioms')}")
    return errors


def run_kats(state: dict, only: list[str]) -> list[str]:
    lake_bin = find_lake() or "lake"
    errors = []
    exes = [k for k in state.get("kat_exes", []) if not only or k["exe"] in only or k["package"] in only]
    if only and not exes:
        return [f"kats: no kat_exes entry matches {only}"]
    for k in exes:
        proc = subprocess.run([lake_bin, "exe", k["exe"]], cwd=REPO / k["package"], capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        print(out)
        if proc.returncode != 0:
            errors.append(f"kats: {k['package']} {k['exe']} rc={proc.returncode}")
    return errors


# Why a finding of the statement audit is known and not repaired, by the first word of the third column.
WHYS = {
    "run": "a premise that each run, receiver or caller has of its own",
    "size": "a premise that a number fits its bytes",
    "cited": "a premise that a paper proves, which is named",
    "trust": "a premise about something outside the theorem, which is named",
    "to prove": "a premise that a theorem of ours has to give, and none does yet",
    "vacuous": "the statement is true for a boring reason and says nothing until it is stated anew",
    "excess": "it asks for more than it uses",
    "meant": "it stands so on purpose",
    "unread": "nobody has said",
}


def finding_word(line: str) -> tuple[str, str]:
    """The word that the third column of a known finding begins with, and what follows its colon."""
    parts = line.split("\t")
    word, _, what = read_why(parts[2]) if len(parts) == 3 else ("", [], "")
    return word, what


# How many lines of a file of known findings may begin with a word: the entry's key, the word, and what brings the number down.
CEILINGS = {
    "unread": ("unread", "read the statement and say why it may stand"),
    "max_to_prove": ("to prove", "prove the premise from what is established, and take out its line"),
    "max_vacuous": ("vacuous", "state the theorem anew, so that it says something"),
    "max_trust": ("trust", "prove the premise, or have the theorem take one that is listed; a new assumption is a decision, and its number is raised by hand"),
    "max_cited": ("cited", "prove the bound, or have the theorem take one that is listed; a new assumption is a decision, and its number is raised by hand"),
}


def check_known_findings(state: dict) -> tuple[list[str], list[str]]:
    errors, said = [], []
    for e in state["statement_roots"]:
        counts: Counter = Counter()
        for n, line in enumerate((REPO / e["known"]).read_text(encoding="utf-8").splitlines(), 1):
            parts = line.split("\t")
            word, _ = finding_word(line)
            if wrong := check_why(parts[2], state["named_assumptions"]) if len(parts) == 3 else "a line is the rule, the declaration and why it is known":
                errors.append(f"known findings: {e['known']}:{n}: {wrong}")
            counts[word] += 1
        for key, (word, remedy) in CEILINGS.items():
            if type(e.get(key)) is not int:
                errors.append(f"known findings: {e['known']}: its entry in statement_roots has no number `{key}`")
            elif counts[word] > e[key]:
                errors.append(f"known findings: {e['known']}: {counts[word]} are `{word}`, and {key} allows {e[key]}: {remedy}")
            elif counts[word] < e[key]:  # what is left open here is what the number could rise by again
                errors.append(f"known findings: {e['known']}: {counts[word]} are `{word}`, and {key} still allows {e[key]}: run --tighten in the same commit")
        said.append(f"known findings: {e['known']}: " + ", ".join(f"{counts[w]} {w}" for w in WHYS if counts[w]))
    return errors, said


def run_statements(state: dict, only: list[str], write: bool) -> list[str]:
    lake_bin = find_lake() or "lake"
    entries = state["statement_roots"]
    if only:
        entries = [e for e in entries if e["package"] in only]
        if not entries:
            return [f"statements: no statement_roots entry matches {only}"]
    probe = subprocess.run([lake_bin, "exe", "olean-audit", "--self-test"], cwd=REPO / "dsig-v2" / "lean")
    if probe.returncode != 0:
        return ["statements: olean-audit --self-test failed (lake build olean-audit AuditProbe first)"]
    errors = []
    for e in entries:
        flag = "--write-baseline" if write else "--baseline"
        cmd = [lake_bin, "exe", "olean-audit", flag, str(REPO / e["known"]), *e["args"]]
        proc = subprocess.run(cmd, cwd=REPO / e["package"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(proc.stdout)
        if proc.returncode != 0 and not write:
            errors.append(f"statements: {e['package']}: {verdict(proc.stdout, proc.returncode, 'findings not in ' + e['known'])}")
    return errors


def run_artifact_self_test() -> list[str]:
    if not ARTIFACT_GATE.is_file():
        return [f"artifact-gate: {rel(ARTIFACT_GATE)} is missing"]
    lake_bin = find_lake()
    if lake_bin is None:
        return ["artifact-gate: `lake` binary not found on PATH or ~/.elan/bin/lake"]
    cwd = REPO / "panzk" / "lean" if (REPO / "panzk" / "lean").is_dir() else REPO
    proc = subprocess.run(
        [lake_bin, "env", "lean", *LEAN_MEM_CAP, "--run", str(ARTIFACT_GATE), "--self-test"],
        cwd=cwd,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout + proc.stderr).strip()
    if out:
        print(out)
    if proc.returncode != 0:
        return [f"artifact-gate --self-test failed (rc={proc.returncode})"]
    return []


def check_artifact_theorems(state: dict, only: list[str] | None = None, read: bool = False) -> tuple[list[str], int]:
    """The list's errors, and with ``read`` those of the theorems' types in the built packages with
    how many types were read; an entry whose package is not built is then an error."""
    entries = state.get("artifact_theorems", [])
    if only:
        entries = [
            e
            for e in entries
            if e.get("package") in only or e.get("module") in only or e.get("theorem") in only
        ]
        if not entries:
            return [f"artifact-gate: no artifact_theorems entry matches {only}"], 0

    if not ARTIFACT_GATE.is_file():
        return [f"artifact-gate: {rel(ARTIFACT_GATE)} is missing"], 0

    errors: list[str] = []
    by_pkg: dict[str, list[dict]] = {}
    for idx, entry in enumerate(entries):
        pkg = entry.get("package", "").strip()
        mod = entry.get("module", "").strip()
        thm = entry.get("theorem", "").strip()
        art = entry.get("artifact_const", "").strip()
        tgt = entry.get("target_const", "").strip()
        if not (pkg and mod and thm and art and tgt):
            errors.append(f"artifact-gate: entry #{idx} has empty required field(s): {entry}")
            continue
        if art == tgt:
            errors.append(f"artifact-gate: {thm}: artifact_const and target_const must be distinct ({art})")
            continue
        pkg_dir = REPO / pkg
        if not pkg_dir.is_dir():
            errors.append(f"artifact-gate: {thm}: package dir {pkg} does not exist")
            continue
        src_path = pkg_dir / Path(*mod.split(".")).with_suffix(".lean")
        if not src_path.is_file():
            errors.append(f"artifact-gate: {thm}: module source {rel(src_path)} does not exist")
            continue
        by_pkg.setdefault(pkg, []).append(entry)

    if errors or not read:
        return errors, 0

    lake_bin = find_lake()
    checked = 0
    for pkg, pkg_entries in sorted(by_pkg.items()):
        pkg_dir = REPO / pkg
        olean_root = pkg_dir / ".lake" / "build" / "lib" / "lean"
        missing = [m for m in dict.fromkeys(e["module"] for e in pkg_entries)
                   if not (olean_root / Path(*m.split(".")).with_suffix(".olean")).is_file()]
        if missing:
            errors.append(f"artifact-gate: {pkg}: not built: {', '.join(missing)} (build the package first)")
            continue
        if lake_bin is None:
            errors.append(f"artifact-gate: `lake` binary not found to inspect {pkg}/.lake/build")
            continue
        mods = list(dict.fromkeys(e["module"] for e in pkg_entries))
        triples = [f"{e['theorem']}:{e['artifact_const']}:{e['target_const']}" for e in pkg_entries]
        cmd = [lake_bin, "env", "lean", *LEAN_MEM_CAP, "--run", str(ARTIFACT_GATE), ",".join(mods), *triples]
        proc = subprocess.run(cmd, cwd=pkg_dir, capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        if out:
            print(out)
        if proc.returncode != 0:
            errors.append(f"artifact-gate: {pkg}: {verdict(out, proc.returncode, 'theorems that do not say what the list says')}")
        else:
            checked += len(pkg_entries)
    return errors, checked


# ---------------------------------------------------------------- main


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="spec locks + anti-cheat scan + protected constructions + trust table")
    ap.add_argument("--known", action="store_true", help="only the files of known findings, their ceilings, and the page of what is assumed")
    ap.add_argument("--built", metavar="PKG", help="the axiom, artifact and statement gates of one built package")
    ap.add_argument("--lock", nargs="+", metavar="RELPATH", help="record the SHA-256 of these Lean spec files")
    ap.add_argument("--axioms", nargs="*", metavar="ROOT", help="run the axiom gate on built trees (all axiom_roots if none named)")
    ap.add_argument("--artifacts", nargs="*", metavar="TARGET", help="run the MetaM artifact->semantics gate on built trees")
    ap.add_argument("--self-test", action="store_true", help="run MetaM ArtifactGate negative-probe self-test (catches Theatre of Teeth)")
    ap.add_argument("--kats", nargs="*", metavar="EXE", help="run the compiled known-answer checks (all kat_exes if none named)")
    ap.add_argument("--statements", nargs="*", metavar="PKG", help="run olean-audit on built trees (all statement_roots if none named)")
    ap.add_argument("--write-known", action="store_true", help="with --statements: rewrite the files of known findings")
    ap.add_argument("--tighten", action="store_true", help="lower the anti-cheat caps and the ceilings of known findings to what the tree now has")
    ap.add_argument("--assumptions-table", action="store_true", help="print the page of what Solana² assumes")
    ap.add_argument("--write-assumptions-table", action="store_true", help=f"write that page to {rel(ASSUMPTIONS_TABLE)}")
    ap.add_argument("--trust-table", action="store_true", help="print the table of what compiled Lean trusts of Rust")
    ap.add_argument("--write-trust-table", action="store_true", help=f"write that table to {rel(TRUST_TABLE)}")
    args = ap.parse_args()
    state = load_state()

    if args.lock:
        return do_lock(state, args.lock)
    if args.tighten:
        return do_tighten(state)
    if args.assumptions_table:
        sys.stdout.write(assumptions_table(state))
        return 0
    if args.write_assumptions_table:
        write_assumptions_table(state)
        return 0
    if args.trust_table:
        sys.stdout.write(trust_table(state, scan(state)[1]))
        return 0
    if args.write_trust_table:
        TRUST_TABLE.write_text(trust_table(state, scan(state)[1]), encoding="utf-8")
        print(f"wrote {rel(TRUST_TABLE)}")
        return 0
    if (
        not args.check
        and not args.known
        and args.built is None
        and args.axioms is None
        and args.artifacts is None
        and not args.self_test
        and args.kats is None
        and args.statements is None
    ):
        args.check = True

    errors: list[str] = []
    if args.self_test:
        errors += run_artifact_self_test()
    if args.check or args.known:
        known_errors, known = check_known_findings(state)
        errors += known_errors or check_assumptions(state)
        for s in known:
            print(s)
    if args.check:
        errors += check_spec_locks(state) + check_admit_forms()
        hits, sites = scan(state)
        ac_errors, slack = check_anticheat(state, hits, sites)
        errors += ac_errors
        errors += check_extern_interfaces(state, sites)
        errors += check_trust_table(state, sites)
        errors += check_constructions(state)
        errors += check_artifact_theorems(state)[0]
        for s in slack:
            print(s)
        print(
            f"spec-lock: {len(state['spec_locks'])} specs, "
            f"anticheat: {len(state['anticheat']['roots'])} roots / {len(state['anticheat']['exceptions'])} baseline exceptions, "
            f"extern interfaces: {len(state.get('extern_interfaces', {}))} modules / "
            f"{sum(len(m['ops']) for m in state.get('extern_interfaces', {}).values())} operations, "
            f"constructions: {len(state['protected_constructions'])} entries, "
            f"artifact-theorems: {len(state.get('artifact_theorems', []))} named, none read here (--built reads them)"
        )
    if args.built:
        pkg = args.built.rstrip("/")
        named = lambda key: any(e["package"] == pkg for e in state.get(key, []))  # noqa: E731
        if named("axiom_roots"):
            errors += run_axioms(state, [pkg])
        if named("artifact_theorems"):
            errors += run_artifact_self_test()
            art_errors, art_read = check_artifact_theorems(state, only=[pkg], read=True)
            errors += art_errors
            print(f"artifact-theorems: {art_read} read in {pkg}")
        if named("statement_roots"):
            errors += run_statements(state, [pkg], False)
    if args.axioms is not None:
        errors += run_axioms(state, args.axioms)
    if args.artifacts is not None:
        art_errors, _ = check_artifact_theorems(state, only=args.artifacts, read=True)
        errors += art_errors
    if args.kats is not None:
        errors += run_kats(state, args.kats)
    if args.statements is not None:
        errors += run_statements(state, args.statements, args.write_known)

    for e in errors:
        print("FAIL " + e, file=sys.stderr)
    print("OK" if not errors else f"{len(errors)} failure(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
