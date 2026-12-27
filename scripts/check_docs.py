#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""What the documentation says, held against the tree, and with --live against the network that runs.

  scripts/check_docs.py [<rev>]          links of every Markdown page; names and paths in the pages that speak for the project: of the working tree, or of a commit
  scripts/check_docs.py --live [<url>]   the figures of the public network, against its explorer and Solana (needs the network)

* A relative link leads to a tracked file, or to one that a program here writes. A link into a page of docs/guide leads to a heading of it.
  What a note says of a file that was removed is linked at the last revision that had it: https://github.com/<repository>/blob/<revision>/<path>.
* In PAGES an identifier in backquotes, with an underscore or a dot in it, is a word of the sources, and a path in backquotes is a path of the tree.
  Names of other projects are in ELSEWHERE. A line that names a revision speaks of that revision and is left alone.
* A piece of source that a page shows, between `// <shown: name>` and `// </shown>`, is on the page as it is in the source (SHOWN).
* A program of scripts/ that the guide names is executable in Git.
* What the page `How it works` of the web app calls tested names the test, and a gate runs it.
* FIGURES has every figure of the public network that a page repeats, with the query it is an answer to. A page that loses one has to lose its row.

The commands in docs/guide are parsed by the program itself (`cargo test -p solana-squared-node guide_`), and so are the paths of docs/guide/http-api.md.
"""
import json
import os
import re
import statistics
import registries
import subprocess
import sys
import urllib.parse
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGES = ["README.md", "panzk/README.md", "dsig-v2/README.md", "docs/guide/", "docs/manual/"]
SOURCES = (".lean", ".rs", ".ts", ".tsx", ".mjs", ".js", ".py", ".sh", ".toml", ".tsv", ".json", ".glsl", ".comp", ".sml", ".pnk", ".hex", ".c", ".h")
# Names that a page has from another repository or a standard, as regular expressions of the whole name.
ELSEWHERE_FILE = "scripts/docs_names_elsewhere.txt"
PUBLIC = "https://solsqrd.dregg.pro/node"
DEVNET = "https://api.devnet.solana.com"

# (source, the page that shows a part of it)
SHOWN = [("dsig-v2/crates/solana-squared-caller-sbf/src/lib.rs", "docs/guide/solana-programs.md")]

# (page, the text with the figure as a group, which figure, how far off it may be)
FIGURES = [
    ("docs/guide/monitoring.md", r"public vault \| (\d+) transactions", "transactions", 0.05),
    ("docs/guide/monitoring.md", r"transactions, ([\d.]+) million units, [\d,]+ lamports,", "million_units", 0.02),
    ("docs/guide/monitoring.md", r"million units, ([\d,]+) lamports,", "fees", 0.05),
    ("docs/guide/monitoring.md", r"The program, ([\d,]+) bytes", "program_bytes", 0),
    ("docs/guide/monitoring.md", r"first \d+ batches \(`(\w+)`\)", "vault", None),
    ("docs/manual/ch08-ledger-and-private-value.typ", r"some (\d+) transactions", "transactions", 0.05),
    ("docs/manual/ch08-ledger-and-private-value.typ", r"\[([\d.]+) million on Devnet", "million_units", 0.02),
    ("docs/manual/ch22-operations.typ", r"about ([\d,]+) lamports on Devnet", "fees", 0.05),
    ("docs/guide/following.md", r"wind time together, ([\d.]+) days on the public network", "days_to_freeze", 0.05),
    ("docs/guide/ledgers.md", r"wind time, ([\d.]+) days on the public network", "days_to_freeze", 0.05),
    ("docs/notes/solana-squared-devnet.md", r"slots after the lease: ([\d.]+) days without a batch", "days_to_freeze", 0.05),
    # What the page says until it has read the index, from which it takes the rest itself.
    ("dreggference/web/src/views/about.tsx", r'"about (\d+) million"', "million_units", 0.05),
]


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True, check=True).stdout


REV = None      # the commit that is read, or the working tree
BLOBS = []      # the Git that reads it: one for its thousands of files


def read(path):
    if REV:
        if not BLOBS:
            BLOBS.append(subprocess.Popen(["git", "-C", ROOT, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
        BLOBS[0].stdin.write(f"{REV}:{path}\n".encode())
        BLOBS[0].stdin.flush()
        head = BLOBS[0].stdout.readline().split()
        return "" if head[-1] == b"missing" else BLOBS[0].stdout.read(int(head[2]) + 1)[:-1].decode("utf-8", "replace")
    if not os.path.isfile(os.path.join(ROOT, path)):
        return ""  # another lane is moving it
    with open(os.path.join(ROOT, path), encoding="utf-8", errors="replace") as f:
        return f.read()


def registry(key):
    if REV:
        return registries.at(ROOT, REV, key)
    return registries.workspace(ROOT, key)


def prose(text):
    """The lines outside code blocks, with their numbers."""
    fenced = False
    for n, line in enumerate(text.split("\n"), 1):
        if line.lstrip().startswith("```"):
            fenced = not fenced
        elif not fenced:
            yield n, line


def headings(text):
    """The anchors that GitHub and the web app make of a page's headings."""
    slugs = set()
    for _, line in prose(text):
        if m := re.match(r"#{1,6}\s+(.*)", line):
            said = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", m[1]).strip().lower()
            slugs.add(re.sub(r"[^\w\- ]", "", said).replace(" ", "-"))
    return slugs


def links(files):
    there = set(files)
    for f in files:
        while "/" in f:
            f = f.rsplit("/", 1)[0]
            there.add(f)
    red, unknown = [], []
    for page in (f for f in files if f.endswith(".md")):
        for n, line in prose(read(page)):
            for target in re.findall(r"\]\(<?([^)\s>]+)>?(?:\s+\"[^\"]*\")?\)", line):
                if re.match(r"[a-zA-Z][\w+.-]*:|/", target):
                    continue
                path, _, anchor = target.partition("#")
                if path and "." not in path and "/" not in path:
                    continue  # mathematics: `f[x](t)`
                to = os.path.normpath(os.path.join(os.path.dirname(page), urllib.parse.unquote(path))) if path else page
                if to != "." and to not in there:
                    unknown.append((page, n, target, to))
                elif anchor and to.startswith("docs/guide/") and anchor not in headings(read(to)):
                    red.append(f"{page}:{n}: no heading #{anchor} in {to}")
    # An export or another checkout may not have emitted these files.
    for output in registries.outputs(registry(registries.ARTIFACTS)):
        there.add(output.rstrip("/"))
        while "/" in output:
            output = output.rsplit("/", 1)[0]
            there.add(output)
    unknown = [item for item in unknown if item[3] not in there]
    asked = "\n".join(sorted({u[3] for u in unknown}))
    out = subprocess.run(["git", "-C", ROOT, "check-ignore", "--no-index", "--stdin"], input=asked, capture_output=True, text=True, env=os.environ | {"GIT_WORK_TREE": ROOT}).stdout
    ignored = set(out.split("\n"))
    return red + [f"{p}:{n}: dead link {t}" for p, n, t, to in unknown if to not in ignored]


def shown():
    """Source that a page shows is the source: what stands between `// <shown: name>` and `// </shown>`."""
    red = []
    for source, page in SHOWN:
        for name, text in re.findall(r"^// <shown: (\w+)>\n(.*?)^// </shown>$", read(source), flags=re.S | re.M):
            if text.strip() not in read(page):
                red.append(f"{page}: `{name}` is not as {source} has it")
        if "// <shown: " not in read(source):
            red.append(f"{source}: shows nothing, and SHOWN names it")
    return red


def runs(files):
    """A program of scripts/ that a page of the guide names can be run by that name."""
    if REV:
        modes = {path: meta.split()[0] == "100755" for meta, _, path in (l.partition("\t") for l in git("ls-tree", "-r", REV, "scripts/").split("\n")) if path}
    else:
        modes = {f: os.access(os.path.join(ROOT, f), os.X_OK) for f in files if f.startswith("scripts/")}
    red = []
    for page in (f for f in files if f.startswith("docs/guide/") and f.endswith(".md")):
        for n, line in enumerate(read(page).split("\n"), 1):
            for said in re.findall(r"(?:^\s*(?:\$ )?|`)(?:\./)?(scripts/[\w./-]+)", line):
                if modes.get(said) is False and read(said).startswith("#!"):
                    red.append(f"{page}:{n}: {said} is not executable")
    return red


def tested():
    """What the page `How it works` calls tested names a test that the integrator runs."""
    page = "dreggference/web/src/views/about.tsx"
    gates, by = registry(registries.GATES).split(), re.findall(r'<Tested by="([^"]+)"', read(page))
    return [f"{page}: no registered gate runs {t}" for t in by if t not in gates]


def names(files):
    words, stems, named = set(), set(), set()
    for f in files:
        stems.update(re.findall(r"\w+", os.path.basename(f)))
        if f.endswith(SOURCES) and os.path.basename(f) != "check_docs.py":
            text = read(f)
            its = set(re.findall(r"\w+", text))
            words |= its
            # Files that a program writes or reads by name.
            named.update(re.findall(r"(?<![\w-])[\w-]{1,60}\.(?:toml|sh|md)\b", text))
            if f.endswith(".rs"):
                # What serde calls a variant.
                words.update(re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", "_", w).lower() for w in its if w[0].isupper() and len(w) < 80)
    tails = set()
    for f in files:
        parts = f.split("/")
        tails.update("/".join(parts[i:j]) for i in range(len(parts)) for j in range(i + 1, len(parts) + 1))
    elsewhere = [re.compile(l) for l in read(ELSEWHERE_FILE).split("\n") if l and not l.startswith("#")]
    red = []
    pages = [f for f in files if f.endswith((".md", ".typ")) and any(f == p or p.endswith("/") and f.startswith(p) for p in PAGES)]
    for page in pages:
        for n, line in prose(read(page)):
            if re.search(r"\brevision\b", line):
                continue
            for said in re.findall(r"`([^`\n]+)`", line):
                if any(e.fullmatch(said) for e in elsewhere):
                    continue
                if re.fullmatch(r"(?:\.\./)*[\w.-]+(?:/[\w.-]+)*\.(?:lean|rs|md|ts|tsx|mjs|py|toml|sh|tsv|typ)", said):
                    at = said.replace("../", "")
                    if at not in tails and at not in named and os.path.splitext(at)[0] not in tails:
                        red.append(f"{page}:{n}: no file `{said}`")
                elif re.fullmatch(r"(?:[A-Za-z]\w*/)*[A-Za-z]\w*(?:(?:\.|::)[A-Za-z]\w*)*'?", said) and re.search(r"[a-z0-9]_[a-z]|[A-Z]\w*\.[a-z]\w*", said):
                    for part in re.split(r"[./:]+", said.rstrip("'")):
                        # The page on monitoring leaves out what every metric's name begins with.
                        if part and part not in words and part not in stems and "solana_squared_" + part not in words:
                            red.append(f"{page}:{n}: no source has `{said}`" + ("" if part == said else f" ({part})"))
                            break
    return red


def ask(url, body=None):
    # Some front ends turn Python's own name away.
    request = urllib.request.Request(url, body and json.dumps(body).encode(), {"content-type": "application/json", "user-agent": "check-docs"})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)


def live(node):
    settled, before = [], ask(f"{node}/explore")["ok"]["batches"]
    vault = ask(f"{node}/explore/vault")["ok"]
    while before > 0:
        batches = ask(f"{node}/explore/batches/{before}")["ok"]["batches"]
        if not batches:
            break
        settled += [b["settled"] for b in batches if b.get("settled")]
        before = min(b["seq"] for b in batches)
    info = lambda key: ask(DEVNET, {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [key, {"encoding": "jsonParsed"}]})["result"]["value"]
    program = info(info(vault["program"])["data"]["parsed"]["info"]["programData"])
    middle = lambda k: statistics.median(b[k] for b in settled)
    true = {
        "vault": vault["vault"],
        "transactions": middle("transactions"),
        "million_units": middle("units") / 1e6,
        "fees": middle("fees"),
        # The 45 bytes before the program are the loader's own.
        "program_bytes": program["space"] - 45,
        # Without a batch, until anybody may freeze the vault.
        "days_to_freeze": (vault["lease_slots"] + vault["wind_slots"]) * vault["slot_ms"] / 86_400_000,
    }
    print(f"{len(settled)} batches of {node}: {true}")
    red = []
    for page, text, which, off in FIGURES:
        found = re.findall(text, read(page))
        if not found:
            red.append(f"{page}: no figure where FIGURES has {which}: /{text}/")
        for said in found:
            if off is None:
                good = said == true[which]
            else:
                value = float(said.replace(",", ""))
                # What a page rounds to a whole number may be off by the rounding.
                rounding = 0 if "." in said or "," in said else 0.5
                good = abs(value - true[which]) <= off * true[which] + rounding
            if not good:
                red.append(f"{page}: says {said} for {which}, and it is {true[which]}")
    return red


def main():
    global REV
    if sys.argv[1:2] == ["--live"]:
        red = live((sys.argv[2] if len(sys.argv) > 2 else PUBLIC).rstrip("/"))
    elif len(sys.argv) > 2 or sys.argv[1:2] and sys.argv[1].startswith("-"):
        sys.exit(__doc__)
    else:
        if len(sys.argv) > 1:
            REV = git("rev-parse", "--verify", sys.argv[1] + "^{commit}").strip()
            files = [f for f in git("ls-tree", "-r", "--name-only", REV).split("\n") if f]
        else:
            files = [f for f in git("ls-files").split("\n") if f and os.path.isfile(os.path.join(ROOT, f))]
        red = links(files) + shown() + runs(files) + tested() + names(files)
    print("\n".join(red) if red else "the documentation agrees")
    sys.exit(1 if red else 0)


if __name__ == "__main__":
    main()
