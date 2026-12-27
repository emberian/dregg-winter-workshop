#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Move the sealed batch and flow modules, retaining the original public paths.

Run python3 scripts/split_crates.py sequencing in a clean git archive of a
pre-split revision. Use python3 scripts/split_crates.py patch <old.diff >new.diff
from a checkout with origin/main after the move. Inspect with git apply --check.
"""

from collections import Counter
from pathlib import Path
import os
import re
import sys
import tomllib

sys.path.insert(0, "scripts")
import gate_census as census

Z, N, Q = "panzk-zkvm", "solana-squared-node", "panzk-sequencing"
C = Path("panzk/crates")
G = Path("scripts/integrator-gates.tsv")
SPDX = "// SPDX-License-Identifier: AGPL-3.0-or-later\n"
SEQ = "accountable_liveness blind_seq flow_curve flow_handover flow_keeper flow_share_proof operator pq_wallet round_layer slot_encrypt venue_superposition".split()
PINS = [
    "dreggference/web/wallet-ext/prover-wasm/src/lib.rs",
    "dreggference/web/wallet-ext/wallet-wasm/src/engine.rs",
]


def src(package):
    return C / package / "src"


def manifest(package):
    return C / package / "Cargo.toml"


def route(f):
    root = str(src(Z) / "solana_squared") + "/"
    if f.startswith(root):
        sub = f[len(root) :]
        if sub in ("economics/price.rs", "tape.rs") or sub.split("/")[0].removesuffix(
            ".rs"
        ).removesuffix("_tests") in (*SEQ, "flow_zero_leak"):
            return f.replace("/" + Z + "/", "/" + Q + "/", 1)
    return f


def translate():
    """Map a git-format patch. Hunk contents and blob IDs stay byte-for-byte intact."""
    import subprocess

    shared = {
        "batch.rs": "batch.rs",
        "wallet_book.rs": "pq_wallet.rs",
        "blind_combinatorial.rs": "dealer.rs",
        "evidence.rs": "../solana_squared.rs",
        "../solana_squared.rs": "../solana_squared.rs",
    }
    split = {
        os.path.normpath(src(Z) / "solana_squared" / a): os.path.normpath(src(Q) / "solana_squared" / b)
        for a, b in shared.items()
    }
    path = re.compile(rb"panzk/crates/[\w./-]+")
    output = []
    for block in re.split(rb"(?m)(?=^diff --git )", sys.stdin.buffer.read()):
        hdr, mark, hunks = block.partition(b"\n@@ ")

        def dest(m):
            f = m[0].decode()
            if f not in split:
                return route(f).encode()
            # A single patch may contain both implementations. Never send
            # an ambiguous change to a stale path. Test against the new tree.
            possible = []
            for target in [f, split[f]]:
                content = subprocess.run(["git", "show", "origin/main:" + target], capture_output=True)
                if content.returncode:
                    continue
                for hunk in hunks.split(b"\n@@ "):
                    old = b"\n".join(x[1:] for x in hunk.splitlines()[1:] if x.startswith((b" ", b"-")))
                    if not old.strip() or old not in content.stdout:
                        break
                else:
                    possible.append(target)
            if len(possible) != 1:
                sys.exit(f"Split or rebase the hunks by hand between {f} and {split[f]}")
            return possible[0].encode()

        if hdr.startswith(b"diff --git "):
            hdr = b"\n".join(
                path.sub(dest, line)
                if line.startswith((b"diff --git ", b"--- ", b"+++ ", b"rename ", b"copy "))
                else line
                for line in hdr.split(b"\n")
            )
        output.append(hdr + mark + hunks)
    sys.stdout.buffer.write(b"".join(output))


def change(s, a, b):
    if s.count(a) != 1:
        raise ValueError(f"expected one {a!r}, found {s.count(a)}")
    return s.replace(a, b, 1)


def take(s, start, end, sub=""):
    a = s.index(start)
    b = s.index(end, a)
    return s[:a] + sub + s[b:], s[a:b]


def write(f, s):
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(s)


def edit(f, a, b):
    write(f, change(f.read_text(), a, b))


def inventory(package):
    path = src(package) / "lib.rs"
    out = []
    census.walk(path, (), path.parent, out, set())
    return out


def gates(old, original, packages):
    tests = {p: inventory(p) for p in packages}
    total = sum((Counter(t) for t in tests.values()), Counter())
    if total != Counter(original):
        raise ValueError((total - Counter(original), Counter(original) - total))
    print("Unit tests", [(k, len(v)) for k, v in tests.items()])
    lines = []
    for line in G.read_text().splitlines(keepends=True):
        row = line.rstrip("\n").split("\t")
        if row[1:3] != [old, "lib"]:
            lines.append(line)
            continue
        filters, args = row[4], row[7]
        seen = set()
        for pkg, items in tests.items():
            matches = census.matches(items, filters, args)
            if not matches:
                continue
            if seen & matches:
                raise ValueError(f"duplicate names {matches & seen}")
            seen.update(matches)
            accept = " ".join(t for t in filters.split() if census.matches(items, t, args))
            lines.append("\t".join([row[0], pkg, *row[2:4], accept, *row[5:]]) + "\n")
        if not seen:
            lines.append(line)  # generated tests, checked against libtest on the builder
        elif seen != census.matches(original, filters, args):
            raise ValueError(line)
    write(G, "".join(lines))


def workspace(base, name, description):
    f = Path("Cargo.toml")
    text = f.read_text()
    for template in (
        '    "panzk/crates/%s",',
        '%s = { path = "panzk/crates/%s" }',
        "%s.opt-level = 1",
        "%s.opt-level = 3",
    ):
        anchor = template.replace("%s", base)
        text = change(text, anchor, template.replace("%s", name) + "\n" + anchor)
    write(f, text)
    return f'''[package]
name = "{name}"
description = "{description}"
version.workspace = true
edition.workspace = true
license.workspace = true
publish.workspace = true
'''


def lockfile(base, name):
    """All direct dependencies already have a single selected version in the old package."""
    f = Path("Cargo.lock")
    text = f.read_text().replace(
        ' "solana2-wallet",\n "solana2-names",', ' "solana2-names",\n "solana2-wallet",'
    )
    head, *rows = text.split("[[package]]\n")
    index = next(i for i, r in enumerate(rows) if r.startswith(f'name = "{base}"\n'))
    orig = tomllib.loads(rows[index])
    by_name = {k.split()[0]: k for k in orig["dependencies"]}
    cfg = tomllib.loads(manifest(name).read_text())
    deps = set()
    for table in [cfg, *cfg.get("target", {}).values()]:
        for kind in ("dependencies", "dev-dependencies", "build-dependencies"):
            deps.update(
                d.get("package", k) if isinstance(d, dict) else k
                for k, d in table.get(kind, {}).items()
            )

    def block(pkg, links):
        strings = "".join(f' "{s}",\n' for s in sorted(links))
        return f'name = "{pkg}"\nversion = "{orig["version"]}"\ndependencies = [\n{strings}]\n\n'

    rows[index] = block(base, [*orig["dependencies"], name])
    new = block(name, [by_name[k] if k != name else k for k in deps])
    rows.insert(next(i for i, x in enumerate(rows) if x.splitlines()[0] > new.splitlines()[0]), new)
    write(f, "[[package]]\n".join([head, *rows]))


def move(base):
    for p in sorted(src(base).rglob("*")):
        if not p.is_file():
            continue
        dest = Path(route(str(p)))
        if p != dest:
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                raise ValueError(dest)
            p.rename(dest)
    for pin in PINS:
        f = Path(pin)
        text = f.read_text()
        updated = re.sub("panzk/crates/[\\w./-]+", lambda m: route(m[0]), text)
        if text != updated:
            write(f, updated)


def dealer(low, high):
    # The opening dereferences to secret coordinates. Keep its only consumer
    # beside it, and share the tape arithmetic with the admission circuit.
    edit(high.with_suffix(".rs"), "mod tape;", "use panzk_sequencing::solana_squared::tape;")
    edit(low / "tape.rs", "pub(super) struct Tape", "pub struct Tape")
    edit(
        low.with_suffix(".rs"),
        "pub mod economics;",
        """pub mod economics;
#[doc(hidden)]
pub mod dealer;
#[doc(hidden)]
pub mod tape;""",
    )
    library = high / "blind_combinatorial.rs"
    s, proof = take(
        library.read_text(),
        "/// Venue-pinned verification key emitted by `private-defi-emit flow-dealer`.",
        "use dsig_certs::lrat_farkas",
        """pub use panzk_sequencing::solana_squared::dealer::DealerKey;
use panzk_sequencing::solana_squared::dealer::{
    PrivateTape, add_term, residue_tape, transform_tape, turbo_shake_words_digest,
};
use super::flow_curve::Q0;

""",
    )
    write(library, s)
    proof = change(proof, "struct PrivateTape(Tape);", "pub struct PrivateTape(pub Tape);")
    proof = change(proof, "pub(super) fn turbo_shake_words_digest", "pub fn turbo_shake_words_digest")
    for name in ["residue_tape", "add_term", "transform_tape"]:
        proof = change(proof, "\nfn " + name + "(", "\npub fn " + name + "(")
    admission = high / "blind_combinatorial/admission.rs"
    s = change(
        admission.read_text(),
        "use super::{BasisChannel, dealer_statement, dealer_tape};",
        "use super::BasisChannel;",
    )
    s, checks = take(
        s,
        "        let cert = &deal.v3s_certs[0];",
        "        let goods = [[0x30;",
        """        panzk_sequencing::solana_squared::dealer::check_dealer_tape(&deal);

""",
    )
    write(admission, s)
    import textwrap

    checks = textwrap.indent(textwrap.dedent(checks).rstrip(), "    ")
    write(
        low / "dealer.rs",
        SPDX
        + """//! Dealer proofs consume the private opening without exporting it.
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::{TurboShake256, digest50_framed};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use zeroize::Zeroizing;
use super::flow_curve::FLOW_DEGREE;

type Hash = [u8; 32];

"""
        + proof
        + """/// The dealer half of the cross-crate admission layout test.
#[cfg(feature = "deterministic-testing")]
pub fn check_dealer_tape(deal: &super::flow_curve::FlowKeyDeal) {
    let key = &deal.epoch_key;
"""
        + checks
        + "\n}\n",
    )


def sequencing():
    old = inventory(Z)
    original = manifest(Z).read_text()
    header = workspace(
        Z, Q, "Committee, sealed batches, slot encryption and flow orders for SolanaSquared"
    )
    deps = "dsig-field dsig-slab dsig-binfield dsig-realcrypto dsig-solana-wire dregg-authmesh dreggference-wire blake3 sha3 libm chacha20poly1305 curve25519-dalek ed25519-dalek libcrux-ml-kem pqtr-core pqtr-sched tee-verify-core zeroize".split()
    direct = original.split("[dependencies]\n")[1].split("\n[")[0]
    lines = [
        l.replace('features = ["alloc"]', 'features = ["std"]')
        for l in direct.splitlines()
        if l.partition(" = ")[0] in deps
    ]
    if len(deps) != len(lines):
        raise ValueError("check the sequencing dependencies against the current manifest")
    enables = "".join(
        '    "dep:' + line.split(" = ")[0] + '",\n' for line in lines if "optional = true" in line
    )
    write(
        manifest(Q),
        header
        + "\n[dependencies]\n"
        + "\n".join(lines)
        + """

[dev-dependencies]
tee-verify-core = { workspace = true, features = ["insecure-synthetic-pki"] }

[features]
# The wallet includes a subset of these modules by path, without the native implementation.
default = ["full"]
full = [
"""
        + enables
        + """]
flow-clearing-search = ["full"]
deterministic-testing = []
""",
    )
    edit(
        manifest(Z),
        "[dependencies]\n",
        "[dependencies]\npanzk-sequencing = { workspace = true, optional = true }\n",
    )
    edit(manifest(Z), "full = [\n", 'full = [\n    "dep:panzk-sequencing",\n')
    edit(
        manifest(Z),
        'flow-clearing-search = ["full"]',
        'flow-clearing-search = ["full", "panzk-sequencing/flow-clearing-search"]',
    )
    edit(
        manifest(Z),
        "deterministic-testing = []",
        'deterministic-testing = ["panzk-sequencing?/deterministic-testing"]',
    )
    lockfile(Z, Q)
    low = src(Q) / "solana_squared"
    high = src(Z) / "solana_squared"
    move(Z)
    lib = high.with_suffix(".rs")
    s = lib.read_text()
    # Older revisions predate this sibling of flow_curve. It uses its
    # module-private API and must be compiled on the same side of the cut.
    group = SEQ + (["flow_zero_leak"] if (low / "flow_zero_leak.rs").exists() else [])
    for m in group:
        s = change(s, f"pub mod {m};\n", "")
    s, refused = take(
        s,
        "/// Why the kernel refuses an action.",
        "// --- The kernel ---",
        "pub use panzk_sequencing::solana_squared::Refused;\n\n",
    )
    exports = (
        "pub use panzk_sequencing::solana_squared::{\n    "
        + ", ".join(group[:5])
        + ",\n    "
        + ", ".join(group[5:])
        + ",\n};\n\n"
    )
    write(lib, change(s, "pub mod agent;\n", exports + "pub mod agent;\n"))
    write(
        src(Q) / "lib.rs",
        SPDX
        + """//! Sequencing shares one privacy boundary. Only a verified committee lock can
//! construct a flow release context. Keep that constructor and seat secrets private.
#![deny(warnings)]

#[cfg(feature = "full")]
pub mod solana_squared;
""",
    )
    write(
        low.with_suffix(".rs"),
        SPDX
        + """//! Committee decisions and the data they certify.
use dregg_authmesh::digest50;
pub use dregg_authmesh::Digest50 as Digest;

"""
        + "".join("pub mod " + m + ";\n" for m in sorted([*group, "batch", "economics"]))
        + """
pub mod evidence {
    pub type Address = [u8; 32];
}

"""
        + refused.rstrip()
        + "\n",
    )
    edit(
        high / "evidence.rs",
        "pub type Address = [u8; 32];",
        "pub use panzk_sequencing::solana_squared::evidence::Address;",
    )
    edit(low / "economics/price.rs", "pub(super) const BPS:", "pub const BPS:")
    write(
        low / "economics.rs",
        SPDX
        + "mod price;\npub use price::{BPS, Prices, Quote, Usage, quote, sealed_fee, sealed_fees};\n",
    )
    edit(
        high / "economics.rs", "mod price;", "use panzk_sequencing::solana_squared::economics as price;"
    )
    wb = high / "wallet_book.rs"
    s, device = take(
        wb.read_text(),
        "/// What a device goes by:",
        "fn named(",
        "pub use super::pq_wallet::device_name;\n\n",
    )
    write(wb, change(s, "use dsig_field::keccak::shake256;\n", ""))
    edit(
        low / "pq_wallet.rs",
        "use crate::bushel_host::digest50;",
        "use dregg_authmesh::digest50;\nuse dsig_field::keccak::shake256;\n\n" + device.rstrip(),
    )
    write(
        low / "pq_wallet.rs",
        (low / "pq_wallet.rs").read_text().replace("super::wallet_book::device_name", "device_name"),
    )
    b = high / "batch.rs"
    s, imports = take(
        b.read_text(), "use dsig_binfield::zoda::", "use dsig_solana_wire::bridge_vault::"
    )
    s, err = take(
        s,
        "#[derive(Clone, Debug, PartialEq, Eq)]\npub enum BatchError",
        "/// Run the kernel on a batch",
        "pub use panzk_sequencing::solana_squared::batch::{Availability, BatchError, data_root, publish, unmatrix};\n\n",
    )
    s, data = take(s, "/// Matrix size includes", "// --- Settlement on L1 ---")
    s = change(s, "use crate::bushel_host::digest50;\n", "")
    write(b, change(s, "LegStatement, Refused, Rules", "LegStatement, Rules"))
    write(
        low / "batch.rs",
        SPDX
        + """//! Publication and openings shared by sealed and executed batches.
use super::{Digest, Refused, digest50};
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
"""
        + imports
        + "\n"
        + err
        + data.rstrip()
        + "\n",
    )
    dealer(low, high)
    gates(Z, old, [Z, Q])
    edit(
        Path("scripts/integrator.py"),
        'QUICK = ("panzk-zkvm",',
        'QUICK = ("panzk-zkvm", "panzk-sequencing",',
    )
    edit(
        Path("scripts/integrator.py"),
        'f[1] in ("panzk-zkvm",',
        'f[1] in ("panzk-zkvm", "panzk-sequencing",',
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["patch"]:
        translate()
    elif sys.argv[1:] == ["sequencing"] and not Path(".git").exists():
        sequencing()
    else:
        sys.exit("use patch, or sequencing in a clean export outside the checkout")
