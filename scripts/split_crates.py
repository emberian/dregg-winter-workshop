#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Move sequencing, VM and order modules, retaining the original public paths.

Run python3 scripts/split_crates.py sequencing in a clean git archive of a
pre-split revision. Use vm-orders on the resulting tree or an archive of the
sequencing revision. The ledger step follows vm-orders and extracts notes, consensus, the sealer and program clients. The node step moves
the runtime and isolates the prover payment worker. Use python3 scripts/split_crates.py patch <old.diff >new.diff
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
import registries

Z, N, Q = "panzk-zkvm", "solana-squared-node", "panzk-sequencing"
C = Path("panzk/crates")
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
        os.path.normpath(src(Z) / "solana_squared" / a): [
            os.path.normpath(src(Q) / "solana_squared" / b)
        ]
        for a, b in shared.items()
    }
    for a, b in {
        "solana_squared.rs": "solana_squared.rs",
        "solana_squared/step.rs": "solana_squared/step.rs",
        "solana_squared/step/state.rs": "solana_squared/step/encoding.rs",
        "solana_squared/step/fold.rs": "solana_squared/step/last_wire.rs",
        "solana_squared/step/claims.rs": "solana_squared/step/claims.rs",
        "solana_squared/step/last_wire.rs": "solana_squared/step/last_wire.rs",
        "solana_squared/step/last_wire/hiding.rs": "solana_squared/step/last_wire/hiding.rs",
    }.items():
        split.setdefault(str(src(Z) / a), []).append(str(src(O) / b))
    split[str(src(Z) / "lib.rs")] = [str(src(V) / "lib.rs")]

    def landed(name):
        return (
            subprocess.run(
                ["git", "cat-file", "-e", "origin/main:" + str(manifest(name))], capture_output=True
            ).returncode
            == 0
        )

    have_node, have_ledger, have_vm = landed(R), landed(L), landed(V)
    have_notes = landed(NOTES)
    if (
        have_vm
        and subprocess.run(
            ["git", "cat-file", "-e", "origin/main:" + str(src(O) / "solana_squared/fission.rs")],
            capture_output=True,
        ).returncode
        == 0
    ):
        split[str(src(Z) / "solana_squared/fission.rs")] = [str(src(O) / "solana_squared/fission.rs")]
    if have_notes:
        split[str(src(Z) / "solana_squared/bounty_hunter_tests.rs")] = [
            str(src(CONTRACTS) / "solana_squared/bounty_hunter_tests.rs"),
            str(src(CONTRACTS) / "solana_squared/hunt.rs"),
            str(src(L) / "solana_squared/bounty_hunter_tests.rs"),
        ]
        for rel in ("shielded_amm.rs", "shielded_amm/hiding.rs"):
            split[str(src(Z) / "solana_squared" / rel)] = [
                str(src(NOTES) / "solana_squared/note_keys.rs")
            ]
    if have_vm:
        split[str(src(Z) / "mldsa_book.rs")] = [str(src(V) / "mldsa_book.rs")]
    if have_node:
        if landed(PROVERS):
            split[str(src(N) / "book.rs")] = [str(src(BOOK) / "book.rs"), str(src(R) / "book.rs")]
            split[str(src(N) / "core/roots_tests.rs")] = [
                str(src(PROVERS) / "core/roots_tests.rs"),
                str(src(R) / "core/roots_tests.rs"),
            ]
        split[str(src(N) / "rehearse.rs")] = [
            str(src(H) / "rehearse/driver.rs"),
            str(src(H) / "rehearse/mod.rs"),
            str(src(R) / "rehearse_config.rs"),
        ]
        for rel in ["rehearse/run.rs", "rehearse/run/turn.rs", "rehearse/amid.rs"]:
            split[str(src(N) / rel)] = [str(src(H) / rel), str(src(R) / "rehearse_config.rs")]
        split[str(src(N) / "till.rs")] = [
            str(src(N) / "till/tests.rs"),
            str(src(R) / "prover_journal.rs"),
        ]
        split[str(src(N) / "front.rs")] = [
            str(src(R) / "front.rs"),
            str(src(WEB) / "front.rs"),
            str(src(WEB) / "server.rs"),
        ]
        split[str(src(N) / "confine.rs")] = [
            str(src(WEB) / "confinement.rs"),
            str(src(WEB) / "confine.rs"),
        ]
        split[str(src(N) / "wire.rs")] = [str(src(R) / "wire.rs"), str(src(W) / "wire.rs")]
        split[str(src(N) / "lib.rs")] = [str(src(R) / "lib.rs")]
        split[str(src(N) / "net.rs")] = [str(src(R) / "net.rs"), str(src(N) / "daemon.rs")]
        split[str(src(N) / "cli.rs")] = [str(src(R) / "cli.rs"), str(src(N) / "dispatch.rs")]
    if have_ledger:
        for key, existing in list(split.items()):
            if key.startswith(str(src(Z)) + "/"):
                existing.append(key.replace("/" + Z + "/", "/" + L + "/"))
    path = re.compile(rb"panzk/crates/[\w./-]+")
    output = []
    for block in re.split(rb"(?m)(?=^diff --git )", sys.stdin.buffer.read()):
        hdr, mark, hunks = block.partition(b"\n@@ ")

        def dest(m):
            f = m[0].decode()
            if f not in split:
                moved = vm_path(route(f)) if have_vm else route(f)
                if have_vm and any(
                    moved == str(src(Z) / "solana_squared" / name) for name in ORDER_FILES
                ):
                    moved = moved.replace("/" + Z + "/", "/" + O + "/", 1)
                if have_node and moved.startswith(str(src(N) / "rehearse") + "/"):
                    return moved.replace("/" + N + "/", "/" + H + "/").encode()
                if (
                    have_node
                    and moved.startswith(str(C / N) + "/")
                    and (
                        moved == str(C / N / "build.rs")
                        or (
                            moved.startswith(str(src(N)) + "/")
                            and not moved.startswith(str(src(N) / "bin") + "/")
                        )
                    )
                ):
                    moved = moved.replace("/" + N + "/", "/" + R + "/")
                if have_node and landed(PROVERS):
                    for pkg, rels in ((BOOK, BOOK_FILES), (PROVERS, PROVER_FILES)):
                        if moved in {str(src(R) / rel) for rel in rels}:
                            moved = moved.replace("/" + R + "/", "/" + pkg + "/")
                if (
                    have_ledger
                    and moved.startswith(str(src(Z)) + "/")
                    and not moved.startswith(str(src(Z) / "bin") + "/")
                ):
                    moved = moved.replace("/" + Z + "/", "/" + L + "/")
                if have_notes and moved.startswith(str(src(L) / "solana_squared") + "/"):
                    key = moved[len(str(src(L) / "solana_squared")) + 1 :].split("/")[0].split(".")[0]
                    if key in (*APPLICATIONS, "forced_inbox_tests"):
                        moved = moved.replace("/" + L + "/", "/" + APPS + "/")
                    elif key in (*CONTRACT_MODULES, "bounty_hunter_tests", "bounty_division_rows"):
                        moved = moved.replace("/" + L + "/", "/" + CONTRACTS + "/")
                    elif key == "lattice_tibe":
                        moved = moved.replace("/" + L + "/", "/" + TIBE + "/")
                    elif key in (*NOTE_MODULES, "shielded_sync"):
                        moved = moved.replace("/" + L + "/", "/" + NOTES + "/")
                    elif key in (
                        *CONSENSUS_MODULES,
                        "samasika_span",
                        "samasika_tests",
                        "samasika_span_tests",
                        "samasika_keys_tests",
                    ):
                        moved = moved.replace("/" + L + "/", "/" + CONSENSUS + "/")
                if have_notes and moved.startswith(str(src(L) / "agile_verifier")):
                    moved = moved.replace("/" + L + "/", "/" + CONTRACTS + "/")
                if have_notes and moved == str(src(L) / "commons_mind.rs"):
                    moved = str(src(APPS) / "commons_mind.rs")
                return moved.encode()
            # A single patch may contain both implementations. Never send
            # an ambiguous change to a stale path. Test against the new tree.
            possible = []
            for target in dict.fromkeys([f, *split[f]]):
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
    for path in registries.workspace_paths(Path.cwd(), registries.GATES):
        text = path.read_text()
        revised = move_gates(text, old, tests, original)
        if revised != text:
            write(path, revised)


def move_gates(text, old, tests, original):
    lines = []
    for line in text.splitlines(keepends=True):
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
    return "".join(lines)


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


# Run after the sequencing cut.
import textwrap

V = "panzk-vm"
UPPER = {"solana_squared", "commons_mind", "agile_verifier", "transparent320", "bin"}


def vm_path(f):
    p = str(src(Z)) + "/"
    if f.startswith(p) and f[len(p) :].split("/")[0].split(".")[0] not in UPPER:
        return f.replace("/" + Z + "/", "/" + V + "/", 1)
    if f == str(C / Z / "build.rs"):
        return str(C / V / "build.rs")
    return f


def vm():
    original = inventory(Z)
    header = workspace(Z, V, "Semantic VM, settlement spines, Bushel host and proof certificates")
    old = manifest(Z).read_text()
    body = old[old.index("[dependencies]") :]
    body = change(body, "panzk-sequencing = { workspace = true, optional = true }\n", "")
    body = change(body, '    "dep:panzk-sequencing",\n', "")
    body = change(body, ', "panzk-sequencing/flow-clearing-search"', "")
    body = change(body, '["panzk-sequencing?/deterministic-testing"]', "[]")
    body = change(body, 'panzk-zkvm = { path = "."', 'panzk-vm = { path = "."')
    write(manifest(V), header + "\n" + body)
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\npanzk-vm = { path = "../panzk-vm", default-features = false }\n',
    )
    # Keep all feature flags, including those used by tests and non-default builds.
    for feature in tomllib.loads(body)["features"]:
        if feature == "default":
            continue
        needle = "\n" + feature + " = ["
        i = s.index(needle) + len(needle)
        addition = '"panzk-vm/' + feature + '"'
        if s[i] == "\n":
            addition = "\n    " + addition + ","
        elif s[i] != "]":
            addition += ", "
        s = s[:i] + addition + s[i:]
    write(manifest(Z), s)
    lockfile(Z, V)
    edit(
        C / Z / "examples/proof_size_accounting.rs",
        '"../src/zolean_corpus.export"',
        '"../../panzk-vm/src/zolean_corpus.export"',
    )
    pins = [
        Path(f)
        for f in [
            "dreggference/crates/dreggference-node/src/protocol_lab/zolean.rs",
            "dreggference/web/wallet-ext/prover-wasm/src/lib.rs",
            "dreggference/web/wallet-ext/prover-wasm/src/uniform_blind_vc.rs",
            "dreggference/web/wallet-ext/wallet-wasm/src/lib.rs",
            "dreggference/web/wallet-ext/wallet-wasm/src/uniform_blind_vc.rs",
            "dsig-v2/crates/dsig-slab/tests/slab_law1_ast_gate.rs",
            "scripts/check-payouts",
            "scripts/lean_spec_locks.json",
            "scripts/integrator.py",
        ]
    ]
    for f in pins:
        if not f.exists():
            continue
        x = f.read_text()
        x = re.sub(r"panzk/crates/panzk-zkvm/src/[\w./-]+", lambda m: vm_path(m[0]), x)
        if f.name == "integrator.py":
            x = x.replace('QUICK = ("panzk-zkvm",', 'QUICK = ("panzk-zkvm", "panzk-vm",')
            x = x.replace('f[1] in ("panzk-zkvm",', 'f[1] in ("panzk-zkvm", "panzk-vm",')
        write(f, x)
    for p in [C / Z / "build.rs", *sorted(src(Z).rglob("*"))]:
        if not p.is_file():
            continue
        dest = Path(vm_path(str(p)))
        if p == dest:
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            raise ValueError(dest)
        p.rename(dest)
        if dest.suffix != ".rs":
            continue
        x = dest.read_text()
        # Only change file lookups. Protocol labels, in particular panzk-zkvm/*, stay verbatim.
        x = re.sub(r'"((?:\.\./)+)(artifacts|descriptors|tests)/', r'"\1../panzk-zkvm/\2/', x)
        x = x.replace('env!("CARGO_MANIFEST_DIR"),', 'env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",')
        x = x.replace(
            'std::path::Path::new(env!("CARGO_MANIFEST_DIR"))',
            'std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm")',
        )
        x = x.replace(
            'Path::new(env!("CARGO_MANIFEST_DIR"))\n',
            'Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm")\n',
        )
        write(dest, x)
    low = src(V)
    high = src(Z)
    s = (low / "lib.rs").read_text()
    exports = ""
    for name in sorted(UPPER - {"bin"}):
        decl = f'#[cfg(feature = "full")]\npub mod {name};\n'
        if decl not in s:
            continue
        s = change(s, decl, "")
        exports += decl
    # Keep wallet policy in the ledger. The generic book and its quorum reader also
    # serve witnessed calls in the VM, without an edge back to wallet or order crates.
    f = low / "mldsa_book.rs"
    body = f.read_text()
    start = body.index("/// The arrays of the signature")
    end = body.index("    let s = mldsa65::verify_trace(", start)
    adapter = body[start:end]
    imports = "use crate::solana_squared::{pq_wallet::WALLET_CTX, step::wide};"
    body = change(body, imports + "\n", "")
    body = change(
        body,
        adapter,
        """/// Lay out the verifier trace of an already formatted message. The ledger
/// supplies its fixed wallet domain and digest encoding in its `lay` adapter.
pub fn lay_formatted(pk: &[u8], m: Vec<u8>, sig: &[u8], roots: &[u64; 256]) -> Option<Vec<u64>> {
""",
    )
    write(f, body)
    write(
        high / "mldsa_book.rs",
        SPDX
        + """//! Wallet policy for the VM's ML-DSA book.
pub use panzk_vm::mldsa_book::*;
use dsig_realcrypto::mldsa65;
"""
        + imports
        + "\n\n"
        + adapter
        + """    lay_formatted(pk, m, sig, roots)
}
""",
    )
    exports += '#[cfg(feature = "full")]\npub mod mldsa_book;\n'
    write(low / "lib.rs", s)
    for file, key, doc in [
        ("sbpf_zk_exec/cpi", "signers_of", "The ledger checks the same call signer set as the VM."),
        (
            "sbpf_zk_exec/sparse",
            "at_entry",
            "Ledger calls can share the program image at a different entry.",
        ),
        (
            "sbpf_zk_exec/sparse",
            "code_page",
            "The ledger supplies code pages and their proofs to the VM.",
        ),
        (
            "sem_vm",
            "assemble_owned_with_room",
            "Ledger proving uses the VM assembler with an assigned room.",
        ),
        ("sem_vm", "keccak_form", "Expose the same Keccak layout to the ledger."),
        ("sem_vm", "build_plain_layout", "The last wire reads the exact layout used by VM proving."),
        (
            "sem_vm",
            "params(&self, layout: &Layout) -> Result<BinPcsParams",
            "Ledger openings share the VM policy parameters.",
        ),
        (
            "transparent_child",
            "record_binpcs_header",
            "The ledger serializes the same header as the child verifier.",
        ),
        (
            "sem_vm",
            "shape_in_room",
            "The step and closing crates size their proof rooms through the same VM shape calculation.",
        ),
        (
            "transparent_child",
            "with_marks",
            "The ledger records the same transcript marks as the VM proof producer.",
        ),
        (
            "verifier_machine",
            "append_main_block",
            "The ledger appends each proof to the verifier heap using the VM layout.",
        ),
    ]:
        f = low / (file + ".rs")
        i = f.read_text().index("pub(crate) fn " + key)
        indent = " " * (i - f.read_text().rindex("\n", 0, i) - 1)
        edit(f, "pub(crate) fn " + key, "/// " + doc + "\n" + indent + "pub fn " + key)
    f = low / "witnessed_call.rs"
    if "pub(crate) fn call_root(" in f.read_text():
        edit(
            f,
            "pub(crate) fn call_root(",
            "/// The ledger agent commits to the same response shape and call as the VM.\npub fn call_root(",
        )
    edit(
        low / "bushel_host.rs",
        "pub(crate) use dregg_authmesh::{digest50, words_bytes};",
        "/// Shared framing for host and ledger commitments.\npub use dregg_authmesh::{digest50, words_bytes};",
    )
    edit(
        low / "verifier_machine.rs",
        "#[cfg(test)]\n    pub(crate) fn checks(",
        '#[cfg(any(test, feature = "deterministic-testing"))]\n    #[doc(hidden)]\n    pub fn checks(',
    )
    edit(
        low / "transparent_child.rs",
        "pub(crate) fn duplex_call",
        "/// Shared by the verifier and its ledger transcript tests.\npub fn duplex_call",
    )
    # Resolved cross-crate references from the execution adapter, ledger
    # instruction recorder, certificate verifier and shape emitters.
    for file, members in {
        "vk_refine": ["fn zlnames("],
        "vk_registry": ["fn check_certificate(", "fn id_of("],
        "sbpf_zk_exec/address": ["fn shown_by("],
        "sbpf_zk_exec": ["mod address;", "fn trace_run(", "fn recorded_calls("],
        "solana_slot/partial_zk": [
            "struct Known<",
            "fn new(",
            "enum Act ",
            "fn accounts(",
            "fn instruction_act(",
            "struct Running ",
            "lamports: u64,",
            "token: Option<DecodedTokenAccount>,",
            "fn of(",
            "fn step_ports(",
            "fn advance(",
        ],
        "transparent_child": [
            "type HeaderParts ",
            "struct Form ",
            "header_parts: HeaderParts,",
            "header: (usize, Vec<u64>),",
            "shape: [String; 3],",
            "fn parts(",
            "fn of<E:",
            "fn render<E:",
            "fn fixture_files<E:",
        ],
    }.items():
        for member in members:
            edit(low / (file + ".rs"), "pub(crate) " + member, "pub " + member)
    if "fn price_call(" in (low / "zktls_oracle.rs").read_text():
        # Only the agent fixture needs a concrete Call. Both test binaries include
        # exactly the same price terms, receipt parser and recorded inputs.
        f = low / "zktls_oracle.rs"
        s = f.read_text()
        s, call = take(
            s, "        /// The price fixture as a call that an agent", "        fn token(caveat_id:"
        )
        s, terms = take(s, "        fn price_terms(notary:", "        fn token(caveat_id:")
        s, pins = take(
            s,
            "        /// Seat pins from a fixture",
            "        pub(crate) fn quote_pins(",
            '        include!("zktls_oracle/price_fixture.rs");\n\n',
        )
        s, values = take(
            s,
            "    pub(crate) const SNI:",
            "    pub(crate) const REQUEST_ECHO:",
            '    include!("zktls_oracle/price_request.rs");\n',
        )
        parts = []
        for item in ("PRICE", "PRICE_PINS", "QUOTE_PINS", "PRICE_ROOT"):
            i = s.index("        const " + item + ":")
            while s[:i].splitlines()[-1].lstrip().startswith("///"):
                i = s.rindex("\n", 0, i - 1) + 1
            j = s.index("));\n", i) + 4
            parts.append(s[i:j])
            s = s[:i] + s[j:]
        write(f, s)
        write(low / "zktls_oracle/price_request.rs", SPDX + textwrap.dedent(values))
        write(
            low / "zktls_oracle/price_fixture.rs",
            SPDX + textwrap.dedent("".join(parts) + pins + terms).rstrip() + "\n",
        )
        f = high / "solana_squared/agent_tests.rs"
        s = change(
            f.read_text(),
            "use crate::zktls_oracle::tests::pqtlsn::price_call;",
            "use price::price_call;",
        )
        write(
            f,
            s.rstrip()
            + """

    mod price {
        use crate::bushel_host::{Digest50, PrincipalId};
        use crate::zktls_oracle::{CaveatJsonSegment, PqTlsnOracleCaveat, PqTlsnOracleTranscript};
        use panzk_zktls::request_commitment;
        use panzk_zktls::pqtlsn_receipt::{VerifiedReceipt, seat_key_digest, seat_key_pair, verify_receipt};
        use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt;
        include!("../../../panzk-vm/src/zktls_oracle/price_request.rs");
        include!("../../../panzk-vm/src/zktls_oracle/price_fixture.rs");

    """
            + textwrap.indent(textwrap.dedent(call).rstrip(), "    ")
            + """
    }
    """,
        )
    # The image cache assumes these fields cannot change after construction.
    # The ledger only reads them. Do not export mutable fields.
    edit(
        low / "sbpf_zk_exec/cpi.rs",
        "impl Program {\n",
        """impl Program {
    /// Input to the ledger's program commitment. The cached image remains immutable.
    pub fn code(&self) -> &[u64] { &self.code }
    pub fn rodata(&self) -> &[u8] { &self.rodata }
    pub fn entry(&self) -> usize { self.entry }
    pub fn version(&self) -> super::SbpfVersion { self.version }

""",
    )
    for file in ["evidence", "private_l3", "private_l3/tier", "private_l3/world", "step/l1_claims"]:
        f = high / "solana_squared" / (file + ".rs")
        x = f.read_text()
        for a, b in [
            ("p.code.iter()", "p.code().iter()"),
            ("p.code.clone()", "p.code().to_vec()"),
            ("program.code.clone()", "program.code().to_vec()"),
            ("p.rodata.clone()", "p.rodata().to_vec()"),
            ("&p.code, &p.rodata", "p.code(), p.rodata()"),
            ("&code, &p.rodata]", "&code, p.rodata()]"),
        ]:
            x = x.replace(a, b)
        write(f, re.sub(r"\b(p|program|runtime\(\))\.(version|entry)\b(?!\()", r"\1.\2()", x))
    for file, member in [
        ("sem_vm", "to_bytes"),
        ("sbpf_zk_exec/sparse", "fits"),
        ("sbpf_zk_exec/sparse", "roots"),
        ("sbpf_zk_exec/sparse", "digest_from_roots"),
    ]:
        edit(low / (file + ".rs"), "pub(crate) fn " + member + "(", "pub fn " + member + "(")
    edit(
        low / "sem_vm.rs",
        "#[cfg(test)]\n        PLAIN_LAYOUTS.set",
        '#[cfg(any(test, feature = "deterministic-testing"))]\n        PLAIN_LAYOUTS.set',
    )
    edit(
        low / "sem_vm.rs",
        "#[cfg(test)]\nthread_local! {\n    pub(crate) static PLAIN_LAYOUTS:",
        '#[cfg(any(test, feature = "deterministic-testing"))]\nthread_local! {\n    #[doc(hidden)]\n    pub static PLAIN_LAYOUTS:',
    )
    edit(low / "sem_vm.rs", "pub(crate) fn table_params(", "pub fn table_params(")
    f = high / "solana_squared/step/l1_claims.rs"
    write(
        f,
        f.read_text().replace(
            '&mut bound(b"program"), n).code;', '&mut bound(b"program"), n).code().to_vec();'
        ),
    )
    # The ignored survey needs a ledger input and the VM's private cut layout.
    # Let its caller supply the room, leaving the exact layout computation in the VM.
    f = low / "sem_vm.rs"
    s, survey = take(
        f.read_text(),
        "    /// What the cuts make of the tables of the rooms L1",
        "    #[test]\n    fn deferred_opening_encoding",
    )
    lines = survey.splitlines()
    i = next(i for i, l in enumerate(lines) if "let shape =" in l)
    j = next(i for i, l in enumerate(lines) if l == "        }")
    report = (
        "\n".join(lines[i:j])
        .replace("step_book()", "self")
        .replace("&room.counts().unwrap()", "counts")
    )
    survey = (
        "\n".join(
            [
                *lines[:i],
                "            step_book().print_room_cuts(name, &room.counts().unwrap());",
                *lines[j:],
            ]
        )
        + "\n"
    )
    write(
        f,
        s.rstrip()
        + """

/// Diagnostic support for the ledger's ignored room survey.
#[cfg(feature = "deterministic-testing")]
impl SemVmProgram {
    #[doc(hidden)]
    pub fn print_room_cuts(&self, name: &str, counts: &SemTileCounts) {
"""
        + textwrap.indent(textwrap.dedent(report), "        ")
        + """
    }
}
""",
    )
    exports += (
        """
#[cfg(test)]
pub mod sem_vm {
    pub use panzk_vm::sem_vm::*;
    mod tests {
"""
        + textwrap.indent(survey.rstrip(), "    ")
        + """
    }
}
"""
    )
    f = low / "uniform_blind_vc.rs"
    s = f.read_text()
    if "fn hiding_machine_credential()" in s:
        s, fixture = take(
            s,
            "    const OPS_ALL: u64",
            '    #[cfg(feature = "full")]\n    #[test]\n    fn hiding_machine_credential',
            '    include!("uniform_blind_vc/fixture.rs");\n\n',
        )
        s, test = take(
            s,
            '    #[cfg(feature = "full")]\n    #[test]\n    fn hiding_machine_credential',
            "    #[test]\n    fn lean_slbc_witness",
        )
        write(low / "uniform_blind_vc/fixture.rs", SPDX + textwrap.dedent(fixture).rstrip() + "\n")
        write(f, s)
        exports += (
            """
#[cfg(all(test, feature = "cap-fold"))]
pub mod uniform_blind_vc {
    pub use panzk_vm::uniform_blind_vc::*;
    mod tests {
        use super::*;
        use crate::tab::TabSigner;

        // This cross-crate case uses only a subset of the shared fixture.
        #[allow(dead_code)]
        mod fixture {
            use super::*;
            include!("../../panzk-vm/src/uniform_blind_vc/fixture.rs");
"""
            + textwrap.indent(
                test.rstrip().replace(
                    '    #[cfg(feature = "full")]\n    #[test]\n    fn hiding_machine_credential()',
                    "    pub(super) fn check()",
                ),
                "        ",
            )
            + """
        }

        #[test]
        fn hiding_machine_credential() {
            fixture::check()
        }
    }
}
"""
        )
    write(
        high / "lib.rs",
        SPDX
        + """//! Public paths for the semantic VM and SolanaSquared applications.
#![deny(warnings)]

pub use panzk_vm::*;

"""
        + exports,
    )
    gates(Z, original, [Z, V])


O = "panzk-orders"
FROZEN = "dreggference/web/wallet-ext/wallet-wasm/src/frozen_reader.rs"
ORDER_FILES = ["accounts.rs", "step/keys.rs", "step/orders.rs", "step/orders_tests.rs"]


def orders():
    original = inventory(Z)
    header = workspace(
        Z, O, "SolanaSquared account and claim encodings, signed orders and last wire proofs"
    )
    write(
        manifest(O),
        header
        + """
[dependencies]
panzk-vm = { workspace = true }
dsig-field = { workspace = true, features = ["std"] }
dsig-binfield = { workspace = true }
dsig-slab = { workspace = true }
dsig-solana-wire = { path = "../../../dsig-v2/crates/dsig-solana-wire", default-features = false, features = ["std"] }

[features]
deterministic-testing = []
""",
    )
    edit(
        manifest(Z),
        "[dependencies]\n",
        "[dependencies]\npanzk-orders = { workspace = true, optional = true }\n",
    )
    edit(manifest(Z), "full = [\n", 'full = [\n    "dep:panzk-orders",\n')
    edit(
        manifest(Z),
        "deterministic-testing = [",
        'deterministic-testing = ["panzk-orders?/deterministic-testing", ',
    )
    lockfile(Z, O)
    low = src(O) / "solana_squared"
    high = src(Z) / "solana_squared"
    write(
        src(O) / "lib.rs",
        SPDX
        + """//! Wire values and orders shared by the host and the step book.
#![deny(warnings)]

use panzk_vm::{sem_vm, transparent_child};
pub mod solana_squared;
""",
    )
    for sub in ORDER_FILES:
        dest = low / sub
        dest.parent.mkdir(parents=True, exist_ok=True)
        (high / sub).rename(dest)
    for path in [*PINS, FROZEN]:
        p = Path(path)
        write(
            p,
            p.read_text()
            .replace(Z + "/src/solana_squared/step/keys.rs", O + "/src/solana_squared/step/keys.rs")
            .replace(Z + "/src/solana_squared/accounts.rs", O + "/src/solana_squared/accounts.rs"),
        )
    edit(
        Path(FROZEN),
        "mod state;",
        """mod state;
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/encoding.rs"]
mod encoding;""",
    )
    f = high.with_suffix(".rs")
    s = change(
        f.read_text(),
        "use crate::bushel_host::{Digest50, digest50};",
        "use crate::bushel_host::digest50;",
    )
    s, base = take(
        s,
        "pub type Digest = Digest50;",
        "/// Amounts of assets.",
        """pub use panzk_orders::solana_squared::{Account, Asset, Balances, Delta, Digest, Key, Leg, LegStatement, NATIVE, VkAccount, bump, net, solana_key};

""",
    )
    s, accounts = take(
        s, "/// Amounts of assets.", "pub use accounts::{Account, VkAccount, bump, net};\n"
    )
    s = change(s, "pub use accounts::{Account, VkAccount, bump, net};\n", "")
    s, delta = take(s, "/// A leg's movement of one asset", "fn of_deltas(")
    s, leg = take(
        s, "/// An update of a [`VkAccount`].", "/// How the Solana accounts an action writes"
    )
    s, states = take(s, "impl VkAccount {", "    /// The account after an accepted leg.")
    s, after = take(s, "    /// The account after an accepted leg.", "/// Add a deposit to an account")
    # Keep the kernel's private transition at the call site.
    import textwrap

    after = (
        textwrap.dedent(after.rstrip()[:-1])
        .replace("fn after<P>(&self,", "fn after<P>(account: &VkAccount,")
        .replace("Result<Self,", "Result<VkAccount,")
        .replace("self.clone()", "account.clone()")
        .replace("self.nonce", "account.nonce")
    )
    s = change(s, "let after = v.after(g)?;", "let after = after(v, g)?;")
    write(
        f,
        change(
            s, "/// Add a deposit to an account", after.rstrip() + "\n\n/// Add a deposit to an account"
        ),
    )
    write(
        low.with_suffix(".rs"),
        SPDX
        + """//! Account and leg encodings shared by actions and orders.
use panzk_vm::bushel_host::{Digest50, digest50};
pub mod step;

"""
        + base
        + accounts
        + "pub use accounts::{Account, VkAccount, bump, net};\n\n"
        + delta
        + leg
        + states.rstrip()
        + "\n}\n",
    )
    f = high / "step.rs"
    s = f.read_text()
    s = change(
        s,
        "pub mod orders;",
        "pub use panzk_orders::solana_squared::step::{DEPTH, KEY_DEPTH, LIMIT, Moves, Root, StepError, chain, orders, wide};\nuse panzk_orders::solana_squared::step::{FUEL, chain_from, encoding, keys};\npub(crate) use panzk_orders::solana_squared::step::{ZERO, h};",
    )
    s = change(s, "mod keys;\n", "")
    s = change(s, "HashSpongeKind, ", "")
    s, constants = take(s, "/// Lean `Dg`: four words.", "const STEP_SEMSTATE:")
    s, hashing = take(s, "pub(super) fn h(", "mod state;")
    s, errors = take(
        s, "/// Why the operator cannot make a batch.", "/// An empty account of the verifier key"
    )
    s, moves = take(
        s, "/// What moves into an account:", "/// How a leg or a change of key is authorized:"
    )
    write(
        f,
        s.replace("Account, Balances, Digest, NATIVE, VkAccount", "Account, Digest, NATIVE, VkAccount"),
    )
    prefix = "pub use keys::{"
    keys = next(t for t in s.splitlines() if t.startswith(prefix))
    constants = constants.replace("pub(crate) const ZERO", "pub const ZERO").replace(
        "const FUEL:", "pub const FUEL:"
    )
    hashing = hashing.replace("pub(super) fn h(", "pub fn h(").replace(
        "fn chain_from(", "pub fn chain_from("
    )
    moves = moves.replace("    fn words(", "    pub fn words(")
    write(
        low / "step.rs",
        SPDX
        + """//! Signed orders and the account and claim encodings used to verify them.
use super::{Account, Balances, Digest, NATIVE};
use crate::sem_vm::{HashSpongeKind, SemVmError};
use dsig_solana_wire::ledger_run as wire;

pub mod claims;
pub mod encoding;
pub mod keys;
pub mod last_wire;
pub mod orders;

"""
        + keys
        + "\n\n"
        + constants
        + hashing
        + errors
        + moves.rstrip()
        + """

// Closed-book negative fixtures use signatures deliberately outside the signer API.
#[cfg(feature = "deterministic-testing")]
#[doc(hidden)]
pub mod test_support {
    use super::*;
    pub fn digit(m: &Root, j: usize) -> u64 { keys::digit(m, j) }
    pub trait TestKey {
        fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature;
    }
    impl TestKey for Keys {
        fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature {
            Keys::show(self, nonce, m, salt)
        }
    }
    pub trait TestSignature {
        fn one_time_key(&self, nonce: u64, m: &Root) -> Root;
    }
    impl TestSignature for Signature {
        fn one_time_key(&self, nonce: u64, m: &Root) -> Root {
            Signature::one_time_key(self, nonce, m)
        }
    }
}
""",
    )
    edit(low / "step/keys.rs", "pub(super) fn sizing()", "pub fn sizing()")
    for f in [high / "step/closed_tests.rs", high / "step_tests.rs"]:
        write(
            f,
            f.read_text()
            .replace(
                "use super::keys::digit;",
                "use panzk_orders::solana_squared::step::test_support::digit;",
            )
            .rstrip()
            + "\n\nuse panzk_orders::solana_squared::step::test_support::{TestKey, TestSignature};\n",
        )
    f = low / "step/orders.rs"
    s = (
        f.read_text()
        .replace("pub(in super::super) fn slip(", "pub fn slip(")
        .replace("pub(super) fn arena(", "pub fn arena(")
        .replace("pub(super) fn execute(", "pub fn execute(")
    )
    write(f, change(s, "../../../artifacts/", "../../../../panzk-zkvm/artifacts/"))
    if "pub(in super::super) fn slips(" in s:
        edit(f, "pub(in super::super) fn slips(", "pub fn slips(")
        # Filled orders and venue execution must commit to exactly the
        # same sequence of roots, including the optional price word.
        file = high / "fission.rs"
        t, ask = take(
            file.read_text(),
            "/// An order as the pool sees it",
            "/// `⌈amount * r⌉`",
            "pub use panzk_orders::solana_squared::fission::Ask;\n\n",
        )
        t, blocks = take(
            t,
            "/// An order with what it was paid, as the proof",
            "/// A leg of a pool's account:",
            """use panzk_orders::solana_squared::fission::block;
pub(super) use panzk_orders::solana_squared::fission::{blocks, how};

""",
        )
        write(file, t)
        write(
            low / "fission.rs",
            SPDX
            + """//! Market order blocks shared with signed orders.
use super::step::Root;

"""
            + ask
            + blocks.replace("fn block(", "pub fn block(").replace("pub(super) fn ", "pub fn ").rstrip()
            + "\n",
        )
        edit(low.with_suffix(".rs"), "pub mod step;", "pub mod fission;\npub mod step;")
    f = high / "step/claims.rs"
    s, claim = take(
        f.read_text(),
        "/// One thing a transaction did,",
        "/// What shows a batch's claims.",
        "pub use panzk_orders::solana_squared::step::claims::{Claim, EvItem, handover};\n\n",
    )
    write(
        f,
        s.replace("narrow, record, short", "narrow, short").replace(
            "Account, Backend, Delta", "Backend, Delta"
        ),
    )
    write(
        low / "step/claims.rs",
        SPDX
        + """//! Claims and the digests that orders sign.
use dsig_solana_wire::ledger_run::Crossing;
use super::{Account, Moves, Root, chain, encoding::record};

"""
        + claim.rstrip()
        + "\n",
    )
    f = high / "step/state.rs"
    s, codec = take(
        f.read_text(),
        "/// Back, for a digest whose last",
        "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub(super) struct Kept",
        "pub use super::encoding::*;\n\n",
    )
    s, record = take(s, "fn port_words(", "/// The ledger, as its operator holds it.")
    write(f, s.replace("Account, Balances, Digest, LIMIT, NATIVE,", "Account, Digest, NATIVE,"))
    write(
        low / "step/encoding.rs",
        SPDX
        + """//! The fixed account record shared by the browser, native state and claim digests.
use super::{Account, Balances, Digest, LIMIT, NATIVE, Root, ZERO, chain, wide};

"""
        + codec.replace("pub(crate) fn", "pub fn")
        + record.replace("pub(super) fn record", "pub fn record").rstrip()
        + "\n",
    )
    f = high / "step/fold.rs"
    s = change(
        f.read_text(),
        "pub(super) const STATEMENT_AT: usize = 9;",
        "use panzk_orders::solana_squared::step::last_wire::runs_file;",
    )
    s, runs = take(s, "pub(super) fn runs_file<", "/// The descriptors of a tree of proofs")
    write(
        f,
        s.replace(
            "use crate::transparent_child::{TransparentChild, TransparentChildTrace};",
            "use crate::transparent_child::TransparentChild;",
        ),
    )
    f = high / "step/last_wire.rs"
    s = f.read_text()
    s, imports = take(s, "use super::fold::{STATEMENT_AT, runs_file};", "use crate::sem_vm::{")
    s, impl = take(s, "impl Batch {", "/// A block or more that a tree")
    tests = '#[cfg(test)]\n#[path = "last_wire_tests.rs"]\npub(crate) mod tests;\n'
    s = change(s, tests, "")
    hiding = "pub mod hiding;\n" if "pub mod hiding;" in s else ""
    s = (
        s.replace(hiding, "")
        .replace("const STREAM_ROW:", "pub const STREAM_ROW:")
        .replace("const ROW_VALUES:", "pub const ROW_VALUES:")
        .replace("type E = BinExt192;", "pub type E = BinExt192;")
    )
    if hiding:
        # The prover constructs private OpeningViews. Keep the constructor
        # internal, alongside both kinds of streams, and test real ledgers above.
        path = high / "step/last_wire/hiding.rs"
        prod, test = path.read_text().split("#[cfg(test)]\npub(crate) fn assert_child", 1)
        write(low / "step/last_wire/hiding.rs", prod.rstrip() + "\n")
        write(
            path,
            SPDX
            + """//! The hiding child checked against the ledger's rooms.
pub use panzk_orders::solana_squared::step::last_wire::hiding::*;

#[cfg(test)]
use super::{E, STREAM_ROW, ROW_VALUES};
#[cfg(test)]
use dsig_binfield::{BinExt192, ChallengeField, GF2_64};
#[cfg(test)]
use dsig_field::duplex::DUPLEX_RATE;
#[cfg(test)]
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, machine};
#[cfg(test)]
use crate::sem_vm::SemVmProgram;

#[cfg(test)]
pub(crate) fn assert_child"""
            + test,
        )
        s = change(s, "pub type E = BinExt192;", "pub mod hiding;\n\npub type E = BinExt192;")
        s = change(s, "struct OpeningView<", "pub struct OpeningView<")
        for method in ["recorded(", "view<", "schedule(", "opened(", "given("]:
            s = change(s, "    fn " + method, "    pub fn " + method)
    if "fn given(t:" in s:
        s = s.replace("    fn opened(", "    pub fn opened(").replace(
            "    fn given(", "    pub fn given("
        )
    s = s.replace(
        "    #[cfg(test)]\n    pub fn given(",
        '    #[cfg(any(test, feature = "deterministic-testing"))]\n    pub fn given(',
    )
    write(
        low / "step/last_wire.rs",
        s.rstrip()
        + """

use crate::sem_vm::SemField;
pub const STATEMENT_AT: usize = 9;
"""
        + runs.replace("pub(super) fn", "pub fn").rstrip()
        + "\n",
    )
    write(
        f,
        SPDX
        + """//! Last-wire adapters for batches and L1 rooms.
pub use panzk_orders::solana_squared::step::last_wire::*;
use super::l1::Room;
use super::{Batch, Ledger, StepError, step_book};
use crate::sem_vm::SemTileCounts;

"""
        + hiding
        + impl
        + tests.rstrip()
        + "\n",
    )
    edit(
        high / "step/last_wire_tests.rs",
        "use crate::sem_vm::SemOutcome;",
        """use crate::sem_vm::{SemBinPcsPolicy, SemOutcome, SemProveOptions, SemVmProgram, TableOpening};
use crate::transparent_child::Form;
use dsig_binfield::{BinTarget, pcs::OpeningEncoding};
use dsig_field::duplex::DUPLEX_RATE;""",
    )
    gates(Z, original, [Z, O])
    for before in ['QUICK = ("panzk-zkvm",', 'f[1] in ("panzk-zkvm",']:
        edit(Path("scripts/integrator.py"), before, before + ' "panzk-orders",')


# Guide links and executable source references travel with the source.
NODE_PINS = [
    "activities/EmittedRust.lean",
    "activities/lakefile.toml",
    "activities/CheckRust.rs",
    "activities/build.sh",
    "dreggference/web/wallet-ext/wallet-wasm/src/light.rs",
    "scripts/lean_spec_locks.json",
]


def links(which):
    files = [
        Path("README.md"),
        *Path("docs/guide").rglob("*.md"),
        Path("activities/README.md"),
        Path("docs/audit/README.md"),
        Path("dreggference/evm/README.md"),
        Path("activities/res-bushel/README.md"),
    ]
    if which == "node":
        files.extend(map(Path, NODE_PINS))

    def placed(m):
        name, sub = m.groups()
        if name == Z and which == "vm-orders":
            new = vm_path(route(str(src(Z) / sub)))
            if sub in ["solana_squared/" + f for f in ORDER_FILES]:
                new = str(src(O) / sub)
            return new.removeprefix("panzk/crates/")
        if name == Z and which == "ledger" and not sub.startswith("bin/"):
            return L + "/src/" + sub
        if name == N and which == "node" and not sub.startswith(("bin/", "till.", "till/")):
            if sub in BOOK_FILES:
                return BOOK + "/src/" + sub
            if sub in PROVER_FILES:
                return PROVERS + "/src/" + sub
            return R + "/src/" + sub
        return m[0]

    for p in files:
        if not p.exists():
            continue
        text = p.read_text()
        new = re.sub(r"(panzk-zkvm|solana-squared-node)/src/([\w./-]+)", placed, text)
        if text != new:
            write(p, new)
    # Some focused checks are called outside the integrator TSV.
    if which == "vm-orders":
        path = Path("dsig-v2/notes/wire/apply_patch.py")
        write(path, path.read_text().replace("panzk-zkvm/src/sem_vm", "panzk-vm/src/sem_vm"))
        edit(Path("activities/res-bushel/run"), "-p panzk-zkvm --lib", "-p panzk-vm --lib")
        edit(
            Path("scripts/fast_gate.sh"),
            "cargo test -p panzk-zkvm --lib --",
            "cargo test -p panzk-vm --lib --",
        )
    if which == "ledger":
        edit(Path("scripts/check-rvcfg-kv"), "-p panzk-zkvm --lib", "-p panzk-ledger --lib")
        bench = Path("docs/papers/proof-authenticated-optimizing-daos/bench.py")
        write(
            bench,
            bench.read_text()
            .replace("panzk-zkvm", "panzk-ledger")
            .replace("panzk_zkvm", "panzk_ledger"),
        )
    if which == "node":
        job = Path("scripts/check-cohort-cutover")
        edit(job, 'CHAINS_TEST = ("solana-squared-node",', 'CHAINS_TEST = ("solana-squared-runtime",')
        edit(job, "in `solana-squared-node`.", "in `solana-squared-runtime`.")
        f = Path("scripts/node-test")
        if not f.is_file():
            return
        s = f.read_text()
        s = s.replace(
            "solana-squared-node|dreggference-node",
            "solana-squared-node|solana-squared-runtime|solana-squared-rehearsal|solana-squared-web|solana-squared-book|solana-squared-prover-market|dreggference-node",
        )
        s = change(
            s,
            "Runs cargo test --locked -p PACKAGE --lib with the remaining arguments.",
            """Runs cargo test --locked -p PACKAGE --lib with the remaining arguments.
The node includes the runtime, rehearsal, web, book and prover libraries. An unambiguous
module filter selects only its package.""",
        )
        write(
            f,
            s[: s.index("exec cargo test --locked")]
            + """packages=("$package")
if [[ "$package" == solana-squared-node ]]; then
    # libtest treats filters as substrings. Reuse the planner's module walk
    # to find overlaps in other packages, even on ignored tests. With
    # additional arguments or an unknown filter retain all packages with tests.
    packages+=(solana-squared-runtime solana-squared-rehearsal solana-squared-web solana-squared-book solana-squared-prover-market)
    if [[ $# == 1 && "$1" != --no-run ]]; then
        owners=$(python3 -B - "$1" "${packages[@]}" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, "scripts")
import gate_census
for package in sys.argv[2:]:
    path = Path("panzk/crates") / package / "src/lib.rs"
    tests = []
    gate_census.walk(path, (), path.parent, tests, set())
    if any(sys.argv[1] in name for name, _ in tests):
        print(package, end=" ")
PY
)
        if [[ -n "$owners" ]]; then read -r -a packages <<<"$owners"; fi
    fi
fi
options=(--locked --lib --config profile.test.incremental=false)
for p in "${packages[@]}"; do
    options+=(-p "$p" --config "profile.test.package.$p.incremental=true")
done
exec cargo test "${options[@]}" "$@"
""",
        )
    if which in ("node", "ledger"):
        # Keep the warm-lane policy of the former package for its new members.
        plan = Path("scripts/change_plan.py")
        if plan.is_file() and "INCREMENTAL = {" in plan.read_text():
            added = (
                [R, H, W, WEB, BOOK, PROVERS]
                if which == "node"
                else [V, L, O, APPS, TIBE, NOTES, CONTRACTS, CONSENSUS, "panzk-sequencing"]
            )
            edit(
                plan,
                "INCREMENTAL = {",
                "INCREMENTAL = {"
                + "".join(
                    repr(package) + ", "
                    for package in added
                    if repr(package)
                    not in plan.read_text().split("INCREMENTAL = {", 1)[1].split("}", 1)[0]
                ),
            )


TOOLS_PINS = [
    "dsig-v2/notes/wire/apply_patch.py",
    "activities/res-bushel/run",
    "scripts/fast_gate.sh",
    "scripts/check-rvcfg-kv",
    "scripts/check-cohort-cutover",
    "scripts/node-test",
    "scripts/change_plan.py",
    "docs/papers/proof-authenticated-optimizing-daos/bench.py",
]

NOTES = "panzk-notes"
CONSENSUS = "panzk-samasika"
NOTE_MODULES = "credentials flow_admit flow_settle routed_nullifiers shielded_consolidate shielded_note shielded_spend tree".split()
CONSENSUS_MODULES = "samasika samasika_keys".split()


def subsystem(name, description, modules, extras, deps, imports, roots=()):
    original = inventory(L)
    header = workspace(L, name, description)
    body = "\n[dependencies]\n"
    for key in deps.split():
        if key in ("panzk-vm", "panzk-orders", "panzk-sequencing"):
            body += key + " = { workspace = true }\n"
        else:
            row = next(x for x in manifest(L).read_text().splitlines() if x.startswith(key + " = "))
            body += row.replace(", optional = true", "") + "\n"
    if name == NOTES:
        body += '\n[features]\ndefault = ["full"]\nfull = []\n'
    write(manifest(name), header + body)
    edit(
        manifest(L),
        "[dependencies]\n",
        f"[dependencies]\n{name} = {{ workspace = true, optional = true }}\n",
    )
    edit(manifest(L), "full = [\n", f'full = [\n    "dep:{name}",\n')
    lockfile(L, name)
    here = src(L) / "solana_squared"
    out = src(name) / "solana_squared"
    write(
        src(name) / "lib.rs",
        SPDX
        + "//! "
        + description
        + ".\n#![deny(warnings)]\n\nuse panzk_vm::*;\npub mod solana_squared;\n",
    )
    write(
        out.with_suffix(".rs"),
        SPDX + imports + "\n\n" + "".join("pub mod " + m + ";\n" for m in modules),
    )
    out.mkdir(exist_ok=True)
    main = here.with_suffix(".rs")
    s = main.read_text()
    for m in modules:
        s = change(s, "pub mod " + m + ";", f"pub use {name.replace('-', '_')}::solana_squared::{m};")
    write(main, s)
    moved = set(modules + extras)
    for p in sorted(here.iterdir()):
        if p.stem in moved:
            p.rename(out / p.name)
    for f in [*map(Path, LPINS), Path("README.md"), *Path("docs/guide").rglob("*.md")]:
        if not f.is_file():
            continue
        text = f.read_text()
        updated = re.sub(
            L + r"/src/solana_squared/([a-zA-Z0-9_]+)(?=\.|/)",
            lambda m: m[0].replace(L, name) if m[1] in moved else m[0],
            text,
        )
        if text != updated:
            write(f, updated)
    for root in roots:
        for p in sorted(src(L).iterdir()):
            if p.stem == root:
                p.rename(src(name) / p.name)
        edit(src(L) / "lib.rs", "pub mod " + root + ";", f"pub use {name.replace('-', '_')}::{root};")
        write(src(name) / "lib.rs", (src(name) / "lib.rs").read_text() + "pub mod " + root + ";\n")
        for p in [*map(Path, LPINS), Path("README.md"), *Path("docs/guide").rglob("*.md")]:
            if p.is_file() and L + "/src/" + root in p.read_text():
                write(p, p.read_text().replace(L + "/src/" + root, name + "/src/" + root))
    if name == CONTRACTS:
        brain_test(out, main)
    gates(L, original, [L, name])
    f = Path("scripts/integrator.py")
    s = f.read_text()
    for before in ['QUICK = ("panzk-zkvm",', 'f[1] in ("panzk-zkvm",']:
        s = change(s, before, before + ' "' + name + '",')
    write(f, s)
    return out


def notes():
    out = subsystem(
        NOTES,
        "Shielded notes, credentials, nullifier routing and flow settlement",
        NOTE_MODULES,
        ["shielded_sync"],
        "panzk-vm panzk-orders panzk-sequencing dsig-field dsig-binfield dsig-realcrypto dsig-slab dsig-sheetpan dsig-solana-wire panzk-unimodular-clearing dreggference-wire blake3 zeroize chacha20poly1305",
        """use panzk_orders::solana_squared::{Asset, Digest, Key, NATIVE, step};
use panzk_sequencing::solana_squared::{flow_curve, flow_keeper, tape};""",
    )
    # The ledger uses these same checked transitions and read-only views.
    for f, methods in [
        ("routed_nullifiers.rs", ("l1_image", "l1_advance", "l1_spend", "l1_spend_bytes")),
        ("routed_nullifiers/hiding.rs", ("commitment", "belongs_to", "counts")),
    ]:
        p = out / f
        for method in methods:
            prefix = "pub(super)" if method.startswith("l1_") else "pub(crate)"
            edit(p, prefix + " fn " + method + "(", "pub fn " + method + "(")
    p = out / "routed_nullifiers/hiding.rs"
    edit(
        p,
        "#[cfg(test)]\n    pub fn counts(",
        '#[cfg(any(test, feature = "deterministic-testing"))]\n    pub fn counts(',
    )
    edit(manifest(NOTES), "full = []", "full = []\ndeterministic-testing = []")
    edit(
        manifest(L),
        "deterministic-testing = [",
        'deterministic-testing = ["panzk-notes?/deterministic-testing", ',
    )
    # Frozen exits and swaps use the note codec and construct the same settlement tape.
    for f, helpers in [
        ("shielded_note.rs", ("const TERMS_TAG:", "fn hash32(")),
        ("flow_settle.rs", ("const NOTE_TAG:", "fn settlement_tape(", "fn body_witness(")),
    ]:
        for helper in helpers:
            edit(out / f, "pub(super) " + helper, "pub " + helper)
    # Keep inherent methods with the types. Only the ledger needs the
    # private checks that interpret epochs and account movements.
    f = src(L) / "solana_squared/shielded_amm.rs"
    s, slots = take(
        f.read_text(),
        "/// The most intents that one proof clears,",
        "/// The nullifiers' ladder",
        "pub use panzk_notes::solana_squared::note_keys::SLOTS;\n",
    )
    s, limit = take(s, "impl ShieldedKey {", "/// The note tree as whoever only adds")
    write(f, s)
    f = src(L) / "solana_squared/shielded_amm/hiding.rs"
    s, keys = take(
        f.read_text(),
        "const PROFILE: BinZkProfile =",
        "    fn epoch(&self, slot: u64)",
        """pub use panzk_notes::solana_squared::note_keys::HidingKey;
use panzk_notes::solana_squared::note_keys::{PROFILE, SHAPE};

trait LedgerKey {
    fn epoch(&self, slot: u64) -> Result<u64, String>;
    fn movement(&self, asset: &[u8; 32], amount: u64, sign: i64) -> Result<Moves, String>;
}

impl LedgerKey for HidingKey {
""",
    )
    for a, b in [
        ("RoutedSpend, Shape, Spending", "RoutedSpend, Spending"),
        ("{Asset, Digest, LegStatement", "{Digest, LegStatement"),
        ("ANCHORS, ShieldedKey, bytes", "ANCHORS, bytes"),
        (
            "use dsig_binfield::BinZkProfile;",
            "#[cfg(test)]\nuse super::ShieldedKey;\n#[cfg(test)]\nuse dsig_binfield::BinZkProfile;",
        ),
    ]:
        s = change(s, a, b)
    write(f, s)
    edit(out.with_suffix(".rs"), "pub mod shielded_note;", "pub mod note_keys;\npub mod shielded_note;")
    write(
        out / "note_keys.rs",
        SPDX
        + """//! Clearing capacities and account keys shared with the ledger.
use super::routed_nullifiers::hiding::{Circuit, Shape};
use super::shielded_note::ShieldedKey;
use super::{Asset, Digest};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::claim_run::shielded as on_l1;
use crate::bushel_host::digest50;

"""
        + slots
        + "\n"
        + limit
        + keys.replace("const PROFILE:", "pub const PROFILE:")
        .replace("const SHAPE:", "pub const SHAPE:")
        .rstrip()
        + "\n}\n",
    )
    subsystem(
        CONSENSUS,
        "Samasika consensus and certified stake transitions",
        CONSENSUS_MODULES,
        ["samasika_span", "samasika_tests", "samasika_span_tests", "samasika_keys_tests"],
        "panzk-vm panzk-orders dsig-field dsig-binfield dsig-realcrypto dsig-slab dsig-solana-wire zeroize",
        "use panzk_orders::solana_squared::step;",
    )


CONTRACTS = "panzk-contracts"
CONTRACT_MODULES = ["market_rule", "bounty_hunter"]


def contracts():
    out = subsystem(
        CONTRACTS,
        "Agile verifier, market rules and circuit offer checks",
        CONTRACT_MODULES,
        ["bounty_hunter_tests", "bounty_division_rows"],
        "panzk-vm panzk-sequencing dsig-slab blake3 ed25519-dalek",
        "pub(crate) use panzk_sequencing::solana_squared::{operator, slot_encrypt};",
        roots=["agile_verifier"],
    )
    # Keep decode counting off the production path, as in the original unit
    # tests. Cargo builds a normal dependency for panzk-ledger's test target.
    edit(
        manifest(L),
        "[dev-dependencies]\n",
        '[dev-dependencies]\npanzk-contracts = { workspace = true, features = ["decode-counts"] }\n',
    )
    write(manifest(CONTRACTS), manifest(CONTRACTS).read_text() + "\n[features]\ndecode-counts = []\n")
    f = out / "bounty_hunter.rs"
    body = f.read_text()
    a, b = body.split("/// One move borrows its current kernel.")
    if a.count("#[cfg(test)]") != 3:
        raise ValueError("inspect the decode counters")
    a = a.replace("#[cfg(test)]", '#[cfg(any(test, feature = "decode-counts"))]').replace(
        "pub(super) static", "pub static"
    )
    b = b.replace("pub(super) ", "pub ")
    write(
        f,
        a
        + "// Shared with ledger bounty checks and the sealed wallet deferral.\n/// One move borrows its current kernel."
        + b,
    )


def brain_test(out, main):
    # The agent is a ledger program. Exercise its real circuit in the
    # ledger test binary and share the exact same test helper with both.
    p = out / "bounty_hunter_tests.rs"
    code, helper = take(
        p.read_text(),
        "/// Search, then check in every way",
        "/// `x = c * a + c * b`.",
        'include!("hunt.rs");\n\n',
    )
    code, brain = take(
        code,
        "/// The network that reads an agent's letters.",
        "#[test]\nfn bounty_hunter_refuses_what_a_receiver_must",
    )
    write(out / "hunt.rs", SPDX + helper.rstrip() + "\n")
    write(p, code)
    write(
        main.with_suffix("") / "bounty_hunter_tests.rs",
        SPDX
        + """use dsig_slab::slab_circuit::LoadedSlabCircuit;
use super::*;

include!("../../../panzk-contracts/src/solana_squared/hunt.rs");

"""
        + brain.rstrip()
        + "\n",
    )
    edit(
        main,
        "pub use panzk_contracts::solana_squared::bounty_hunter;",
        """#[cfg(not(test))]
pub use panzk_contracts::solana_squared::bounty_hunter;
#[cfg(test)]
pub mod bounty_hunter {
    pub use panzk_contracts::solana_squared::bounty_hunter::*;
    mod tests {
        include!("solana_squared/bounty_hunter_tests.rs");
    }
}""",
    )


TIBE = "panzk-tibe"
APPS = "panzk-programs"
APPLICATIONS = "universal_vk named_crosschain_invoice wallet_authority_account lifecycle focil forced_inbox mempool sealed_queue".split()


def apps():
    # No dependence on the ledger or the VM on the standalone order sealer path.
    out = subsystem(
        TIBE,
        "Lattice threshold order sealer",
        ["lattice_tibe"],
        [],
        "dsig-field pqtr-core zeroize chacha20poly1305",
        "",
    )
    edit(src(TIBE) / "lib.rs", "use panzk_vm::*;\n", "")
    write(out.with_suffix(".rs"), SPDX + "pub mod lattice_tibe;\n")
    # Applications which consume public ledger facilities sit above the
    # ledger. Keep the public paths in the facade, including the feature set.
    before = inventory(L)
    header = workspace(
        Z, APPS, "SolanaSquared programs, publication, forced inclusion and account clients"
    )
    old = manifest(Z).read_text()
    deps = old[old.index("[dependencies]") :].replace(
        'panzk-zkvm = { path = "."', 'panzk-programs = { path = "."'
    )
    write(manifest(APPS), header + "\n" + deps)
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\npanzk-programs = { path = "../panzk-programs", default-features = false }\n',
    )
    for feature in tomllib.loads(old)["features"]:
        if feature == "default":
            continue
        item = '"panzk-ledger/' + feature + '"'
        s = change(s, item, '"panzk-programs/' + feature + '", ' + item)
    write(manifest(Z), s)
    lockfile(Z, APPS)
    lo = src(L)
    hi = src(APPS)
    write(
        src(Z) / "lib.rs",
        SPDX
        + "//! Compatibility paths for the VM and SolanaSquared ledger.\npub use panzk_programs::*;\n",
    )
    write(
        hi / "lib.rs",
        SPDX
        + """//! Ledger clients and programs, built above execution and settlement.
pub use panzk_ledger::*;
#[cfg(feature = "full")]
pub mod commons_mind;
#[cfg(feature = "full")]
pub mod solana_squared;
""",
    )
    edit(lo / "lib.rs", '#[cfg(feature = "full")]\npub mod commons_mind;\n', "")
    (lo / "commons_mind.rs").rename(hi / "commons_mind.rs")
    f = lo / "solana_squared.rs"
    text = f.read_text()
    imports = "pub use panzk_ledger::solana_squared::*;\nuse crate::bushel_host::digest50;\n"
    for m in APPLICATIONS:
        line = ('#[cfg(feature = "devnet")]\n' if m == "lifecycle" else "") + "pub mod " + m + ";\n"
        imports += line
        text = change(text, line, "")
    write(f, text)
    write(hi / "solana_squared.rs", SPDX + imports)
    (hi / "solana_squared").mkdir()
    for p in sorted((lo / "solana_squared").iterdir()):
        if p.stem in APPLICATIONS or p.stem.removesuffix("_tests") in APPLICATIONS:
            p.rename(hi / "solana_squared" / p.name)
    gates(L, before, [L, APPS])
    f = Path("scripts/integrator.py")
    s = f.read_text()
    for a in ['QUICK = ("panzk-zkvm",', 'f[1] in ("panzk-zkvm",']:
        s = change(s, a, a + ' "' + APPS + '",')
    write(f, s)
    f = lo / "solana_squared/agent.rs"
    s = f.read_text()
    # The same Lean-generated spend checks also implement commons_mind.
    for method in ("dww_agent_spend", "dww_agent_spent_after", "dww_agent_free_after"):
        s = change(
            s, "pub(crate) safe fn " + method + "(", "#[doc(hidden)]\n    pub safe fn " + method + "("
        )
    write(f, s)
    for p in [*map(Path, LPINS), Path("README.md"), *Path("docs/guide").rglob("*.md")]:
        if not p.is_file():
            continue
        t = p.read_text()
        s = t.replace(L + "/src/commons_mind.rs", APPS + "/src/commons_mind.rs")
        for m in APPLICATIONS:
            s = s.replace(L + "/src/solana_squared/" + m, APPS + "/src/solana_squared/" + m)
        if s != t:
            write(p, s)


W = "solana-squared-wire"


def wire():
    # The primitives precede the node messages which dispatch into market and book code.
    header = workspace(R, W, "SolanaSquared network binary codecs and consensus wire values")
    old = manifest(R).read_text()
    names = {"panzk-zkvm", "pqtr-core", "pqtr-sched", "serde", "dsig-binfield", "dsig-solana-wire"}
    deps = "".join(
        l for l in old.split("[dev-dependencies]")[0].splitlines(True) if l.split(" = ")[0] in names
    )
    write(manifest(W), header + "\n[dependencies]\n" + deps)
    edit(
        manifest(R), "[dependencies]\n", "[dependencies]\nsolana-squared-wire = { workspace = true }\n"
    )
    lockfile(R, W)
    write(
        src(W) / "lib.rs",
        SPDX
        + """//! Canonical binary encodings shared by the node book, consensus, and network handlers.
pub mod wire;
""",
    )
    f = src(R) / "wire.rs"
    s = f.read_text()
    s, head = take(s, "/// The header in `bytes`", "use panzk_zkvm::sem_vm::SemVmZkProof;")
    imports = s[s.index("use dsig_solana_wire::ledger_run") : s.index("use crate::l1_shown::Shown;")]
    s, body = take(
        s,
        "/// Logical peer address",
        "fn write_kernel_leg(" if "fn write_kernel_leg(" in s else "pub fn write_vk_desc(",
        "pub use solana_squared_wire::wire::*;\n\n",
    )
    # Framing depends on the node's message types. The cursor itself is independent.
    if "pub(crate) mod packed;" in body:
        body = change(body, "pub(crate) mod packed;\n\n", "")
        s = change(
            s,
            "pub use solana_squared_wire::wire::*;",
            "pub use solana_squared_wire::wire::*;\npub(crate) mod packed;",
        )

    def retain(body, omit):
        kept = []
        for whole in re.findall("use [^;]+;", imports):
            path = whole[4:-1]
            prefix, brace, items = path.partition("::{")
            selected = []
            for item in items.strip("}").split(",") if brace else [prefix]:
                item = item.strip()
                key = item.split(" as ")[-1].split("::")[-1]
                if key == "self":
                    key = prefix.split("::")[-1]
                if key in omit:
                    continue
                if key and (key == "_" or re.search(r"\b" + key + r"\b", body)):
                    selected.append(item)
            if not selected:
                continue
            if brace:
                kept.append("use " + prefix + "::{" + ", ".join(selected) + "};")
            else:
                kept.append(whole)
        return "\n".join(kept) + "\n\n"

    s = change(
        s,
        imports,
        retain(
            s.split("use crate::l1_shown::Shown;")[1],
            {
                "Lane",
                "Phase",
                "SealedOrder",
                "Vote",
                "operator",
                "Claim",
                "BatchZk",
                "Commitment",
                "ShieldedKey",
            },
        ),
    )
    if "fn hiding_account_wire_keeps_the_clear_tag() {" in s:
        s = change(
            s,
            "fn hiding_account_wire_keeps_the_clear_tag() {",
            "fn hiding_account_wire_keeps_the_clear_tag() {\n    use panzk_zkvm::solana_squared::shielded_amm::ShieldedKey;",
        )
    write(f, s)
    body = body.replace("pub(crate) ", "pub ").replace("fn read_circuit(", "pub fn read_circuit(")
    body = body.replace("crate::core::rounds::MOST", "MOST_ROUND_BYTES")
    f = src(R) / "core/rounds.rs"
    edit(
        f,
        "pub(crate) const MOST: usize = 1 << 20;",
        "pub(crate) use solana_squared_wire::wire::MOST_ROUND_BYTES as MOST;",
    )
    write(
        src(W) / "wire.rs",
        SPDX
        + """//! Consensus, ledger and prover binary formats shared by node services.
"""
        + retain(head + body, {"agent", "Exit", "_"})
        + """/// Upper bound shared with the core's round messages.
pub const MOST_ROUND_BYTES: usize = 1 << 20;

"""
        + head
        + "\n"
        + body.rstrip()
        + "\n",
    )


BOOK = "solana-squared-book"
PROVERS = "solana-squared-prover-market"
BOOK_FILES = ("book/flow_orders.rs", "book/note_log.rs")
PROVER_FILES = ("prover_market.rs", "core/roots.rs", "core/roots_tests.rs")


def provers():
    original = inventory(R)
    high = src(R)
    for pkg, about in [
        (BOOK, "SolanaSquared book data, sealed orders, note history and batch fees"),
        (PROVERS, "SolanaSquared proof scheduling, offers and credit allocation"),
    ]:
        header = workspace(R, pkg, about)
        deps = "panzk-zkvm = { workspace = true }\n"
        if pkg == PROVERS:
            deps += "solana-squared-book = { workspace = true }\n"
            deps += (
                "\n[dev-dependencies]\nblake3 = { workspace = true }\n"
                + next(
                    line
                    for line in manifest(R).read_text().splitlines()
                    if line.startswith("dsig-solana-wire = ")
                )
                + "\n"
            )
            # Replays on older nodes keep that revision's development features.
            dev = manifest(R).read_text().split("[dev-dependencies]", 1)[1].split("[features]", 1)[0]
            deps += next(l for l in dev.splitlines() if l.startswith("panzk-zkvm = ")) + "\n"
        write(manifest(pkg), header + "\n[dependencies]\n" + deps)
        edit(manifest(R), "[dependencies]\n", f"[dependencies]\n{pkg} = {{ workspace = true }}\n")
        lockfile(R, pkg)
    # The meter and the opened orders it accounts for live together. No
    # dependency on any producer role, the executor, or payment authority.
    write(src(BOOK) / "lib.rs", SPDX + "//! Shared book data and fee accounting.\npub mod book;\n")
    p = high / "book.rs"
    body, fees = take(
        p.read_text(),
        "/// An order of a locked batch, opened.",
        "/// The trace bits of a transfer",
        "pub use solana_squared_book::book::{FeeMeter, Unsealed};\n\n",
    )
    body = change(
        body,
        "mod flow_orders;\nmod note_log;\npub use note_log::NoteLog;",
        "use solana_squared_book::book::flow_orders;\npub use solana_squared_book::book::NoteLog;",
    )
    body = change(
        body,
        "use panzk_zkvm::solana_squared::economics::{Prices, Usage, quote, sealed_fee, trace_bits};",
        """#[cfg(test)]
use panzk_zkvm::solana_squared::economics::Usage;
use panzk_zkvm::solana_squared::economics::{Prices, sealed_fee, trace_bits};""",
    )
    write(p, body)
    write(
        src(BOOK) / "book.rs",
        SPDX
        + """//! The fee meter records what signed orders contribute to a batch.
use std::collections::BTreeMap;
use panzk_zkvm::solana_squared::blind_seq::{Payload, SealedOrder};
use panzk_zkvm::solana_squared::economics::{Prices, Usage, quote};

pub mod flow_orders;
mod note_log;
pub use note_log::NoteLog;

"""
        + fees.replace("    fn add(", "    pub fn add(")
        .replace("    fn blind(", "    pub fn blind(")
        .rstrip()
        + "\n",
    )
    for rel in BOOK_FILES:
        old = high / rel
        s = old.read_text().replace(
            "    #[cfg(test)]\n    pub(crate) fn is_empty(", "    pub(crate) fn is_empty("
        )
        write(src(BOOK) / rel, s.replace("pub(super) ", "pub ").replace("pub(crate) ", "pub "))
        old.unlink()
    write(
        src(PROVERS) / "lib.rs",
        SPDX
        + """//! Scheduling the proof tree and accounting for its work.
use solana_squared_book::book;
pub mod core;
pub mod prover_market;
""",
    )
    write(src(PROVERS) / "core.rs", SPDX + "pub mod roots;\npub use roots::Task;\n")
    edit(
        high / "lib.rs",
        "pub mod prover_market;",
        "pub use solana_squared_prover_market::prover_market;",
    )
    for rel in PROVER_FILES:
        dest = src(PROVERS) / rel
        dest.parent.mkdir(exist_ok=True)
        (high / rel).rename(dest)
    f = src(PROVERS) / "core/roots.rs"
    edit(f, "pub(super) most: u64,", "most: u64,")
    edit(
        f,
        "impl Roots {",
        """impl Roots {
    /// Batch limit observed by the idle policy.
    pub fn most(&self) -> u64 {
        self.most
    }
""",
    )
    f = high / "core/idle.rs"
    write(f, f.read_text().replace("r.most.min(", "r.most().min(").replace("r.most <=", "r.most() <="))
    # Keep the test of the installed room files in the runtime.
    f = src(PROVERS) / "core/roots_tests.rs"
    body, test = take(f.read_text(), "/// What is copied to a machine", "/// The shortest lease,")
    write(f, body)
    write(high / "core/roots_tests.rs", SPDX + test.rstrip() + "\n")
    write(
        high / "core/roots.rs",
        SPDX
        + """pub use solana_squared_prover_market::core::roots::*;

#[cfg(test)]
#[path = "roots_tests.rs"]
mod tests;
""",
    )
    gates(R, original, [R, BOOK, PROVERS])
    f = Path("scripts/integrator.py")
    s = f.read_text()
    if s.count('"solana-squared-rehearsal", "solana-squared-runtime",') != 2:
        raise ValueError("node integrator shortlist")
    write(
        f,
        s.replace(
            '"solana-squared-rehearsal", "solana-squared-runtime",',
            '"solana-squared-book", "solana-squared-prover-market", "solana-squared-rehearsal", "solana-squared-runtime",',
        ),
    )


H = "solana-squared-rehearsal"


def rehearsals():
    # CLI data is shared. Only the command dispatcher needs the program.
    inventory_of_runtime = inventory(R)
    lo = src(R)
    hi = src(H)
    header = workspace(N, H, "SolanaSquared network rehearsal programs")
    old = manifest(N).read_text()
    deps = old[old.index("[dependencies]") :]
    deps = deps[: deps.index("[build-dependencies]")] + deps[deps.index("[dev-dependencies]") :]
    write(manifest(H), header + "\n" + deps)
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\nsolana-squared-rehearsal = { path = "../solana-squared-rehearsal", default-features = false }\n',
    )
    for feature in tomllib.loads(old)["features"]:
        if feature == "default":
            continue
        s = change(
            s,
            '"solana-squared-runtime/' + feature + '"',
            '"solana-squared-rehearsal/' + feature + '", "solana-squared-runtime/' + feature + '"',
        )
    write(manifest(N), s)
    lockfile(N, H)
    write(
        hi / "lib.rs",
        SPDX
        + """//! Rehearsal driver over the same production node facilities as the command line.
pub use solana_squared_runtime::*;
pub mod rehearse;
""",
    )
    edit(
        src(N) / "lib.rs",
        "pub use solana_squared_runtime::*;",
        "pub use solana_squared_runtime::*;\npub use solana_squared_rehearsal::rehearse;",
    )
    edit(
        src(N) / "dispatch.rs",
        "dispatch(crate::till::open_payments, cli)",
        "dispatch(crate::till::open_payments, crate::rehearse::run, cli)",
    )
    f = lo / "cli.rs"
    s = change(
        f.read_text(),
        "what: crate::rehearse::RehearseCmd,",
        "what: crate::rehearse_config::RehearseCmd,",
    )
    s = change(
        s,
        "pub fn dispatch(open: crate::net::OpenPayments, cli:",
        "pub fn dispatch(open: crate::net::OpenPayments, rehearse: fn(crate::rehearse_config::RehearseCmd) -> Result<(), String>, cli:",
    )
    write(f, change(s, "=> crate::rehearse::run(what),", "=> rehearse(what),"))
    f = lo / "lib.rs"
    edit(
        f,
        "pub mod rehearse;",
        """pub mod rehearse_config;
// The CLI tests dispatch the very same runner as the node executable.
#[cfg(test)]
#[path = "../../solana-squared-rehearsal/src/rehearse/driver.rs"]
mod rehearse;""",
    )
    for f in (lo / "net.rs", lo / "l1_settle.rs"):
        edit(f, "crate::rehearse::amid::Part", "crate::rehearse_config::Part")
    (lo / "rehearse").rename(hi / "rehearse")
    f = lo / "rehearse.rs"
    s = f.read_text()
    f.unlink()
    s, cmd = take(
        s,
        "#[derive(Debug, Subcommand)]",
        "pub fn run(cmd: RehearseCmd)",
        "pub use crate::rehearse_config::RehearseCmd;\n\n",
    )
    s = s.replace("use clap::Subcommand;\n", "")
    docs, s = s.split("use std::collections::{BTreeMap, BTreeSet};", 1)
    write(
        hi / "rehearse/mod.rs",
        docs
        + """include!("driver.rs");

#[cfg(test)]
mod tests;
""",
    )
    write(
        hi / "rehearse/driver.rs",
        SPDX
        + "use std::collections::{BTreeMap, BTreeSet};"
        + s.split("#[cfg(test)]")[0].rstrip()
        + "\n",
    )
    f = hi / "rehearse/amid.rs"
    s, part = take(
        f.read_text(),
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, clap::ValueEnum)]",
        "/// Kill the first of",
        "pub use crate::rehearse_config::Part;\n\n",
    )
    write(f, s.replace("use serde::Serialize;\n", ""))
    f = hi / "rehearse/run.rs"
    s, args = take(
        f.read_text(),
        "#[derive(Clone, Copy, Debug, clap::Args)]",
        "// --- What is broken",
        "pub use crate::rehearse_config::RunArgs;\n\n",
    )
    write(f, s)
    f = hi / "rehearse/run/turn.rs"
    s, turn = take(
        f.read_text(),
        "#[derive(Clone, Debug, clap::Args)]",
        "/// The first of Solana",
        "pub use crate::rehearse_config::TurnArgs;\n\n",
    )
    write(f, s)
    cmd = (
        cmd.replace("run::turn::TurnArgs", "TurnArgs")
        .replace("run::RunArgs", "RunArgs")
        .replace("amid::Part", "Part")
    )
    part = (
        part.replace("pub(crate) fn line", "pub fn line")
        .replace("pub(crate) enum Part", "pub enum Part")
        .replace("pub(crate) fn batch", "pub fn batch")
    )
    parts = re.sub(r"(?m)^    ([a-z_]+: )", r"    pub \1", args + turn)
    write(
        lo / "rehearse_config.rs",
        SPDX
        + """//! Arguments shared between the node CLI and the network rehearsal driver.
use std::path::PathBuf;
use clap::Subcommand;
use serde::Serialize;

"""
        + part
        + parts
        + cmd.rstrip()
        + "\n",
    )
    for file, names in {
        "cli": ["fn most_unbond(", "fn fresh_secret(", "fn generate_network("],
        "deploy": [
            "fn under(",
            "fn gigabytes(",
            "struct Control",
            "fn script(",
            "fn plain(",
            "const HERE:",
        ],
        "journey": ["const ORDERS:"],
        "bootstrap": ["fn pay("],
        "core": ["const KEPT:"],
        "layers/proof_vaults": ["fn run("],
        "config": ["fn write_private(", "fn proof_programs("],
        "lib": ["const LIAR:"],
        "layers": ["use swaps::proof_vaults;"],
        "layers/swaps": ["mod proof_vaults;"],
    }.items():
        f = lo / (file + ".rs")
        for name in names:
            if "pub(crate) " + name in f.read_text():
                edit(f, "pub(crate) " + name, "pub " + name)
    gates(R, inventory_of_runtime, [R, H])


L = "panzk-ledger"
LPINS = [
    "dreggference/web/wallet-ext/" + p
    for p in [
        "art-wasm/src/lib.rs",
        "names-wasm/src/lib.rs",
        "prover-wasm/src/credentials.rs",
        "prover-wasm/src/lib.rs",
        "wallet-wasm/src/engine.rs",
        "wallet-wasm/src/frozen_reader.rs",
        "wallet-wasm/src/interchain.rs",
    ]
] + [
    "panzk/crates/panzk-unimodular-clearing/tests/adversarial_cohort_sim.rs",
    "dsig-v2/crates/dsig-slab/tests/slab_law1_ast_gate.rs",
    "scripts/lean_spec_locks.json",
]


def ledger():
    original = inventory(Z)
    high = src(Z)
    low = src(L)
    old = manifest(Z).read_text()
    header = workspace(Z, L, "SolanaSquared ledger, step execution and settlement")
    deps = old[old.index("[dependencies]") :]
    deps = change(deps, 'panzk-zkvm = { path = "."', 'panzk-ledger = { path = "."')
    write(manifest(L), header + "\n" + deps)
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\npanzk-ledger = { path = "../panzk-ledger", default-features = false }\n',
    )
    for feature in tomllib.loads(old)["features"]:
        if feature == "default":
            continue
        needle = "\n" + feature + " = ["
        i = s.index(needle) + len(needle)
        item = '"panzk-ledger/' + feature + '"'
        if s[i] == "\n":
            item = "\n    " + item + ","
        elif s[i] != "]":
            item += ", "
        s = s[:i] + item + s[i:]
    write(manifest(Z), s)
    lockfile(Z, L)
    low.mkdir(parents=True)
    for p in sorted(high.iterdir()):
        if p.name != "bin":
            p.rename(low / p.name)
    for f in low.rglob("*.rs"):
        s = f.read_text()
        s = re.sub(r'"((?:\.\./)+)(artifacts|descriptors|tests)/', r'"\1../panzk-zkvm/\2/', s)
        s = s.replace('env!("CARGO_MANIFEST_DIR"),', 'env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",')
        s = s.replace(
            'Path::new(env!("CARGO_MANIFEST_DIR"))',
            'Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm"))',
        )
        write(f, s)
    write(
        high / "lib.rs",
        SPDX
        + """//! Compatibility paths for the VM and SolanaSquared ledger.
pub use panzk_ledger::*;
""",
    )
    for path in LPINS:
        f = Path(path)
        write(f, f.read_text().replace("panzk-zkvm/src/", "panzk-ledger/src/"))
    gates(Z, original, [L, Z])
    f = Path("scripts/integrator.py")
    s = f.read_text()
    for before in ['QUICK = ("panzk-zkvm",', 'f[1] in ("panzk-zkvm",']:
        s = change(s, before, before + ' "panzk-ledger",')
    write(f, s)


def journal(high, low):
    # Keep signing inside the runtime. Its only new input is an opaque selection
    # made from the live journal, consumed once after the journal lock is dropped.
    f = high / "till.rs"
    s = f.read_text()
    s, amounts = take(s, "/// Nobody is paid less", "/// How often it looks")
    s, account = take(s, "/// The record of a payment", "/// See the module")
    s, state = take(s, "/// How the till stands,", "/// The sequencer writes")
    s, codec = take(s, "fn write_accounts(", "impl Till {")
    s, recover = take(
        s,
        "    /// With what is on the disk",
        "    pub fn standing(",
        """    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let (journal, sent) = Journal::open(dir)?;
        Ok(Till { journal: Arc::new(Mutex::new(journal)), sent, looked: None, most: AT_ONCE, after: None })
    }

""",
    )
    s, methods = take(s, "impl Journal {", "impl Till {")
    s, due = take(
        s,
        "            let due: Vec<(Address, Account)> = {",
        "            if due.is_empty()",
        """            let due = self.journal.lock().expect("prover journal").due(self.after, self.most);
""",
    )
    s, sign = take(
        s,
        "            let tx = l1.payment(",
        "            self.journal.lock()",
        """            let sent = due.sign(l1)?;
""",
    )
    s = change(s, "journal.has(who, Account { paid, ..a })?;", "journal.mark_paid(who, paid)?;")
    s = s.replace("use std::collections::BTreeMap;\nuse std::ops::Bound;\n", "").replace(
        "use std::sync::atomic::{AtomicU64, Ordering};", ""
    )
    s = s.replace("use solana_transaction::versioned::VersionedTransaction;\n\n", "")
    s = change(
        s,
        "use crate::durable::{Frames, Log, Records};",
        """pub use crate::prover_journal::Standing;
use crate::prover_journal::{Account, Journal, Sent, SENT, AT_ONCE, disk};
#[cfg(test)]
use crate::{durable::Records, prover_journal::{LEAST, FRAMES, LOGGED, MADE, SPARE, read_frame, read_made, write_accounts}};""",
    )
    if "const UNREAD:" in codec:
        s = change(s, "read_frame, read_made, write_accounts", "read_frame, UNREAD")
    s = s.replace("VaultClient, decode_transaction, encode_transaction", "VaultClient")
    s = change(
        s,
        "use crate::prover_market::{Attribution, Event};",
        """use crate::prover_market::Event;
#[cfg(test)]
use crate::prover_market::Attribution;""",
    )
    write(f, s)
    recover = recover.replace("Result<Self, String>", "Result<(Self, Option<Sent>), String>").replace(
        "Ok(Till { journal: Arc::new(Mutex::new(journal)), sent, looked: None, most: AT_ONCE, after: None })",
        "Ok((journal, sent))",
    )
    due = (
        due[due.index("                let later") : due.rindex("            };")]
        .replace("journal.of", "self.of")
        .replace("self.after", "after")
        .replace("self.most", "most")
    )
    due = re.sub(r"(?m)^        ", "", due)
    sign = re.sub(r"(?m)^    ", "", sign)
    methods = change(methods, "impl Journal {", "impl Journal {\n" + recover)
    methods = change(
        methods,
        "    fn has(",
        """    pub fn mark_paid(&mut self, who: Address, paid: u64) -> Result<(), String> {
        let a = self.account(&who);
        self.has(who, Account { paid, ..a })
    }

    fn has(""",
    )
    text = (
        SPDX
        + """//! Durable prover attribution and pending transfers. A transfer is selected
//! under the journal lock, then signed and sent after the lock is dropped.
use std::collections::BTreeMap;
use std::ops::Bound;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use solana_transaction::versioned::VersionedTransaction;
use panzk_zkvm::solana_squared::evidence::Address;
use crate::durable::{Frames, Log, Records};
use crate::l1::{L1Rpc, VaultClient, decode_transaction, encode_transaction};
use crate::prover_market::{Attribution, Event};

"""
        + amounts
        + account
        + state
        + codec
        + methods
        + """/// A single pending payment selected by the journal, before any RPC.
pub struct Pending(Vec<(Address, Account)>);

impl Journal {
    pub fn due(&self, after: Option<Address>, most: usize) -> Pending {
"""
        + due.replace("        later.chain", "        Pending(later.chain").rstrip()
        + """)
    }
}

impl Pending {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn sign<R: L1Rpc>(self, l1: &VaultClient<R>) -> Result<Sent, String> {
        let due = self.0;
"""
        + sign
        + """        Ok(sent)
    }
}
"""
    )
    text = re.sub(
        r"(?m)^(const (?:AT_ONCE|SENT|LEAST|FRAMES|LOGGED|MADE|SPARE|UNREAD):|fn (?:disk|read_made|read_frame|write_accounts)\(|struct (?:Account|Journal|Sent) \{)",
        r"pub \1",
        text,
    )
    text = re.sub(
        r"(?m)^    ((?:earned|paid|tx|of|records|log|made|failed|standing): (?!BTreeMap)|fn (?:anew|account|owed|to_bytes|hears)\()",
        r"    pub \1",
        text,
    )
    if "const UNREAD:" in codec:
        text = change(text, "pub fn write_accounts(", "fn write_accounts(")
    # Only a test needs to insert an arbitrary balance.
    text = change(
        text,
        "    fn has(",
        """    #[cfg(feature = "node-tests")]
    pub fn has(&mut self, who: Address, a: Account) -> Result<(), String> {
        self.store(who, a)
    }

    fn store(""",
    ).replace("self.has(", "self.store(")
    write(low / "prover_journal.rs", text)
    edit(low / "lib.rs", "pub mod prover_market;", "pub mod prover_market;\npub mod prover_journal;")
    f = low / "l1.rs"
    s = f.read_text()
    s = change(
        s,
        """    // Used by the node payment journal, which lives above the runtime.
    pub fn payment(""",
        """    pub(crate) fn payment(""",
    )
    write(f, s)
    # The original crash test constructs a payment in flight.
    edit(
        f,
        '#[path = "l1_tests.rs"]\npub(crate) mod tests;',
        """#[path = "l1_tests.rs"]
pub(crate) mod tests;

/// Simulate a restart between writing and submitting a payment, on the test vault only.
#[cfg(all(feature = "node-tests", feature = "litesvm-backend"))]
pub trait PendingTestPayment {
    fn payment(&self, to: &[(Address, u64)]) -> Result<VersionedTransaction, String>;
}
#[cfg(all(feature = "node-tests", feature = "litesvm-backend"))]
impl PendingTestPayment for InMemoryLiteSvmL1 {
    fn payment(&self, to: &[(Address, u64)]) -> Result<VersionedTransaction, String> {
        VaultClient::payment(self, to)
    }
}""",
    )
    edit(
        high / "till/tests.rs",
        "use crate::l1::L1Adapter as _;",
        "use crate::l1::{L1Adapter as _, PendingTestPayment as _};",
    )
    edit(low / "durable.rs", "pub(crate) fn scan<", "pub fn scan<")
    edit(low / "durable.rs", "pub(crate) struct Damage", "pub struct Damage")
    f = low / "prover_market.rs"
    for name in ("credits", "allocate"):
        edit(f, "pub(crate) fn " + name + "<W>", "pub fn " + name + "<W>")
    if "pub fn to_bytes(" in f.read_text():
        edit(
            f,
            "#[cfg(test)]\n    pub fn to_bytes(",
            '#[cfg(any(test, feature = "node-tests"))]\n    pub fn to_bytes(',
        )
    f = high / "till.rs"
    imports = re.findall(r"(?m)^#\[cfg\(test\)\]\n(use crate::[^\n]+;\n)", f.read_text())
    for imp in imports:
        edit(f, "#[cfg(test)]\n" + imp, "")
    edit(high / "till/tests.rs", "use super::*;\n", "use super::*;\n" + "".join(imports))


R = "solana-squared-runtime"


def runtime():
    original = inventory(N)
    high = src(N)
    low = src(R)
    old = manifest(N).read_text()
    header = workspace(N, R, "SolanaSquared node runtime, book, consensus and network services")
    deps = old[old.index("[dependencies]") :]
    # Both library targets get the same feature selection as the former node.
    write(
        manifest(R),
        header
        + "\n"
        + deps
        + "\n# Storage fault injection and local vault fixture for the node tests.\nnode-tests = []\n",
    )
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\nsolana-squared-runtime = { path = "../solana-squared-runtime", default-features = false }\n',
    )
    s = change(
        s,
        "[dev-dependencies]\n",
        '[dev-dependencies]\nsolana-squared-runtime = { path = "../solana-squared-runtime", default-features = false, features = ["node-tests"] }\n',
    )
    for feature in tomllib.loads(old)["features"]:
        if feature == "default":
            continue
        needle = "\n" + feature + " = ["
        i = s.index(needle) + len(needle)
        item = '"solana-squared-runtime/' + feature + '"'
        if s[i] == "\n":
            item = "\n    " + item + ","
        elif s[i] != "]":
            item += ", "
        s = s[:i] + item + s[i:]
    write(manifest(N), s)
    lockfile(N, R)
    low.mkdir(parents=True)
    for p in sorted(high.iterdir()):
        if p.name not in ("bin", "till.rs"):
            p.rename(low / p.name)
    if (C / N / "build.rs").exists():
        (C / N / "build.rs").rename(C / R / "build.rs")
    write(
        high / "lib.rs",
        SPDX
        + """//! Node entry points, payment journal and public runtime modules.
pub use solana_squared_runtime::*;
pub mod till;
pub mod cli {
    pub use solana_squared_runtime::cli::*;
    include!("dispatch.rs");
}
pub mod net {
    pub use solana_squared_runtime::net::*;
    use crate::config::{NetworkManifest, RoleConfig};
    include!("daemon.rs");
}
""",
    )
    edit(
        low / "lib.rs",
        "pub mod till;",
        """// Other unit tests use the actual journal with the in-process vault.
#[cfg(test)]
#[path = "../../solana-squared-node/src/till.rs"]
mod till;""",
    )
    f = low / "net.rs"
    s = f.read_text()
    # Keep exactly one implementation of the payment producer and one queue.
    s, launch = take(s, "/// Start a node. It serves when this returns.", "async fn start_daemon(")
    launch = launch.replace(
        "start_daemon(cfg, manifest, seat, ",
        "start_daemon(crate::till::open_payments, cfg, manifest, seat, ",
    )
    write(
        high / "daemon.rs",
        SPDX
        + launch
        + """/// Run a node until interrupt or termination.
pub async fn run_daemon(role_cfg: RoleConfig, manifest: NetworkManifest) -> Result<(), String> {
    run_with_payments(crate::till::open_payments, role_cfg, manifest).await
}
""",
    )
    s = change(
        s,
        "async fn start_daemon(\n",
        """/// The three handles created from a single prover journal.
pub struct Payments {
    pub record: Box<dyn Fn(crate::prover_market::Event<u32>, Option<crate::prove::Asker>) -> Result<(), String> + Send + Sync>,
    pub report: Box<dyn Fn() -> Value + Send + Sync>,
    pub pay: Box<dyn FnOnce() + Send>,
}
pub type OpenPayments = fn(&RoleConfig, &NetworkManifest) -> Result<Payments, String>;

#[cfg(test)]
include!("../../solana-squared-node/src/daemon.rs");

pub async fn start_daemon(
    open: OpenPayments,
""",
    )
    s = change(
        s,
        "Option<crate::till::Recorder>",
        "Option<Box<dyn Fn(crate::prover_market::Event<u32>, Option<crate::prove::Asker>) -> Result<(), String> + Send + Sync>>",
    )
    s = change(s, "Option<Arc<crate::till::Standing>>", "Option<Box<dyn Fn() -> Value + Send + Sync>>")
    s = change(s, "till.record(e, prover)", "till(e, prover)")
    s = change(
        s,
        'v["till"] = self.earned.as_ref().map_or(Value::Null, |t| t.to_json());',
        'v["till"] = self.earned.as_ref().map_or(Value::Null, |t| t());',
    )
    s, opening = take(
        s,
        "        let till = crate::till::Till::open(",
        "    } else {\n        (None, None)",
        """        let Payments { record, report, pay } = open(&cfg, &manifest)?;
        earned = Some(report);
        (Some(record), Some(pay))
""",
    )
    s, worker = take(
        s,
        "    if let Some((till, wake)) = payments {",
        "    // A member's keys of the epoch",
        """    if let Some(pay) = payments {
        thread("ssq-till", &ended_tx, pay)?;
    }

""",
    )
    s = change(
        s,
        "pub async fn run_daemon(role_cfg:",
        "pub async fn run_with_payments(open: OpenPayments, role_cfg:",
    )
    s = change(
        s,
        "let mut node = spawn_daemon_with_shutdown(role_cfg, manifest).await?;",
        """let enabled = std::env::var("SSQ_NAMES_V2").as_deref() == Ok("enabled");
    let mut node = start_daemon(open, role_cfg, manifest, None, enabled).await?;""",
    )
    write(f, s)
    f = high / "till.rs"
    s = f.read_text()
    # The same wrappers and fixture serve runtime unit tests and the node binary.
    opening = opening.split("        (Some(writer)")[0].replace(
        "earned = Some(till.standing());", "let standing = till.standing();"
    )
    worker = worker[worker.index("        let (payer") : worker.index("        })?;")].replace(
        'thread("ssq-till", &ended_tx, move || {', "let pay = Box::new(move || {"
    )
    s = change(
        s,
        '#[cfg(all(test, feature = "litesvm-backend"))]\nmod tests {',
        """pub(crate) fn open_payments(cfg: &crate::config::RoleConfig, manifest: &crate::config::NetworkManifest) -> Result<crate::net::Payments, String> {
    use crate::l1::SolanaRpcL1Client;
    let role = cfg.role;
"""
        + opening.replace("\n        ", "\n    ")
        .lstrip(" ")
        .rjust(len(opening.replace("\n        ", "\n    ")) - 4)
        + re.sub(r"(?m)^    ", "", worker)
        + """    });
    Ok(crate::net::Payments {
        record: Box::new(move |event, prover| writer.record(event, prover)),
        report: Box::new(move || standing.to_json()),
        pay,
    })
}

#[cfg(all(test, feature = "litesvm-backend", not(feature = "node-tests")))]
mod tests {""",
    )
    write(f, s)
    f = low / "cli.rs"
    s = f.read_text()
    s, runner = take(s, "pub fn run_node_daemon_cli(", "/// Have the system")
    write(
        high / "dispatch.rs",
        SPDX
        + """pub fn run_cli(cli: Cli) -> Result<(), String> {
    dispatch(crate::till::open_payments, cli)
}

"""
        + runner.rstrip()
        + "\n",
    )
    s = change(
        s, "pub fn run_cli(cli: Cli)", "pub fn dispatch(open: crate::net::OpenPayments, cli: Cli)"
    )
    s = change(
        s,
        "crate::net::run_daemon(role_cfg, manifest)",
        "crate::net::run_with_payments(open, role_cfg, manifest)",
    )
    write(
        f,
        s.rstrip()
        + """

#[cfg(test)]
include!("../../solana-squared-node/src/dispatch.rs");
""",
    )
    # The runtime uses the same source in unit tests. Only the node registers the till tests.
    f = high / "till.rs"
    s = f.read_text()
    docs, s = s.split("use std::collections::BTreeMap;", 1)
    s, tests = s.split(
        '#[cfg(all(test, feature = "litesvm-backend", not(feature = "node-tests")))]\nmod tests {'
    )
    write(f, SPDX + "use std::collections::BTreeMap;" + s.rstrip() + "\n")
    write(
        high / "till/tests.rs", SPDX + re.sub(r"(?m)^    ", "", tests.rstrip()[:-1].strip("\n")) + "\n"
    )
    edit(
        high / "lib.rs",
        "pub mod till;",
        docs.removeprefix(SPDX).strip().replace("//!", "///")
        + """
pub mod till {
    include!("till.rs");
    #[cfg(all(test, feature = "litesvm-backend"))]
    mod tests;
}
pub mod l1 {
    pub use solana_squared_runtime::l1::*;
    #[cfg(all(test, feature = "litesvm-backend"))]
    pub(crate) mod tests {
        use super::*;
        use std::path::PathBuf;
        use ed25519_dalek::SigningKey;
        use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
        use crate::config::{L1ExecutionKind, NetworkManifest, load_ed25519_signing_key};
        include!("../../solana-squared-runtime/src/vault_fixture.rs");
    }
}""",
    )
    f = low / "l1_tests.rs"
    s, fixture = take(
        f.read_text(),
        "fn workshop() -> PathBuf {",
        "/// Send a node's first proved batch",
        'include!("vault_fixture.rs");\n\n',
    )
    s, more = take(s, "pub(crate) fn net() -> Net {", "    /// A client of `url`", "impl Net {\n")
    write(f, s)
    write(low / "vault_fixture.rs", SPDX + fixture + more.rstrip() + "\n}\n")
    f = low / "durable.rs"
    s = f.read_text().replace(
        "#[cfg(test)]\n    pub fn stop_after",
        '#[cfg(any(test, feature = "node-tests"))]\n    pub fn stop_after',
    )
    for term in ("struct Frames", "fn log(", "const HEAD:"):
        s = change(s, "pub(crate) " + term, "pub " + term)
    write(f, s)
    f = low / "l1.rs"
    for name in ("payment", "settlement_end"):
        edit(
            f,
            "    pub(crate) fn " + name + "(",
            "    // Used by the node payment journal, which lives above the runtime.\n    pub fn "
            + name
            + "(",
        )
    f = low / "prover_market.rs"
    s = f.read_text()
    for name in (
        "write_bytes",
        "take",
        "needs_history",
        "pending",
        "settlement_budget",
        "apply",
        "len",
        "changes",
        "to_bytes",
    ):
        s = s.replace("pub(crate) fn " + name + "(", "pub fn " + name + "(")
    write(f, s)
    f = low / "rehearse/tests.rs"
    write(
        f,
        f.read_text().replace(
            "../../tests/multi_node/", "../../../solana-squared-node/tests/multi_node/"
        ),
    )
    for path in (low / "book/tests").glob("*.rs"):
        x = path.read_text()
        if "../../../tests/holder/mod.rs" in x:
            write(
                path,
                x.replace(
                    "../../../tests/holder/mod.rs",
                    "../../../../solana-squared-node/tests/holder/mod.rs",
                ),
            )
    journal(high, low)
    gates(N, original, [R, N])
    f = Path("scripts/integrator.py")
    text = f.read_text()
    for before in ["QUICK = (", "return (f[1] in ("]:
        lines = text.splitlines(True)
        found = [line for line in lines if before in line and '"solana-squared-node",' in line]
        if len(found) != 1:
            raise ValueError(before)
        text = change(
            text,
            found[0],
            found[0].replace(
                '"solana-squared-node",',
                '"solana-squared-rehearsal", "solana-squared-runtime", "solana-squared-node",',
            ),
        )
    write(f, text)


WEB = "solana-squared-web"


def web():
    before = inventory(R)
    lo = src(R)
    hi = src(WEB)
    old = manifest(N).read_text()
    deps = manifest(H).read_text()
    header = workspace(N, WEB, "The web front of a SolanaSquared network")
    write(manifest(WEB), header + "\n" + deps[deps.index("[dependencies]") :])
    s = change(
        old,
        "[dependencies]\n",
        '[dependencies]\nsolana-squared-web = { path = "../solana-squared-web", default-features = false }\n',
    )
    for feature in tomllib.loads(old)["features"]:
        if feature == "default":
            continue
        s = change(
            s,
            '"solana-squared-runtime/' + feature + '"',
            '"solana-squared-web/' + feature + '", "solana-squared-runtime/' + feature + '"',
        )
    write(manifest(N), s)
    lockfile(N, WEB)
    write(
        hi / "lib.rs",
        SPDX
        + """//! The HTTP server, static files and browser-facing proxy.
pub use solana_squared_runtime::*;
pub mod front;
mod confine;
""",
    )
    edit(
        src(N) / "lib.rs",
        "pub use solana_squared_runtime::*;",
        "pub use solana_squared_runtime::*;\npub use solana_squared_web::front;",
    )
    edit(
        src(N) / "dispatch.rs",
        "crate::rehearse::run, cli)",
        "crate::rehearse::run, crate::front::run, cli)",
    )
    f = lo / "cli.rs"
    s = change(
        f.read_text(),
        "crate::rehearse_config::RehearseCmd) -> Result<(), String>, cli:",
        "crate::rehearse_config::RehearseCmd) -> Result<(), String>, front: fn(crate::front::FrontConfig) -> Result<(), String>, cli:",
    )
    write(f, change(s, "crate::front::run(toml::", "front(toml::"))
    # The CLI tests invoke the same server and confinement code. Register
    # the confinement tests in the web package only.
    edit(
        lo / "lib.rs",
        "mod confine;",
        """#[cfg(test)]
#[path = "../../solana-squared-web/src/confinement.rs"]
mod confine;""",
    )
    f = lo / "confine.rs"
    policy, tests = f.read_text().split("#[cfg(test)]\nmod tests {")
    f.unlink()
    write(hi / "confinement.rs", policy.rstrip() + "\n")
    write(
        hi / "confine.rs",
        SPDX
        + """#[path = "confinement.rs"]
mod platform;
pub(crate) use platform::*;
#[cfg(test)]
mod tests {"""
        + tests,
    )
    f = lo / "front.rs"
    s = f.read_text()
    header = s[: s.index("use std::collections::HashMap;")]
    s, serve = take(s, "fn who(peer:", "/// The connections of each address")
    serve, busy = take(serve, "/// Too much is asked for now,", "fn passed(")
    s, launch = take(
        s,
        "/// Serve until the process ends.",
        "#[cfg(test)]\nmod tests {",
        busy
        + """#[cfg(test)]
include!("../../solana-squared-web/src/server.rs");

""",
    )
    server = serve + launch
    # Keep HTTP policy in the runtime for both inbound relay and proxy.
    # Reserving a request body returns a guard whose fields stay private.
    s = change(s, "struct Body<'a>", "pub struct Body<'a>")
    s = change(
        s,
        "impl Drop for Body<'_>",
        """impl<'a> Body<'a> {
    pub fn reserve(known: &'a Mutex<Known>, who: IpAddr, bytes: usize) -> Result<Self, &'static str> {
        known.lock().unwrap_or_else(|e| e.into_inner()).open(who, bytes)?;
        Ok(Body { known, who, bytes })
    }
}

impl Drop for Body<'_>""",
    )
    for n in (8, 16):
        space = " " * n
        a = (
            "if let Err(why) = self.known().open(who, bytes) {\n"
            + space
            + "    return busy(why);\n"
            + space
            + "}\n"
            + space
            + "let _body = Body { known: &self.known, who, bytes };"
        )
        b = (
            "let _body = match Body::reserve(&self.known, who, bytes) {\n"
            + space
            + "    Ok(body) => body,\n"
            + space
            + "    Err(why) => return busy(why),\n"
            + space
            + "};"
        )
        server = change(server, a, b)
    # Move the tests that exercise server routes and files. Tests of the
    # shared admission counters continue to run beside their private fields.
    index = s.index("#[cfg(test)]\nmod tests {")
    s, tests = s[:index], s[index:]
    body = []
    for start, end in [
        ("    #[test]\n    fn a_test_build_serves_", "    #[test]\n    fn what_the_wallet_asks"),
        (
            "    #[tokio::test]\n    async fn a_network_has_",
            "    #[test]\n    fn an_address_has_its_share",
        ),
    ]:
        tests, part = take(tests, start, end)
        body.append(part)
    i = tests.index("    #[test]\n    fn who_asks_is_a_proxys_")
    body.append(tests[i:])
    tests = tests[:i].rstrip() + "\n}\n"
    write(
        hi / "front.rs",
        header
        + """pub use solana_squared_runtime::front::*;
use crate::net::{Reply, refuse, reply, websocket};
use crate::{peers, prove};
use crate::wire::WsEvent;
use std::collections::HashMap;
use std::net::{IpAddr, SocketAddr};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use bytes::Bytes;
use futures_util::StreamExt as _;
use http_body_util::{BodyExt as _, Full, Limited};
use hyper::body::Incoming;
use hyper::header::{self, HeaderMap, HeaderName, HeaderValue};
use hyper::{Method, Request, Response, StatusCode};
use tokio::net::TcpListener;
use tokio::sync::{Semaphore, broadcast, watch};

include!("server.rs");

#[cfg(test)]
mod tests {
    use super::*;
"""
        + "".join(body),
    )
    write(hi / "server.rs", SPDX + server.rstrip() + "\n")
    # Export the shared protocol only where the web service calls it.
    s = change(s, "use crate::upstream::{Nodes, once};", "pub use crate::upstream::{Nodes, once};")
    for x in ("enum What", "struct Known", "fn admit(&mut self,", "fn known_as("):
        s = change(s, "pub(crate) " + x, "pub " + x)
    for x in re.findall(r"^(?:async )?(?:fn|const) (\w+)", s, re.M):
        if re.search(r"\b" + x + r"\b", server):
            s = re.sub(r"^(?=(?:async )?(?:fn|const) " + x + r"\b)", "pub ", s, flags=re.M)
    s = change(
        s,
        "    sockets: HashMap<(IpAddr, bool), usize>,",
        "    pub sockets: HashMap<(IpAddr, bool), usize>,",
    )
    write(f, s + tests)
    f = lo / "upstream.rs"
    s = f.read_text()
    s = change(s, "pub(crate) struct Nodes", "pub struct Nodes")
    s = change(s, "pub(crate) fn once(", "pub fn once(")
    for name in ["new", "is_empty", "watch", "first", "only", "look", "act"]:
        s = re.sub(r"pub\(crate\) ((?:async )?fn " + name + r"\()", r"pub \1", s)
    write(f, s)
    f = lo / "net.rs"
    for x in ["type Reply =", "fn reply(", "fn refuse(", "fn websocket<"]:
        edit(f, "pub(crate) " + x, "pub " + x)
    gates(R, before, [R, WEB])
    f = Path("scripts/integrator.py")
    write(
        f,
        f.read_text().replace(
            '"solana-squared-rehearsal", "solana-squared-runtime",',
            '"solana-squared-web", "solana-squared-rehearsal", "solana-squared-runtime",',
        ),
    )
    # Compile the HTTP client and file-serving imports only with the server.
    f = lo / "front.rs"
    s = f.read_text()
    for a, b in [
        ("pub(crate) const CONNECTIONS:", "pub const CONNECTIONS:"),
        (
            "use std::path::{Path, PathBuf};",
            "use std::path::PathBuf;\n#[cfg(test)]\nuse std::path::Path;",
        ),
        ("use bytes::Bytes;", "#[cfg(test)]\nuse bytes::Bytes;"),
        ("use futures_util::StreamExt as _;", "#[cfg(test)]\nuse futures_util::StreamExt as _;"),
        (
            "use http_body_util::{BodyExt as _, Full, Limited};",
            "#[cfg(test)]\nuse http_body_util::{BodyExt as _, Full, Limited};",
        ),
        (
            "use hyper::header::{self, HeaderMap, HeaderName, HeaderValue};",
            "use hyper::header::{self, HeaderValue};\n#[cfg(test)]\nuse hyper::header::{HeaderMap, HeaderName};",
        ),
        (
            "use hyper::{Method, Request, Response, StatusCode};",
            "use hyper::{Method, Request, StatusCode};\n#[cfg(test)]\nuse hyper::Response;",
        ),
        (
            "use tokio::net::{TcpListener, TcpStream};",
            "use tokio::net::TcpListener;\n#[cfg(test)]\nuse tokio::net::TcpStream;",
        ),
        (
            "use tokio::sync::{OwnedSemaphorePermit, Semaphore, broadcast, watch};",
            "use tokio::sync::{OwnedSemaphorePermit, Semaphore};\n#[cfg(test)]\nuse tokio::sync::{broadcast, watch};",
        ),
        (
            "use crate::net::{Reply, refuse, reply, websocket};",
            "use crate::net::{Reply, refuse};\n#[cfg(test)]\nuse crate::net::{reply, websocket};",
        ),
        ("use crate::{peers, prove};", "use crate::prove;\n#[cfg(test)]\nuse crate::peers;"),
        ("use crate::wire::WsEvent;", "#[cfg(test)]\nuse crate::wire::WsEvent;"),
    ]:
        s = change(s, a, b)
    write(f, s)
    edit(hi / "front.rs", "use tokio::net::TcpListener;", "use tokio::net::{TcpListener, TcpStream};")
    edit(lo / "front.rs", "pub(crate) async fn listen<F>", "pub async fn listen<F>")


if __name__ == "__main__":
    if sys.argv[1:] == ["patch"]:
        translate()
    elif Path(".git").exists():
        sys.exit("Run the migration in a clean archive outside the checkout.")
    elif sys.argv[1:] == ["sequencing"]:
        sequencing()
    elif sys.argv[1:] == ["vm-orders"]:
        vm()
        orders()
        links("vm-orders")
    elif sys.argv[1:] == ["node"]:
        runtime()
        wire()
        rehearsals()
        web()
        provers()
        links("node")
    elif sys.argv[1:] == ["ledger"]:
        ledger()
        links("ledger")
        notes()
        contracts()
        apps()
    else:
        sys.exit("use patch, sequencing, vm-orders, ledger or node")
