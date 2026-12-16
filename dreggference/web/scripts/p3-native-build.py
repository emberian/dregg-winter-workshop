"""Build the opt-in single-module P3 wallet without updating the public WASM.

Use a warm cargo build of the matching browser wallet. Rustc
relinks only its two entry crates, against that build's fingerprint-selected
dependencies. The direct proof source is compiled into custody. Its interface
is fn prove(&[u64], &[u8;352], &[u8;32]) -> Result<Vec<u8>, String>.
"""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
WEB = HERE.parent
ROOT = WEB.parents[1]
TARGET = "wasm32-unknown-unknown"
FLAGS = ["-C", "target-feature=+simd128"]
WALLET = ROOT / "panzk/crates/panzk-passkey-wasm/src"
# Pin the release profile independently of future research builds.
PLONKY3_REV = "0d803737b681774186cd283b1fd2d8e493655c82"
PLAN_SHA256 = "07340c5a7d93b81857cbd52a6c348c692cebba58ca11f5e59eeca07c8a683e48"
PROVER = WEB.parent / "scripts/p3_native.rs"
EXT = (
    "p3_binary_field",
    "p3_binary_pcs",
    "p3_challenger",
    "p3_keccak",
    "p3_multilinear_util",
    "p3_symmetric",
    "p3_whir",
    "p3_sumcheck",
    "p3_field",
    "p3_matrix",
    "p3_commit",
    "rand",
    "postcard",
    "serde_json",
)


def marker(release, name, match):
    for file in (release / ".fingerprint").glob(f"*/lib-{name}"):
        if int.from_bytes(bytes.fromhex(file.read_text()), "little") == match:
            return file.with_suffix(".json")
    raise ValueError(f"missing warm dependency {name}")


def bindings(release, manifest, skip=None):
    data = json.loads(manifest.read_text())
    files = {}
    for _, name, _, fingerprint in data["deps"]:
        if name != skip:
            stamp = marker(release, name, fingerprint)
            suffix = stamp.parent.name.split("-")[-1]
            lib = release / "deps" / f"lib{name}-{suffix}.rlib"
            if not lib.is_file():
                raise ValueError(f"no release artifact at {lib}")
            files[name] = lib
    return files


def build_wallet(release):
    """Collect the current Cargo invocation's rlibs, including fresh cache hits."""
    result = subprocess.run(
        ["cargo", "build", "--manifest-path", WEB / "wasm/Cargo.toml", "--target", TARGET,
         "--release", "--locked", "--message-format=json-render-diagnostics"],
        cwd=ROOT,
        check=True,
        env=dict(os.environ, RUSTFLAGS=" ".join(FLAGS), CARGO_TARGET_DIR=str(release.parents[1])),
        stdout=subprocess.PIPE,
        text=True,
    )
    return {
        Path(path).resolve()
        for line in result.stdout.splitlines()
        for path in json.loads(line).get("filenames", [])
        if path.endswith(".rlib")
    }


def warm(release, current=None):
    choices = (release / ".fingerprint").glob(
        "dreggfi-web-vault-*/lib-dreggfi_web_vault.json"
    )
    for path in sorted(choices, key=lambda p: p.stat().st_mtime_ns, reverse=True):
        try:
            web = bindings(release, path, "panzk_passkey_wasm")
            ((_, _, _, ref),) = [
                d
                for d in json.loads(path.read_text())["deps"]
                if d[1] == "panzk_passkey_wasm"
            ]
            wallet = bindings(release, marker(release, "panzk_passkey_wasm", ref))
            if current is not None:
                selected = {p.resolve() for p in (*web.values(), *wallet.values())}
                if not selected.issubset(current):
                    continue
            return web, wallet
        except ValueError:
            continue
    raise RuntimeError(
        f"No complete warm wallet release found under {release}"
    )


def compile_module(
    src,
    name,
    artifact,
    kind,
    libs,
    dep_roots,
    *,
    plan,
    rate,
    folded,
    rank_check=False,
    salted=False,
    stream_salts=False,
    with_standard_abi=False,
):
    opts = [
        "rustc",
        "--target",
        TARGET,
        "--edition=2024",
        "--crate-type",
        kind,
        "--crate-name",
        name,
        # Temporary source paths appear in Rust panic strings. Avoid changing
        # the public module hash on every build against the same dependencies.
        "--remap-path-prefix",
        f"{src.parent}=dreggfi/direct",
        "-C",
        "panic=abort",
        "-C",
        "opt-level=2",
        "-C",
        "codegen-units=1",
        *FLAGS,
        "--cfg",
        'feature="evm-proof"',
        "-o",
        artifact,
    ]
    if with_standard_abi:
        opts += ["--cfg", 'feature="evm-row-lab"']
    if salted:
        opts += ["--cfg", "p3_salted"]
    if stream_salts and "p3_binary_dft" in libs:
        opts += ["--cfg", "p3_cosets"]
    if stream_salts:
        opts += ["--cfg", "p3_stream_salts"]
    if rank_check:
        opts += ["--cfg", "p3_rank_check"]
    if folded:
        opts += ["--cfg", "p3_folded"]
    if rate == 8:
        opts += ["--cfg", "p3_rate8"]
    if kind == "cdylib":
        opts += ["-C", "strip=symbols"]
    for dep in dep_roots:
        opts += ["-L", f"dependency={dep}"]
    for alias, path in libs.items():
        opts += ["--extern", f"{alias}={path}"]
    subprocess.run(
        [*opts, src],
        check=True,
        cwd=ROOT,
        env=dict(os.environ, DSIG_THREADS="2", P3_NATIVE_PLAN=str(plan)),
    )


def build(
    folder,
    release,
    p3_deps,
    prover,
    out,
    plan,
    rate,
    folded,
    rank_check=False,
    salted=False,
    stream_salts=False,
    with_standard_abi=False,
):
    web, wallet = warm(release, build_wallet(release) if with_standard_abi else None)
    extras = ("p3_binary_dft",) if stream_salts and (p3_deps.parents[2] / "cosets").is_file() else ()
    for name in EXT + extras + (("p3_merkle_tree",) if salted else ()):
        candidates = list(p3_deps.glob(f"lib{name}-*.rlib"))
        if len(candidates) != 1:
            raise ValueError(f"expected one {name} dependency in {p3_deps}")
        wallet[name] = candidates[0]
    for name in ["dsig_binfield", "dsig_field"]:
        wallet[name] = web[name]
    roots = [
        release / "deps",
        p3_deps,
        p3_deps.parents[2] / "release/deps",
        release.parents[1] / "release/deps",
    ]

    # Copy only the two entry points. Pin all relative module and include
    # paths to the originals. This leaves the live wallet untouched.
    generated = folder / "panzk_passkey_wasm.rs"
    src = (WALLET / "lib.rs").read_text()
    src = src.replace(
        "pub mod chan;", f'#[path = "{WALLET / "chan.rs"}"] pub mod chan;'
    )
    src = src.replace("../../../../dreggference/", f"{ROOT}/dreggference/")
    src += f'\n#[allow(dead_code)] #[path = "{prover}"] mod p3_native;\n'
    src += "pub fn direct_payment_key() -> [u8;32] { p3_native::program() }\n"
    generated.write_text(src)
    body = (WALLET / "pool5.rs").read_text()
    body = body.replace(
        "mod evm_delivery;",
        f'#[path = "{WALLET / "pool5/evm_delivery.rs"}"] mod evm_delivery;',
    )
    if not with_standard_abi:
        # The isolated EVM experiment can use an older wire without PayWord.
        body = body.replace(
            "    pub fn fund_registered_payword_channel(",
            '    #[cfg(feature = "payword")]\n    pub fn fund_registered_payword_channel(',
        )
        begin = body.index("    /// Fill both input credentials inside the vault")
        end = body.index("    /// Shielded `receive_precommit`", begin)
        body = body[:begin] + body[end:]
    body = body.replace(
        'include_bytes!("../../../../dreggference/',
        f'include_bytes!("{ROOT}/dreggference/',
    )
    body += f'\ninclude!("{HERE / "p3-native-custody.rs"}");\n'
    (folder / "pool5.rs").write_text(body)
    rlib = folder / "libpanzk_direct_wallet.rlib"
    compile_module(
        generated,
        "panzk_direct_wallet",
        rlib,
        "rlib",
        wallet,
        roots,
        plan=plan,
        rate=rate,
        folded=folded,
        rank_check=rank_check,
        salted=salted,
        stream_salts=stream_salts,
        with_standard_abi=with_standard_abi,
    )

    glue = (WEB / "wasm/src/lib.rs").read_text()
    glue = glue.replace("../../../../panzk/", f"{ROOT}/panzk/")
    if not with_standard_abi:
        glue = glue.replace("mod payment;", "")
        prove = glue.index('pub unsafe extern "C" fn dw_evm_prove(')
        glue = glue[:glue.rindex("/// # Safety", 0, prove)]
    for name in ("evm_delivery", "payment"):
        path = WEB / f"wasm/src/{name}.rs"
        glue = glue.replace(f"mod {name};", f'#[path = "{path}"] mod {name};')
    glue += """
#[unsafe(no_mangle)]
pub extern "C" fn dw_evm_program_key() -> i32 {
    replace_result(panzk_passkey_wasm::direct_payment_key().to_vec());
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_evm_prove_direct(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut f = Fields(req);
        let w = evm_witness(&mut f)?;
        let entropy = Zeroizing::new(f.array::<32>("entropy")?);
        f.finish()?;
        with_vault(|vault| vault.prove_evm_direct(w, &entropy))
    })
}
"""
    entry = folder / "direct.rs"
    entry.write_text(glue)
    web["panzk_passkey_wasm"] = rlib
    wasm = folder / "direct.wasm"
    compile_module(
        entry,
        "direct_wallet",
        wasm,
        "cdylib",
        web,
        roots,
        plan=plan,
        rate=rate,
        folded=folded,
        rank_check=rank_check,
        salted=salted,
        stream_salts=stream_salts,
        with_standard_abi=with_standard_abi,
    )
    with out.open("xb") as output:
        output.write(wasm.read_bytes())
    print("direct wallet", out, wasm.stat().st_size, "bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--wallet-target", type=Path, default=ROOT / "target")
    cli.add_argument("--p3-target", type=Path, required=True)
    cli.add_argument("--prover", type=Path, default=PROVER)
    cli.add_argument("--with-standard-abi", action="store_true",
                     help="Keep the full wallet ABI alongside the screened S03 rate-8 prover")
    cli.add_argument("--rate", type=int, choices=(5, 8), default=5)
    cli.add_argument(
        "--folded", action="store_true", help="Include the folded terminal check"
    )
    cli.add_argument(
        "--rank-check",
        action="store_true",
        help="Check fixed-challenge masking ranks before returning proof bytes",
    )
    cli.add_argument("--salted", action="store_true")
    cli.add_argument("--stream-salts", action="store_true", help="Regenerate S03 salts per row")
    cli.add_argument("--plan", type=Path, default=os.environ.get("P3_NATIVE_PLAN"))
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    if (args.p3_target / "threads").is_file():
        if not args.stream_salts:
            cli.error("threaded coset target requires --stream-salts")
        TARGET = "wasm32-wasip1-threads"
        FLAGS += ["-C", "link-arg=--max-memory=4294967296"]
    if args.salted and not args.folded:
        cli.error("--salted requires --folded")
    if args.stream_salts and not args.salted:
        cli.error("--stream-salts requires --salted")
    if args.plan is None:
        cli.error("supply --plan or P3_NATIVE_PLAN, generated by p3_native_trace.py")
    if args.with_standard_abi:
        marker_file = args.p3_target / "cosets"
        if not (args.salted and args.stream_salts and args.rank_check and args.rate == 8
                and marker_file.is_file()):
            cli.error("--with-standard-abi requires cosets, --rate 8 --folded --salted --stream-salts --rank-check")
        if marker_file.read_text().strip() != PLONKY3_REV:
            cli.error("use the pinned Plonky3 coset dependencies for the standard wallet")
        if args.prover.resolve() != PROVER or hashlib.sha256(args.plan.read_bytes()).hexdigest() != PLAN_SHA256:
            cli.error("use the pinned Pool5 circuit plan and prover for the standard wallet")
    if args.out.exists():
        cli.error("choose a fresh --out file")
    with tempfile.TemporaryDirectory(dir=args.out.resolve().parent) as tmp:
        build(
            Path(tmp),
            args.wallet_target.resolve() / TARGET / "release",
            args.p3_target.resolve() / TARGET / "release/deps",
            args.prover.resolve(strict=True),
            args.out.resolve(),
            args.plan.resolve(strict=True),
            args.rate,
            args.folded,
            args.rank_check,
            args.salted,
            args.stream_salts,
            args.with_standard_abi,
        )
