"""Local source freshness checks shared by the two funded demo drivers."""
from pathlib import Path
import shlex
import sys

BUILD = "DSIG_THREADS=2 cargo build --profile test --offline --locked -j2 -p dreggference-sdk --example funded_inference"
ENTRY = Path("dreggference/crates/dreggference-sdk/examples/funded_inference.rs")


def inputs(root, exe):
    root, exe = Path(root).resolve(), Path(exe).resolve()
    dep = exe.with_suffix(".d")
    if not dep.exists():
        # A standalone build can still run the functional check. Its source
        # closure cannot be inferred from a timestamp on the executable.
        print("No Cargo depfile. Checking only the local example and meter sources.", file=sys.stderr)
        sdk = (root / ENTRY).parents[1]
        node = sdk.parent / "dreggference-node/src/bonsai_engine"
        return {root / ENTRY, sdk / "tests/support/auction.rs", node.with_suffix(".rs"),
                node / "meter.rs", *node.glob("meter/**/*.rs"),
                *(sdk / "examples/funded_inference").glob("*.*")}
    rule = dep.read_text().replace("\\\n", " ").partition("\n")[0]
    target, sep, paths = rule.partition(": ")
    targets = shlex.split(target)
    if not sep or len(targets) != 1 or Path(targets[0]).resolve() != exe:
        raise ValueError(f"unexpected build target in {dep}")
    sources = {p for p in (Path(x).resolve() for x in shlex.split(paths)) if p.is_relative_to(root)}
    if root / ENTRY not in sources:
        raise ValueError(f"{dep} does not identify this checkout")
    return sources


def check_fresh(root, exe):
    if not exe.is_file():
        raise SystemExit(f"Missing {exe}. Build with {BUILD}")
    try:
        deps = inputs(root, exe)
        newest, path = max((p.stat().st_mtime_ns, p) for p in deps)
        if newest > exe.stat().st_mtime_ns:
            raise ValueError(f"{exe} predates {path}")
    except (OSError, ValueError) as exc:
        raise SystemExit(f"{exc}. Rebuild with {BUILD}") from exc
