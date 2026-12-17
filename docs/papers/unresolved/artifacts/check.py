#!/usr/bin/env python3
"""Replay finite examples, recompile Lean sources and audit named results."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from difflib import unified_diff
from fractions import Fraction
from io import StringIO
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
VERSION = "4.37.0-rc2"
THEOREMS = {
    "Activity": "compile_correct compile_attempts_iff",
    "Hfhss.BonsaiContinuation": "adequate_iff factors_iff coarsest observe_iff",
    "DarkLadder": "prefix_optimal owner_prefix tap_conserves tap_out telescope "
                  "funded_run cannot_exit_again adjacent_exits",
    "PrefixNet": "join sound confluence exists_greatest",
    "CommonPlan": "worst greatest_allowed uniform uniform_actions Shared.covered Shared.reveals Shared.no_uniform Shared.mixed_stalls",
    "BranchRights": "safe_iff single_iff all_iff lower upper extract preview_eq fork_law "
                    "used_once Examples.triangle_bound Examples.path_endpoints",
    "ChoiceEffects": "hoist_seed canSwap_iff Trace.hidden Trace.disclosed Twin.no_fixed_draw",
    "SlotPrivacy": "two one_pin spare fair privacy_cost noise_bound",
    "EpochInclusion": "intersect batch_nodup mem_batch checked included prepared_in_quorum prepared_before",
    "OpenMarket": "hide_early link_assoc Refines.link_both closed_tests certificate "
                  "Lots.same_price_responses Lots.distinguishes Persistent.sim_connect Persistent.sim_trace",
    "DecisionInterface": "market_label bounded_label menu_label all_boosts anchored",
    "JointObservation": "adaptive_iff SharedMask.single SharedMask.relative_iff SharedMask.obstruction",
    "BoundedMenu": "box_label",
    "IndependentCover": "separated attainable quota_band reserve_band reserve_floor privacy_floor",
    "PositionCross": "order_independent welfare budget rollover uncrossed no_lp_churn certified_iff local_side local_update stable_key churn_bound",
    "SaturatedDecision": "argmin_iff cap_sum local_saturation Path.telescope path_saturation",
    "ChoiceResource": "one_way exact_iff dot_lower dot_upper Wiring.forced",
    "SwitchChoice": "forced classical_bound shared_bound coordinated uniform_marginal",
    "Hfhss.BonsaiEvidence": "bits_iff zero_bits",
    "OneSeam": "telescope one_register worst_fiber",
    "ClippedSignal": "local_law unit_law exact unit_defect bound tube lift_zero",
    "DecisionTube": "spread locked",
    "GlobalMinimum": "minimum endpoint Pair.overlap Pair.accepted Pair.rounding",
    "PermissionCircuit": "keeps falls stable greatest conservation reference",
}


def lean_checks(root):
    paths = (HERE / "sources.txt").read_text().splitlines()
    sources = [root / p for p in paths if p.endswith(".lean")]
    sources.append(HERE / "protocol/PermissionCircuit.lean")
    names = [f"{ns}.{t}" for ns, ts in THEOREMS.items() for t in ts.split()]
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN=f"leanprover/lean4:v{VERSION}")

        def lean(*args):
            proc = subprocess.run(["lean", *args], cwd=tmp, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise SystemExit(proc.stdout)
            return proc.stdout

        if f"version {VERSION}," not in lean("--version"):
            raise SystemExit(f"Use Lean {VERSION}. See README.md.")
        flags = ["-j1", "-M", "8000", "-DwarningAsError=true"]
        for src in sources:
            shutil.copyfile(src, Path(tmp) / src.name)
            lean(*flags, "-o", src.stem + ".olean", src.name)
        audit = [f"import {src.stem}" for src in sources]
        audit += [f"#print axioms {name}" for name in names]
        (Path(tmp) / "Audit.lean").write_text("\n".join(audit) + "\n")
        report = lean(*flags, "Audit.lean")
        for name in names:
            pattern = rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$"
            match = re.search(pattern, report, re.MULTILINE)
            if not match:
                raise SystemExit(f"Missing axiom report for {name}\n{report}")
            deps = set((match[1] or "").replace(",", " ").split())
            if deps - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"Unexpected dependencies for {name}: {deps}")
    print(f"Lean {VERSION} | {len(sources)} modules | {len(names)} axiom reports")
    for ns, ts in THEOREMS.items():
        print(f"{ns} | {ts}")


def exact_checks(folder):
    import branch_rights
    import claim_floor
    import choice_resource
    import prefix_net
    import tree_law

    runpy.run_path(str(folder.parent / "private-dispatch.py"))["dispatch"]()
    runpy.run_path(str(folder.parent / "dark-ladder.py"), run_name="__main__")
    runpy.run_path(str(folder / "claim_laws.py"), run_name="__main__")
    with redirect_stdout(StringIO()) as results:
        tree_law.checks()
    for case, n in Counter(results.getvalue().splitlines()).items():
        print(f"{n} x {case}")
    with redirect_stdout(StringIO()) as sparse:
        tree_law.sparse(18, 4096)
    print(sparse.getvalue().split(" ms ")[0])
    claim_floor.exhaustive()
    # Edge order is 01, 02, 03, 12, 13, 23. Compare both three-ticket portfolios.
    for label, mask, floor in [("triangle", (1, 1, 0, 1, 0, 0), 0),
                               ("star", (1, 1, 1, 0, 0, 0), 1)]:
        law = tree_law.brute((1,) * 6)
        mean = sum(p * sum(mask[i] for i in tree) for tree, p in law.items())
        assert mean == Fraction(3, 2)
        assert min(sum(mask[i] for i in tree) for tree in law) == claim_floor.minimum(mask)[1] == floor
        print(f"K4 {label} | mean {mean} | floor {floor}")
    child = (0, 1)
    for _ in range(6):
        child = claim_floor.combine([child] * 6)
    pooled = claim_floor.combine([child] * 6)[1]
    assert child == (18662, 18663) and pooled == 111975
    print(f"Depth 7 | one child {child} | all six {pooled} | gain {pooled - 6*child[0]}")
    prefix_net.examples()
    prefix_net.all_certificates()
    choice_resource.check_jobs()
    choice_resource.check_tables()
    for n in (3, 5, 7, 9, 11):
        edges = [(i, (i+1) % n) for i in range(n)]
        bags = [{(i+2*j) % n for j in range(n//2)} for i in range(n)]
        seen = branch_rights.independent_cover(n, edges, bags)
        assert seen == Fraction(n+1, 2*n)
        print(f"C{n} | worst single-target probability in construction {seen}")


def numerical_checks():
    from branch_rights import optimize, representatives

    count = 0
    for n in range(2, 6):
        for edges in representatives(n):
            optimize(n, edges)
            count += 1
    assert count == 33
    print(f"LP comparisons | {count} graph classes on 2 to 5 vertices without isolates")
    for label, n, edges in [("path", 4, [(0, 1), (1, 2), (2, 3)]),
                            ("pentagon", 5, [(i, (i+1) % 5) for i in range(5)])]:
        chi, single, any_goal = optimize(n, edges)
        print(f"{label} | fractional chromatic number {chi} | single {single} | any {any_goal}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="source tree, e.g. a checkout or the evidence directory")
    parser.add_argument("--python-only", action="store_true", help="skip Lean")
    parser.add_argument("--scipy", action="store_true", help="also compare numerical linear programs")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Python assertions are required. Disable -O and PYTHONOPTIMIZE.")
    root = args.root or next((p / "evidence" for p in (HERE.parent, HERE)
                              if (p / "evidence").is_dir()), None)
    if root is None:
        parser.error("supply --root with the path to the source checkout")
    root = root.resolve()
    folder = root / "docs/notes/epoch-mpc"
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(folder))
    cases = [("Python", lambda: exact_checks(folder))]
    if args.scipy:
        cases.append(("SciPy", numerical_checks))
    if not args.python_only:
        cases.append(("Lean", lambda: lean_checks(root)))
    expected = (HERE / "expected.txt").read_text(encoding="utf-8").split("\n\n")
    for label, run in cases:
        print(f"[{label}]", flush=True)
        buffer = StringIO()
        with redirect_stdout(buffer):
            run()
        actual = buffer.getvalue().strip()
        print(actual, flush=True)
        want = next(s for s in expected if s.startswith(f"[{label}]\n")).strip()
        got = f"[{label}]\n{actual}"
        if got != want:
            raise SystemExit("\n".join(unified_diff(want.splitlines(), got.splitlines(),
                                                    "expected", "observed", lineterm="")))


if __name__ == "__main__":
    main()
