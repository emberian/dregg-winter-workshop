"""Run the public 27B cache-cross fixture with actual projected residuals."""

import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path
from time import perf_counter

from trajectory_locator import DOMAIN, ROWS, P, locate, moments, solve


def prepare(dst):
    # Keep the production checker unchanged. Fail closed if the audit moves.
    src = Path(__file__).resolve().parent
    dst.mkdir(mode=0o700)
    for f in (
        "trajectory_replay.rs",
        "trajectory_replay.packed.rs",
        "trajectory_adapter.rs",
        "trajectory_head.rs",
        "locator_live.rs",
    ):
        shutil.copyfile(src / f, dst / f)
    seam = (src / "trajectory_seam.rs").read_text()
    if (
        hashlib.sha256(seam.encode()).hexdigest()
        != "2a56e45f4cf67c2d05b2f26d48eedbb0a35f481d57627ea19e126a9843b8f87d"
    ):
        raise ValueError("reinspect seam before applying instrumentation")
    changes = [
        ("use super::*;", '#[path="locator_live.rs"] mod locator_live;\nuse super::*;'),
        (
            "    assert_eq!(openings[64].pin(), pins[64]);",
            (
                "    assert_eq!(openings[64].pin(), pins[64]);\n"
                "    let mut live=locator_live::Projection::new(&pins,name,input,&tokens)?;"
            ),
        ),
        (
            "        let count = bad_rows(&suffix, &s.layers[i]);",
            (
                "        live.record(i,&suffix,&s.layers[i]);\n"
                "        let count = bad_rows(&suffix, &s.layers[i]);"
            ),
        ),
        ("    Ok(bad)", "    live.finish(name,times.iter().sum())?;\n    Ok(bad)"),
    ]
    for old, new in changes:
        if seam.count(old) != 1:
            raise ValueError(old)
        seam = seam.replace(old, new)
    (dst / "trajectory_seam.rs").write_text(seam)


def kernel():
    coords = [c for c in DOMAIN if c[0] >= 10][:13]
    v = solve(
        [[pow(DOMAIN[c], k, P) for c in coords[:12]] for k in range(12)],
        [-pow(DOMAIN[coords[12]], k, P) for k in range(12)],
    )
    e = dict(zip(coords, v + [1]))
    assert moments(e, 12) == [0] * 12 and moments(e, 13)[-1]
    return e


def run(exe, model):
    expected = {"honest_a": 0, "honest_b": 0, "crossed": 384, "one": 6}
    results = {}
    bad = kernel()
    start = perf_counter()
    with subprocess.Popen(
        [str(exe.resolve()), str(model), "10", "--seam"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as child:
        for line in child.stdout:
            if line.startswith("live-pin "):
                _, name, pin = line.split()
                results[name] = {"pin": pin}
            elif line.startswith("live-data "):
                (_, name, words, rows, nonzero, replay_s, proj_s, moment_s, encoded) = (
                    line.split(maxsplit=8)
                )
                syndromes = json.loads(encoded)
                assert len(syndromes) == 12
                r = results[name]
                r.update(
                    changed_words=int(words),
                    changed_rows=int(rows),
                    projected_rows=int(nonzero),
                    layer_replay_s=float(replay_s),
                    projection_s=float(proj_s),
                    moments_s=float(moment_s),
                )
                candidates = []
                for budget in (4, 6):
                    before = perf_counter()
                    candidate = locate(syndromes[: 2 * budget], budget=budget)
                    r[f"s{budget}"] = {
                        "decoded": candidate is not None,
                        "decode_s": perf_counter() - before,
                        "locations": sorted(candidate or {}),
                    }
                    candidates.append(candidate or {})
                # Use zero as a diagnostic baseline on decode failure. A failed
                # decode never accepts, even if this baseline matches.
                # Add a 13-term null vector entirely on suffix positions.
                # This forged alternative preserves all twelve moments of
                # both clean and successfully decoded single-cross records.
                forged = candidates[-1].copy()
                for coord, v in bad.items():
                    forged[coord] = (forged.get(coord, 0) + v) % P
                if name != "crossed":
                    assert moments(forged, 12) == syndromes
                payload = (
                    str(c.get((pos % ROWS, pos // ROWS), 0))
                    for c in candidates + [forged]
                    for pos in range(len(DOMAIN))
                )
                child.stdin.write(" ".join(payload) + "\n")
                child.stdin.flush()
            elif line.startswith("live-check "):
                _, name, z, elapsed, flags = line.split(maxsplit=4)
                r = results[name]
                r.update(validation_point=int(z), validation_s=float(elapsed))
                flags = json.loads(flags)
                for j, size in enumerate((4, 6)):
                    c = r[f"s{size}"]
                    c.update(
                        matches_point=bool(flags[2 * j]),
                        matches_exact=bool(flags[2 * j + 1]),
                    )
                    success = expected[name] <= size
                    assert (
                        c["decoded"] and c["matches_point"] and c["matches_exact"]
                    ) == success
                assert r["changed_rows"] == r["projected_rows"] == expected[name]
                if name == "one":
                    assert r["s6"]["locations"] == [(t, 37) for t in range(10, 16)]
                if name != "crossed":
                    r["kernel_rejected"] = not any(flags[4:])
                    assert r["kernel_rejected"]
                print(json.dumps({name: r}), flush=True)
        if child.wait():
            raise RuntimeError("instrumented model failed")
    assert results.keys() == expected.keys()
    print(json.dumps({"process_s": perf_counter() - start}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--prepare", type=Path)
    parser.add_argument("--executable", type=Path)
    parser.add_argument("--model", type=Path)
    args = parser.parse_args()
    if args.prepare:
        prepare(args.prepare)
    else:
        run(args.executable, args.model)
