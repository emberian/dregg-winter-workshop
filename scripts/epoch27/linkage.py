"""Materialize the private issuer from graph_trace.rs and compare its reports.

Run with assertions enabled. This is an experiment, not a protocol endpoint.
The single-reader issuance fault changes the actual input to one projection.
It does not post-edit any trace or public checkpoint. See docs/notes/linkage.md.
"""

import argparse
import json
import re
from pathlib import Path
from unittest.mock import patch

import graph_trace as trace

HERE = Path(__file__).resolve().parent


def materialize():
    s = (HERE / "graph_trace.rs").read_text()
    patches = [
        ("fn main() ->", "fn issue() ->"),
        (
            "        let y = w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)?;",
            """        let altered;
        let x=if i==4*37+1 && (self.batch || self.step==4) {
            // Interpose at the opaque mixer -> rotated input boundary.
            // In the nine-row batch, affect the final position only.
            let mut v=x.to_vec();
            let factor=std::env::args().nth(2).unwrap().parse::<f32>().unwrap();
            assert!(factor.is_finite());
            for e in &mut v[(rows-1)*w.k..] {*e*=factor;}
            altered=v;
            &altered[..]
        } else {x};
        let y = w.apply_col_quant_rows(x, rows, QUANT.0, QUANT.1)?;""",
        ),
        (
            "        assert_eq!(selected, expected);",
            """        if step<4 {assert_eq!(selected,expected);}
        answers.push(selected);""",
        ),
        (
            "    let mut all_ids = INPUT.to_vec();",
            "    let mut answers=vec![];\n    let mut all_ids=INPUT.to_vec();",
        ),
        (
            "    assert_eq!(tip, TRANSCRIPT);",
            '    if std::env::args().nth(2).unwrap()=="1" {assert_eq!(tip,TRANSCRIPT);}',
        ),
        (
            "    let xs: usize",
            """    archive(&model,&all_ids,&observer.serial,&answers,pin)?;
    let xs: usize""",
        ),
    ]
    for before, after in patches:
        if s.count(before) != 1:
            raise ValueError("observer changed, review instrumentation")
        s = s.replace(before, after)
    print(s)
    print((HERE / "linkage.rs").read_text())


def count_words(a, b):
    x, y = a.read_bytes(), b.read_bytes()
    assert len(x) == len(y) and len(x) % 4 == 0
    return sum(x[i : i + 4] != y[i : i + 4] for i in range(0, len(x), 4))


def report(private):
    g = json.loads((private / "graph.json").read_text())
    cases = []
    for factor in ["1", "1.0001", "-256"]:
        d = private / ("data" + factor)
        lines = [
            s.split("\t")
            for s in (private / ("trace" + factor + ".tsv")).read_text().splitlines()
        ]
        answer = [int(v[4]) for v in lines if v[0] == "draw"]
        tip = lines[-1][3]
        values = {(int(r[1]), int(r[2])): r[7:9] for r in lines if r[0] == "project"}
        assert len(values) == 1285
        edited = factor != "1"
        # Only the diagnostic version trusts the reporter's answer & tip.
        # The original pinned fixture must continue to reject both substitutions.
        try:
            trace.join(g, lines)
        except ValueError:
            assert edited
        else:
            assert not edited
        with patch.object(trace, "DRAWS", answer), patch.object(trace, "TIP", tip):
            observed = trace.join(g, lines)
        assert answer[:4] == trace.DRAWS[:4]
        assert answer[4] == (38350 if factor == "-256" else 248045)
        replay = (d / "verify.log").read_text()
        first = re.search(r"first=(\d+|none) replay_s=([0-9.]+)", replay)
        assert first and first[1] == ("37" if edited else "none")
        assert ('Error: "wrong transition"' in replay) == edited
        assert "head=pass" in (d / "head.log").read_text()
        assert (d / "37").read_bytes() == (private / "data1/37").read_bytes()
        if edited:
            assert (d / "witness").read_bytes() == (d / "37").read_bytes()
        edges = {}
        for edge in [37, 38]:
            text = (d / f"edge{edge}.log").read_text()
            result = re.search(
                r"edge=(\d+) matches=(true|false) input=(\w+) actual=(\w+) declared=(\w+) wall_s=([0-9.]+)",
                text,
            )
            assert result and int(result[1]) == edge
            mismatch = edited and edge == 37
            assert (result[2] == "false") == mismatch and (
                result[4] != result[5]
            ) == mismatch
            differed = []
            ports = re.findall(
                r"^projection (\d+) (\d+) (\w+) (\w+)", text, re.MULTILINE
            )
            assert len(ports) == 20
            for step, slot, u, v in ports:
                key = int(step), int(slot)
                if values[key] != [u, v]:
                    differed.append(key)
            assert differed == ([(4, j) for j in (149, 150, 151)] if mismatch else [])
            edges[str(edge)] = {
                "matches": not mismatch,
                "replay_s": float(result[6]),
                "differing_projection_ports": differed,
            }
        changed = [
            i
            for i in range(65)
            if (d / str(i)).read_bytes() != (private / "data1" / str(i)).read_bytes()
        ]
        assert changed == (list(range(38, 65)) if edited else [])
        assert (d / "record").stat().st_size == 2132
        record = (d / "root").read_text().strip()
        assert len(record) == 64
        cases.append(
            {
                "mixer_multiplier": float(factor),
                "tokens": answer,
                "self_consistent_graph_syntax": True,
                "agrees_with_pinned_control": not edited,
                "head_only_passes": True,
                "portable_transcript": tip,
                "trace_pin": observed["trace_pin"],
                "record_root": record,
                "full_replay_passes": not edited,
                "first_bad_layer": 37 if edited else None,
                "replay_s_excluding_load_and_plan": float(first[2]),
                "edge_checks": edges,
                "changed_residual_boundaries": len(changed),
                "changed_logit_words": count_words(
                    d / "logits", private / "data1/logits"
                ),
            }
        )
    for name, error in [
        ("nonce", "record binding"),
        ("wrong_root", "record binding"),
        ("mislabel", "unbound witness"),
        ("forged", "unbound witness"),
    ]:
        assert f'Error: "{error}"' in (private / f"{name}.log").read_text()
    return {
        "model": trace.MODEL,
        "graph_pin": observed["graph_pin"],
        "provider_record_bytes": 2132,
        "challenger_opening_bytes": 9 * 5120 * 4,
        "nonce": "55" * 32,
        "cases": cases,
        "controls": ["nonce", "wrong_root", "mislabel", "forged"],
        "scope": "Full public 27B portable ColMaxNorm7 10-bit inference, five draws on nine input positions. Test-only issuer substitutes a rotated mixer output after GDN at position 8 layer 37. Full verifier starts from known prompt with authentic weights. Per-edge replay times exclude loading, hashing the model plan and reading the witness. No cryptographic proof of execution or private inference.",
    }


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--report", type=Path)
    args = cmd.parse_args()
    if not __debug__:
        raise SystemExit("assertions required")
    if args.report:
        print(json.dumps(report(args.report), indent=2))
    else:
        materialize()
