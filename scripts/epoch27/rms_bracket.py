"""Generate a private build-host probe of the graph_trace.rs experiment.

python3 -B scripts/epoch27/rms_bracket.py > "$private/observer.rs"
Compile observer.rs as for graph_trace.rs. Run in a fresh private
directory, preserving only the aggregate measurements in version control.
"""

import argparse
import csv
import json
from fractions import Fraction
from pathlib import Path
from struct import unpack


def value(bits):
    return unpack("<d", bits.to_bytes(8, "little"))[0]


def direct(a, b):
    """Integer-rational oracle for nearest-even single-rounded rsqrt(a)."""
    v = Fraction(value(a))
    m = Fraction(value(b))
    lo = (m + Fraction(value(b - 1))) / 2
    hi = (m + Fraction(value(b + 1))) / 2
    l = v * lo * lo
    h = v * hi * hi
    return (l < 1 or l == 1 and b % 2 == 0) and (h > 1 or h == 1 and b % 2 == 0)


def summary(path):
    with path.open() as f:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    assert [(r["site"], r["row"]) for r in rows] == [
        (i, t) for i in range(129) for t in range(9)
    ]
    eps = rows[0]["eps"]
    assert all(r["eps"] == eps for r in rows)
    for r in rows:
        a, b = r["arg"], r["inv"]
        assert value(a) == value(r["sum"]) / 5120 + value(eps)
        assert value(a) > 0
        hits = [i for i in (b - 1, b, b + 1) if direct(a, i)]
        assert len(hits) == 1
        r["single"] = hits[0]
        f = Fraction(value(a))
        r["floor"] = f * Fraction(value(b)) ** 2 <= 1 < f * Fraction(value(b + 1)) ** 2

    def counts(rows):
        return {
            "rows": len(rows),
            "equal_integer_rms_outputs": len(rows) * 5120,
            "candidate_counts": {
                str(n): sum(r["candidates"] == n for r in rows) for n in (1, 2, 3)
            },
            "changed_scalars": {
                key: sum(r[key] != r["inv"] for r in rows)
                for key in ["single", "reverse_inv", "eps_decimal_inv", "fp32_inv"]
            },
            "floor_surrogate_rejects_honest": sum(not r["floor"] for r in rows),
            "reverse_sums_changed": sum(r["sum"] != r["reverse_sum"] for r in rows),
            "changed_f32_outputs": {
                key: sum(r[key] for r in rows)
                for key in ["reverse_words", "fp32_words", "ulp_plus_words"]
            },
        }

    r = next(r for r in rows if r["single"] != r["inv"])
    return {
        "model_sha256": "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431",
        "graph_trace_tip": "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691",
        "site_order": "2*l = input RMS, 2*l+1 = post-mixer RMS, 128 = readout norm. Nine positions including five prompt rows. Positions 0–3 at site 128 diagnostic only.",
        "width": 5120,
        "epsilon": value(eps),
        "epsilon_bits": hex(eps),
        "all": counts(rows),
        "serial_live": counts([r for r in rows if r["site"] != 128 or r["row"] >= 4]),
        "first_single_rounded_disagreement": {
            "site": r["site"],
            "row": r["row"],
            "bits": {k: hex(r[k]) for k in ["arg", "root", "inv", "single"]},
        },
        "source_scope": "Local instrumented portable Rust. The checker starts from trusted f32 input/gain bits. Integer target output and scale checks include the active sites and diagnostic rows. fp32_words changes only the inverse computation, keeping both subsequent products in binary64. No authentication or proof cost measured.",
    }


cmd = argparse.ArgumentParser(description=__doc__)
cmd.add_argument("--summary", type=Path, help="summarize private Rust rows.csv")
args = cmd.parse_args()
if not __debug__:
    raise SystemExit("assertions required")
if args.summary:
    print(json.dumps(summary(args.summary), indent=2))
    raise SystemExit


tracer = Path(__file__).with_name("graph_trace.rs").read_text()
site = "        let plain = match i % 4 {"
if tracer.count(site) != 1:
    raise ValueError("inspect graph_trace.rs before instrumenting")
print(
    tracer.replace(
        site,
        r"""
        if self.batch && i % 2 == 0 {
            use std::io::Write;
            let w = if i == 256 {
                &m.output_norm
            } else if i % 4 == 0 {
                &m.layers[i / 4].attn_norm
            } else {
                &m.layers[i / 4].post_attention_norm
            };
            // Also evaluate the four unrequested prompt readouts. The other
            // 1,157 scaled rows correspond to the live serial computation.
            let y = norm(&self.hidden, w);
            assert_eq!(self.hidden.len(), 9*5120);
            let mut file = std::fs::OpenOptions::new();
            file.write(true);
            if i==0 {file.create_new(true);} else {file.append(true);}
            let mut out = std::io::BufWriter::new(file.open("rms.bin")?);
            out.write_all(&((i/2) as u32).to_le_bytes())?;
            out.write_all(&m.config.rms_norm_eps.to_le_bytes())?;
            for v in w.iter().chain(&self.hidden).chain(&y) {
                out.write_all(&v.to_le_bytes())?;
            }
            out.flush()?;
        }
"""
        + site,
    )
)
