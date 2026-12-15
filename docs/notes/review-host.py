"""Generate host conformance cases from related Rust entry points. No Cargo or network."""
import json
import re
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / "panzk/crates/panzk-zkvm/src"


def body(path, name):
    # Deliberately require a single function with a conventional closing line.
    # A source reorganization should invalidate this pilot, not turn it green.
    src = (SRC / path).read_text()
    matches = list(re.finditer(r"^( *)[^\n]*?\bfn " + re.escape(name) + r"\b", src, re.M))
    if len(matches) != 1:
        raise ValueError((path, name, len(matches)))
    m = matches[0]
    end = src.index("\n" + m[1] + "}", m.end())
    return re.sub(r"//[^\n]*", "", src[m.start():end])


def matrix():
    host = "bushel_host.rs"
    # Generate only from the declared single typed namespace.
    occupied = body(host, "cell_occupied")
    kinds = set(re.findall(r"self\.(\w+)\.contains(?:_key)?\(", occupied))
    if not kinds:
        raise ValueError("no cell kinds detected")
    hold = body(host, "hold_peer_cohort")
    for kind in sorted(kinds):
        direct = f"self.{kind}.contains" in hold or "self.cell_occupied(" in hold
        yield ("R014-1", f"open {kind} then hold_peer_cohort on same cell", direct,
               "refuse second admission, preserve first cell through checkpoint")

    valid = body("bushel_host/agent/snapshot.rs", "valid_for")
    suspend = body("bushel_host/agent.rs", "check_suspend")
    pins = re.findall(r"form\.(\w+) == host\.(zk_\w+)", valid)
    if not pins:
        raise ValueError("no profile pins detected")
    for field, setting in pins:
        direct = f"form.{field} != self.{setting}" in suspend
        yield ("R014-2", f"bounded pending form with different {field}", direct,
               "refuse before insert or restore the accepted form with identical authority")

    sem = "sem_vm.rs"
    baseline = body(sem, "verify_transparent")
    fields = re.findall(r"inner\.(\w+)\.(num_regions|len|is_some)\(\) !=", baseline)
    if not fields:
        raise ValueError("no shape obligations detected")
    for operation in ("collect_binpcs_deferred_advice", "verify_binpcs_deferred"):
        deferred = body(sem, operation)
        for name, check in fields:
            direct = f"inner.{name}.{check}()" in deferred
            cases = ["omit", "add"] if check != "is_some" else ["toggle presence"]
            for case in cases:
                yield ("R004-1", f"{operation} {case} {name}", direct,
                       "agree with direct shape refusal before committing any deferred output")


if __name__ == "__main__":
    rows = [{"lead": lead, "case": case, "direct_check_seen": seen, "oracle": oracle}
            for lead, case, seen, oracle in matrix()]
    print(json.dumps({"scope": "source-derived test plan, not executed Rust tests",
                      "count": len(rows), "cases": rows}, indent=2))
