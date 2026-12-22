#!/usr/bin/env python3
"""Audit mutations: apply one change, run the crate's own named tests (never tests_audit), restore."""
import subprocess, sys, os
ROOT = sys.argv[1]
SRC = os.path.join(ROOT, "crates/pqtr-tske/src/")
ENV = dict(os.environ, CARGO_TARGET_DIR=os.path.join(ROOT, "..", "target"))
BFT = ["tests_audit::"]
M = [
 ("M1 release digest omits the block", "release.rs", "        enc.extend(self.block);\n", "", BFT),
 ("M2 release digest omits the slot", "release.rs", "        enc.extend(self.slot.to_le_bytes());\n", "", BFT),
 ("M5 cert counts repeated votes of one seat", "bft.rs",
  "                && seats.insert(v.seat)\n        }) && seats.len() >= chain.quorum()",
  "                && { seats.insert(v.seat); true }\n        }) && self.votes.len() >= chain.quorum()", BFT),
 ("M6 vote digest omits the round", "bft.rs",
  "            &height.to_le_bytes(),\n            &round.to_le_bytes(),\n            &block.unwrap_or_default(),",
  "            &height.to_le_bytes(),\n            &block.unwrap_or_default(),", BFT),
 ("M11 LosingRelease accepts a block without a certificate", "bft.rs",
  "                    && cert.decides(chain, block)\n                    && block.height == slot.round",
  "                    && block.height == slot.round", BFT),
 ("M12 EarlyRelease accepts a block without a certificate", "bft.rs",
  "                    && cert.decides(chain, block)\n                    && block.height <= slot.round",
  "                    && block.height <= slot.round", BFT),
 ("M13 combine skips the key norm check", "release.rs", "if key_valid(&pp.public_key(slot), &s) {", "if true {",
  BFT),
 ("M14 Setup skips the inflation check", "params.rs", "if inflation_bound(dealers.len(), f) > NOISE_CAP {", "if false {",
  BFT),
 ("M18 rebuild interpolates openings without the degree test", "dkg.rs",
  "                        && dp.degree_ok(setup, o)\n                    {\n                        found.entry(from).or_insert(o);",
  "                    {\n                        found.entry(from).or_insert(o);",
  ["tests_release::wrong_or_missing", "tests_release::honest_validators"]),
]
only = sys.argv[2:] 
for name, f, old, new, tests in M:
    if only and not any(name.startswith(o + " ") for o in only):
        continue
    p = SRC + f
    orig = open(p).read()
    assert orig.count(old) == 1, (name, orig.count(old))
    try:
        open(p, "w").write(orig.replace(old, new))
        cmd = ["cargo", "test", "--release", "-p", "pqtr-tske", "--offline", "--"] + tests
        r = subprocess.run(cmd, cwd=ROOT, env=ENV, capture_output=True, text=True)
        out = r.stdout + r.stderr
        if "error[" in out or "could not compile" in out:
            print(name, ": BUILD FAILED", flush=True); print(out[-2000:]); continue
        failed = [l.split()[1] for l in out.splitlines() if l.startswith("test ") and l.endswith("FAILED")]
        res = [l for l in out.splitlines() if l.startswith("test result")]
        print("%s: %s | %s" % (name, ("KILLED by " + ", ".join(failed)) if failed else "SURVIVED", res[0] if res else "?"), flush=True)
    finally:
        open(p, "w").write(orig)
print("done")
