"""Build the paired prefix-opening probe in private scratch against a warm field rlib."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--field", type=Path, required=True)
parser.add_argument("--rustc", default="rustc")
parser.add_argument("--toolchain", default="1.99.1")
args = parser.parse_args()
root = Path(__file__).resolve().parents[2]
scratch = Path(tempfile.mkdtemp(prefix="market-prefix-"))
src = scratch / "src"
shutil.copytree(root / "dsig-v2/crates/dsig-binfield/src", src)
field = args.field.resolve(strict=True)
file = src / "pcs_prefix.rs"
s = file.read_text()

def splice(old, new):
    global s
    if s.count(old) != 1:
        raise RuntimeError(f"Expected exactly one source match for {old!r}")
    s = s.replace(old, new)

# Use a public plan mask. A numerically zero active row is still active.
splice("        let mut raw = vec![BinExt::ZERO; rw];\n        for (mono, eq_r, ep) in &monos {",
"""        if sparse && !(live[u] || live[u ^ 1]) {
            return Vec::new();
        }
        let mut raw = vec![BinExt::ZERO; rw];
        for (mono, eq_r, ep) in &monos {""")
splice("    // Build all `total_rows` rows in parallel", """    let sparse = market_sparse::late();
    let mut live = vec![false; total_rows];
    if sparse {
        for &u in plan.active_rows() { live[u] = true; }
    }
    // Build all `total_rows` rows in parallel""")
splice("    let mut w_rows = build_stage0_weights", """    let start = std::time::Instant::now();
    let sparse = market_sparse::late();
    let mut deferred = market_sparse::Deferred::default();
    let mut w_rows = build_stage0_weights""")
splice("        let (c0, c2) = if round == 0 {", """        if sparse && round != 0 {
            deferred.restore(&mut w_rows, &r_row, claims, &eta_pows, &pows,
                words.map(|wc| (wc, cur_eta)), m);
        }
        let (c0, c2) = if round == 0 {""")
splice("        let next_w: Vec<Vec<BinExt>> = par::map_range(pairs, 1, |u| {",
"""        let next_w: Vec<Vec<BinExt>> = par::map_range(pairs, 1, |u| {
            if sparse && next_p[u].is_none() {
                return Vec::new();
            }""")
splice('    let w_table = w_rows.pop().expect("one folded weight row");',
'''    let w_table = w_rows.pop().expect("one folded weight row");
    market_sparse::STAGE_US.set(start.elapsed().as_micros());
    market_sparse::LATE_ROWS.set(deferred.generated);''')
splice("    if !plan.general_position_hiding(claims, words, &coins) {",
"""    let start = std::time::Instant::now();
    let valid = plan.general_position_hiding(claims, words, &coins);
    market_sparse::POSITION_US.set(start.elapsed().as_micros());
    if !valid {""")
splice("        mat.forward_rank(view_len) == target_rank",
"""        let start = std::time::Instant::now();
        let valid = mat.forward_rank(view_len) == target_rank;
        market_sparse::RANK_US.set(start.elapsed().as_micros());
        valid""")
file.write_text(s + '\n#[path = "market-sparse.rs"]\npub mod market_sparse;\n')
shutil.copyfile(Path(__file__).with_suffix(".rs"), src / "market-sparse.rs")
with (src / "lib.rs").open("a") as f:
    f.write("\nfn main() { pcs_prefix::market_sparse::benchmark() }\n")
cmd = [args.rustc]
if args.toolchain:
    cmd.append("+" + args.toolchain)
subprocess.run(cmd + ["--edition=2024", "--crate-name", "dsig_binfield", "-C", "codegen-units=1",
    "-C", "opt-level=3", "-L", f"dependency={field.parent}", "--extern", f"dsig_field={field}",
    "src/lib.rs", "-o", "probe"], check=True, cwd=scratch,
    env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="2"))
print(scratch / "probe")
