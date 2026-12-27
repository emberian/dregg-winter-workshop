// SPDX-License-Identifier: AGPL-3.0-or-later
//! Link the compiled Lean honest voter, committee `SignsOnce` WAL, and one-time-key wallet guards
//! from `panzk/lean/PanZk/Zkvm/HonestCoresC.lean` (proved equal to `PanZk.Zkvm.SignsOnce.write`,
//! monotone finality `Voter`, `HolderRecord`, and `Holder.planned` in
//! `PanZk.Zkvm.HonestCoresCSound`). `src/honest_cores.rs` supplies the per-call input and output
//! word operations (`hc_word`, `hc_push`).

use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "PanZk/Zkvm/HonestCoresC.lean",
        &[
            ("hc_signs_once_decide", "uint64_t %(uint64_t,uint64_t)"),
            ("hc_voter_decide", "uint64_t %(uint64_t,uint64_t)"),
            ("hc_holder_record_decide", "uint64_t %(uint64_t,uint64_t)"),
            ("hc_holder_plan", "uint64_t %(uint64_t,uint64_t)"),
        ],
        "honest_cores",
    );
}
