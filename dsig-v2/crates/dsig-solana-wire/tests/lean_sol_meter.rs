//! Gate between the verifier's crank meter and the Lean cost model.
//!
//! `lean/Dsig/Cost/Solana.lean` holds the counted meter's prices (`meter`, `meterS128`) and prints
//! each in a `solmeter` line, pinned by `#guard_msgs`. This test requires those lines to be exactly
//! the ones `meter::METER` and `meter::METER_S128` give, field for field and in order.

use dsig_solana_wire::meter::{METER, METER_S128, MeterPrices};

const LEAN: &str = include_str!("../../../lean/Dsig/Cost/Solana.lean");

/// The `solmeter` lines of `/-- ... -/` docblocks immediately followed by `#guard_msgs in`.
fn guard_msgs_lines(src: &str) -> Vec<&str> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].trim() == "/--" {
            let mut end = i + 1;
            while end < lines.len() && lines[end].trim() != "-/" {
                end += 1;
            }
            if end + 1 < lines.len() && lines[end + 1].trim() == "#guard_msgs in" {
                out.extend(
                    lines[i + 1..end]
                        .iter()
                        .map(|l| l.trim().trim_start_matches("info: "))
                        .filter(|l| l.starts_with("solmeter ")),
                );
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

fn line(m: &MeterPrices) -> String {
    let MeterPrices {
        budget, crank, eq_setup, eq_parent, eq_tile, const_setup, const_chunk, weight_setup,
        weight_row, weight_term, weight_sparse_term, chi_cycle, chi_run, fold_setup, fold_product, slir_setup, slir_unit, slir_static, slir_member, slir_tail, rot_setup,
        rot_term, rot_ref, rot_strip, rot_member, rot_scan, rot_fill, rot_kernel, outer, shout, pub_inner,
        inner_final, ring_switch, bf_sumcheck, bf_wfinal, tree0_leaves, tree0_merkle, final_check,
        tree_setup, tree_fiber, tree_level,
    } = m;
    format!(
        "solmeter budget={budget} crank={crank} eqSetup={eq_setup} eqParent={eq_parent} \
         eqTile={eq_tile} constSetup={const_setup} constChunk={const_chunk} \
         weightSetup={weight_setup} weightRow={weight_row} weightTerm={weight_term} \
         weightSparseTerm={weight_sparse_term} \
         chiCycle={chi_cycle} chiRun={chi_run} foldSetup={fold_setup} foldProduct={fold_product} \
         slirSetup={slir_setup} slirUnit={slir_unit} slirStatic={slir_static} slirMember={slir_member} slirTail={slir_tail} \
         rotSetup={rot_setup} rotTerm={rot_term} rotRef={rot_ref} rotStrip={rot_strip} \
         rotMember={rot_member} rotScan={rot_scan} \
         rotFill={rot_fill} rotKernel={rot_kernel} \
         outer={outer} shout={shout} pubInner={pub_inner} innerFinal={inner_final} \
         ringSwitch={ring_switch} bfSumcheck={bf_sumcheck} bfWfinal={bf_wfinal} \
         tree0Leaves={tree0_leaves} tree0Merkle={tree0_merkle} finalCheck={final_check} \
         treeSetup={tree_setup} treeFiber={tree_fiber} treeLevel={tree_level}"
    )
}

#[test]
fn the_meter_prices_are_leans() {
    let lean = guard_msgs_lines(LEAN);
    assert_eq!(lean, [line(&METER), line(&METER_S128)]);
}
