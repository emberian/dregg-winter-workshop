//! Candidate public envelopes for shape profiling and a test-only
//! standalone opening experiment. The normal prover never selects these.
use crate::sem_vm::SemRegion;
use dsig_slab::{Axis, Layout, SegId};

// Re-run the native placement algorithm on alternate tilings. A public
// ceiling requires its own registered shape and a proof that all excess
// lanes repeat a disabled lane. Nothing here changes the production book.
pub(crate) fn retile(
    regions: &[SemRegion],
    layout: &Layout,
    tight: bool,
    cap: Option<usize>,
    arena_cap: Option<usize>,
) -> Result<Layout, Box<dyn std::error::Error>> {
    let mut specs = layout
        .segments()
        .iter()
        .enumerate()
        .map(|(i, seg)| (seg.name.as_str(), layout.parts(SegId(i)).to_vec()))
        .collect::<Vec<_>>();
    if let Some(n) = arena_cap {
        let id = layout.id("arena").ok_or("missing arena")?;
        let axis = &mut specs[id.0].1[0][0];
        if n == 0 || n > 1 << axis.vars || n % 2 != 0 {
            return Err(
                "Arena cap must be even and cover the measured Arena within its size class".into(),
            );
        }
        *axis = Axis::zero(axis.vars, n);
    }
    let mut capped = false;
    for (k, r) in regions.iter().enumerate() {
        let Some(id) = layout.id(&format!("r{k}")) else {
            continue;
        };
        if let Some(fb) = r.field.as_ref().filter(|_| tight) {
            let parts = &mut specs[id.0].1;
            // See SemVmProgram::zk_layout_cut, which drops zero-bit axes.
            parts[0][0].live = fb.body_words;
            if fb.system.slot_vars > 0 {
                parts[1][1].live = fb.live_slots;
            }
        }
        if let Some(cap) = cap.filter(|_| r.name.ends_with("uniform_bank_slot")) {
            let lv = layout.segment(id).vars - r.system.transparent_segment_vars();
            if cap == 0 || cap >= 1 << lv || capped {
                return Err("need one bank with calls <= cap < padded lanes".into());
            }
            for seg in [
                id,
                layout.id(&format!("p{k}")).ok_or("missing bank pointer")?,
            ] {
                for part in &mut specs[seg.0].1 {
                    let axis = part.last_mut().ok_or("missing lane axis")?;
                    if *axis != Axis::whole(lv) {
                        return Err("unexpected lane axis".into());
                    }
                    *axis = Axis::repeat(lv, cap);
                }
            }
            capped = true;
        }
    }
    if cap.is_some() && !capped {
        return Err("no active bank region".into());
    }
    let parts = specs
        .iter()
        .map(|(_, p)| p.iter().map(Vec::as_slice).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let refs = specs
        .iter()
        .zip(&parts)
        .map(|((name, _), p)| (*name, p.as_slice()))
        .collect::<Vec<_>>();
    Layout::tiled_parts(&refs).map_err(|e| format!("{e:?}").into())
}
pub(crate) const BANK: usize = 12_800;
pub(crate) const ARENA: usize = 327_680;
const QUERIES: usize = 186;
const HEIGHTS: [usize; 4] = [21, 18, 15, 13];

/// One climb lane per distinct parent. Each level contains at most
/// the number of samples or all the nodes at that level, whichever is smaller.
fn parents(height: usize) -> usize {
    (0..height).map(|d| QUERIES.min(1 << d)).sum()
}

/// Componentwise upper bounds for the bound, merged q30 book
/// (Qrom148, one claim, 389 transcript rows, folds 6/3/3/2).
pub(crate) fn envelope() -> Vec<usize> {
    let mut rows = vec![1, 389, QUERIES];
    for height in HEIGHTS {
        rows.extend([QUERIES, parents(height)]);
    }
    rows.extend([256, 128, 1, 40, 1, 5, 64, 1, 256, BANK]);
    rows
}

/// Upper bound for the honest merged advice constructor. See
/// sem_vm_query_tests::{lay_out, field_advice} and fp_pcs::prepare.
pub(crate) fn arena_bound() -> usize {
    let header = 2 * (3758 + 2 + 13 + 3) + (5_usize * 31).next_multiple_of(2);
    let mut words = header;
    for (s, (k, height)) in [6, 3, 3, 2].into_iter().zip(HEIGHTS).enumerate() {
        let p = parents(height);
        // Each non-base fiber reuses at least one preceding fold.
        let symbols = if s == 0 { 1 << k } else { 5 * ((1 << k) - 1) };
        let list = if s == 0 { 0 } else { 2 };
        // For m leaves and p parents there are p+1-m siblings. After
        // charging the m queue entries too, the total increases with m.
        words += ((symbols + list + 6) * QUERIES).next_multiple_of(2)
            + 8 * (p + QUERIES)
            + 6 * (p + 1 - QUERIES);
    }
    let field = 6 * (2 * 8192 + 64 + 64 + 12 + 1 + 2);
    let bank = 12 + 4608 + 5 * BANK;
    words + field + bank + 64 + 6 // guard and one aligned digest allocation
}

#[cfg(test)]
pub(crate) fn fixed_shape() -> crate::sem_vm::SemTraceShape {
    use crate::sem_vm::{ArenaShape, SemTraceShape};
    SemTraceShape {
        region_lane_vars: envelope()
            .iter()
            .map(|n| Some(n.next_power_of_two().ilog2() as usize))
            .collect(),
        arena: Some(ArenaShape { log_k: 20 }),
        hash_log_instances: None,
        intmul_log_n: None,
        outerlab_pad: false,
        tiles: None,
    }
}

#[cfg(test)]
pub(crate) fn selected(prog: &crate::sem_vm::SemVmProgram) -> bool {
    std::env::var_os("DWW_FP_PCS_CAPS").is_some_and(|v| v == "1")
        && prog.name() == "uniform_child_opening"
        && prog.regions().len() == 21
        && prog.regions()[20].name == "uniform_bank_slot"
}
