use dsig_binfield::{BinPcsParams, BinTarget, pcs::uniform::UniformPlan};
use dsig_slab::{Axis, Layout};

// Only the 12-round shape has a prover. For other cuts, model one boundary
// per segment and a shared gather, and check actual table placement.
fn checkpoint_model(u: &UniformPlan, cut: usize) {
    let segments = 24 / cut;
    let words = 3926 + 90 * (12 / cut - 1) * 25;
    let vars = words.next_power_of_two().ilog2() as usize;
    let fields = 2 * segments + 22 + cut * (2 * (6 + segments.ilog2() as usize) + 36);
    let hash = fields + 2 * (vars + 6) + 1 + 3 * cut;
    let slots = hash + 135 + 4 * (vars - 12);
    let bank = 5 * (slots + 40);
    let fits = |l: Layout| {
        l.place_with_reserved(20, &u.reserved_blocks(), bank, 1 << u.row_bits())
            .is_ok()
    };
    let tiled = fits(Layout::tiled(&[("host", &[Axis::zero(vars, words)])]).unwrap());
    let whole = fits(Layout::new(&[("host", vars + 6)]).unwrap());
    println!(
        "cut={cut} words={words} slots={slots} hash_bytes={} whole={whole} tiled={tiled}",
        40 * hash + 72
    );
}
fn main() {
    for bv in 20..=21 {
        for r in 6..=9 {
            for f in 5..=6 {
                let Ok(p) = BinPcsParams::new_with_schedule(bv, r, vec![f], bv - 6 - f, BinTarget::Qrom128, 18) else {
                    continue;
                };
                let Ok(u) = UniformPlan::from_params(p, 16) else {
                    continue;
                };
                if (bv, r, f) == (20, 9, 6) {
                    for cut in [12, 6, 3] {
                        checkpoint_model(&u, cut);
                    }
                }
                let p = &u.params;
                println!(
                    "bv={bv} r={r} f={f} data={} q={} bits={:.2} w=({},{},{}) full_pcs_expected_bytes={:.0}",
                    u.data_words(),
                    p.queries,
                    p.qrom_bits,
                    p.agreement,
                    p.mca_m,
                    p.mca_d,
                    p.expected_proof_bytes(1).total()
                );
            }
        }
    }
}
