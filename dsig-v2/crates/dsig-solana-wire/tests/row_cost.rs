//! Host census on the exact resumable verifier. Single threaded only.
#![cfg(all(feature = "opcount", feature = "row-verifier"))]
use dsig_solana_wire::{
    field::opcount::*, keccak::HostKeccak256, row_stage::*, row_tree::suffix::Schedule,
};
use std::sync::atomic::Ordering::Relaxed;

#[test]
#[ignore = "set ROW_TRANSFER to browser export directory"]
fn count_cost() {
    let dir = std::path::PathBuf::from(std::env::var_os("ROW_TRANSFER").unwrap());
    let s = std::fs::read(dir.join("row-statement.bin")).unwrap();
    let mut p = std::fs::read(dir.join("row-proof.bin")).unwrap();
    let mut work = vec![0; WORK];
    let mut phase = REPLAY;
    while phase != COMPLETE {
        reset();
        enable(true);
        let next = step(
            &HostKeccak256,
            phase,
            Schedule::Everyday80,
            &s,
            &mut p,
            &mut work,
        )
        .unwrap();
        enable(false);
        let (gf, sq, _) = snapshot();
        let pre = GF64_PRE.load(Relaxed);
        println!(
            "phase={phase} full={} fixed={} gf64={} pre64={pre} logs={} sq={sq}",
            EXT5_MUL.load(Relaxed),
            EXT5_PRE.load(Relaxed),
            gf - pre,
            GF64_LOG.load(Relaxed)
        );
        phase = next;
    }
}
