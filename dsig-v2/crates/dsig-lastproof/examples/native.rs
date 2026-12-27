// SPDX-License-Identifier: AGPL-3.0-or-later
//! Profile and audit LPROWS04. An optional fourth file receives complete
//! Keccak states (private witness data) for the custody GKR benchmark.
#[cfg(feature = "native")]
fn main() -> Result<(), String> {
    use dsig_lastproof::circuit::{Circuit, read_streams};
    use std::time::Instant;
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let read = |p: &String| std::fs::read(p).map_err(|e| format!("{p}: {e}"));
    if !matches!(args.len(), 1 | 3 | 4) {
        return Err("native ROWS [STREAMS FRAME [BOUNDARIES]]".into());
    }
    let c = Circuit::read(&read(&args[0])?)?;
    let h = &c.hashing;
    let size = c.native_size()?;
    println!(
        "{} gates, {} duplex calls, {} tree blocks in {} sponges",
        c.gates.len(),
        h.calls.len(),
        h.sponges.iter().map(|s| s.blocks.len()).sum::<usize>(),
        h.sponges.len()
    );
    println!("{size:?}, k={}, {} bytes for 4N witness cells", size.k(), 96u64 << size.k());
    match size.config() {
        Ok(cfg) => println!("B1 payload {} bytes", cfg.payload_bytes()),
        Err(reason) => println!("{reason}"),
    }
    if args.len() >= 3 {
        let streams = read_streams(&read(&args[1])?)?;
        let frame = read(&args[2])?.try_into().map_err(|_| "expected a 256-byte frame")?;
        let t = Instant::now();
        let mut count = 34;
        let trace = c.native_trace(&frame, &streams, |row| {
            assert_eq!(count, row.index as usize);
            assert!(row.reads.iter().all(|w| *w < row.index));
            count += 1;
        })?;
        assert_eq!(trace, size);
        assert_eq!(count, size.rows);
        println!("streaming audit {:?} (no proof)", t.elapsed());
        if let Some(path) = args.get(3) {
            use std::io::Write;
            let pairs = c.native_boundaries(&streams)?;
            let mut file = std::io::BufWriter::new(std::fs::File::create_new(path).map_err(|e| e.to_string())?);
            for w in pairs.into_iter().flatten().flatten() {
                file.write_all(&w.to_le_bytes()).map_err(|e| e.to_string())?;
            }
            file.flush().map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

#[cfg(not(feature = "native"))]
fn main() -> Result<(), String> {
    Err("enable --features native".into())
}
