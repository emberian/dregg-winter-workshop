// Diagnostic expression for the non-speculative ChunkBuf branch in
// bonsai_engine.rs. Used only with the pinned public teacher fixture.
// The archive contains raw activations. Run with umask 077 in a fresh directory.
{
    // The sequential arm consumes 5,1,...,1 rows. The independent
    // teacher-forced pass consumes 20 at once and must not overwrite them.
    if rows <= 5 && std::env::var_os("ROLLBACK_CAPTURE").is_some() {
        use std::io::Write as _;
        let file = format!("gdn-{:02}.bin", lw.layer_idx);
        let mut f = std::fs::OpenOptions::new()
            .create_new(cb.tokens == 0).append(true).open(file).expect("fresh fixture archive");
        let mut record = Vec::new();
        for values in [&q_unit[..], &k_unit[..], v_slice, &alpha[..], &beta[..]] {
            record.extend(values.iter().flat_map(|v| v.to_le_bytes()));
        }
        assert_eq!(record.len(), (16*128*2 + 48*128 + 48*2)*4);
        f.write_all(&record).expect("write fixture");
    }
    cb.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta)
}
