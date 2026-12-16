// Diagnostic expression for an isolated build of bonsai_engine.rs.
{
    // Replay exactly one step without flushing the copy. This exposes all
    // completed update factors to the independent inverse in this control.
    let mut copy = if cb.flushes > 0 && cb.k_buf[0].len() + 1 == cb.cfg.chunk_size {
        let mut t = cb.clone();
        t.cfg.chunk_size += 1;
        Some(t)
    } else {
        None
    };
    let answer = cb.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta);
    if let Some(t) = copy.as_mut() {
        let expected = t.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta);
        assert_eq!(expected, answer);
        assert!(t.cfg.decayed_ef && t.wraps == 0 && cb.wraps == 0);
        let s = 1i128 << 20;
        let mut matched = 0;
        let mut bits = 0;
        let mut fallback = 0;
        let mut dirty = 0;
        for h in 0..nv {
            let g = t.gamma_base[h] as i128;
            if g == 0 {
                fallback += 1;
                continue;
            }
            let width = 20 - g.ilog2();
            let den = 1i128 << width;
            bits += width;
            let kh = h % nk;
            let len = t.k_buf[kh].len();
            let dt: Vec<Vec<_>> = (0..len)
                .map(|i| {
                    (0..hd)
                        .map(|j| {
                            let v = t.d_buf[h][i][j] as i128;
                            if i + 1 == len {
                                v
                            } else {
                                (v * t.gamma_buf[i][h] as i128 + s / 2) >> 20
                            }
                        })
                        .collect()
                })
                .collect();
            for row in 0..hd {
                for col in 0..hd {
                    let at = row * hd + col;
                    let u = (0..len)
                        .map(|i| t.k_buf[kh][i][row] as i128 * dt[i][col])
                        .sum::<i128>()
                        << 6;
                    let z = (cb.m0[h][at] as i128) * s + cb.r_ef[h][at] as i128;
                    let tag = (t.r_ef[h][at] as i128).rem_euclid(den);
                    let old = tag + den * (s * (z - u) + s / 2 - 1 - tag * g).div_euclid(den * g);
                    let m = (old + s / 2) >> 20;
                    assert_eq!(m, t.m0[h][at] as i128);
                    assert_eq!(old - m * s, t.r_ef[h][at] as i128);
                    matched += 1;
                    if tag != 0 {
                        dirty += 1;
                    }
                }
            }
        }
        eprintln!(
            "inverse {} {} {} {} {}",
            lw.layer_idx, matched, bits, fallback, dirty
        );
    }
    answer
}
