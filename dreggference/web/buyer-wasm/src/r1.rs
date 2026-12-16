//! Exercise the production R1 profile in a real WASI guest, with no wallet,
//! test ring, worker identity or networking. The test calculates the expected
//! product independently so paired mistakes cannot pass by round trip alone.
use crate::{paid_service::config, verified_receipt::sketch_verify_packed};
use dark_pouw::{
    bonsai_ternary_pouw::IntWeight,
    stream_reinspire::{PackedStreamServerLayer, StreamError, StreamSession, Q_STREAM},
    xof::SeedSource,
};

#[test]
fn fresh_sessions_decrypt_exact_products_and_reject_a_corrupt_cell_before_reading_keys() {
    dark_3pc_core::par::set_num_threads(1);
    let cfg = config();
    let p = cfg.stream_params();
    assert_eq!(p.n, 2048);
    let k = p.n;
    let cols = 32;
    let w = IntWeight::from_integers(
        k,
        cols,
        (0..k * cols).map(|i| ((i * 7) % 17) as i8 - 8).collect(),
    )
    .unwrap();
    let x: Vec<i16> = (0..k).map(|i| ((i * 3) % 1023) as i16 - 511).collect();
    let (server, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
        &p,
        &cfg.crs_seed,
        0,
        &w,
        1,
        k,
        &SeedSource::OsEntropy,
    )
    .unwrap();
    let layer = &server.public;
    let mut keys = std::collections::HashSet::new();
    for corrupt in [false, true] {
        let session = StreamSession::new_single(&p, &cfg.crs_seed, &SeedSource::OsEntropy).unwrap();
        assert!(keys.insert(session.packed_ksk_root().unwrap()));
        let (query, pending) = session.query_packed_slice_i16(layer, &x, 0, 1).unwrap();
        assert!(matches!(
            session.query_packed_slice_i16(layer, &x, 0, 1),
            Err(StreamError::SecretReuse)
        ));
        let (mut reply, _, _) = server
            .respond_packed_rows(&w, &query, &session.upload()[0])
            .unwrap();
        if corrupt {
            reply.b_star[1] = (reply.b_star[1] + 1) % Q_STREAM;
        }
        let result = sketch_verify_packed(&session, pending, layer, &reply, &mask, &sketch);
        if corrupt {
            assert!(result.is_err());
            assert_eq!(session.sk_reads(), 0);
            assert!(sketch.is_retired());
        } else {
            let (values, _) = result.unwrap();
            assert_eq!(session.sk_reads(), 1);
            assert_eq!(values.len(), cols);
            for (j, got) in values.into_iter().enumerate() {
                let expected: i64 = x
                    .iter()
                    .enumerate()
                    .map(|(i, a)| i64::from(*a) * i64::from(w.w[i * cols + j]))
                    .sum();
                assert_eq!(got, expected);
            }
        }
    }
}
