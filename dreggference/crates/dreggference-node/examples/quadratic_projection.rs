// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare two encrypted maps with one precomposed ternary map for a client
//! who needs only (U x) dot (V x). Local trusted preprocessing, insecure test ring.
use dark_pouw::stream_reinspire::StreamParams;
use dreggference_node::{
    inference::{
        InferenceError, Ptq1MatrixWorker, StreamReinsPireClient, StreamReinsPireServer,
        PTQ1_GROUP as N,
    },
    verified_receipt::sketch_verify_direct,
};
use dreggference_wire::col_dispute::ptq1_0_encode;

const K: usize = 16;
// Six balanced trits cover [-364, 364], including all sums of N=128 ternary products.
const D: usize = 6;
type Tile = [[i8; N]; N];

fn fixture(seed: u8) -> Tile {
    let mut rng = blake3::Hasher::new().update(&[seed]).finalize_xof();
    std::array::from_fn(|_| {
        let mut r = [0; K];
        rng.fill(&mut r);
        std::array::from_fn(|i| if i < K { (r[i] % 3) as i8 - 1 } else { 0 })
    })
}

fn compose(u: &Tile, v: &Tile) -> Tile {
    let mut w = [[0; N]; N];
    for i in 0..K {
        for j in 0..K {
            let mut a: i64 = u
                .iter()
                .zip(v)
                .map(|(l, r)| i64::from(l[i]) * i64::from(r[j]))
                .sum();
            for digit in &mut w[D * i..D * (i + 1)] {
                let t = (a + 1).rem_euclid(3) - 1;
                digit[j] = t as i8;
                a = (a - t) / 3;
            }
            assert_eq!(a, 0);
        }
    }
    w
}

fn main() -> Result<(), InferenceError> {
    assert!(K * D <= N);
    let u = fixture(1);
    let v = fixture(2);
    let w = compose(&u, &v);
    let mut x = [0; N];
    for (i, xi) in x[..K].iter_mut().enumerate() {
        *xi = i as i8 - 7;
    }
    let params = StreamParams::insecure_test(N);
    let crs = *blake3::hash(b"dreggference/experiment/quadratic").as_bytes();
    let apply = |id, t: &Tile, client: &StreamReinsPireClient| -> Result<_, InferenceError> {
        let mut tile = Vec::new();
        for row in t {
            tile.extend_from_slice(&ptq1_0_encode(row, 0x3c00));
        }
        tile.extend_from_slice(&[1; N]);
        let worker =
            Ptq1MatrixWorker::new_with_k(1, N as u32, N as u32)?.with_weight_tiles(tile)?;
        let s = StreamReinsPireServer::setup(&params, &crs, id, &worker, 1)?;
        let lp = &s.layer.public;
        let sketch = s.build_direct_sketch()?;
        let (wire, q, pending) = client.encrypt(lp, &x)?;
        let (reply, _) = s.respond(&q, &s.prestage(client.upload())?)?;
        let (out, _) = sketch_verify_direct(
            client.session(),
            pending,
            lp,
            &reply,
            &s.mask_public,
            &sketch,
        )
        .map_err(InferenceError::StreamRejected)?;
        for (row, y) in t.iter().zip(&out) {
            assert_eq!(
                *y,
                row.iter()
                    .zip(x)
                    .map(|(&a, b)| i64::from(a) * i64::from(b))
                    .sum::<i64>()
            );
        }
        assert_eq!(out.len(), N);
        Ok((out, wire.len() + reply.wire_bytes()))
    };
    let pair = StreamReinsPireClient::new(&params, &crs, 1)?;
    let (a, ab) = apply(0, &u, &pair)?;
    let (b, bb) = apply(1, &v, &pair)?;
    let separate: i64 = a.iter().zip(b).map(|(s, t)| s * t).sum();
    let fused = StreamReinsPireClient::new(&params, &crs, 1)?;
    let (c, cb) = apply(2, &w, &fused)?;
    let combined: i64 = x[..K]
        .iter()
        .zip(c.chunks_exact(D))
        .map(|(&xi, row)| i64::from(xi) * row.iter().rev().fold(0, |n, y| 3 * n + y))
        .sum();
    assert_eq!(separate, combined);
    println!(
        "score={combined}  query+answer {} -> {cb} B  key upload {} -> {} B",
        ab + bb,
        pair.upload_bytes(),
        fused.upload_bytes()
    );
    Ok(())
}
