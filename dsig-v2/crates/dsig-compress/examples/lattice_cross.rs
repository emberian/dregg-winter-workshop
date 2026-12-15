//! Lossless MPF1 cross-term codec for public Ring71 linear relations.
//! Run with cargo run --offline --profile test -j2 -p dsig-compress --example lattice_cross
//!
//! Let L be the public lanes after adding the same JL correction to every
//! lane, W the witnesses, H = L W^T + W L^T. MPF1 sends the strict upper
//! triangle of H. Let B denote the first b rows and C = [I; D] interpolate
//! all lanes from B with coefficients summing to one per row. The shared
//! correction cancels. Then (I - C select_B) L = 0, so
//! H = C H[B,:] + H[:,B] C^T - C H[B,B] C^T.
//!
//! There is extra structure even for fully random lanes. Commitments
//! T = W A^T give a public subspace for free. Solve L = C L[B,:] + M A.
//! Apply the same reconstruction to H - M T^T - T M^T and then add the
//! known terms back. C and M are derived, never sent. For w witness rings,
//! a rank-r Ajtai map and generic lanes this takes b = 1 + w - r anchors.
//!
//! Send the b anchor rows without their diagonals. Recover those b missing
//! entries from b extra off-diagonal samples. The decoder uses only public
//! lanes and entries of the original wire. The ordinary verifier still sees
//! every original term. No sampling change, no modified extraction argument.
//! Choosing the first b anchors and b check edges is a fixture convention.
//! Fall back to MPF1 on dependent anchors, insufficient samples or singular
//! interpolation. This fixture measures the proof body with b fixed by
//! the public profile. Excludes CRS, commitments, statements and framing.
//! MPF1 is a non-hiding linear check. It does not prove encrypted inference.

use dsig_field::{rng::SplitMix64, transcript::Transcript};
use dsig_lattice_pcs::{
    micro_payment_fold::{
        MicroPaymentCrs, MicroPaymentFolder, MicroPaymentInstance, MicroPaymentPlan,
        MicroPaymentSettlementProof, PaymentFoldMode,
    },
    ring71::{DEG71, RING71_WIRE_BYTES, Ring71Coeff as R, dot71, fp_from_signed},
};

// Affine families parameterized by base-field scalars avoid an entire
// extension-field multiplication per product during reconstruction.
fn product(x: &R, y: &R) -> R {
    if x.0[1..].iter().all(|c| c.value() == 0) {
        y.scale(x.0[0])
    } else {
        x.mul(y)
    }
}

fn dot(a: &[R], b: &[R]) -> R {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .fold(R::ZERO, |s, (x, y)| s.add(&product(x, y)))
}

// Solve M X = Y with an invertible square matrix M over F_p[X]/Phi_71.
fn solve(mut m: Vec<Vec<R>>, mut y: Vec<Vec<R>>) -> Option<Vec<Vec<R>>> {
    let n = m.len();
    for i in 0..n {
        let p = (i..n).find(|&p| !m[p][i].is_zero())?;
        m.swap(i, p);
        y.swap(i, p);
        let inv = m[i][i].inverse()?;
        for x in m[i].iter_mut().chain(y[i].iter_mut()) {
            *x = x.mul(&inv);
        }
        for j in 0..n {
            if j == i {
                continue;
            }
            let scale = m[j][i];
            for a in [&mut m, &mut y] {
                for l in 0..a[j].len() {
                    a[j][l] = a[j][l].sub(&scale.mul(&a[i][l]));
                }
            }
        }
    }
    Some(y)
}

struct Interpolation {
    c: Vec<Vec<R>>,
    m: Vec<Vec<R>>,
}

fn interpolation(
    inst: &[MicroPaymentInstance],
    b: usize,
    crs: Option<&MicroPaymentCrs>,
) -> Option<Interpolation> {
    let a = crs.map_or(&[][..], |crs| crs.a_mat.as_slice());
    let d = b + a.len();
    let mut cols = vec![vec![R::one(); inst.len()]];
    for j in 0..inst[0].lane.len() {
        cols.push(inst.iter().map(|i| i.lane[j].to_coeff()).collect());
    }
    // The leading one enforces affine coordinates. Ajtai rows have a
    // leading zero because they do not receive a JL correction.
    let anchors: Vec<_> = cols
        .iter()
        .enumerate()
        .map(|(j, col)| {
            let mut row = col[..b].to_vec();
            row.extend(a.iter().map(|entry| {
                if j == 0 {
                    R::ZERO
                } else {
                    entry[j - 1].to_coeff()
                }
            }));
            row
        })
        .collect();
    let sol = solve(anchors.get(..d)?.to_vec(), cols[..d].to_vec())?;
    let mut c = Vec::new();
    let mut m = Vec::new();
    for i in 0..inst.len() {
        let mut w: Vec<_> = sol.iter().map(|s| s[i]).collect();
        if anchors
            .iter()
            .zip(&cols)
            .skip(d)
            .any(|(row, col)| dot(&w, row) != col[i])
        {
            return None;
        }
        m.push(w.split_off(b));
        c.push(w);
    }
    Some(Interpolation { c, m })
}

fn edges(k: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..k).flat_map(move |i| (i + 1..k).map(move |j| (i, j)))
}

fn keep(i: usize, j: usize, b: usize) -> bool {
    i < b || (i == b && j <= 2 * b)
}

fn decode(
    crs: Option<&MicroPaymentCrs>,
    inst: &[MicroPaymentInstance],
    b: usize,
    wire: &[u8],
) -> Option<Vec<R>> {
    let k = inst.len();
    if b == 0 || 2 * b >= k {
        return None;
    }
    let Interpolation { c, m } = interpolation(inst, b, crs)?;
    let correction = |i: usize, j: usize| {
        if crs.is_some() {
            dot(&m[i], &inst[j].commit).add(&dot(&m[j], &inst[i].commit))
        } else {
            R::ZERO
        }
    };
    let mut h = vec![vec![R::ZERO; k]; k];
    let mut chunks = wire.chunks_exact(RING71_WIRE_BYTES);
    for (i, j) in edges(k).filter(|&(i, j)| keep(i, j, b)) {
        h[i][j] = R::from_wire_bytes(chunks.next()?.try_into().ok()?)?.sub(&correction(i, j));
        h[j][i] = h[i][j];
    }
    if !chunks.remainder().is_empty() || chunks.next().is_some() {
        return None;
    }
    // Predict H with the missing diagonals set to zero. The error at (i,j)
    // is exactly sum_a c[i,a] c[j,a] H[a,a].
    let mut residual = vec![vec![R::ZERO; b]; k];
    for i in b..k {
        for a in 0..b {
            residual[i][a] = h[i][a].sub(&dot(&c[i], &h[a][..b]));
        }
    }
    let predict = |i: usize, j: usize, r: &[Vec<R>]| dot(&c[i], &h[j][..b]).add(&dot(&c[j], &r[i]));
    let coeff = |i: usize, j: usize| (0..b).map(|a| c[i][a].mul(&c[j][a])).collect::<Vec<R>>();
    let check = b + 1..=2 * b;
    let d = solve(
        check.clone().map(|j| coeff(b, j)).collect(),
        check
            .map(|j| vec![predict(b, j, &residual).sub(&h[b][j])])
            .collect(),
    )?;
    for i in b..k {
        for (a, diag) in d.iter().enumerate() {
            residual[i][a] = residual[i][a].sub(&product(&c[i][a], &diag[0]));
        }
    }
    Some(
        edges(k)
            .map(|(i, j)| {
                if keep(i, j, b) {
                    h[i][j]
                } else {
                    predict(i, j, &residual)
                }
                .add(&correction(i, j))
            })
            .collect(),
    )
}

fn measure(k: usize, affine: bool, quotient: bool) {
    let n = 16;

    let plan = MicroPaymentPlan::build_standard_128(
        k,
        n,
        PaymentFoldMode::HeterogeneousLanes,
        (n * DEG71 * 16) as u128,
    )
    .unwrap();
    let crs = MicroPaymentCrs::setup(&plan, [0x42; 32]);
    let public_map = quotient.then_some(&crs);
    let b = if affine {
        2
    } else {
        n + 1 - public_map.map_or(0, |c| c.a_mat.len())
    };
    let mut rng = SplitMix64::new(0x5011_CAFE);
    let mut lane = || {
        (0..n)
            .map(|_| R(std::array::from_fn(|_| rng.fp())))
            .collect::<Vec<_>>()
    };
    let (u, v) = (lane(), lane());
    let lanes: Vec<_> = (0..k)
        .map(|i| {
            if affine {
                (0..n)
                    .map(|j| u[j].add(&v[j].scale(fp_from_signed(i as i64))))
                    .collect()
            } else {
                lane()
            }
        })
        .collect();
    let mut inst = Vec::new();
    let mut ws = Vec::new();
    for l in lanes {
        let w: Vec<_> = (0..n)
            .map(|_| {
                R(std::array::from_fn(|_| {
                    fp_from_signed((rng.next_u64() % 9) as i64 - 4)
                }))
            })
            .collect();
        let (commit, wn) = crs.commit_with_ntt(&w);
        let lane: Vec<_> = l.iter().map(R::to_ntt).collect();
        inst.push(MicroPaymentInstance {
            commit,
            rhs: dot71(&lane, &wn),
            lane,
        });
        ws.push(w);
    }
    let transcript = || Transcript::new(b"lattice-cross-test");
    let mut t = transcript();
    let proof = MicroPaymentFolder::settle(&crs, &plan, &mut t, &inst, &ws).unwrap();
    let raw = proof.to_bytes();
    let mut wire = Vec::new();
    for ((i, j), h) in edges(k).zip(&proof.cross_terms) {
        if keep(i, j, b) {
            wire.extend_from_slice(&h.to_wire_bytes());
        }
    }
    let now = std::time::Instant::now();
    let recovered = decode(public_map, &inst, b, &wire).unwrap();
    let decode_time = now.elapsed();
    assert_eq!(recovered, proof.cross_terms);
    let cross_len = recovered.len() * RING71_WIRE_BYTES;
    let offset = proof.fold_overhead_bytes() - cross_len;
    let mut full = raw[..offset].to_vec();
    for x in recovered {
        full.extend_from_slice(&x.to_wire_bytes());
    }
    full.extend_from_slice(&raw[offset + cross_len..]);
    assert_eq!(raw, full);
    let mut decoded = MicroPaymentSettlementProof::from_bytes(&plan, &full).unwrap();
    let mut v = transcript();
    MicroPaymentFolder::verify_settlement(&crs, &plan, &mut v, &inst, &decoded).unwrap();
    assert_eq!(t.challenge_bytes32(), v.challenge_bytes32());
    assert!(decode(public_map, &inst, b, &wire[1..]).is_none());
    wire[0] ^= 1;
    decoded.cross_terms = decode(public_map, &inst, b, &wire).unwrap();
    assert!(
        MicroPaymentFolder::verify_settlement(&crs, &plan, &mut transcript(), &inst, &decoded)
            .is_err()
    );
    println!(
        "k={k} affine={affine} b={b} commit_rank={} cross={cross_len}->{} proof={}->{} decode={decode_time:?}",
        plan.commit_rank,
        wire.len(),
        raw.len(),
        raw.len() - cross_len + wire.len()
    );
}

fn main() {
    measure(16, true, false);
    measure(64, true, false);
    measure(64, false, false);
    measure(64, false, true);
}
