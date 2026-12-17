// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Standalone, single-matrix opening in the wire format of epoch27/log_opening.
//! With the row and time challenges fixed by the caller, E commits to
//! `<sum_j alpha[j] W[j,:], right>`. Both leaf equations are required.
//! The first authenticates the row fold and the second proves knowledge of
//! E's scalar opening in the evaluation and blinding bases.

use super::{challenge, digest, dot, encode, h, point, release_id, scalar, u};
use curve25519_dalek::{ristretto::RistrettoPoint, scalar::Scalar, traits::VartimeMultiscalarMul};

const DOMAIN: &[u8] = b"epoch27/log-opening/v1";
type State = [u8; 64];

fn nonzero(label: &[u8], mut state: State) -> Scalar {
    loop {
        let x = challenge(&[DOMAIN, label, &state]);
        if x != Scalar::ZERO {
            return x;
        }
        state = digest(DOMAIN, &[b"retry", &state]);
    }
}

fn start(
    pin: &[u8; 32],
    ctx: &State,
    alpha: &[Scalar],
    right: &[Scalar],
    endpoint: &[u8],
) -> (State, Scalar) {
    // Preserve the batch framing even for one release. Its matrix mix is 1.
    let width = (right.len() as u64).to_le_bytes();
    let statement = digest(DOMAIN, &[pin, &width, &encode(alpha), endpoint]);
    let state = digest(DOMAIN, &[b"batch", ctx, &encode(right), &statement]);
    (state, nonzero(b"evaluation", state))
}

fn fold(state: &mut State, pair: &[u8]) -> (Scalar, Scalar) {
    *state = digest(DOMAIN, &[b"pair", state, pair]);
    let x = nonzero(b"fold", *state);
    (x, x.invert())
}

/// The verifier supplies the exact prefix of its own generator cache.
/// The packet contains E, L/R pairs, two announcements and four responses.
pub(super) fn verify_opening(
    pin: &[u8; 32],
    ctx: &State,
    rows: &[[u8; 32]],
    alpha: &[Scalar],
    right: &[Scalar],
    packet: &[u8],
    columns: &[RistrettoPoint],
) -> bool {
    let width = right.len();
    if width == 0 || rows.is_empty() || rows.len() != alpha.len() || columns.len() != width {
        return false;
    }
    let rounds = width.ilog2() as usize + usize::from(!width.is_power_of_two());
    if packet.len() != 32 * (7 + 2 * rounds) || &release_id(rows, width) != pin {
        return false;
    }

    let (endpoint, rest) = packet.split_at(32);
    let (pairs, tail) = rest.split_at(64 * rounds);
    let (ann, response) = tail.split_at(64);
    let (Some(eval), Some(a), Some(b)) = (point(endpoint), point(&ann[..32]), point(&ann[32..]))
    else {
        return false;
    };
    let (Some(s), Some(t), Some(y), Some(gamma)) = (
        scalar(&response[..32]),
        scalar(&response[32..64]),
        scalar(&response[64..96]),
        scalar(&response[96..]),
    ) else {
        return false;
    };

    let (mut state, scale) = start(pin, ctx, alpha, right, endpoint);
    let mut factors = Vec::with_capacity(2 * rounds);
    for pair in pairs.chunks_exact(64) {
        let (x, inv) = fold(&mut state, pair);
        factors.extend([x, inv]);
    }
    let c = challenge(&[DOMAIN, b"leaf", &state, ann]);
    let (eval_base, blind_base) = (u(), h());
    if RistrettoPoint::vartime_multiscalar_mul([y, gamma, -c], [eval_base, blind_base, eval]) != b {
        return false;
    }

    // Reconstruct the folded base in reverse round order, low bit first.
    // The first (possibly ragged) split contributes only its live suffix.
    let mut coeff = Vec::with_capacity(width);
    coeff.push(Scalar::ONE);
    for &inv in factors.iter().skip(1).step_by(2).rev() {
        let live = coeff.len().min(width - coeff.len());
        for i in 0..live {
            coeff.push(coeff[i] * inv);
        }
    }
    // s * (<coeff,G> + scale <right,coeff> U) + t H
    //   - c * (scale E + <alpha,rows> + sum(x L + x^-1 R)) = A.
    // One variable-time MSM over public data. Even zero-weight points
    // must decode, including every supplied row and round announcement.
    let scalars = [s * scale * dot(right, &coeff), t, -c * scale]
        .into_iter()
        .chain(coeff.iter().map(|v| s * v))
        .chain(alpha.iter().chain(&factors).map(|v| -c * v));
    let points = [eval_base, blind_base, eval]
        .into_iter()
        .map(Some)
        .chain(columns.iter().copied().map(Some))
        .chain(rows.iter().map(|row| point(row)))
        .chain(pairs.chunks_exact(32).map(point));
    RistrettoPoint::optional_multiscalar_mul(scalars, points) == Some(a)
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_opening(
    pin: &[u8; 32],
    ctx: &State,
    weights: &[Vec<i16>],
    blinds: &[Scalar],
    alpha: &[Scalar],
    right: &[Scalar],
    columns: &[RistrettoPoint],
    fresh: &mut impl FnMut() -> Scalar,
) -> (Vec<u8>, Scalar) {
    assert!(!right.is_empty() && !weights.is_empty());
    assert_eq!(weights.len(), blinds.len());
    assert_eq!(weights.len(), alpha.len());
    assert_eq!(columns.len(), right.len());
    let mut v = vec![Scalar::ZERO; right.len()];
    for (row, &mix) in weights.iter().zip(alpha) {
        assert_eq!(row.len(), v.len());
        for (z, &w) in v.iter_mut().zip(row) {
            *z += mix * super::signed(i64::from(w));
        }
    }
    let (eval_base, blind_base) = (u(), h());
    let commit = |value: Scalar, blind: Scalar| eval_base * value + blind_base * blind;
    let (y, gamma) = (dot(&v, right), fresh());
    let mut packet = commit(y, gamma).compress().to_bytes().to_vec();
    let (mut state, scale) = start(pin, ctx, alpha, right, &packet);
    let mut blind = dot(alpha, blinds) + scale * gamma;
    let mut bases = columns.to_vec();
    let mut r = right.to_vec();
    while v.len() > 1 {
        let split = 1usize << (v.len() - 1).ilog2();
        let k = v.len() - split;
        let (a, b) = (fresh(), fresh());
        let left = RistrettoPoint::vartime_multiscalar_mul(&v[split..], &bases[..k])
            + commit(scale * dot(&v[split..], &r[..k]), a);
        let right = RistrettoPoint::vartime_multiscalar_mul(&v[..k], &bases[split..])
            + commit(scale * dot(&v[..k], &r[split..]), b);
        let offset = packet.len();
        packet.extend(left.compress().to_bytes());
        packet.extend(right.compress().to_bytes());
        let (x, inv) = fold(&mut state, &packet[offset..]);
        blind += x * a + inv * b;
        for i in 0..k {
            v[i] = v[i] + x * v[split + i];
            r[i] = r[i] + inv * r[split + i];
            bases[i] = bases[i] + inv * bases[split + i];
        }
        v.truncate(split);
        r.truncate(split);
        bases.truncate(split);
    }
    let base = bases[0] + (scale * r[0]) * eval_base;
    let (a, b, d, e) = (fresh(), fresh(), fresh(), fresh());
    let offset = packet.len();
    packet.extend((a * base + b * blind_base).compress().to_bytes());
    packet.extend(commit(d, e).compress().to_bytes());
    let c = challenge(&[DOMAIN, b"leaf", &state, &packet[offset..]]);
    packet.extend(encode(&[
        a + c * v[0],
        b + c * blind,
        d + c * y,
        e + c * gamma,
    ]));
    (packet, gamma)
}

#[cfg(test)]
mod tests {
    use super::super::{column, signed};
    use super::*;
    use sha2::{Digest, Sha512};

    #[test]
    fn standalone_opening_binds_the_ragged_row_and_evaluation() {
        let ctx = [91u8; 64];
        let alpha = [signed(2), signed(5)];
        let blinds = [signed(11), signed(13)];
        for width in [1, 5, 8, 9] {
            let columns: Vec<_> = (0..width).map(column).collect();
            let right: Vec<_> = (1..=width).map(|i| signed(i as i64)).collect();
            let mut weights = [(1..=width).map(|i| -(i as i16)).collect(), vec![7; width]];
            let rows: Vec<_> = weights
                .iter()
                .zip(blinds)
                .map(|(row, blind)| {
                    let factors = row.iter().map(|&v| signed(i64::from(v)));
                    (RistrettoPoint::vartime_multiscalar_mul(factors, &columns) + blind * h())
                        .compress()
                        .to_bytes()
                })
                .collect();
            let pin = release_id(&rows, width);
            let mut coin = Scalar::ZERO;
            let mut fresh = || {
                coin += Scalar::ONE;
                coin
            };
            let mut issue = |weights: &[Vec<i16>]| {
                prove_opening(
                    &pin, &ctx, weights, &blinds, &alpha, &right, &columns, &mut fresh,
                )
            };
            let (packet, gamma) = issue(&weights);
            let check =
                |packet: &[u8]| verify_opening(&pin, &ctx, &rows, &alpha, &right, packet, &columns);
            assert!(check(&packet));
            let direct = (1..=width as i64).map(|i| (35 - 2 * i) * i).sum::<i64>();
            assert_eq!(
                point(&packet[..32]),
                Some(signed(direct) * u() + gamma * h())
            );
            assert!(!check(&packet[..packet.len() - 1]));
            assert!(!check(&[&packet[..], &[0]].concat()));
            assert!(!verify_opening(
                &pin, &[92; 64], &rows, &alpha, &right, &packet, &columns
            ));
            assert!(!verify_opening(
                &pin,
                &ctx,
                &rows,
                &alpha,
                &right,
                &packet,
                &columns[1..]
            ));
            weights[0][width - 1] += 1;
            assert!(!check(&issue(&weights).0));

            if width == 5 {
                // Independent libsodium/Ruby checkpoint for all 416 bytes.
                // Synthetic public coins 1..11, splits 4, 2, 1. In particular
                // the initial unpaired three coordinates pass through unchanged.
                assert_eq!(
                    format!("{:x}", Sha512::digest(&packet)),
                    concat!(
                        "c38545f90cd76ab83110a8a4062f4bef131a436532c66082e80df07b8b8c8855",
                        "3a1d74208db3e2ef47795dbe34d2f279345be5ded28083f34a4a6860c4579d14",
                    )
                );
                let end = packet.len() - 128;
                for i in (0..packet.len()).step_by(32) {
                    let mut changed = packet.clone();
                    let word = &mut changed[i..i + 32];
                    let replacement = if i < end {
                        (point(word).unwrap() + h()).compress().to_bytes()
                    } else {
                        (scalar(word).unwrap() + Scalar::ONE).to_bytes()
                    };
                    word.copy_from_slice(&replacement);
                    assert!(!check(&changed), "accepted changed word at {i}");
                    changed[i..i + 32].fill(255);
                    assert!(!check(&changed), "accepted malformed word at {i}");
                }
            }
        }
    }
}
