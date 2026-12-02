//! Greedy token selection inside the 3PC: the index of the largest logit, of which only the index is ever opened.
//!
//! The comparison is `sarvam_moe_3proc/gates.rs`'s [`gates::greater`], included unchanged: exact `[a beats b]` for
//! integer-valued shares with `|2 (a - b)| + 1 <= CMP_DELTA_MAX = 2^20 - 2^10` (`lean/Hfhss/RnsCompare.lean`,
//! `greater_exact` / `greater_sound`: one truncation by `2^9`, two one-tick integer tables read by the spline, a Beaver
//! product, the sign table; exact 0 or 1 for every mask and every deviation the gates' checks let through).
//!
//! [`argmax_index`] is a knockout tree over the `V` logits: at each node the left child (the lower vocabulary indices)
//! wins ties, the winner's value is `b + [a beats b] (a - b)` and its index `i_b + [a beats b] (i_a - i_b)`, one Beaver
//! call for both. Since every bit is exactly 0 or 1, each node carries exactly the larger value of its two children and
//! the index of that value's lowest occurrence; the root carries the cleartext argmax under the order "higher logit,
//! then lower index" (the greedy decoder's tie rule). `V - 1` comparisons in `ceil(log2 V)` levels, no one-hot.
//!
//! What it relies on: (1) the logits are integers at the comparison scale (the caller truncates them to `2^LS`), so
//! the error is the truncation's, at most two units per logit (`trunc_error_bound`): two logits within four units can
//! be ordered either way, the only way the index can differ from the cleartext argmax of the unrounded logits; (2) every
//! pairwise difference stays in the domain, `|a - b| < 2^19 - 2^9` at the comparison scale, a public calibration bound
//! the caller states (an out-of-domain pair would read a wrapped table value, not abort, `gates.rs` module doc).

#[path = "../sarvam_moe_3proc/gates.rs"]
#[allow(dead_code)]
mod gates;

pub use gates::CmpTables;
#[cfg(test)]
pub use gates::CMP_DELTA_MAX;

/// The `mpc` module as `gates.rs` names it (`super::mpc`).
use super::mpc;

/// The ring interface `gates.rs` uses (`super::planes::{ri, scale, MoeRing}`): the verified spline without output
/// truncation, over this binary's rings.
mod planes {
    use super::mpc::ring::{Arith, Aw, Fp61, Ring, Zm};
    use super::mpc::{Party, SplineSpec};

    pub trait MoeRing: Ring {
        /// Verified spline of `x` (`spec.in_frac` fraction bits) to the table's `Q_out` output: `spline_v` at `Fp61`,
        /// `spline_v2` at `Zm`.
        fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self>;
    }

    impl MoeRing for Fp61 {
        fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
            p.spline_v(spec, &x.to_au()).into()
        }
    }

    impl MoeRing for Zm {
        fn spline(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>) -> Aw<Self> {
            (&p.spline_v2(spec, &x.to_au2())).into()
        }
    }

    pub fn ri<R: Arith>(c: i128) -> R::E {
        R::from_i128(c)
    }

    pub fn scale<R: Arith>(x: &Aw<R>, c: R::E) -> Aw<R> {
        Aw { v: x.v.iter().map(|&a| R::mul(a, c)).collect(), m: x.m.iter().map(|&a| R::mul(a, c)).collect() }
    }
}

pub use planes::MoeRing;
#[cfg(test)]
use mpc::ring::Arith;
use mpc::ring::Aw;
use mpc::Party;

/// Index (as an authenticated integer, one element) of the largest of the integer-valued `logits`, the lowest index
/// among equal maxima (module doc). Every pairwise difference must be below `2^19 - 2^9`.
pub fn argmax_index<R: MoeRing>(p: &mut Party, tabs: &CmpTables, logits: &Aw<R>) -> Aw<R> {
    let n = logits.len();
    assert!(n >= 1);
    let mut vals = logits.clone();
    let idx: Vec<R::E> = (0..n).map(|i| R::from_i128(i as i128)).collect();
    let mut ids = p.add_public_vec_r(&Aw::<R>::zeros(n), &idx);
    while vals.len() > 1 {
        let m = vals.len();
        let half = m / 2;
        let ev: Vec<usize> = (0..half).map(|i| 2 * i).collect();
        let od: Vec<usize> = (0..half).map(|i| 2 * i + 1).collect();
        let (a, b) = (vals.gather(&ev), vals.gather(&od));
        let (ia, ib) = (ids.gather(&ev), ids.gather(&od));
        let bit = gates::greater(p, tabs, &a, &b, &vec![true; half]);
        let mut x = a.sub(&b);
        x.extend(&ia.sub(&ib));
        let map: Vec<u32> = (0..2 * half).map(|i| (i % half) as u32).collect();
        let prod = p.mul_map_r(&x, &bit, &map);
        let mut nv = b.add(&prod.range(0..half));
        let mut ni = ib.add(&prod.range(half..2 * half));
        if m % 2 == 1 {
            nv.extend(&vals.range(m - 1..m));
            ni.extend(&ids.range(m - 1..m));
        }
        vals = nv;
        ids = ni;
    }
    ids
}

#[cfg(test)]
mod tests {
    use super::*;
    use mpc::ring::Zm;
    use super::super::net::*;
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
    use dark_nonlin::turboshake::turboshake128;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("argmax/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    /// `argmax_index` at `Zm` on logits input by custodian 0 (`auth3`), the index opened to 0 and 1.
    /// `tamper`: (class, custodian); `weak`: the MAC check off. Returns the opened index or `None` on an abort.
    fn run(tag: &str, logits: Vec<i128>, tamper: Option<(&'static str, usize)>, weak: bool) -> Option<i128> {
        let dir = std::env::temp_dir().join(format!("argmax-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let (dir, tag, logits) = (dir.clone(), tag.clone(), logits.clone());
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    p.checks.mac = !weak;
                    if let Some((c, who)) = tamper {
                        if who == id || who == 3 {
                            p.tamper = Some(c.into());
                        }
                    }
                    catch_unwind(AssertUnwindSafe(|| {
                        let mine: Vec<(u64, u64)> = logits.iter().map(|&v| if p.id == 0 { Zm::from_i128(v) } else { Zm::zero() }).collect();
                        let x: Aw<Zm> = p.auth3_r::<Zm>(&mine);
                        let tabs = CmpTables::new();
                        let ix = argmax_index(&mut p, &tabs, &x);
                        let (z, mz) = p.open_any_r::<Zm>(2, &ix, "argmax_open");
                        if p.id != 2 {
                            p.record_r::<Zm>(2, &z, &mz);
                        }
                        p.flush();
                        z.first().map(|&(a, b)| crt_centered(a, b, p61_inv_mod_m61()))
                    }))
                    .ok()
                    .flatten()
                })
            })
            .collect();
        let per: Vec<Option<i128>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        match (per[0], per[1]) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        }
    }

    fn cleartext(l: &[i128]) -> i128 {
        let mut best = 0;
        for (i, &v) in l.iter().enumerate() {
            if v > l[best] {
                best = i;
            }
        }
        best as i128
    }

    /// The opened index is the cleartext argmax (lowest index among ties) on odd and even lengths, ties, negative
    /// values and the domain's edge.
    #[test]
    fn argmax_index_is_the_cleartext_argmax() {
        let lim = (CMP_DELTA_MAX as i128 - 1) / 2;
        for (k, l) in [
            vec![5i128, -3, 9, 9, 2],
            vec![-7, -7, -7],
            vec![0, 1],
            (0..37).map(|i| ((i * 7919) % 101) as i128 - 50).collect::<Vec<_>>(),
            vec![-lim / 2, lim / 2, lim / 2 - 1, -lim / 2],
            vec![42],
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(run(&format!("ok{k}"), l.clone(), None, false), Some(cleartext(&l)), "logits {l:?}");
        }
    }

    /// Every custodian, as the lead evaluator of its first product, adds `2^8` to its output share (the first is the
    /// first comparison's `delta_2`, which flips the first pair): the MAC check rejects it;
    /// with the MAC check off it is accepted and the opened index moves.
    #[test]
    fn rejects_a_wrong_selection_opening_that_the_weakened_checker_accepts() {
        let l: Vec<i128> = vec![3, 100, -5, 7];
        assert_eq!(run("dev-real", l.clone(), Some(("mul_out", 3)), false), None);
        let w = run("dev-weak", l.clone(), Some(("mul_out", 3)), true);
        assert!(w.is_some() && w != Some(cleartext(&l)), "weakened: {w:?}");
    }
}
