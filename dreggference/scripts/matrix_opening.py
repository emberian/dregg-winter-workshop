"""Screen a partial row sumcheck in Quarter's fields. No cryptographic proof.

Run with python3 -B dreggference/scripts/matrix_opening.py. Cargo locates
the current library. Only the temporary linear algebra harness uses rustc.
"""
import argparse
import json
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

from opening_budget import FIXTURES, fixture_parts, immediate_call, staged

ROOT = Path(__file__).resolve().parents[2]


def screen(h, queries, expansion=9):
    """DKT Theorem 5.12, Corollary 7.8. Interactive matrix check only."""
    k = 1 << (14 - h)
    d, n = k - 1, k << expansion
    # Maximize A at this query count to minimize the multiplicity.
    lo, hi = 0, n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid**queries << 255) <= n**queries:
            lo = mid
        else:
            hi = mid
    a = lo + 1  # a candidate below threshold agrees in at most A-1 places
    if a*a <= n*d:
        return
    m = 3
    while (2*m + 1)**2 * d*n > (2*m*a)**2:
        m += 1
    exc = Fraction(h * (2*m+1)**3 * n*n, 3*d)
    size = n*(a-d) // (a*a-n*d)
    folded = staged(expansion, (h,), queries)
    # Keep batch, lane evaluations, root, framing and nonce. Remove the
    # current 14+6 pairs. Retain one pair per row variable and no high term.
    estimate = 5960 - 80*(20-h) + 40*k + folded.samples + folded.paths
    print(f"h={h} q={queries} r={expansion} A={a} m={m} list<={size} "
          f"fold exceptions / 2^320 <= {int(exc)+1} / 2^320 "
          f"expected opening ~{estimate:,.0f} B")


# Work directly against the crate's two fields and additive FFT coordinates.
RUST = r"""
use dsig_binfield::{
    ext::BinExt as E,
    gf64::GF2_64 as K,
    pcs::{Subspaces, powers_alpha},
};
const Z: K = K::ZERO;
const O: K = K::ONE;

// Row reduction, returning the free-coordinate basis of the kernel.
fn kernel(mut mat: Vec<Vec<K>>) -> Vec<Vec<K>> {
    let n = mat[0].len();
    let mut piv = Vec::new();
    let mut free = Vec::new();
    for col in 0..n {
        let i = piv.len();
        let Some(j) = (i..mat.len()).find(|&j| mat[j][col] != Z) else {
            free.push(col);
            continue;
        };
        mat.swap(i, j);
        let inv = mat[i][col].inverse();
        for v in &mut mat[i] {
            *v *= inv;
        }
        let row = mat[i].clone();
        for (j, other) in mat.iter_mut().enumerate() {
            let c = other[col];
            if j != i && c != Z {
                for (a, &b) in other[col..].iter_mut().zip(&row[col..]) {
                    *a ^= b * c;
                }
            }
        }
        piv.push(col);
    }
    free.into_iter()
        .map(|j| {
            let mut v = vec![Z; n];
            v[j] = O;
            for (i, &p) in piv.iter().enumerate() {
                v[p] = mat[i][j];
            }
            v
        })
        .collect()
}

fn tensor(z: &[E], eq: bool) -> Vec<E> {
    let mut t = vec![E::ONE];
    for &x in z {
        for j in 0..t.len() {
            let v = t[j] * x;
            if eq {
                t[j] ^= v;
            }
            t.push(v);
        }
    }
    t
}

// For one column coefficient, evaluate the packed lanes and both
// independent coefficients of each row sumcheck message on a row shift.
fn images(row: &[K], z: &[E], alpha: &[E; 320], r: &[E]) -> Vec<K> {
    let mut out = vec![Z; 320];
    let mut w = vec![E::ZERO; z.len()];
    for (i, &p) in z.iter().enumerate() {
        for k in 0..320 {
            if p.bit(k) != 0 {
                out[k] ^= row[i];
                w[i] ^= alpha[k];
            }
        }
    }
    let mut f: Vec<E> = row.iter().copied().map(E::from_gf64).collect();
    let mut claim = dsig_binfield::ext::dot(&f, &w);
    assert_eq!(claim, dsig_binfield::ext::dot_gf64(alpha, &out));
    for &x in r {
        let mut c0 = E::ZERO;
        let mut c2 = E::ZERO;
        for i in 0..f.len() / 2 {
            let df = f[2 * i] ^ f[2 * i + 1];
            let dw = w[2 * i] ^ w[2 * i + 1];
            c0 ^= f[2 * i] * w[2 * i];
            c2 ^= df * dw;
            f[i] = f[2 * i] ^ x * df;
            w[i] = w[2 * i] ^ x * dw;
        }
        f.truncate(f.len() / 2);
        w.truncate(w.len() / 2);
        out.extend(c0.0);
        out.extend(c2.0);
        claim = c0 ^ x * (claim ^ c2 ^ x * c2);
        assert_eq!(claim, dsig_binfield::ext::dot(&f, &w));
    }
    assert_eq!(f[0], E::ZERO);
    out
}

fn run(h: usize, permute: bool, seed: u64, indices: &[usize]) {
    // The rows here are values in the row variables and novel coefficients
    // in the column variables. Last two original row bits select uniform rows.
    let rows = 1 << h;
    let cols = 1 << (14 - h);
    let mut state = seed;
    let mut draw = || {
        E(std::array::from_fn(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            K(state)
        }))
    };
    let r: Vec<E> = (0..h).map(|_| draw()).collect();
    let z: Vec<E> = (0..14).map(|_| draw()).collect();
    let alpha = powers_alpha(draw());
    let mut row_z = tensor(&z[..h], true);
    let order: Vec<usize> = (0..rows)
        .map(|i| if permute { i ^ ((i & 3) << (h - 2)) } else { i })
        .collect();
    row_z = order.iter().map(|&i| row_z[i]).collect();
    let col_z = tensor(&z[h..], false);
    let fold = tensor(&r, true);
    let uniform: Vec<usize> = (0..rows).filter(|&i| order[i] >= rows * 3 / 4).collect();
    let ker = kernel(
        (0..5)
            .map(|k| uniform.iter().map(|&i| fold[i].0[k]).collect())
            .collect(),
    );
    assert_eq!(uniform.len() - ker.len(), 5);

    // First 58 novel coefficients span all 58 evaluations by degree.
    // Use a subset of free columns to witness surjectivity.
    let width = if permute {
        (indices.len() + (320 + 10 * h).div_ceil(ker.len()) + 8).min(cols)
    } else {
        cols
    };
    let domain = Subspaces::coset(23, 14);
    let eval: Vec<Vec<K>> = indices
        .iter()
        .map(|&idx| {
            let mut t = vec![O];
            for j in 0..14 - h {
                let x = domain.point(h + j, idx >> j);
                for i in 0..t.len() {
                    t.push(t[i] * x);
                }
            }
            t.truncate(width);
            t
        })
        .collect();
    let vanishing = kernel(eval);
    assert_eq!(width - vanishing.len(), indices.len());
    let mut changes = Vec::new();
    for v in ker {
        let mut shift = vec![Z; rows];
        for (&i, b) in uniform.iter().zip(v) {
            shift[i] = b;
        }
        let unit: Vec<_> = col_z[..width]
            .iter()
            .map(|&c| {
                let p: Vec<_> = row_z.iter().map(|&x| x * c).collect();
                images(&shift, &p, &alpha, &r)
            })
            .collect();
        for p in &vanishing {
            let mut delta = vec![Z; 320 + 10 * h];
            for (&a, b) in p.iter().zip(&unit) {
                if a != Z {
                    for (x, &y) in delta.iter_mut().zip(b) {
                        *x ^= a * y;
                    }
                }
            }
            changes.push(delta);
        }
    }
    let rank = 320 + 10 * h - kernel(changes).len();
    let goal = 320 + 10 * h - 5;
    println!("seed={seed} rows={rows} permute={permute} columns_tested={width} rank={rank}/{goal}");
    assert_eq!(rank, if permute { goal } else { goal - 20 });
}

fn main() {
    let indices: Vec<_> = std::env::args()
        .skip(1)
        .map(|s| s.parse().unwrap())
        .collect();
    for h in [5, 6] {
        run(h, false, 23, &indices);
        for seed in 23..=25 {
            run(h, true, seed, &indices);
        }
    }
}
"""


def ranks(lib):
    tree = (FIXTURES / "jsp2-tree.bin").read_bytes()
    _, proof = immediate_call()
    prefix, parts = fixture_parts(proof, tree)
    assert len(proof) - prefix - sum(parts) == 5960
    indices = [str(int.from_bytes(tree[i:i+32], "big")) for i in range(80, 80 + 58*544, 544)]
    assert len(set(indices)) == 58
    if lib is None:
        output = subprocess.check_output(["cargo", "build", "--offline", "--locked", "-j2",
                                          "-p", "dsig-binfield", "--message-format=json"], cwd=ROOT)
        lib, = [Path(a["filenames"][0]) for a in map(json.loads, output.splitlines())
                if a.get("target", {}).get("name") == "dsig_binfield"]
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "ranks"
        subprocess.run(["rustc", "--edition=2024", "-O", "-L", f"dependency={lib.parent}/deps",
                        "--extern", f"dsig_binfield={lib}", "-o", exe, "-"],
                       cwd=ROOT, check=True, input=RUST.encode())
        subprocess.run([exe, *indices], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rlib", type=Path, help="warm target/debug/libdsig_binfield.rlib")
    ranks(parser.parse_args().rlib)
    for h in (5, 6):
        for q in (57, 58):
            screen(h, q)
