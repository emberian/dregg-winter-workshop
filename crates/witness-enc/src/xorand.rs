//! XOR-AND circuits (panzk's `panzk-xorand` format, Lean `PanZk.Zkvm.XorAnd`) as Boolean
//! quadratic systems.
//!
//! A circuit row reads `w(out) = A(w) B(w) + C(w)` over `GF(2)` with XOR forms `A, B, C`. Over
//! `F_q` the row becomes one product `a * b = d`, where `a`, `b`, `d` are bit forms for the
//! parities of `A`, `B` and `C + out`. A parity of one wire (or of a constant plus one wire) is
//! the affine form `x` or `1 - x`; a parity of `t >= 2` wires and constant `c` takes the linear
//! constraint `sum x_i + c = p + 2 sum_j 2^j h_j` with fresh bits `p, h`, where the `h` bits are
//! just enough for `floor((t + c) / 2)`. Every value is at most `t + 1 < q`, so the constraint
//! holds over `F_q` exactly when it does over the integers, and then `p` is the parity.
//!
//! The statement fixes some input wires to public bits and some output forms to public bits;
//! the other input wires and every row's output wire are unknowns.

use crate::bqs::Bqs;
use crate::circuit::{Builder, Lin};
use anyhow::{ensure, Result};
use panzk_xorand::{Circuit, Lin as XLin};

/// Public constraints on a circuit: input wire `i` is `inputs[i]` when given; output form `j`
/// must evaluate to `outputs[j]` when given.
pub struct Statement<'a> {
    pub circuit: &'a Circuit,
    pub inputs: Vec<Option<bool>>,
    pub outputs: Vec<Option<bool>>,
}

/// The parity of a sum of bit forms plus a constant, as a bit form.
fn parity(b: &mut Builder, terms: &[Lin], c: bool) -> Lin {
    let sum = terms.iter().fold(Lin::constant(c as i128), |acc, t| acc.add(t));
    let cst = terms.iter().filter(|t| t.is_const()).map(Lin::cval).sum::<i128>() + c as i128;
    let vars: Vec<&Lin> = terms.iter().filter(|t| !t.is_const()).collect();
    match vars.len() {
        0 => return Lin::constant(cst & 1),
        1 => return if cst & 1 == 0 { vars[0].clone() } else { Lin::constant(1).sub(vars[0]) },
        _ => {}
    }
    let max = vars.len() as i128 + cst;
    let v = b.val(&sum);
    let p = b.fresh(v.map(|v| v & 1 == 1));
    let mut rhs = p.clone();
    for j in 0..(128 - (max / 2).leading_zeros() as usize) {
        let h = b.fresh(v.map(|v| (v >> (j + 1)) & 1 == 1));
        rhs = rhs.add(&h.scale(1 << (j + 1)));
    }
    b.linear(sum, rhs);
    p
}

fn form(b: &mut Builder, f: &XLin, wires: &[Lin], extra: Option<&Lin>) -> Lin {
    let mut terms: Vec<Lin> = f.ws.iter().map(|i| wires[*i as usize].clone()).collect();
    terms.extend(extra.cloned());
    parity(b, &terms, f.c)
}

/// The statement as a system; with `witness` (one bit per non-fixed input, in wire order) the
/// honest assignment too.
pub fn build(st: &Statement, witness: Option<&[bool]>) -> Result<(Bqs, Option<Vec<u8>>)> {
    let c = st.circuit;
    ensure!(st.inputs.len() == c.inputs() && st.outputs.len() == c.outputs().len(), "statement shape");
    let free = st.inputs.iter().filter(|x| x.is_none()).count();
    if let Some(w) = witness {
        ensure!(w.len() == free, "one witness bit per free input");
    }
    let mut b = Builder::new(witness.is_some());
    let mut wires: Vec<Lin> = Vec::with_capacity(c.wires());
    let mut k = 0;
    for x in &st.inputs {
        wires.push(match x {
            Some(v) => Lin::bit(*v),
            None => {
                let v = witness.map(|w| w[k]);
                k += 1;
                b.fresh(v)
            }
        });
    }
    for row in c.rows() {
        let a = form(&mut b, &row.a, &wires, None);
        let bb = form(&mut b, &row.b, &wires, None);
        let cv = form(&mut b, &row.c, &wires, None);
        // out = a b XOR c. Constant rows fold; otherwise out is an unknown with a b = c XOR out.
        let out = if a.is_const() && bb.is_const() && cv.is_const() {
            Lin::constant((a.cval() * bb.cval()) ^ cv.cval())
        } else {
            let v = b.val(&a).zip(b.val(&bb)).zip(b.val(&cv)).map(|((x, y), z)| (x * y) ^ z == 1);
            let out = b.fresh(v);
            let d = parity(&mut b, &[cv.clone(), out.clone()], false);
            b.quadratic(vec![(a, bb)], d);
            out
        };
        wires.push(out);
    }
    for (f, want) in c.outputs().iter().zip(&st.outputs) {
        if let Some(v) = want {
            let o = form(&mut b, f, &wires, None);
            if o.is_const() {
                ensure!(o.cval() == *v as i128, "an output is a constant that contradicts the statement");
            } else {
                b.assert_bit(&o, *v);
            }
        }
    }
    Ok(b.finish())
}
