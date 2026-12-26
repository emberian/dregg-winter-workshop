// SPDX-License-Identifier: AGPL-3.0-or-later
//! A verifier program as a graph of field values, and what makes it smaller.
//!
//! The graph starts as the straight-line programs Lean writes (`PanZk.Zkvm.TransparentRun.VOp`). Nothing here is trusted:
//! [`super::key`] evaluates the program it writes and Lean's at random words and compares every check.

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, vec, vec::Vec};

use super::machine::LIMBS;

/// The challenge field `GF(2^192)` as the proof system writes it: three words over `GF(2^64) = F_2[X]/(X^64 + X^4 + X^3 + X + 1)`,
/// modulo `Y^3 + Y + 1`.
pub type E = [u64; LIMBS];
pub const ZERO: E = [0; LIMBS];
pub const ONE: E = [1, 0, 0];

pub fn gf64_mul(a: u64, mut b: u64) -> u64 {
    let (mut r, mut a) = (0, a);
    while b != 0 {
        r ^= a & (b & 1).wrapping_neg();
        a = (a << 1) ^ (0x1b & (a >> 63).wrapping_neg());
        b >>= 1;
    }
    r
}

pub fn gf64_inv(a: u64) -> u64 {
    // a^(2^64 - 2)
    let (mut r, mut s) = (1, a);
    for _ in 1..64 {
        s = gf64_mul(s, s);
        r = gf64_mul(r, s);
    }
    r
}

pub fn add(a: &E, b: &E) -> E {
    core::array::from_fn(|i| a[i] ^ b[i])
}

pub fn mul(a: &E, b: &E) -> E {
    let mut p = [0u64; 2 * LIMBS - 1];
    for i in 0..LIMBS {
        for j in 0..LIMBS {
            if a[i] != 0 && b[j] != 0 {
                p[i + j] ^= gf64_mul(a[i], b[j]);
            }
        }
    }
    // `Y^3 = Y + 1`.
    [p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4]]
}

pub type Id = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Node {
    Const(E),
    /// The three absorbed words from this one on.
    Absorbed(u32),
    /// The three drawn words from this one on.
    Drawn(u32),
    /// A bit of an absorbed word.
    Bit(u32, u8),
    /// A value an instruction of its own leaves.
    Given(u32),
    /// `c + sum k x`: the terms by value, none with a zero factor.
    Sum(E, Vec<(Id, E)>),
    /// The product of these, with repeats, in order.
    Prod(Vec<Id>),
    /// A structured operation. Its values are [`Node::Out`]s.
    Loop(Box<Loop>),
    /// The value `.1` of the structured operation `.0`. Those past a body's last are what it checks to be zero.
    Out(Id, u32),
    /// In a body, a value it is given.
    Arg(u32),
}

/// A structured operation of a program (Lean `TransparentVm.Mark`), which the machine runs as a loop.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Loop {
    pub kind: Kind,
    pub args: Vec<Id>,
    /// The first words of the transcript it reads, absorbed and drawn.
    pub at: (u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Kind {
    /// `eq(x, i)` for the indices `i` of the coordinates.
    Table,
    /// Rounds of a sum-check of degree `degree` from the claim: the point, then the claim it leaves.
    Rounds { degree: u32, vars: u32 },
    /// Rounds `(c0, c2)` of degree 2, likewise.
    Quads { vars: u32 },
    /// The constants of a region's rows, which the book has as entry `entry`: `eq` of each of `rows` rows, `eq` of each bit of a word,
    /// then the weights of the second and third sides.
    Constants { entry: u16, rows: u32 },
    /// The terms of a region's rows, likewise: `eq` of each row, `eq` of each of `words` words, the forms of the shifts, then the
    /// weights of the second and third sides.
    Rows { entry: u16, rows: u32, words: u32 },
    /// A computation that occurs more than once, by its number: it leaves `outs` values.
    Body { body: u32, outs: u32 },
    /// `eq(x, i)` for the `n` indices `i` that the key's lists have from `list` on, from the tables of the low `low` coordinates and
    /// of the others: `lows` values of the first, then those of the second.
    Index { list: u16, n: u32, low: u32, lows: u32 },
    /// `eq` at the point of the place of each of `n` pieces of a tiling, in the order of their places, which the lists have from `list`
    /// on. After them come as many values as the deepest is deep, and one, which nothing reads.
    Selectors { list: u16, n: u32, depth: u32 },
    /// The weight of a claim on a segment of `vars` variables, whose tiling the lists have from `list` on: its point there, then the
    /// table's point, `point` coordinates, then the selectors. After it the machine keeps what it knows of the `covers` of the axes and
    /// of the first one's variables, which nothing reads.
    Tiling { list: u16, vars: u32, point: u32, covers: u32 },
    /// The sum of the values but the last, each by a power of the last, from the zeroth on.
    Horner,
    /// The products of the first half of the values, each with one of the second, added up.
    Dot,
    /// The first value times each of the others.
    Scale,
    /// The first half of the values, each added to one of the second.
    Halve,
    /// Sums of `eq(x, w)` by powers of one value over runs of consecutive words, by the plan that the lists have from `list` on
    /// ([`super::key`]): `vars` coordinates `x`, those of the ports, and the value. It leaves `outs` sums, and after them come `work`
    /// values that nothing reads.
    Runs { list: u16, vars: u32, outs: u32, work: u32 },
}

#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub(super) ids: BTreeMap<Node, Id>,
}

impl Graph {
    pub fn put(&mut self, n: Node) -> Id {
        if let Some(&i) = self.ids.get(&n) {
            return i;
        }
        let i = self.nodes.len() as Id;
        self.nodes.push(n.clone());
        self.ids.insert(n, i);
        i
    }

    pub fn get(&self, i: Id) -> &Node {
        &self.nodes[i as usize]
    }

    pub fn constant(&mut self, c: E) -> Id {
        self.put(Node::Const(c))
    }

    pub fn sum(&mut self, mut c: E, terms: impl IntoIterator<Item = (Id, E)>) -> Id {
        let mut by: BTreeMap<Id, E> = BTreeMap::new();
        for (x, k) in terms {
            match self.get(x) {
                Node::Const(v) => c = add(&c, &mul(v, &k)),
                _ => {
                    let e = by.entry(x).or_insert(ZERO);
                    *e = add(e, &k);
                }
            }
        }
        let t: Vec<_> = by.into_iter().filter(|(_, k)| *k != ZERO).collect();
        match t[..] {
            [] => self.constant(c),
            [(x, ONE)] if c == ZERO => x,
            _ => self.put(Node::Sum(c, t)),
        }
    }

    pub fn add(&mut self, a: Id, b: Id) -> Id {
        self.sum(ZERO, [(a, ONE), (b, ONE)])
    }

    pub fn prod(&mut self, factors: impl IntoIterator<Item = Id>) -> Id {
        let (mut k, mut f) = (ONE, Vec::new());
        for x in factors {
            match self.get(x) {
                Node::Const(v) => k = mul(&k, v),
                _ => f.push(x),
            }
        }
        f.sort_unstable();
        // A bit is its own square.
        let nodes = &self.nodes;
        f.dedup_by(|a, b| a == b && matches!(nodes[*a as usize], Node::Bit(..)));
        if k == ZERO {
            return self.constant(ZERO);
        }
        let p = match f[..] {
            [] => return self.constant(k),
            [x] => x,
            _ => self.put(Node::Prod(f)),
        };
        if k == ONE { p } else { self.sum(ZERO, [(p, k)]) }
    }

    pub fn mul(&mut self, a: Id, b: Id) -> Id {
        self.prod([a, b])
    }

    /// Walk edges in either direction without copying a node's arguments.
    fn args(&self, i: Id) -> impl DoubleEndedIterator<Item = Id> + '_ {
        let (terms, ids): (&[(Id, E)], &[Id]) = match self.get(i) {
            Node::Sum(_, t) => (t, &[]),
            Node::Prod(f) => (&[], f),
            Node::Loop(l) => (&[], &l.args),
            Node::Out(l, _) => (&[], core::slice::from_ref(l)),
            _ => (&[], &[]),
        };
        terms.iter().map(|t| t.0).chain(ids.iter().copied())
    }

    /// The values `roots` need, each after its arguments.
    pub fn order(&self, roots: &[Id]) -> Vec<Id> {
        let (mut seen, mut out) = (vec![false; self.nodes.len()], Vec::new());
        let mut stack = Vec::new();
        for &r in roots {
            stack.push((r, false));
            while let Some((x, done)) = stack.pop() {
                if done {
                    out.push(x);
                } else if !core::mem::replace(&mut seen[x as usize], true) {
                    stack.push((x, true));
                    stack.extend(self.args(x).rev().filter(|a| !seen[*a as usize]).map(|a| (a, false)));
                }
            }
        }
        out
    }

    /// How many values, checks included, use each value.
    pub fn uses(&self, roots: &[Id]) -> Vec<u32> {
        let mut n = vec![0; self.nodes.len()];
        roots.iter().for_each(|r| n[*r as usize] += 1);
        for x in self.order(roots) {
            self.args(x).for_each(|a| n[a as usize] += 1);
        }
        n
    }

    /// Products of two values neither of which is a bit.
    pub fn products(&self, roots: &[Id]) -> usize {
        let bit = |i: &&Id| !matches!(self.get(**i), Node::Bit(..));
        self.order(roots).iter().map(|x| if let Node::Prod(f) = self.get(*x) { f.iter().filter(bit).count().saturating_sub(1) } else { 0 }).sum()
    }

    /// The graph rebuilt value by value: `f` makes a value of the new graph from one of the old and the new names of the
    /// old one's arguments.
    pub fn rebuild(&self, roots: &[Id], mut f: impl FnMut(&Graph, Id, &mut Graph, &dyn Fn(Id) -> Id) -> Id) -> (Graph, Vec<Id>) {
        let (mut g, mut to) = (Graph::default(), vec![Id::MAX; self.nodes.len()]);
        for x in self.order(roots) {
            to[x as usize] = f(self, x, &mut g, &|i| to[i as usize]);
        }
        (g, roots.iter().map(|r| to[*r as usize]).collect())
    }
}

fn copy(old: &Graph, x: Id, g: &mut Graph, to: &dyn Fn(Id) -> Id) -> Id {
    match old.get(x) {
        Node::Sum(c, t) => g.sum(*c, t.iter().map(|(x, k)| (to(*x), *k)).collect::<Vec<_>>()),
        Node::Prod(f) => g.prod(f.iter().map(|x| to(*x)).collect::<Vec<_>>()),
        Node::Loop(l) => g.put(Node::Loop(Box::new(Loop { args: l.args.iter().map(|x| to(*x)).collect(), ..**l }))),
        Node::Out(l, i) => g.put(Node::Out(to(*l), *i)),
        n => g.put(n.clone()),
    }
}

/// Sums inside sums and products inside products, where nothing else uses the inner one, become one.
pub fn flatten(g: &Graph, roots: &[Id]) -> (Graph, Vec<Id>) {
    let uses = g.uses(roots);
    g.rebuild(roots, |old, x, g, to| match old.get(x) {
        Node::Sum(c, t) => {
            let (mut c, mut out) = (*c, Vec::new());
            for (y, k) in t {
                match (uses[*y as usize], g.get(to(*y)).clone()) {
                    (1, Node::Sum(d, s)) => {
                        c = add(&c, &mul(&d, k));
                        out.extend(s.into_iter().map(|(z, m)| (z, mul(&m, k))));
                    }
                    _ => out.push((to(*y), *k)),
                }
            }
            g.sum(c, out)
        }
        Node::Prod(f) => {
            let mut out = Vec::new();
            for y in f {
                match (uses[*y as usize], g.get(to(*y)).clone()) {
                    (1, Node::Prod(h)) => out.extend(h),
                    _ => out.push(to(*y)),
                }
            }
            g.prod(out)
        }
        _ => copy(old, x, g, to),
    })
}

/// A sum of products each of which is a value `y` times factors `r + n` of one `r` with constants `n` of the base field is
/// a polynomial in `r` with coefficients linear in the `y`: Newton's form of it at the nodes that occur.
///
/// This is what a round of a sum-check of degree `d` leaves: Lagrange's formula, `d (d + 1)` products; here `d`.
pub fn interpolate(g: &Graph, roots: &[Id]) -> (Graph, Vec<Id>) {
    // `x` as `r + n`.
    let node = |g: &Graph, x: Id| -> Option<(Id, u64)> {
        match g.get(x) {
            Node::Sum(c, t) if c[1..] == [0; 2] => match t[..] {
                [(r, ONE)] => Some((r, c[0])),
                _ => None,
            },
            Node::Const(_) | Node::Prod(_) => None,
            _ => Some((x, 0)),
        }
    };
    g.rebuild(roots, |old, x, g, to| {
        let same = |g: &mut Graph| copy(old, x, g, to);
        let Node::Sum(c, t) = old.get(x) else { return same(g) };
        // The challenge most of the products are in.
        let mut in_: BTreeMap<Id, usize> = BTreeMap::new();
        for (y, _) in t {
            if let Node::Prod(f) = old.get(*y) {
                f.iter().filter_map(|z| node(old, *z)).map(|n| n.0).collect::<BTreeSet<_>>().into_iter().for_each(|r| *in_.entry(r).or_default() += f.len() - 1);
            }
        }
        let Some((&r, _)) = in_.iter().filter(|(r, _)| matches!(old.get(**r), Node::Drawn(_))).max_by_key(|(_, n)| **n) else { return same(g) };
        // Every term is a polynomial in `r` times a value without it.
        let (mut polys, mut rest, mut before, mut nodes) = (Vec::new(), Vec::new(), 0, BTreeSet::new());
        for (y, k) in t {
            let f = match old.get(*y) {
                Node::Prod(f) => f.clone(),
                _ => vec![*y],
            };
            let (inr, out): (Vec<Id>, Vec<Id>) = f.iter().partition(|z| node(old, **z).is_some_and(|n| n.0 == r));
            if out.is_empty() && inr.len() != 1 {
                return same(g);
            }
            if inr.is_empty() {
                rest.push((*y, *k));
                continue;
            }
            before += f.len() - 1;
            let mut p = vec![*k];
            for z in &inr {
                let n = node(old, *z).expect("a node").1;
                nodes.insert(n);
                // p (r + n)
                let mut q = vec![ZERO; p.len() + 1];
                for (i, a) in p.iter().enumerate() {
                    q[i + 1] = add(&q[i + 1], a);
                    q[i] = add(&q[i], &mul(a, &[n, 0, 0]));
                }
                p = q;
            }
            polys.push((out, p));
        }
        let d = polys.iter().map(|p| p.1.len() - 1).max().unwrap_or(0);
        if d < 2 || before <= d {
            return same(g);
        }
        // Newton's basis at the nodes, as many as the degree: divide each polynomial by them in turn.
        let at: Vec<u64> = nodes.into_iter().chain([0; 64]).take(d).collect();
        let mut coef: Vec<Vec<(Id, E)>> = vec![Vec::new(); d + 1];
        for (out, mut p) in polys {
            let v = if out.is_empty() { g.constant(ONE) } else { g.prod(out.iter().map(|x| to(*x)).collect::<Vec<_>>()) };
            for (j, slot) in coef.iter_mut().enumerate() {
                if p.is_empty() {
                    break;
                }
                // p = (r + n) q + rem
                let n = [at.get(j).copied().unwrap_or(0), 0, 0];
                let mut rem = ZERO;
                let mut q = vec![ZERO; p.len() - 1];
                for i in (0..p.len()).rev() {
                    let v = add(&p[i], &mul(&rem, &n));
                    if i > 0 {
                        q[i - 1] = v;
                    }
                    rem = v;
                }
                if rem != ZERO {
                    slot.push((v, rem));
                }
                p = q;
            }
        }
        let r = to(r);
        let mut acc = g.constant(ZERO);
        for j in (0..=d).rev() {
            let here = g.sum(ZERO, core::mem::take(&mut coef[j]));
            // acc = here + (r + n_j) acc, `acc` of the terms above.
            if j < d {
                let x = g.sum([at[j], 0, 0], [(r, ONE)]);
                acc = g.mul(x, acc);
            }
            acc = g.add(acc, here);
        }
        let rest: Vec<_> = rest.into_iter().map(|(y, k)| (to(y), k)).chain([(acc, ONE)]).collect();
        g.sum(*c, rest)
    })
}

/// `sum a x + a y + z` to `a (x + y) + z`, the factor in most terms first.
pub fn factor(g: &Graph, roots: &[Id]) -> (Graph, Vec<Id>) {
    let uses = g.uses(roots);
    fn rec(g: &mut Graph, c: E, terms: Vec<(Vec<Id>, E)>) -> Id {
        let mut n: BTreeMap<Id, usize> = BTreeMap::new();
        for (f, _) in terms.iter().filter(|t| t.0.len() > 1) {
            f.iter().collect::<BTreeSet<_>>().into_iter().for_each(|x| *n.entry(*x).or_default() += 1);
        }
        let best = n.into_iter().filter(|(x, n)| *n > 1 && !matches!(g.get(*x), Node::Bit(..))).max_by_key(|(x, n)| (*n, core::cmp::Reverse(*x)));
        let Some((a, _)) = best else {
            let t: Vec<_> = terms.into_iter().map(|(f, k)| (g.prod(f), k)).collect();
            return g.sum(c, t);
        };
        let (with, without): (Vec<_>, Vec<_>) = terms.into_iter().partition(|t| t.0.contains(&a));
        let inner = with
            .into_iter()
            .map(|(mut f, k)| {
                f.remove(f.iter().position(|x| *x == a).expect("the factor"));
                (f, k)
            })
            .collect();
        let inner = rec(g, ZERO, inner);
        let p = g.mul(a, inner);
        let rest = rec(g, c, without);
        g.add(p, rest)
    }
    g.rebuild(roots, |old, x, g, to| {
        let Node::Sum(c, t) = old.get(x) else { return copy(old, x, g, to) };
        let terms = t
            .iter()
            .map(|(y, k)| match old.get(*y) {
                // A product something else needs is there anyway.
                Node::Prod(f) if uses[*y as usize] == 1 => (f.iter().map(|z| to(*z)).collect(), *k),
                _ => (vec![to(*y)], *k),
            })
            .collect();
        rec(g, *c, terms)
    })
}

/// Products of what is left once the pairs in most products are made once.
pub fn pair(g: &Graph, roots: &[Id]) -> (Graph, Vec<Id>) {
    // The factors of every product, over the values and the pairs made so far.
    let order = g.order(roots);
    let mut lists: BTreeMap<Id, Vec<u32>> = BTreeMap::new();
    for x in &order {
        if let Node::Prod(f) = g.get(*x) {
            lists.insert(*x, f.clone());
        }
    }
    let base = g.nodes.len() as u32;
    let mut pairs: Vec<(u32, u32)> = Vec::new();
    let mut at: BTreeMap<(u32, u32), BTreeSet<Id>> = BTreeMap::new();
    let all = |f: &[u32]| -> BTreeSet<(u32, u32)> { (0..f.len()).flat_map(|i| (i + 1..f.len()).map(move |j| (i, j))).map(|(i, j)| (f[i].min(f[j]), f[i].max(f[j]))).collect() };
    for (x, f) in &lists {
        all(f).into_iter().for_each(|p| {
            at.entry(p).or_default().insert(*x);
        });
    }
    let mut heap: BTreeSet<(usize, core::cmp::Reverse<(u32, u32)>)> = at.iter().filter(|a| a.1.len() > 1).map(|(p, s)| (s.len(), core::cmp::Reverse(*p))).collect();
    while let Some((n, core::cmp::Reverse(p))) = heap.pop_last() {
        if at.get(&p).is_none_or(|s| s.len() != n) {
            continue;
        }
        let new = base + pairs.len() as u32;
        pairs.push(p);
        let mut touched = BTreeSet::new();
        for x in at.remove(&p).expect("the pair") {
            let f = lists.get_mut(&x).expect("a product");
            let old = all(f);
            let i = f.iter().position(|y| *y == p.0).expect("a factor");
            f.remove(i);
            let j = f.iter().position(|y| *y == p.1).expect("a factor");
            f.remove(j);
            f.push(new);
            let now = all(f);
            for q in old.difference(&now) {
                if let Some(s) = at.get_mut(q) {
                    s.remove(&x);
                    touched.insert(*q);
                }
            }
            for q in now.difference(&old) {
                at.entry(*q).or_default().insert(x);
                touched.insert(*q);
            }
        }
        for q in touched {
            if let Some(s) = at.get(&q).filter(|s| s.len() > 1) {
                heap.insert((s.len(), core::cmp::Reverse(q)));
            }
        }
    }
    // A pair is made when the first product needs it: its factors may be pairs.
    let mut made: BTreeMap<u32, Id> = BTreeMap::new();
    g.rebuild(roots, |old, x, g, to| {
        let Some(f) = lists.get(&x) else { return copy(old, x, g, to) };
        fn name(y: u32, base: u32, pairs: &[(u32, u32)], made: &mut BTreeMap<u32, Id>, g: &mut Graph, to: &dyn Fn(Id) -> Id) -> Id {
            if y < base {
                return to(y);
            }
            if let Some(i) = made.get(&y) {
                return *i;
            }
            let (a, b) = pairs[(y - base) as usize];
            let (a, b) = (name(a, base, pairs, made, g, to), name(b, base, pairs, made, g, to));
            let i = g.mul(a, b);
            made.insert(y, i);
            i
        }
        let f: Vec<Id> = f.iter().map(|y| name(*y, base, &pairs, &mut made, g, to)).collect();
        g.prod(f)
    })
}

/// The passes above, each as often as it has been found to gain.
pub fn shrink(mut g: Graph, mut roots: Vec<Id>) -> (Graph, Vec<Id>) {
    for f in [flatten, interpolate, flatten, factor, flatten, factor, flatten, pair] {
        (g, roots) = f(&g, &roots);
    }
    (g, roots)
}

#[test]
fn ordered_arguments_keep_repeated_edges_and_shared_roots() {
    let mut g = Graph::default();
    let a = g.put(Node::Arg(0));
    let b = g.put(Node::Arg(1));
    let sum = g.put(Node::Sum(ZERO, vec![(a, ONE), (b, ONE)]));
    let product = g.put(Node::Prod(vec![a, a, sum]));
    let call = g.put(Node::Loop(Box::new(Loop { kind: Kind::Dot, args: vec![product, b, sum, b], at: (0, 0) })));
    let out = g.put(Node::Out(call, 0));
    let roots = [out, product, out];
    assert!(g.args(call).rev().eq([b, sum, b, product]));
    assert_eq!(g.order(&roots), [a, b, sum, product, call, out]);
    assert_eq!(g.uses(&roots), [3, 3, 2, 2, 1, 2]);
}
