// Measured by splicing the article reader of panzk-zkvm/examples/hol_library.rs
// ahead of this file; see hol-support.md. The original kernel checks the reference DAG.
// The alternative checker sees only the arena, environments and obligations.
type Pair = (u32, u32);
const SAME: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Arena<'a> {
    nodes: &'a [Node],
    envs: &'a [Vec<Pair>],
}

#[derive(Clone, Copy)]
struct Request {
    src: u32,
    env: u32,
    dst: u32,
}

// Read both consumer kinds from outside the free-substitution table.
// The membership check for a mapped hypothesis names its expected term.
fn consumers(d: &Dag) -> Vec<Request> {
    let mut out = vec![];
    for s in &d.steps {
        if s.rule == R_SUBST {
            out.push(Request {
                src: d.steps[s.p0 as usize].concl,
                env: s.aux,
                dst: s.concl,
            });
        }
    }
    for m in &d.w.memo {
        if m.kind == K_MAPSUB && m.cut == 0 {
            if let View::HCons(hd, _) = d.w.view_at(m.src) {
                let member = d.w.memo[m.m2 as usize];
                assert_eq!(member.kind, K_MEM);
                out.push(Request {
                    src: hd,
                    env: m.env,
                    dst: member.env,
                });
            }
        }
    }
    out
}

// One bit per bucket. Arena admission guarantees unique typed variable
// handles and backward child references. Collisions retain excess bindings.
fn bit(key: u32, width: u32) -> u8 {
    1u8 << (key % width)
}

struct Support {
    terms: Vec<u8>,
    domains: Vec<u8>,
}

impl Support {
    fn new(a: Arena, width: u32) -> Self {
        let mut terms = vec![];
        let mut domains = vec![];
        if width != 0 {
            assert!(width <= 8);
            terms.reserve_exact(a.nodes.len());
            domains.reserve_exact(a.envs.len());
            for (i, node) in a.nodes.iter().enumerate() {
                terms.push(match node.view() {
                    View::Fvar(..) => bit(i as u32, width),
                    View::App(f, x, _) => terms[f as usize] | terms[x as usize],
                    View::Abs(_, body, _) => terms[body as usize],
                    _ => 0,
                });
            }
            for env in a.envs {
                domains.push(env.iter().fold(0, |mask, &(x, _)| mask | bit(x, width)));
            }
        }
        Self { terms, domains }
    }
}

#[derive(Clone, Copy)]
struct Row {
    req: Request,
    left: u32,
    right: u32,
}

struct Proof {
    rows: Vec<Row>,
    roots: Vec<u32>,
}

// Construct from obligations alone, without reading the original memo rows.
// The child destinations come from the claimed output and are checked later.
struct Producer<'a> {
    a: Arena<'a>,
    masks: Support,
    width: u32,
    share: bool,
    rows: Vec<Row>,
    exact: HashMap<Pair, u32>,
    cache: HashMap<(u32, Vec<Pair>), u32>,
}

impl Producer<'_> {
    fn emit(&mut self, req: Request) -> u32 {
        let Request { src, env, dst } = req;
        let mut projection = vec![];
        if self.width != 0 {
            let mask = self.masks.terms[src as usize];
            if mask & self.masks.domains[env as usize] == 0 {
                return SAME;
            }
            if self.share {
                let theta = &self.a.envs[env as usize];
                for (i, &(k, v)) in theta.iter().enumerate() {
                    if k != v
                        && mask & bit(k, self.width) != 0
                        && !theta[..i].iter().any(|p| p.0 == k)
                    {
                        projection.push((k, v));
                    }
                }
                if projection.is_empty() {
                    return SAME;
                }
                projection.sort_unstable();
            }
        }
        let key = (src, projection);
        let hit = if self.share {
            self.cache.get(&key)
        } else {
            self.exact.get(&(src, env))
        };
        if let Some(&id) = hit {
            return id;
        }
        let mut row = Row {
            req,
            left: SAME,
            right: SAME,
        };
        match (
            self.a.nodes[src as usize].view(),
            self.a.nodes[dst as usize].view(),
        ) {
            (View::App(f, x, _), View::App(g, y, _)) => {
                row.left = self.emit(Request {
                    src: f,
                    env,
                    dst: g,
                });
                row.right = self.emit(Request {
                    src: x,
                    env,
                    dst: y,
                });
            }
            (View::Abs(_, body, _), View::Abs(_, result, _)) => {
                row.left = self.emit(Request {
                    src: body,
                    env,
                    dst: result,
                });
            }
            _ => {}
        }
        let id = u32::try_from(self.rows.len()).unwrap();
        assert_ne!(id, SAME);
        self.rows.push(row);
        if self.share {
            self.cache.insert(key, id);
        } else {
            self.exact.insert((src, env), id);
        }
        id
    }
}

fn compact(a: Arena, inputs: &[Request], width: u32, share: bool) -> Proof {
    let mut producer = Producer {
        a,
        masks: Support::new(a, width),
        width,
        share,
        rows: vec![],
        exact: HashMap::new(),
        cache: HashMap::new(),
    };
    let roots = inputs.iter().map(|&r| producer.emit(r)).collect();
    Proof {
        rows: producer.rows,
        roots,
    }
}

fn lookup(env: &[Pair], key: u32, stats: &mut Uses) -> u32 {
    for &(k, v) in env {
        stats.probes += 1;
        if k == key {
            return v;
        }
    }
    key
}

// Deliberately independent of the producer's projected keys. Compare
// actual lookup results for every possibly relevant key from either side.
fn agree(l: &[Pair], r: &[Pair], mask: u8, width: u32, stats: &mut Uses) -> bool {
    l.iter()
        .chain(r)
        .all(|&(k, _)| mask & bit(k, width) == 0 || lookup(l, k, stats) == lookup(r, k, stats))
}

#[derive(Default, Debug)]
struct Uses {
    local: usize,
    same: usize,
    other: usize,
    keys: usize,
    probes: usize,
}

fn check(a: Arena, inputs: &[Request], proof: &Proof, width: u32) -> Option<Uses> {
    let s = Support::new(a, width);
    let mut stats = Uses::default();
    let resolve =
        |stats: &mut Uses, earlier: &[Row], ptr: u32, src: u32, env: u32| -> Option<u32> {
            let theta = a.envs.get(env as usize)?;
            if ptr == SAME {
                if width == 0 {
                    return None;
                }
                let mask = *s.terms.get(src as usize)?;
                stats.same += 1;
                if mask & s.domains[env as usize] != 0 {
                    stats.keys += theta.len();
                    if !agree(theta, &[], mask, width, stats) {
                        return None;
                    }
                }
                return Some(src);
            }
            let q = earlier.get(ptr as usize)?.req;
            if q.src != src {
                return None;
            }
            if q.env == env {
                stats.local += 1;
            } else {
                if width == 0 {
                    return None;
                }
                let phi = &a.envs[q.env as usize];
                stats.other += 1;
                stats.keys += theta.len() + phi.len();
                if !agree(theta, phi, s.terms[src as usize], width, stats) {
                    return None;
                }
            }
            Some(q.dst)
        };
    for (j, row) in proof.rows.iter().enumerate() {
        let Request { src, env, dst } = row.req;
        let theta = a.envs.get(env as usize)?;
        let prefix = &proof.rows[..j];
        let valid = match a.nodes.get(src as usize)?.view() {
            View::Fvar(..) => dst == lookup(theta, src, &mut stats),
            View::Const(..) | View::Bvar(..) => dst == src,
            View::App(f, x, t) => {
                let f = resolve(&mut stats, prefix, row.left, f, env)?;
                let x = resolve(&mut stats, prefix, row.right, x, env)?;
                a.nodes.get(dst as usize)?.view() == View::App(f, x, t)
            }
            View::Abs(b, body, t) => {
                let body = resolve(&mut stats, prefix, row.left, body, env)?;
                a.nodes.get(dst as usize)?.view() == View::Abs(b, body, t)
            }
            _ => false,
        };
        if !valid {
            return None;
        }
    }
    if inputs.len() != proof.roots.len() {
        return None;
    }
    for (req, &p) in inputs.iter().zip(&proof.roots) {
        if !a.nodes.get(req.src as usize)?.view().is_tm()
            || resolve(&mut stats, &proof.rows, p, req.src, req.env)? != req.dst
        {
            return None;
        }
    }
    Some(stats)
}

fn bench(d: Dag) {
    check_dag(&d).unwrap();
    let requests = consumers(&d);
    let original = d.w.memo.iter().filter(|m| m.kind == K_FSUB).count();
    let Dag {
        w: Witness { ar, fv_envs, .. },
        ..
    } = d;
    let a = Arena {
        nodes: &ar,
        envs: &fv_envs,
    };
    println!(
        "original={original} arena={} envs={} requests={} scratch_bytes={}",
        a.nodes.len(),
        a.envs.len(),
        requests.len(),
        a.nodes.len() + a.envs.len()
    );
    for (width, share) in [(0, false), (8, false), (1, true), (8, true)] {
        let start = Instant::now();
        let mut proof = compact(a, &requests, width, share);
        let ms = start.elapsed().as_secs_f64() * 1000.;
        let stats = check(a, &requests, &proof, width).unwrap();
        if width == 0 {
            assert_eq!(proof.rows.len(), original);
        }
        let mut times = [0.; 9];
        for t in &mut times {
            let start = Instant::now();
            black_box(check(a, &requests, black_box(&proof), width).unwrap());
            *t = start.elapsed().as_secs_f64() * 1000.;
        }
        times.sort_by(f64::total_cmp);
        println!(
            "width={width} share={share} rows={} bytes={} build_ms={ms:.3} check_ms={:.3} {stats:?}",
            proof.rows.len(),
            proof.rows.len() * size_of::<Row>() + 4 * proof.roots.len(),
            times[4]
        );
        if width == 8 && share {
            if let Some(row) = proof.rows.first_mut() {
                let old = row.req.dst;
                row.req.dst = u32::MAX;
                assert!(check(a, &requests, &proof, width).is_none());
                proof.rows[0].req.dst = old;
            }
            if let Some(k) = requests.iter().position(|q| q.src != q.dst) {
                let old = proof.roots[k];
                proof.roots[k] = SAME;
                assert!(check(a, &requests, &proof, width).is_none());
                proof.roots[k] = old;
            }
            if let Some(i) = proof.rows.iter().position(|r| {
                matches!(
                    a.nodes[r.req.src as usize].view(),
                    View::App(..) | View::Abs(..)
                )
            }) {
                let old = proof.rows[i].left;
                proof.rows[i].left = i as u32;
                assert!(check(a, &requests, &proof, width).is_none());
                proof.rows[i].left = old;
            }
            if !proof.roots.is_empty() {
                proof.roots.pop();
                assert!(check(a, &requests, &proof, width).is_none());
            }
        }
    }
}

fn regression() {
    let mut b = Builder::new();
    let bo = b.bool_ty();
    let n = b.name(&["x"]);
    let x = b.fvar(n, bo);
    let n = b.name(&["p"]);
    let p = b.konst(n, bo);
    let n = b.name(&["q"]);
    let q = b.konst(n, bo);
    let n = b.name(&["y"]);
    let y = b.fvar(n, bo);
    let s = b.assume(x);
    for theta in [
        [(x, p), (x, q)],
        [(x, q), (x, p)],
        [(x, x), (x, p)],
        [(y, p), (x, p)],
        [(x, p), (x, x)],
    ] {
        b.subst(s, &theta);
    }
    let d = b.finish();
    check_dag(&d).unwrap();
    let a = Arena {
        nodes: &d.w.ar,
        envs: &d.w.fv_envs,
    };
    // A single bucket forces every distinct variable to collide.
    let mut requests = consumers(&d);
    let mut proof = compact(a, &requests, 1, true);
    assert!(check(a, &requests, &proof, 1).is_some());
    assert_eq!(proof.roots[0], proof.roots[4]);
    assert_ne!(proof.roots[0], proof.roots[3]);
    assert_eq!(proof.roots[2], SAME);
    // Claim the earlier row's destination too, so checking the output alone
    // would accept the altered first binding.
    requests[1].dst = p;
    proof.roots[1] = proof.roots[0];
    assert!(check(a, &requests, &proof, 1).is_none());
}

fn main() {
    regression();
    // @READER@
    println!("exports={} hits={hits}", exports.len());
    bench(b.finish());
}
