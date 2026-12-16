//! Check simultaneous signed adjustments against the same clipped label
//! as DecisionInterface.lean. Compile with rustc --edition=2021 -O
//! -C overflow-checks=yes. Pass the private refine_head capture on stdin.
use std::io::{BufReader, Read};
const SCALE: i64 = 1 << 43;
const VOCAB: usize = 248320;
const BUDGETS: [i64; 12] = [
    0,
    1 << 39,
    1 << 40,
    1 << 41,
    1 << 42,
    1 << 43,
    1 << 44,
    1 << 45,
    1 << 46,
    1 << 47,
    1 << 48,
    1 << 49,
];

fn best(z: &[i64]) -> usize {
    (0..z.len())
        .max_by_key(|&j| (z[j], std::cmp::Reverse(j)))
        .unwrap()
}
struct Label {
    best: usize,
    live: Vec<(usize, i64)>,
}
impl Label {
    fn compile(z: &[i64], budget: i64) -> Self {
        let c = best(z);
        let mut live = vec![];
        for (j, &v) in z.iter().enumerate() {
            let d = z[c] - v + i64::from(j > c);
            if d <= budget {
                live.push((j, d))
            }
        }
        Self { best: c, live }
    }
    fn query(&self, a: &[i64]) -> usize {
        self.live
            .iter()
            .max_by_key(|&&(j, d)| (a[j] - d + i64::from(j > self.best), std::cmp::Reverse(j)))
            .unwrap()
            .0
    }
}
fn agrees(z: &[i64], a: &[i64], b: i64, label: &Label) -> usize {
    assert!(a.iter().max().unwrap() - a.iter().min().unwrap() <= b);
    let choice = best(&z.iter().zip(a).map(|(v, e)| v + e).collect::<Vec<_>>());
    assert_eq!(label.query(a), choice);
    choice
}
fn main() {
    // Three mutually exclusive feasible plans of different integer cost.
    // One unit of demand, route 0/1/2 has fixed cost; discounts may be
    // negative. The same writer/reader handles negative costs as scores.
    let mut tests = 0;
    for code in 0..125 {
        let z = [-(code % 5), -(code / 5 % 5), -(code / 25)];
        let label = Label::compile(&z, 4);
        for edit in 0..125 {
            let a = [edit % 5 - 2, edit / 5 % 5 - 2, edit / 25 - 2];
            agrees(&z, &a, 4, &label);
            tests += 1;
        }
    }
    // Removing the winner from the feasible set is outside the theorem.
    let z = [0, -2, -3];
    let other = [0, -3, -2];
    assert_eq!(Label::compile(&z, 1).live, Label::compile(&other, 1).live);
    assert_ne!(best(&z[1..]), best(&other[1..]));
    let mut rx = BufReader::new(std::io::stdin());
    let mut buf = vec![0; 8 + 5120 * 2 + VOCAB * 4];
    let mut totals = [0; 12];
    let mut changes = [0; 12];
    let mut seed = 72348927u64;
    for _ in 0..72 {
        rx.read_exact(&mut buf).unwrap();
        let id = u32::from_le_bytes(buf[..4].try_into().unwrap()) as usize;
        let z: Vec<_> = buf[8 + 5120 * 2..]
            .chunks_exact(4)
            .map(|v| {
                let y = f32::from_le_bytes(v.try_into().unwrap()) as f64;
                let tick = (y * SCALE as f64) as i64;
                assert_eq!(tick as f64 / SCALE as f64, y);
                tick
            })
            .collect();
        assert_eq!(id, best(&z));
        for (k, &b) in BUDGETS.iter().enumerate() {
            let label = Label::compile(&z, b);
            totals[k] += label.live.len() - 1;
            let a: Vec<_> = (0..VOCAB)
                .map(|_| {
                    seed = seed
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    ((seed >> 1) as i64) % (b + 1) - b / 2
                })
                .collect();
            changes[k] += usize::from(agrees(&z, &a, b, &label) != id);
            // Closest adverse corner for the original winner.
            let mut a = vec![b / 2; VOCAB];
            a[id] = -b / 2;
            assert_eq!(agrees(&z, &a, b, &label) != id, label.live.len() > 1);
        }
    }
    assert_eq!(rx.read(&mut [0]).unwrap(), 0);
    println!("{{\"ticks_per_logit\":{SCALE},\"fixed_route_tests\":{tests},\"full_queries\":1728,\"spread_ticks\":{BUDGETS:?},\"challengers\":{totals:?},\"seeded_changed\":{changes:?},\"deletion_breaks\":true}}");
}
