// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

const P: BinZkProfile = BinZkProfile::Everyday80;
const THREE: Committee = Committee { threshold: 2, seats: 3 };
const FIVE: Committee = Committee { threshold: 3, seats: 5 };
const GRID: Shape = Shape { periods: 4, buses: 3 };
const ASSET: Hash = [9; 32];

fn rng(n: u8) -> XofRng {
    XofRng::from_seed([n; 32])
}

fn any(bus: u16, periods: u16) -> Plant {
    let limits = Limits { minimum: 1, capacity: 4, up: 4, down: 4 };
    Plant::limited(bus, 0, limits, (1 << periods) - 1, [4, 8, 15, 22])
}

fn payee(n: u8) -> Payee {
    Payee { owner: [n; 32], salt: [n; 24] }
}

/// Four periods and three buses: one provider at each bus, and a second one at the last.
fn grid() -> (Market, Vec<(Plant, [u8; 4])>) {
    let demand = vec![1, 0, 2, 0, 3, 4, 2, 0, 5, 1, 1, 0];
    let prices = vec![5, 5, 5, 5, 7, 5, 5, 5, 6, 5, 5, 5];
    let plants = vec![(any(0, 4), [1, 0, 2, 1]), (any(1, 4), [0, 3, 0, 1]), (any(2, 4), [1, 3, 4, 0]), (any(2, 4), [1, 1, 1, 0])];
    (Market { shape: GRID, epoch: [4, 7], prices, demand, epsilon: 60, asset: ASSET }, plants)
}

struct Dealt {
    m: Market,
    committee: Committee,
    plants: Vec<Digest>,
    plans: Vec<PlanCertificate>,
    notes: Vec<DrgPool5Note>,
    custodians: Vec<Custodian>,
}

fn deal(m: Market, committee: Committee, who: &[(Plant, [u8; 4])], r: &mut XofRng) -> Dealt {
    let custodians = (0..committee.seats).map(|s| Custodian::new(s, committee, m.shape).unwrap()).collect();
    let mut d = Dealt { m, committee, plants: vec![], plans: vec![], notes: vec![], custodians };
    for (i, (plant, plan)) in who.iter().enumerate() {
        let (p, sealed) = Provider::enroll(d.m.shape, d.m.epoch, i, plant.clone(), r).unwrap();
        let (c, packets, note) = p.certify(&d.m, committee, Some(plan), payee(i as u8 + 1), P, r).unwrap();
        d.custodians.iter_mut().zip(packets).for_each(|(k, p)| k.ingest(&c, p).unwrap());
        d.plants.push(sealed);
        d.plans.push(c);
        d.notes.push(note);
    }
    d
}

impl Dealt {
    /// Every answer of these seats.
    fn answers(&self, seats: &[usize], r: &mut XofRng) -> Vec<(usize, PieceSum)> {
        seats.iter().flat_map(|s| self.custodians[*s].holds().into_iter().map(|a| (*s, a)).collect::<Vec<_>>())
            .map(|(s, a)| (a, self.custodians[s].answer(&self.m, &self.plans, a, P, r).unwrap())).collect()
    }
    fn verify(&self, b: &Balance) -> Result<(), Error> {
        verify(&self.m, self.committee, &self.plants, &self.plans, b, P)
    }
}

#[test]
fn a_grid_of_four_periods_and_three_buses_is_dispatched() {
    let mut r = rng(1);
    let (m, who) = grid();
    let d = deal(m, THREE, &who, &mut r);
    let b = collect(&d.m, THREE, &d.plans, d.answers(&[0, 1], &mut r), P).unwrap();
    d.verify(&b).unwrap();
    // The notes are worth what the demand is, at the prices.
    let revenue: u64 = d.m.prices.iter().zip(&d.m.demand).map(|(p, q)| u64::from(*p) * u64::from(*q)).sum();
    assert_eq!(d.notes.iter().map(|n| n.amount).sum::<u64>(), revenue);
    assert!(d.notes.iter().zip(&d.plans).all(|(n, c)| n.commitment() == c.cm));
    // Another demand, a tighter bound, another epoch, another plant's seal, and providers in another order.
    let mut other = d.m.clone();
    other.demand[2] += 1;
    assert!(verify(&other, THREE, &d.plants, &d.plans, &b, P).is_err());
    let over = gap(&d.m, &b).unwrap();
    assert!(over > 0);
    let tight = Market { epsilon: over as u32 - 1, ..d.m.clone() };
    assert!(verify(&tight, THREE, &d.plants, &d.plans, &b, P).is_err());
    assert!(verify(&Market { epoch: [4, 8], ..d.m.clone() }, THREE, &d.plants, &d.plans, &b, P).is_err());
    let mut plants = d.plants.clone();
    plants[1] = plants[0];
    assert!(verify(&d.m, THREE, &plants, &d.plans, &b, P).is_err());
    let (mut plants, mut plans) = (d.plants.clone(), d.plans.clone());
    plants.swap(0, 1);
    plans.swap(0, 1);
    assert!(verify(&d.m, THREE, &plants, &plans, &b, P).is_err());
}

/// Lean `any_t_custodians_clear`: every set of three of five is enough, and none of two.
#[test]
fn any_three_of_five_custodians_are_enough() {
    let mut r = rng(2);
    let (m, who) = grid();
    let d = deal(m, FIVE, &who, &mut r);
    let all: Vec<_> = (0..5).map(|s| d.answers(&[s], &mut r)).collect();
    let mut sets = 0;
    for present in 0u32..32 {
        let answers = (0..5).filter(|s| present >> s & 1 == 1).flat_map(|s| all[s].clone());
        let got = collect(&d.m, FIVE, &d.plans, answers, P);
        if present.count_ones() >= 3 {
            d.verify(&got.unwrap()).unwrap();
            sets += 1;
        } else {
            assert_eq!(got.err(), Some(Error::Share));
        }
    }
    assert_eq!(sets, 16);
}

#[test]
fn a_wrong_sum_is_in_nobodys_way() {
    let mut r = rng(3);
    let (m, who) = grid();
    let d = deal(m, FIVE, &who, &mut r);
    // Two of the five send sums that are off by one, with the proofs of the true ones, and sums of other pieces. They come first.
    let mut answers = d.answers(&[0, 1], &mut r);
    let other = answers[0].1.clone();
    for (i, (_, s)) in answers.iter_mut().enumerate() {
        if i % 2 == 0 { s.total[i % 5] = s.total[i % 5].wrapping_add(1) } else { *s = other.clone() }
    }
    let first = answers[0].clone();
    assert!(verify_sum(&d.m, FIVE, &d.plans, first.0, &first.1, P).is_err());
    assert!(collect(&d.m, FIVE, &d.plans, answers.clone(), P).is_err());
    answers.extend(d.answers(&[2, 3, 4], &mut r));
    d.verify(&collect(&d.m, FIVE, &d.plans, answers, P).unwrap()).unwrap();
}

#[test]
fn a_packet_that_is_not_of_the_digests_is_seen_when_it_comes() {
    let mut r = rng(4);
    let (m, who) = grid();
    let (p, _) = Provider::enroll(m.shape, m.epoch, 0, who[0].0.clone(), &mut r).unwrap();
    let (c, packets, _) = p.certify(&m, THREE, None, payee(1), P, &mut r).unwrap();
    let mut k = Custodian::new(1, THREE, m.shape).unwrap();
    assert_eq!(k.holds(), [0, 2]);
    assert_eq!(k.ingest(&c, packets[0].clone()), Err(Error::Share), "another seat's");
    let mut wrong = packets[1].clone();
    wrong.0[1].values[3] ^= 1;
    assert_eq!(k.ingest(&c, wrong), Err(Error::Share));
    k.ingest(&c, packets[1].clone()).unwrap();
}

/// Lean `fewer_see_nothing`: for the pieces that two of five hold of one plan there is a deal of another plan with the same ones, and what differs is one piece that both lack.
#[test]
fn fewer_custodians_hold_the_same_of_another_plan() {
    let mut r = rng(5);
    let (m, _) = grid();
    let (p, _) = Provider::enroll(m.shape, m.epoch, 0, any(2, 4), &mut r).unwrap();
    let deal = |plan: [u8; 4]| p.certify(&m, FIVE, Some(&plan), payee(1), P, &mut rng(6)).unwrap().1;
    let (one, two) = (deal([1, 3, 4, 0]), deal([0, 0, 1, 4]));
    let sets = FIVE.pieces();
    assert_eq!(sets.len(), 10);
    // The pieces after the first are drawn before the plan is looked at; the first one is what is left of it.
    assert_eq!(sets[0], [0, 1]);
    for seat in [0, 1] {
        assert_eq!(one[seat], two[seat]);
    }
    for seat in 2..5 {
        assert_ne!(one[seat], two[seat]);
    }
    // And every pair lacks one and the same piece.
    for a in 0..5u8 {
        for b in 0..a {
            assert!(sets.iter().any(|s| s.contains(&a) && s.contains(&b)));
        }
    }
}

#[test]
fn a_proof_is_of_one_shape_and_one_committee() {
    let mut r = rng(7);
    let demand = vec![1, 0, 0, 1, 1, 0];
    let small = Market { shape: Shape { periods: 3, buses: 2 }, epoch: [1, 2], prices: vec![5; 6], demand, epsilon: 40, asset: ASSET };
    let mut plants = vec![];
    let mut plans = vec![];
    let mut custodians: Vec<_> = (0..3).map(|s| Custodian::new(s, THREE, small.shape).unwrap()).collect();
    for (i, plan) in [[1, 0, 1], [0, 1, 0]].iter().enumerate() {
        let (p, sealed) = Provider::enroll(small.shape, small.epoch, i, any(i as u16, 3), &mut r).unwrap();
        let (c, packets, _) = p.certify(&small, THREE, Some(plan), payee(1), P, &mut r).unwrap();
        custodians.iter_mut().zip(packets).for_each(|(k, p)| k.ingest(&c, p).unwrap());
        plants.push(sealed);
        plans.push(c);
    }
    let answers: Vec<_> = custodians.iter().flat_map(|k| k.holds().into_iter().map(|a| (a, k.answer(&small, &plans, a, P, &mut rng(8)).unwrap())).collect::<Vec<_>>()).collect();
    let b = collect(&small, THREE, &plans, answers, P).unwrap();
    verify(&small, THREE, &plants, &plans, &b, P).unwrap();
    // The same numbers as four periods of three buses, and the same dispatch for five custodians.
    let grown = Market { shape: GRID, prices: vec![5; 12], demand: [&small.demand[..], &[0; 6]].concat(), ..small.clone() };
    assert!(verify(&grown, THREE, &plants, &plans, &b, P).is_err());
    assert!(verify(&small, FIVE, &plants, &plans, &b, P).is_err());
    assert_eq!(verify(&Market { shape: Shape { periods: 5, buses: 2 }, ..small }, THREE, &plants, &plans, &b, P), Err(Error::Shape));
}

#[test]
fn a_day_of_three_buses_and_five_providers() {
    let mut r = rng(9);
    let shape = Shape { periods: 24, buses: 3 };
    let limits = Limits { minimum: 1, capacity: 4, up: 2, down: 2 };
    let there = (1 << 24) - 1;
    let plants: Vec<_> = (0..5u16).map(|i| Plant::limited(i % 3, 0, limits, if i == 4 { there & !(3 << 10) } else { there }, [30, 55 + i, 90, 130])).collect();
    // Each runs as it likes best at the prices, and the demand is what they do.
    let prices: Vec<u16> = (0..72).map(|k| 20 + (k * 7 % 40) as u16).collect();
    let mut m = Market { shape, epoch: [1, 1], prices, demand: vec![0; 72], epsilon: 0, asset: ASSET };
    for v in &plants {
        v.solve(&m).1.iter().enumerate().for_each(|(t, n)| m.demand[3 * t + usize::from(v.bus)] += u16::from(*n));
    }
    let (mut sealed, mut plans, mut k) = (vec![], vec![], [0, 2].map(|s| Custodian::new(s, THREE, shape).unwrap()));
    for (i, v) in plants.into_iter().enumerate() {
        let (p, d) = Provider::enroll(shape, m.epoch, i, v, &mut r).unwrap();
        let (c, packets, _) = p.certify(&m, THREE, None, payee(1), P, &mut r).unwrap();
        k[0].ingest(&c, packets[0].clone()).unwrap();
        k[1].ingest(&c, packets[2].clone()).unwrap();
        sealed.push(d);
        plans.push(c);
    }
    let answers: Vec<_> = k.iter().flat_map(|k| k.holds().into_iter().map(|a| (a, k.answer(&m, &plans, a, P, &mut rng(8)).unwrap())).collect::<Vec<_>>()).collect();
    let b = collect(&m, THREE, &plans, answers, P).unwrap();
    assert_eq!(gap(&m, &b), Ok(0));
    verify(&m, THREE, &sealed, &plans, &b, P).unwrap();
}

/// The table is the least that any plan costs, tried one by one.
#[test]
fn the_bound_is_the_least_of_all_plans() {
    let shape = Shape { periods: 3, buses: 1 };
    let m = Market { shape, epoch: [0, 0], prices: vec![30, 5, 41], demand: vec![0; 3], epsilon: 0, asset: ASSET };
    for (up, down, there) in [(1, 1, 7), (2, 1, 7), (4, 4, 5), (1, 2, 3), (1, 1, 6)] {
        for initial in 0..5 {
            let v = Plant::limited(0, initial, Limits { minimum: 2, capacity: 4, up, down }, there, [10, 25, 33, 60]);
            let (dp, plan) = v.solve(&m);
            let cost = |q: [u8; 3]| {
                let ok = (0..3).all(|t| v.step(t, if t == 0 { initial } else { q[t - 1] }, q[t]));
                ok.then(|| (0..3).map(|t| v.cost_of(q[t]) + SHIFT - u64::from(q[t]) * u64::from(m.prices[t])).sum::<u64>())
            };
            let all = (0..125u8).filter_map(|k| cost([k / 25, k / 5 % 5, k % 5])).min();
            match all {
                Some(least) => assert_eq!((dp[0][usize::from(initial)], cost(plan.try_into().unwrap())), (least, Some(least))),
                None => assert!(dp[0][usize::from(initial)] >= 1 << 32),
            }
        }
    }
}

/// The witness is the circuit's own: another plan, plant, or sum in its words does not satisfy it.
#[test]
fn the_circuits_take_no_other_witness() {
    let mut r = rng(10);
    let (m, _) = grid();
    let v = Plant::limited(2, 0, Limits { minimum: 1, capacity: 4, up: 1, down: 1 }, 15, [4, 8, 15, 22]);
    let salt = [1, 2, 3, 4];
    let circuit = plan_circuit(GRID, THREE).unwrap();
    let mut check = |v: &Plant, q: [u8; 4], lift: u64| {
        let (mut dp, _) = v.solve(&m);
        dp[0][0] += lift;
        let paid: u64 = (0..4).map(|t| u64::from(q[t]) * u64::from(m.price(t, v.bus))).sum();
        let spent: u64 = q.iter().map(|n| v.cost_of(*n) + SHIFT).sum();
        let over = spent - paid - dp[0][0];
        let mut values: Vec<u64> = q.iter().map(|n| u64::from(*n) << (12 * v.bus)).chain([over]).collect();
        values.resize(GRID.width(), 0);
        let one = |r: &mut XofRng, number| Piece { number, values: (0..GRID.width()).map(|_| r.next_u64()).collect(), salts: vec![[number as u64; 4]] };
        let mut pieces = vec![one(&mut r, 0), one(&mut r, 1), one(&mut r, 2)];
        for k in 0..GRID.width() {
            pieces[0].values[k] = values[k].wrapping_sub(pieces[1].values[k]).wrapping_sub(pieces[2].values[k]);
        }
        let note = DrgPool5Note::standard(ASSET, paid, [1; 32], [2; 24]);
        let plant = sealed(PLANT_TAG, &plant_words(m.epoch, 0, v, &salt)).1;
        let digests: Vec<_> = pieces.iter().map(|p| sealed(PIECE_TAG, &piece_words(&p.values, 0, &p.salts[0])).1).collect();
        let public = m.plan_words(0, &plant, &note.commitment(), &digests);
        let witness = [&public[..], &Trace::plan(&m, v, &salt, [4, 7, 0], &q, &dp, over, &note, &values, &pieces).0].concat();
        assert_eq!(witness.len(), circuit.num_words());
        circuit.check_witness(&public, &witness).is_ok()
    };
    assert!(check(&v, [1, 2, 1, 0], 0));
    assert!(!check(&v, [1, 3, 2, 1], 0), "a step of two");
    assert!(!check(&v, [1, 2, 1, 0], 1), "a bound that a plan beats");
}
