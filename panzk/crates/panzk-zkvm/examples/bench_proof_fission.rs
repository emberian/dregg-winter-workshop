// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders on one pool proved as lanes of one book, beside a swap proved as a run of sBPF.
//!
//! `DSIG_THREADS=n bench_proof_fission [orders|clmm|lob|run|settle] [repeats]`, Everyday80 and Standard128. Each on its own:
//! * `orders`: a proof of 64, 256 and 1,024 orders, 0, 965 and 1,000 in a thousand of which ask more than the pool pays;
//! * `clmm`: a proof of 1,024 orders on a concentrated pool of nine ticks, 0, 900 and 1,000 in a thousand of which ask more than the pool
//!   pays, and a tenth of which reach past a tick, filled or not;
//! * `lob`: a proof of 1,024 operations on an order book of eight standing quotes: a quarter are makers' (new quotes and cancellations),
//!   the others takers' orders, of which 0, 900 and 1,000 in a thousand ask more than they are paid and a tenth go past a quote;
//! * `run`: a proof of the AMM swap workload of `sbpf_zk_exec` at about 2,000, 15,000 and 45,000 instructions. It has no
//!   invocation and no proof of the accounts' places in a ledger, which a swap by a deployed program needs besides;
//! * `settle`: the step book's proof of the transaction that holds the pool's leg and one leg an order.

use std::time::Instant;

use dsig_binfield::{BinZkProfile, Destination};
use panzk_zkvm::sbpf_zk_exec::{SBPF_MM_INPUT_START, SbpfVersion, build_defi_amm_token2022_swap_workload, prove_sbpf_shard_zk, trace_sbpf_shard, verify_sbpf_shard_zk};
use panzk_zkvm::sem_vm::SemHidingPolicy;
use panzk_zkvm::solana_squared::fission::{self, Ask, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::fission_clmm::{self, ClmmKey, ClmmOrder, ClmmPool, Tick};
use panzk_zkvm::solana_squared::fission_lob::{self, Answer, LobKey, LobOp, Orderbook, Quote, SCALE};
use panzk_zkvm::solana_squared::step::{Auth, Batch, LIMIT, Ledger, Moves, Root, StepLeg, Transaction, verify_batch_zk, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount};

const PROFILES: [BinZkProfile; 2] = [BinZkProfile::Everyday80, BinZkProfile::Standard128];
const KEY: PoolKey = PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: 7 };
const POOL: Pool = Pool { lamports: 1_000_000_007, tokens: 3_000_000_019, fees: 11, withheld: 5 };

fn asks(n: u64, probes: u64) -> Vec<Ask> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let least = if i * 1_000 / n >= 1_000 - probes { LIMIT } else { 1 };
            Ask { sell: x >> 40 & 1 == 1, amount: 1_000 + (x >> 44) % 900_000, least }
        })
        .collect()
}

/// The median of `n` times of `f` in milliseconds, and its last value.
fn timed<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut last = None;
    let mut ms: Vec<f64> = (0..n)
        .map(|_| {
            let t = Instant::now();
            last = Some(f());
            t.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    ms.sort_by(f64::total_cmp);
    (ms[n / 2], last.expect("a run"))
}

fn orders(repeats: usize) {
    println!("orders | asking too much | profile | witness bits/order | table bits | prove ms | ms/order | verify ms | bytes | bytes/order | replay us");
    for profile in PROFILES {
        for (n, probes) in [(64, 0), (64, 965), (256, 0), (256, 965), (256, 1_000), (1_024, 0), (1_024, 965)] {
            let l = asks(n, probes);
            let (_, exec) = fission::run(&KEY, &POOL, &l).expect("orders");
            let shape = fission::book().zk_opening_shape(&exec, &SemHidingPolicy::new(profile, Destination::Offchain)).expect("a shape");
            let (prove, (o, leg)) = timed(repeats, || fission::prove(&KEY, &POOL, &l, profile, [9; 32]).expect("a proof"));
            let (verify, ()) = timed(repeats, || leg.verify(&POOL.commitment(), &o.after.commitment(), &o.gained, profile).expect("accepted"));
            // What a receiver that has the orders could do instead.
            let (replay, _) = timed(repeats, || std::hint::black_box(fission::replay(&KEY, &POOL, std::hint::black_box(&l))));
            let bytes = leg.proof.to_bytes().len();
            let k = n as f64;
            println!(
                "{n} | {}/1000 | {profile:?} | {:.0} | {} | {prove:.1} | {:.3} | {verify:.1} | {bytes} | {:.0} | {:.1}",
                probes, shape.data_words as f64 * 64.0 / k, shape.caller_words * 64, prove / k, bytes as f64 / k, replay * 1e3
            );
        }
    }
}

/// Nine ticks a hundredth of the price apart, with less liquidity the further from a price of one.
fn clmm_pool() -> ClmmPool {
    let one = 1u128 << 64;
    let net = [1_000_000_000_000i64, 2_000_000_000_000, 3_000_000_000_000, 4_000_000_000_000, -500_000_000_000, -3_500_000_000_000, -3_000_000_000_000, -2_000_000_000_000, -1_000_000_000_000];
    let ticks = net.iter().zip(0u128..).map(|(&net, i)| Tick { sqrt_price: one + i * (one / 200) - 4 * (one / 200), net }).collect();
    let reserves = Pool { lamports: 1_000_000_000_007, tokens: 1_000_000_000_019, fees: 11, withheld: 5 };
    ClmmPool { reserves, sqrt_price: one + 12_345_678_901, liquidity: 9_500_000_000_000, tick: 4, ticks }
}

/// `n` orders; of 1,000, `probes` ask more than the pool pays and 100 are large enough to reach past a tick.
fn clmm_orders(n: u64, probes: u64) -> Vec<ClmmOrder> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let least = if (x >> 20) % 1_000 < probes { LIMIT } else { 1 };
            let amount = if (x >> 8) % 10 == 0 { 50_000_000_000 + (x >> 34) } else { 1_000 + (x >> 44) % 900_000 };
            ClmmOrder { ask: Ask { sell: x >> 40 & 1 == 1, amount, least }, limit: None }
        })
        .collect()
}

fn clmm(repeats: usize) {
    let (key, pool) = (ClmmKey { terms: KEY.terms, asset: KEY.asset }, clmm_pool());
    println!("orders | asking too much | filled | lanes | profile | witness bits/lane | table bits | prove ms | ms/order | verify ms | bytes | replay us");
    for profile in PROFILES {
        for (n, probes) in [(1_024, 0), (1_024, 900), (1_024, 1_000)] {
            let l = clmm_orders(n, probes);
            let (_, exec) = fission_clmm::run(&key, &pool, &l).expect("orders");
            let shape = fission_clmm::book().zk_opening_shape(&exec, &SemHidingPolicy::new(profile, Destination::Offchain)).expect("a shape");
            let (prove, (o, leg)) = timed(repeats, || fission_clmm::prove(&key, &pool, &l, profile, [9; 32]).expect("a proof"));
            let (verify, ()) = timed(repeats, || leg.verify(&pool.commitment(), &o.after.commitment(), &o.gained, profile).expect("accepted"));
            let (replay, _) = timed(repeats, || std::hint::black_box(fission_clmm::replay(&key, &pool, std::hint::black_box(&l))));
            let filled = o.paid.iter().filter(|p| **p != 0).count();
            println!(
                "{n} | {probes}/1000 | {filled} | {} | {profile:?} | {:.0} | {} | {prove:.1} | {:.3} | {verify:.1} | {} | {:.1}",
                o.steps, shape.data_words as f64 * 64.0 / o.steps as f64, shape.caller_words * 64, prove / n as f64, leg.proof.to_bytes().len(), replay * 1e3
            );
        }
    }
}

fn lob_quote(maker: u64, slot: u64, ask: bool, off: u64, qty: u64) -> LobOp {
    LobOp::Quote { maker, quote: Quote { slot, ask, price: if ask { 3 * SCALE + off } else { 3 * SCALE - off }, qty } }
}

/// `n` operations on a book of four asks and four bids; of 1,000 orders `probes` ask more than they are paid.
fn lob_ops(n: u64, probes: u64) -> Vec<LobOp> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let r = |at: u32, m: u64| (x >> at) % m;
            let slot = r(8, 8);
            if r(20, 4) == 0 {
                return lob_quote(slot % 4 + 1, slot, slot < 4, 1_000 + r(30, 8_000), if r(44, 8) == 0 { 0 } else { 20_000_000 + r(33, 1_000_000) });
            }
            let amount = if r(26, 10) == 0 { 25_000_000 + r(30, 9_000_000) } else { 1_000 + r(33, 900_000) };
            Ask { sell: r(40, 2) == 1, amount, least: if r(24, 1_000) < probes { LIMIT } else { 1 } }.into()
        })
        .collect()
}

fn lob(repeats: usize) {
    let key = LobKey { terms: KEY.terms, asset: KEY.asset, makers: (1..5).map(|i| [i; 50]).collect() };
    let standing: Vec<LobOp> = (0..8).map(|i| lob_quote(i % 4 + 1, i, i < 4, 1_000 * (i % 4 + 1), 20_000_000)).collect();
    let (book, _) = fission_lob::replay(&key, &Orderbook::EMPTY, &standing).expect("quotes");
    println!("operations | asking too much | orders filled | quotes taken | lanes | profile | witness bits/lane | table bits | prove ms | ms/operation | verify ms | bytes | replay us");
    for profile in PROFILES {
        for (n, probes) in [(1_024, 0), (1_024, 900), (1_024, 1_000)] {
            let l = lob_ops(n, probes);
            let (_, exec) = fission_lob::run(&key, &book, &l).expect("operations");
            let shape = fission_lob::book().zk_opening_shape(&exec, &SemHidingPolicy::new(profile, Destination::Offchain)).expect("a shape");
            let (prove, (o, leg)) = timed(repeats, || fission_lob::prove(&key, &book, &l, profile, [9; 32]).expect("a proof"));
            let (verify, ()) = timed(repeats, || leg.verify(&book.commitment(), &o.after.commitment(), &o.gained, profile).expect("accepted"));
            let (replay, _) = timed(repeats, || std::hint::black_box(fission_lob::replay(&key, &book, std::hint::black_box(&l))));
            let count = |f: &dyn Fn(&Answer) -> bool| o.answers.iter().filter(|a| f(a)).count();
            println!(
                "{n} | {probes}/1000 | {} | {} | {} | {profile:?} | {:.0} | {} | {prove:.1} | {:.3} | {verify:.1} | {} | {:.1}",
                count(&|a| matches!(a, Answer::Paid(p) if *p != 0)), count(&|a| matches!(a, Answer::Moved(m) if *m != [0, 0])), o.steps,
                shape.data_words as f64 * 64.0 / o.steps as f64, shape.caller_words * 64, prove / n as f64, leg.proof.to_bytes().len(), replay * 1e3
            );
        }
    }
}

fn run(repeats: usize) {
    println!("sBPF instructions | profile | prove ms | verify ms | bytes");
    for profile in PROFILES {
        for ticks in [19, 135, 410] {
            let input = build_defi_amm_token2022_swap_workload(SbpfVersion::V3, 0, SBPF_MM_INPUT_START, ticks, 1_000, 100, 50_000, 1);
            let units = trace_sbpf_shard(&input).expect("a trace").cu_used;
            let (prove, proof) = timed(repeats, || prove_sbpf_shard_zk(&input, profile, [8; 32]).expect("a proof").0);
            let (verify, _) = timed(repeats, || verify_sbpf_shard_zk(&proof.public_io, &proof, profile).expect("accepted"));
            println!("{units} | {profile:?} | {prove:.1} | {verify:.1} | {}", proof.proof_byte_len());
        }
    }
}

fn settle(repeats: usize) {
    println!("orders | profile | prove ms | ms/order | verify ms | bytes");
    let place = |i: u64| -> Root { [i + 1, 0, 0, 0] };
    for (profile, n) in PROFILES.into_iter().flat_map(|p| [(p, 16u64), (p, 64)]) {
        let account = |vk: Root, com: &Root, tokens: u64| {
            let port = vec![(NATIVE, 0), (KEY.asset, tokens as i128)];
            Account::Vk(VkAccount { vk: wide(&vk), floor: None, commitment: wide(com), port, nonce: 0 })
        };
        let mut accounts: Vec<_> = (0..n).map(|i| (place(i), account([9; 4], &[1; 4], 2_000_000))).collect();
        accounts.push((place(n), account([8; 4], &POOL.commitment(), POOL.tokens + POOL.withheld)));
        let empty = Ledger::genesis(accounts, &[]).expect("a ledger");
        let mut b = Batch::new([1; 4], &empty);
        (0..n).for_each(|i| b.deposit(place(i), 2_000_000).expect("a deposit"));
        b.deposit(place(n), POOL.lamports + POOL.fees).expect("a deposit");
        let funded = b.ledger().clone();
        let l = asks(n, 965);
        let (o, _) = fission::run(&KEY, &POOL, &l).expect("orders");
        let leg = |i, commitment, m: [i64; 2]| StepLeg {
            key: place(i),
            commitment,
            moves: Moves { lamports: m[0], asset: KEY.asset, amount: m[1] },
            auth: Auth::Claimed,
        };
        let mut legs: Vec<_> = l
            .iter()
            .zip(&o.paid)
            .zip(0..)
            .map(|((a, &p), i)| {
                let (amount, p) = (a.amount as i64, p as i64);
                leg(i, [1; 4], if p == 0 { [0, 0] } else if a.sell { [p, -amount] } else { [-amount, p] })
            })
            .collect();
        legs.push(leg(n, o.after.commitment(), o.gained));
        let t = Transaction { salt: [1; 4], legs, ..Default::default() };
        let (prove, (z, _)) = timed(repeats, || {
            let mut b = Batch::new([1; 4], &funded);
            b.transaction(&t).expect("a transaction");
            b.prove(profile, [7; 32]).expect("a proof")
        });
        let (verify, ()) = timed(repeats, || verify_batch_zk(&[1; 4], &funded.root(), &[], &[], profile, &z).expect("accepted"));
        println!("{n} | {profile:?} | {prove:.1} | {:.2} | {verify:.1} | {}", prove / n as f64, z.proof.to_bytes().len());
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let what = args.next().unwrap_or_else(|| "orders".into());
    let repeats = args.next().map_or(5, |n| n.parse().expect("a number"));
    println!("# {} threads, medians of {repeats}", dsig_field::par::threads());
    match &what[..] {
        "orders" => orders(repeats),
        "clmm" => clmm(repeats),
        "lob" => lob(repeats),
        "run" => run(repeats),
        "settle" => settle(repeats),
        w => panic!("no part {w}"),
    }
}
