// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verdicts under private weights, with the circuit `emit-moe-private 4 32 32` writes.
use dreggference_moe_verify::private::*;
use dreggference_qwen_verify::claim::{evm_address, uint, Ruling, Withdrawal};

const NETWORK: Network = Network { experts: 4, features: 32, activations: 32 };

fn circuit() -> Circuit {
    Circuit::new(NETWORK, include_bytes!("../artifacts/private_4_32_32.slbc")).unwrap()
}

fn next(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

/// Blocks with any codes and scales between 2^-13 and 2^3.
fn blocks(n: usize, s: &mut u64) -> Vec<u8> {
    (0..n).flat_map(|_| {
        let mut b: Vec<u8> = (0..17).map(|_| next(s) as u8).collect();
        b[16] = 114 + (next(s) % 17) as u8;
        b
    }).collect()
}

fn random(seed: u64) -> Weights {
    let mut s = seed;
    let router = blocks(4, &mut s);
    Weights::new(NETWORK, &router, &(0..4).map(|_| blocks(33, &mut s)).collect::<Vec<_>>()).unwrap()
}

/// Rows of zeros but for `cells`: a row, a column and a code, scaled by 1.
fn sparse(rows: usize, cells: &[(usize, usize, u8)]) -> Vec<u8> {
    let mut b = [[0; 16].as_slice(), &[127]].concat().repeat(rows);
    cells.iter().for_each(|&(r, c, code)| b[17 * r + c / 2] |= code << (4 * (c % 2)));
    b
}

/// The policy of `screen::demonstration`: old recipients go to expert 0, which flags half the balance, new ones to expert 1, which
/// flags a tenth.
fn policy() -> Weights {
    const TWO: u8 = 4;
    let expert = |reading| sparse(33, &[(0, reading, TWO), (32, 0, TWO)]);
    Weights::new(NETWORK, &sparse(4, &[(0, 2, TWO), (1, 1, TWO)]), &[expert(5), expert(3), sparse(33, &[]), sparse(33, &[])]).unwrap()
}

/// The circuit computes what the plain run does: a trace with that verdict satisfies it, and with the other one nothing is proved.
#[test]
fn the_circuit_gives_the_verdict_of_the_weights() {
    let (c, mut taken, mut verdicts) = (circuit(), [0; 4], [0; 2]);
    for seed in 0..12 {
        let (w, mut s) = (random(seed), seed + 100);
        let x: Vec<bool> = (0..32).map(|_| next(&mut s) % 2 == 0).collect();
        let (expert, logit) = w.run(&x);
        taken[expert] += 1;
        verdicts[usize::from(logit > 0)] += 1;
        assert!(c.satisfied(&w, &[seed as u8; 32], &x, logit > 0).unwrap(), "seed {seed}");
        assert!(!c.satisfied(&w, &[seed as u8; 32], &x, logit <= 0).unwrap_or(false), "seed {seed}");
    }
    assert!(taken.iter().filter(|&&n| n > 0).count() >= 3 && verdicts.iter().all(|&n| n > 0), "{taken:?} {verdicts:?}");
}

/// Equal logits take the first expert.
#[test]
fn equal_experts_go_to_the_first() {
    let expert = |reading| sparse(33, &[(0, reading, 4), (32, 0, 4)]);
    let w = Weights::new(NETWORK, &sparse(4, &[(1, 0, 4), (2, 0, 4)]), &[expert(1), expert(2), expert(3), expert(4)]).unwrap();
    let x: Vec<bool> = (0..32).map(|i| i == 0 || i == 3).collect();
    assert_eq!(w.run(&x), (1, 0));
    assert!(circuit().satisfied(&w, &[1; 32], &x, false).unwrap());
}

fn withdrawal(id: u128, amount: u128, new: bool) -> Withdrawal {
    Withdrawal {
        chain: uint(11_155_111),
        gate: evm_address(&[0x5e; 20]),
        id: uint(id),
        recipient: evm_address(&[id as u8; 20]),
        amount,
        free_balance: 1_000,
        new_recipient: new,
    }
}

#[test]
fn a_private_screen_rules_and_its_evidence_is_for_one_withdrawal() {
    use Ruling::{Clean as C, Suspicious as S};
    let (w, salt) = (policy(), [42; 32]);
    let screen = PrivateScreen::new(circuit(), w.commitment(&salt));
    let (mut proving, mut checking) = (std::time::Duration::ZERO, std::time::Duration::ZERO);
    let mut made = Vec::new();
    for (i, (amount, new, want)) in [(99, true, C), (100, true, S), (499, false, C), (500, false, S)].into_iter().enumerate() {
        let q = withdrawal(i as u128, amount, new);
        let t = std::time::Instant::now();
        let (ruling, evidence) = screen.prove(&w, &salt, &q).unwrap();
        proving += t.elapsed();
        assert_eq!(ruling, want);
        let t = std::time::Instant::now();
        assert_eq!(screen.rule(&q, &evidence).unwrap(), want);
        checking += t.elapsed();
        made.push((q, evidence));
    }
    println!("{} rows, {} bytes, a proof in {:?}, a check in {:?}", circuit().rows(), made[0].1.len(), proving / 4, checking / 4);
    let (q, evidence) = &made[1];
    // The other ruling, another withdrawal with the same features, another commitment.
    let mut flipped = evidence.clone();
    flipped[0] ^= 1;
    assert!(screen.rule(q, &flipped).is_err());
    assert!(screen.rule(&withdrawal(9, 100, true), evidence).is_err());
    let other = PrivateScreen::new(circuit(), w.commitment(&[43; 32]));
    assert!(other.rule(q, evidence).is_err());
    assert!(other.prove(&w, &salt, q).is_err(), "the salt is part of the opening");
    // The proof is randomized: a second one of the same statement is another.
    let (_, again) = screen.prove(&w, &salt, q).unwrap();
    assert_ne!(&again, evidence);
}
