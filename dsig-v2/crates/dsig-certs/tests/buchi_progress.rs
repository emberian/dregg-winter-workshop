//! `buchi_progress`: packed-word Jurdziński progress-measure liveness (`□◇ F`),
//! synthesizer, checker, and pinned HVZK proof tests + regression rejection tests.

use dsig_certs::buchi_progress::*;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;

#[test]
fn fair_liveness_loop_accepted_and_verified() {
    let c = BuchiProgressCircuit::v16_e32_r64();
    // 4-state fair request/response loop: 0 -> 1 -> 2 -> 3 (accepting) -> 0, plus a trap 1 -> 4 -> 4 (non-accepting).
    // Even owns 1 so she steers away from the trap 4 toward accepting state 3.
    let game = BuchiGame {
        num_vertices: 5,
        owner: vec![Player::Odd, Player::Even, Player::Odd, Player::Even, Player::Even],
        accepting: vec![false, false, false, true, false],
        edges: vec![(0, 1), (1, 2), (1, 4), (2, 3), (3, 0), (4, 4)],
        start: 0,
    };
    let wit = c.synthesize(&game).expect("Eve wins by avoiding trap 4");
    assert!(check_buchi_progress(&game, &wit, c.rank_bound()));
    assert!(wit.win[0] && wit.win[1] && wit.win[2] && wit.win[3]);
    assert!(!wit.win[4], "trap vertex 4 is losing");
    assert_eq!(wit.next[1], 2);

    let mut rng = XofRng::from_seed([77; 32]);
    let proof = c.prove(&game, &wit, &mut rng);
    c.verify(&game, &proof).expect("fair liveness proof verifies");
    let mut invalid = game.clone();
    invalid.start = invalid.num_vertices;
    assert_eq!(c.verify(&invalid, &proof), Err(ZkVerifyError::Shape));
}

#[test]
fn regression_unavoidable_non_accepting_self_loop_rejected() {
    let c = BuchiProgressCircuit::v16_e32_r64();
    // Unavoidable non-accepting self-loop at v0 = 0.
    let odd_loop = BuchiGame {
        num_vertices: 2,
        owner: vec![Player::Even, Player::Even],
        accepting: vec![false, true],
        edges: vec![(0, 0), (1, 1)],
        start: 0,
    };
    assert!(c.synthesize(&odd_loop).is_none(), "synthesizer rejects non-accepting self-loop");

    let mut rng = XofRng::from_seed([88; 32]);

    // Forgery 1: claim win[0] = true with equal rank (non-strict progress violates `bb_even_dec`).
    let forged_eq = BuchiWitness { win: vec![true, true], rank: vec![5, 0], next: vec![0, 1] };
    assert!(!check_buchi_progress(&odd_loop, &forged_eq, c.rank_bound()));
    let proof_eq = c.prove(&odd_loop, &forged_eq, &mut rng);
    assert!(
        matches!(c.verify(&odd_loop, &proof_eq), Err(ZkVerifyError::ChannelBalance)),
        "non-strict self-loop rank fails beforeBound channel balance"
    );

    // Forgery 2: invent an illegal edge 0 -> 1 to escape to the accepting vertex.
    let forged_edge = BuchiWitness { win: vec![true, true], rank: vec![1, 0], next: vec![1, 1] };
    assert!(!check_buchi_progress(&odd_loop, &forged_edge, c.rank_bound()));
    let proof_edge = c.prove(&odd_loop, &forged_edge, &mut rng);
    assert!(
        matches!(c.verify(&odd_loop, &proof_edge), Err(ZkVerifyError::ChannelBalance)),
        "illegal edge fails pull_eve_edge channel balance"
    );

    // Forgery 3: mark v0 as losing (`win[0] = false`) while claiming start is winning.
    let forged_start = BuchiWitness { win: vec![false, true], rank: vec![0, 0], next: vec![0, 1] };
    let proof_start = c.prove(&odd_loop, &forged_start, &mut rng);
    assert!(
        matches!(c.verify(&odd_loop, &proof_start), Err(ZkVerifyError::ChannelBalance)),
        "losing start vertex fails pull_start channel balance"
    );
}

#[test]
fn regression_adversarial_odd_branch_to_non_accepting_cycle_rejected() {
    let c = BuchiProgressCircuit::v16_e32_r64();
    // Odd owns vertex 0 and can either go to accepting 1 or self-loop at 0!
    // Even cannot force liveness because Odd can stay at 0 forever.
    let adversarial = BuchiGame {
        num_vertices: 2,
        owner: vec![Player::Odd, Player::Even],
        accepting: vec![false, true],
        edges: vec![(0, 1), (0, 0), (1, 0)],
        start: 0,
    };
    assert!(c.synthesize(&adversarial).is_none(), "Odd can force non-accepting self-loop");

    let mut rng = XofRng::from_seed([99; 32]);
    let forged = BuchiWitness { win: vec![true, true], rank: vec![2, 0], next: vec![1, 0] };
    let proof = c.prove(&adversarial, &forged, &mut rng);
    assert!(
        matches!(c.verify(&adversarial, &proof), Err(ZkVerifyError::ChannelBalance)),
        "Odd edge (0, 0) fails bb_odd_dec strict decrease"
    );

    // Removing Odd's self-loop (0, 0) makes the game fair (every path visits accepting 1 every 2 steps).
    let fair = BuchiGame {
        num_vertices: 2,
        owner: vec![Player::Odd, Player::Even],
        accepting: vec![false, true],
        edges: vec![(0, 1), (1, 0)],
        start: 0,
    };
    let wit = c.synthesize(&fair).expect("fair alternating game is winning");
    let proof = c.prove(&fair, &wit, &mut rng);
    c.verify(&fair, &proof).expect("fair game verifies");
}
