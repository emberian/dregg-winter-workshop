//! Registration, continuity and receipt portability for arbitrary word transitions.
//!
//! `cargo test --locked -j4 -p dsig-sheetpan --test transition -- --nocapture`
//! with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`: 15.9 s wall and 3.13 GiB peak RSS
//! on this Mac (2026-12-17), the two proving tests running side by side; each
//! block proves in 6.6 to 9.1 s and is about 526 KB.
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::{Lane, State, Transition, TransitionPorts};
use dsig_slab::word_ops::{WordLin, WordSystem};
use std::time::Instant;

const MIX: &[u8] = include_bytes!("../descriptors/transition_mixer.wprg");
const STORE: &[u8] = include_bytes!("../descriptors/transition_store.wprg");
const INITIAL: State = [1, 17, 23, 41];

fn mix([a, b, c, d]: State, message: u64) -> Lane {
    let mut lane = [0; 64];
    lane[..9].copy_from_slice(&[a, b, c, d, b, c, d, a ^ message ^ (b & c), message]);
    lane
}

#[test]
fn program_ports_and_batch_are_part_of_the_key() {
    let mixer = Transition::from_lean_wprg(MIX, 3).unwrap();
    let store = Transition::from_lean_wprg(STORE, 3).unwrap();
    let mut keys = std::collections::HashSet::from([mixer.key_digest()]);
    assert!(keys.insert(store.key_digest()));
    for lanes in [1, 2, 64] {
        assert!(keys.insert(Transition::from_lean_wprg(MIX, lanes).unwrap().key_digest()));
    }
    let mut ports = mixer.ports();
    ports.output.swap(0, 1);
    let rewired = Transition::new(WordSystem::from_lean_wprg_bytes(MIX).unwrap(), ports).unwrap();
    assert!(keys.insert(rewired.key_digest()));
    assert_eq!(
        mixer.key_digest(),
        Transition::from_lean_wprg(MIX, 3).unwrap().key_digest()
    );
}

#[test]
fn refuse_invalid_programs_and_discontinuous_valid_lanes() {
    for lanes in [0, 65] {
        assert!(Transition::from_lean_wprg(MIX, lanes).is_err());
    }
    let app = Transition::from_lean_wprg(MIX, 2).unwrap();
    let system = WordSystem::from_lean_wprg_bytes(MIX).unwrap();
    let ports = TransitionPorts {
        input: [0, 1, 2, 9],
        ..app.ports()
    };
    assert!(Transition::new(system.clone(), ports).is_err());
    let a = mix(INITIAL, 1);
    let b = mix(INITIAL, 2);
    assert!(system.eval_check(&a) && system.eval_check(&b));
    assert!(app.append(INITIAL, None, &[a, b], [1; 32]).is_err());
    assert!(app.append(INITIAL, None, &[a], [1; 32]).is_err());
    let mut invalid = mix([17, 23, 41, 17], 2);
    invalid[7] ^= 1;
    assert!(app.append(INITIAL, None, &[a, invalid], [1; 32]).is_err());
    let mut malformed = system;
    malformed.push_lin(&WordLin::word(10), &WordLin::zero(), &WordLin::zero());
    assert!(Transition::new(malformed, app.ports()).is_err());
}

/// The store update exchanges the bits of the first two words that the message selects.
fn store([a, b, c, d]: State, message: u64) -> Lane {
    let delta = (a ^ b) & message;
    let mut lane = [0; 64];
    lane[..9].copy_from_slice(&[a, b, c, d, a ^ delta, b ^ delta, c, d, message]);
    lane
}

/// Prove one block per `lanes` messages from INITIAL. Each block after the
/// first extends a predecessor that the producer verified first.
fn prove_history(
    app: &Transition,
    update: fn(State, u64) -> Lane,
    messages: &[u64],
) -> (Vec<u8>, State) {
    let lanes = app.ports().lanes;
    let output = app.ports().output;
    let mut state = INITIAL;
    let mut prior = None;
    let mut receipt = Vec::new();
    for (block, chunk) in messages.chunks(lanes).enumerate() {
        let rows: Vec<Lane> = chunk
            .iter()
            .map(|&message| {
                let lane = update(state, message);
                state = output.map(|i| lane[i]);
                lane
            })
            .collect();
        let start = Instant::now();
        receipt = app
            .append(INITIAL, prior.as_ref(), &rows, [block as u8 + 1; 32])
            .unwrap();
        eprintln!("block {block} proved in {:?}, {} B", start.elapsed(), receipt.len());
        let count = ((block + 1) * lanes) as u64;
        prior = Some(app.verify(&receipt, INITIAL, count, state).unwrap());
    }
    (receipt, state)
}

/// Six mixer updates in two recursive blocks of three, checked by a
/// receiver that builds its own key from the same Lean program.
#[test]
fn receiver_checks_mixer_receipt_statement() {
    let (bytes, end) = prove_history(
        &Transition::from_lean_wprg(MIX, 3).unwrap(),
        mix,
        &[1, 2, 3, 4, 5, 6],
    );
    assert_eq!(end, [21, 61, 4, 1]);
    let app = Transition::from_lean_wprg(MIX, 3).unwrap();
    let start = Instant::now();
    let checked = app.verify(&bytes, INITIAL, 6, end).unwrap();
    eprintln!("receiver verified six updates in {:?}", start.elapsed());
    assert_eq!(checked.state(), end);
    assert_eq!(checked.steps(), 6);
    let mut changed = bytes.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(app.verify(&changed, INITIAL, 6, end).is_err());
    for count in [0, 3, 5, 7, 9, u64::MAX] {
        assert!(app.verify(&bytes, INITIAL, count, end).is_err());
    }
    assert!(app.verify(&bytes, end, 6, end).is_err());
    assert!(app.verify(&bytes, INITIAL, 6, INITIAL).is_err());
    let store = Transition::from_lean_wprg(STORE, 3).unwrap();
    assert!(matches!(
        store.verify(&bytes, INITIAL, 6, end),
        Err(StepError::BadStatement(_))
    ));
    assert!(
        store
            .append(INITIAL, Some(&checked), &[[0; 64]; 3], [1; 32])
            .is_err()
    );
    let two = Transition::from_lean_wprg(MIX, 2).unwrap();
    assert!(two.verify(&bytes, INITIAL, 4, end).is_err());
    assert!(two.verify(&bytes, INITIAL, 6, end).is_err());
}

/// The store program at one update per block: each block is one recursive
/// step, so the count is the number of blocks.
#[test]
fn receiver_checks_single_lane_store_receipt() {
    let messages = [u64::MAX, 0xff00_ff00_ff00_ff00];
    let (bytes, end) = prove_history(
        &Transition::from_lean_wprg(STORE, 1).unwrap(),
        store,
        &messages,
    );
    assert_eq!(end, [17, 1, 23, 41]);
    let app = Transition::from_lean_wprg(STORE, 1).unwrap();
    assert_eq!(app.verify(&bytes, INITIAL, 2, end).unwrap().state(), end);
    assert!(app.verify(&bytes, INITIAL, 1, end).is_err());
    assert!(app.verify(&bytes, INITIAL, 3, end).is_err());
    assert!(app.verify(&bytes, INITIAL, 2, INITIAL).is_err());
    assert!(
        Transition::from_lean_wprg(MIX, 1)
            .unwrap()
            .verify(&bytes, INITIAL, 2, end)
            .is_err()
    );
}
