//! Registration, continuity and receipt portability for arbitrary word transitions.
use dsig_sheetpan::transition::{Lane, State, Transition, TransitionPorts};
use dsig_slab::word_ops::{WordLin, WordSystem};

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

#[test]
#[ignore = "set SHEETPAN_MIXER_RECEIPT to the six-update example"]
fn verify_independent_mixer_receipt() {
    let bytes = std::fs::read(std::env::var_os("SHEETPAN_MIXER_RECEIPT").unwrap()).unwrap();
    let app = Transition::from_lean_wprg(MIX, 3).unwrap();
    let end = [21, 61, 4, 1];
    let checked = app.verify(&bytes, INITIAL, 6, end).unwrap();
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
    assert!(store.verify(&bytes, INITIAL, 6, end).is_err());
    assert!(
        store
            .append(INITIAL, Some(&checked), &[[0; 64]; 3], [1; 32])
            .is_err()
    );
    let two = Transition::from_lean_wprg(MIX, 2).unwrap();
    assert!(two.verify(&bytes, INITIAL, 4, end).is_err());
}
