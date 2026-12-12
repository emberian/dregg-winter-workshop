//! Adversarial checks of the hiding (`prove_zk`) mode of `sem_vm`: words the hiding mode reads
//! that some constraint must bind.

use dsig_field::keccak::{RC, round as keccak_round};
use dsig_slab::word_ops::WordSystem;
use panzk_zkvm::sem_vm::{KECCAK256_64B_SHA256, KECCAK256_64B_WPROG, TURBOSHAKE12_64B_SHA256, TURBOSHAKE12_64B_WPROG};

/// One instance of the single-block sponge witness from an arbitrary first state.
fn sponge_words(first: [u64; 25], rounds: usize, word_count: usize) -> Vec<u64> {
    let mut words = vec![0u64; word_count.next_power_of_two()];
    let mut st = first;
    words[..25].copy_from_slice(&st);
    for r in 0..rounds {
        keccak_round(&mut st, RC[24 - rounds + r]);
        words[(r + 1) * 25..(r + 2) * 25].copy_from_slice(&st);
    }
    words
}

fn honest_first(msg: [u64; 8], domain: u8) -> [u64; 25] {
    let mut st = [0u64; 25];
    st[..8].copy_from_slice(&msg);
    st[8] = domain as u64;
    st[16] = 1u64 << 63;
    st
}

/// The hiding sponge system's first state outside the message (`8..25`: the domain/padding byte,
/// the final padding bit, the capacity) must be fixed by the system itself: `build_zk_wiring`
/// pins none of the sponge's words, so a free word there lets the prover hash any 25-word state
/// and present its digest as the hash of a message.
#[test]
fn the_hiding_sponge_fixes_its_padding_and_capacity() {
    for (bytes, sha, rounds, domain) in [
        (KECCAK256_64B_WPROG, KECCAK256_64B_SHA256, 24usize, 0x01u8),
        (TURBOSHAKE12_64B_WPROG, TURBOSHAKE12_64B_SHA256, 12usize, 0x1Fu8),
    ] {
        let _ = sha;
        let sys = WordSystem::from_lean_wprg_bytes(bytes).expect("pinned wprog");
        assert_eq!(sys.word_count, 25 * (rounds + 1));
        let msg = [0x0123_4567_89ab_cdefu64, 2, 3, 4, 5, 6, 7, 8];
        let honest = sponge_words(honest_first(msg, domain), rounds, sys.word_count);
        assert!(sys.eval_check(&honest), "honest instance (domain {domain:#x})");
        for lane in 8..25 {
            let mut first = honest_first(msg, domain);
            first[lane] ^= 0x40;
            let forged = sponge_words(first, rounds, sys.word_count);
            assert!(!sys.eval_check(&forged), "first-state lane {lane} is free (rounds {rounds})");
        }
    }
}

/// The words of an `SVE1` entry artifact this test needs (format of `sem_vm::decode_entry`).
struct Entry {
    sys: WordSystem,
    record: [usize; 8],
    pre_root: [usize; 4],
    post_root: [usize; 4],
    envelope: Option<usize>,
}

fn decode_entry(bytes: &[u8]) -> Entry {
    let mut pos = 0usize;
    let mut take = |n: usize| {
        let s = &bytes[pos..pos + n];
        pos += n;
        s
    };
    assert_eq!(take(4), b"SVE1");
    let _version = take(4);
    let _root_mode = take(1);
    let _oblivious = take(1);
    let len = u32::from_le_bytes(take(4).try_into().unwrap()) as usize;
    let sys = WordSystem::from_lean_wprg_bytes(take(len)).expect("entry wprg");
    let mut word = || u32::from_le_bytes(take(4).try_into().unwrap()) as usize;
    let record: [usize; 8] = core::array::from_fn(|_| word());
    let pre_root: [usize; 4] = core::array::from_fn(|_| word());
    let post_root: [usize; 4] = core::array::from_fn(|_| word());
    let _settled: [usize; 4] = core::array::from_fn(|_| word());
    let flag = take(1)[0];
    let envelope = (flag == 1).then(|| u32::from_le_bytes(take(4).try_into().unwrap()) as usize);
    Entry { sys, record, pre_root, post_root, envelope }
}

/// The oblivious entry's fuel bound `fuel_in - fuel_out <= fuel_envelope` (the only thing that
/// ties the hidden `fuel_out` to the public quantized statement): the bound at equality holds,
/// one unit over fails, and a `fuel_out` above `fuel_in` (a wrapped, "negative" spend) fails.
#[test]
fn the_oblivious_entry_bounds_the_hidden_fuel() {
    use panzk_zkvm::sem_vm::{ENTRY_ARENAHASH_OBLIVIOUS_SEMENTRY, ENTRY_RETWORD_OBLIVIOUS_SEMENTRY};
    use panzk_zkvm::simd_jit::CompiledWordWitness;
    for (bytes, arena) in [(ENTRY_RETWORD_OBLIVIOUS_SEMENTRY, false), (ENTRY_ARENAHASH_OBLIVIOUS_SEMENTRY, true)] {
        let e = decode_entry(bytes);
        let w_env = e.envelope.expect("oblivious entry has an envelope word");
        let mut inputs: Vec<usize> = e.record.to_vec();
        inputs.push(w_env);
        inputs.extend_from_slice(&e.pre_root);
        if arena {
            inputs.extend_from_slice(&e.post_root);
        }
        let jit = CompiledWordWitness::compile(&e.sys, &inputs).expect("entry compiles");
        let holds = |fuel_in: u64, fuel_out: u64, env: u64| {
            // en, region, arg0, arg1, fuel_in, ret0, fuel_out, status
            let mut vals = vec![u64::MAX, 0, 7, 9, fuel_in, 11, fuel_out, 0, env, 1, 2, 3, 4];
            if arena {
                vals.extend_from_slice(&[5, 6, 7, 8]);
            }
            let words = jit.eval_1_vec(&vals);
            e.sys.eval_check(&words)
        };
        assert!(holds(1000, 900, 100), "spend at the envelope (arena {arena})");
        assert!(holds(1000, 950, 100), "spend under the envelope (arena {arena})");
        assert!(!holds(1000, 899, 100), "spend one over the envelope (arena {arena})");
        assert!(!holds(1000, 1001, 100), "fuel_out above fuel_in (arena {arena})");
        assert!(!holds(5, u64::MAX, 100), "wrapped spend (arena {arena})");
    }
}
