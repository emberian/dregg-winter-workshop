//! Transparent SemVM sponges have a fixed 64-byte input and 32-byte digest.
//! Write the compact 16-word I/O slots (`[msg[0..8], digest[0..4], 0, 0, 0, 0]`) in a single pass.
use super::HashSpongeKind;

pub(super) fn fill(
    kind: HashSpongeKind,
    instances: usize,
    dest: &mut [u64],
    message: impl Fn(usize) -> [u64; 8] + Sync,
) {
    // `KeccakSpongeIoCo` stores each instance in a 16-word slot: words `0..8` are the 64-byte
    // message, words `8..12` are the 32-byte digest, and words `12..16` are zero padding.
    let (slots, tail) = dest.as_chunks_mut::<16>();
    assert!(tail.is_empty() && slots.len() == instances && instances.is_power_of_two());
    dsig_field::par::for_each_chunk_mut(slots, 64, |first, chunk| {
        for (i, slot) in chunk.iter_mut().enumerate() {
            let msg = message(first + i);
            let mut state = [0u64; 25];
            state[..8].copy_from_slice(&msg);
            state[8] = u64::from(kind.domain_byte());
            state[16] = 1 << 63;
            slot[..8].copy_from_slice(&msg);
            dsig_field::keccak::keccak_p(&mut state, kind.rounds());
            slot[8..12].copy_from_slice(&state[..4]);
            slot[12..].fill(0);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_slab::{KeccakSpongeIoCo, Layout};
    use std::time::Instant;

    fn compare(kind: HashSpongeKind, instances: usize, live: usize) {
        let layout = Layout::new(&[("sponge", KeccakSpongeIoCo::vars(instances))]).unwrap();
        let seg = layout.id("sponge").unwrap();
        let co = KeccakSpongeIoCo::new(kind.variant(), seg, instances, kind.domain_byte()).unwrap();
        let message = |i: usize| {
            if i < live {
                core::array::from_fn(|j| ((i * 8 + j) as u64).wrapping_mul(0x9176_3adb_c82e_4021))
            } else {
                [0; 8]
            }
        };
        let mut reference = vec![u64::MAX; layout.words()];
        let mut actual = reference.clone();
        let start = Instant::now();
        let msgs: Vec<[u64; 8]> = (0..instances).map(message).collect();
        co.fill(&layout, &msgs, &mut reference);
        drop(msgs);
        let staged = start.elapsed();
        let start = Instant::now();
        fill(kind, instances, &mut actual[layout.word_range(seg)], message);
        let direct = start.elapsed();
        assert_eq!(actual, reference);
        eprintln!("{kind:?} {live}/{instances} live, staged {staged:?}, direct {direct:?}");
    }

    #[test]
    fn io_slots_match_slab() {
        for kind in [HashSpongeKind::Keccak256, HashSpongeKind::TurboShake12] {
            for (instances, live) in [(1, 1), (8, 0), (32, 17), (256, 129), (256, 256)] {
                compare(kind, instances, live);
            }
        }
    }

    #[test]
    #[ignore = "reports transparent sponge fill times for padded batches"]
    fn profile_padded_sponges() {
        for kind in [HashSpongeKind::Keccak256, HashSpongeKind::TurboShake12] {
            compare(kind, 4096, 2049);
        }
    }
}
