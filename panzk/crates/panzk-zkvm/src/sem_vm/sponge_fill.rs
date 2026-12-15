//! Transparent SemVM sponges have a fixed 64-byte little-endian message.
//! Write the two stacked, padded Keccak boundary tables in a single pass.
use super::HashSpongeKind;

pub(super) fn fill(
    kind: HashSpongeKind,
    instances: usize,
    dest: &mut [u64],
    message: impl Fn(usize) -> [u64; 8] + Sync,
) {
    // dsig_keccak_gkr::stacked_boundary_words stores a 1600-bit state
    // in a 2048-bit row. Partition by whole rows even for odd worker counts.
    let (rows, tail) = dest.as_chunks_mut::<32>();
    assert!(tail.is_empty() && rows.len() == 2 * instances && instances.is_power_of_two());
    dsig_field::par::for_each_block_pair_mut(rows, 2 * instances, 64, |first, inputs, outputs| {
        for (i, (input, output)) in inputs.iter_mut().zip(outputs).enumerate() {
            let mut state = [0u64; 25];
            state[..8].copy_from_slice(&message(first + i));
            state[8] = u64::from(kind.domain_byte());
            state[16] = 1 << 63;
            input[..25].copy_from_slice(&state);
            input[25..].fill(0);
            dsig_field::keccak::keccak_p(&mut state, kind.rounds());
            output[..25].copy_from_slice(&state);
            output[25..].fill(0);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_slab::{KeccakCo, KeccakSponge1BlockCo, Layout};
    use std::time::Instant;

    fn compare(kind: HashSpongeKind, instances: usize, live: usize) {
        let layout = Layout::new(&[("sponge", KeccakCo::vars(instances))]).unwrap();
        let seg = layout.id("sponge").unwrap();
        let co = KeccakSponge1BlockCo::new(kind.variant(), seg, instances, 64, kind.domain_byte())
            .unwrap();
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
        let msgs = (0..instances)
            .map(|i| HashSpongeKind::pack_msg_bytes(message(i)))
            .collect::<Vec<_>>();
        co.fill(&layout, &msgs, &mut reference);
        drop(msgs);
        let staged = start.elapsed();
        let start = Instant::now();
        fill(
            kind,
            instances,
            &mut actual[layout.word_range(seg)],
            message,
        );
        let direct = start.elapsed();
        assert_eq!(actual, reference);
        eprintln!("{kind:?} {live}/{instances} live, staged {staged:?}, direct {direct:?}");
    }

    #[test]
    fn stacked_words_match_slab_including_padding() {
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
