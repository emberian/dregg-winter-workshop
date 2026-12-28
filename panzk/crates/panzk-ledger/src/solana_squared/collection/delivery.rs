// SPDX-License-Identifier: AGPL-3.0-or-later
//! The input and statement of the word-only Studio delivery circuit.
//! The envelope digest covers both the encapsulation and the encrypted body.
//! Five 50-byte digests occupy seven words each, followed by the four-word
//! SHA3-256 recipient digest. The proof context is separate from these words.

use super::{Digest, Envelope, Hash, Held, Payee, Record, words4};
use dsig_field::keccak::digest50_to_words;

pub const MOVE_ENVELOPE_INPUT_WORDS: usize = 223;
pub const MOVE_ENVELOPE_PUB_WORDS: usize = 39;

pub fn move_envelope_input(sk: &Hash, held: &Held, to: &Payee, m: &Hash) -> [u64; MOVE_ENVELOPE_INPUT_WORDS] {
    let mut input = [0u64; MOVE_ENVELOPE_INPUT_WORDS];
    input[0..4].copy_from_slice(&words4(sk));
    input[4..8].copy_from_slice(&words4(&held.guard));
    input[8..12].copy_from_slice(&held.blind);
    input[12..16].copy_from_slice(&held.content_key);
    input[16] = held.trait_word;
    input[17..21].copy_from_slice(&held.trait_salt);
    for (dst, chunk) in input[21..219].iter_mut().zip(to.0.chunks_exact(8)) {
        *dst = u64::from_le_bytes(chunk.try_into().expect("8 bytes"));
    }
    input[219..223].copy_from_slice(&words4(m));
    input
}

/// Build the exact 39-word public I/O vector for `PanZk.Zkvm.StudioMoveEnvelope`:
/// `[before.holder(7), before.content(7), before.traits(7), after_holder(7), envelope.digest()(7), recipient(4)]`.
pub fn move_envelope_public_io(before: &Record, after_holder: &Digest, envelope: &Envelope, recipient: &Hash) -> [u64; MOVE_ENVELOPE_PUB_WORDS] {
    let mut io = [0u64; MOVE_ENVELOPE_PUB_WORDS];
    io[0..7].copy_from_slice(&digest50_to_words(&before.holder));
    io[7..14].copy_from_slice(&digest50_to_words(&before.content));
    io[14..21].copy_from_slice(&digest50_to_words(&before.traits));
    io[21..28].copy_from_slice(&digest50_to_words(after_holder));
    io[28..35].copy_from_slice(&digest50_to_words(&envelope.digest()));
    io[35..39].copy_from_slice(&words4(recipient));
    io
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{CollectionKey, KINDS, STUDIO, Secret, art, digest, move_binding, moved};
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_field::{keccak::sha3_256, rng::XofRng};
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use dsig_slab::slab_circuit::{LoadedSlabCircuit, machine};

    #[test]
    fn delivery_matches_native_sealing() {
        let src = include_bytes!("../../../../panzk-zkvm/artifacts/studio_move/move_envelope.slbc");
        let order = include_bytes!("../../../../panzk-zkvm/artifacts/studio_move/move_envelope.slrn");
        let circuit = LoadedSlabCircuit::from_slbc_bytes(src).unwrap();
        let (_, _, muls, reads, calls) = circuit.mosaic_cost_counts();
        assert_eq!((muls, reads, calls), (0, 0, 0));
        assert_eq!(circuit.pub_io_words().len(), MOVE_ENVELOPE_PUB_WORDS);
        let sk = [11; 32];
        let pk = pool5_pk_prf(&sk);
        let owner = Wallet::from_seed(&[31; 32], &pk);
        let friend_pk = pool5_pk_prf(&[22; 32]);
        let friend = Wallet::from_seed(&[32; 32], &friend_pk);
        let to = friend.address(&friend.index(&[3; 8]));
        let p = art::piece(KINDS[0], &Secret { seed: [11, 2, 3, 4], settings: 6 });
        let mut canvas = p.canvas;
        art::cipher(&p.content_key, &mut canvas);
        let (initial, holder) = Envelope::seal(&owner.address(&owner.index(&[1; 8])),
            &p.content_key, p.traits, &p.trait_salt, &[17; 32]).unwrap();
        let before = Record {
            kind: 0, moves: 0, shown: false, holder,
            art: digest(&art::art_commit(&p.canvas)),
            content: digest(&art::key_commit(&p.content_key)),
            cipher: digest(&art::cipher_commit(&canvas)),
            traits: digest(&art::trait_commit(p.traits, &p.trait_salt)),
        };
        let held = initial.open(&owner, &pk, &before).unwrap();
        let m = [51; 32];
        let (env, holder) = Envelope::seal(&to, &held.content_key, held.trait_word, &held.trait_salt, &m).unwrap();
        let after = moved(&before, holder).unwrap();
        let opened = env.open(&friend, &friend_pk, &after).unwrap();
        assert_eq!(*opened.picture(&canvas, &after).unwrap(), p.canvas);

        let input = move_envelope_input(&sk, &held, &to, &m);
        let io = move_envelope_public_io(&before, &holder, &env, &sha3_256(&to.0));
        let trace = circuit.run(order, &input).unwrap();
        circuit.check_witness(&io, &trace).unwrap();
        let guest = super::super::word_guest::WordGuest::delivery().unwrap();
        assert_eq!(guest.circuit().digest50(), circuit.digest50());
        assert_eq!(guest.circuit().pub_io_words(), circuit.pub_io_words());
        assert_eq!(guest.run(&input).unwrap(), trace);
        // Hold the public statement fixed. A different owner, content key,
        // trait word, recipient address or encapsulation randomness cannot
        // explain the original delivery.
        for i in [0, 12, 16, 21, 219] {
            let mut wrong = input;
            wrong[i] ^= 1;
            if let Ok(w) = guest.run(&wrong) {
                assert!(circuit.check_witness(&io, &w).is_err(), "input {i}");
            }
        }
        let key = CollectionKey::new(STUDIO);
        assert_eq!(&key.moving, circuit.digest50());
        let binding = |envelope: &Envelope| move_binding(&key, &[9; 50], &[0; 50], 0, [&before, &after], envelope);
        let context = binding(&env);
        let proof = machine::prove(&circuit, &io, &trace, &context, &mut XofRng::from_seed([99; 32])).unwrap();
        machine::record(&circuit, &io, &context, &proof).unwrap();
        for i in [0, 7, 14, 21, 28, 35, 36, 37, 38] {
            let mut bad = io;
            bad[i] ^= 1;
            assert!(machine::record(&circuit, &bad, &context, &proof).is_err(), "word {i}");
        }
        for body in [false, true] {
            let mut bad = env.clone();
            if body { bad.body[71] ^= 1; } else { bad.kem[0] ^= 1; }
            let altered = move_envelope_public_io(&before, &holder, &bad, &sha3_256(&to.0));
            assert_ne!(io, altered);
            assert!(circuit.check_witness(&altered, &trace).is_err());
            assert!(machine::record(&circuit, &altered, &binding(&bad), &proof).is_err());
        }
    }
}
