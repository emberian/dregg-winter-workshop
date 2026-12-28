// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same guest compiled by `rv-key words`, for receivers without ARX
//! calls. Load the extra key and order on demand. The registration comes
//! from the trusted build of the guest, never from a presentation.
//!
//! Common128 over BinExt192 with CanopyPaths is a distinct proof format. These proofs
//! supplement the collection evidence, which still checks at the network's
//! configured level. Both proofs have to hide the same private input. The
//! recursive step checks this registered word circuit and its public
//! statement. The ARX-to-word translation is part of the trusted build.
//! Witness-order validation alone does not prove it preserves RV64 semantics.

use super::{Digest, Guest, LoadedSlabCircuit, XofRng, digest50};
use dsig_binfield::BinExt192;
use dsig_slab::slab_circuit::{SlabCircuitProof, machine};

pub type Proof = SlabCircuitProof<BinExt192>;

/// The owner's evidence for a free handover, and what it is bound to. The studio's module for browsers has this file too, and no recorder of
/// transcripts: `step::closing::directory::handover_streams` makes the one that crosses the node boundary.
pub struct HandoverProof {
    pub proof: Proof,
    pub context: Digest,
    pub public: Vec<u64>,
}

pub struct WordGuest<'a> {
    source: &'a Guest,
    translated: Option<LoadedSlabCircuit>,
    order: &'a [u8],
}

impl<'a> WordGuest<'a> {
    /// Pin both programs and the witness order before accepting any input.
    pub fn registration(source: &Guest, key: &[u8], order: &[u8]) -> Digest {
        digest50(b"solana-squared.studio.words/v1", &[&source.digest(), key, order])
    }

    pub fn load(source: &'a Guest, key: &[u8], order: &'a [u8], expected: &Digest) -> Result<Self, String> {
        if &Self::registration(source, key, order) != expected {
            return Err("another Studio guest or witness order".into());
        }
        let key = LoadedSlabCircuit::from_slbc_bytes(key).map_err(|e| format!("word guest: {e:?}"))?;
        if key.pub_io_words() != source.key.pub_io_words() || key.num_words() < source.words() {
            return Err("wrong Studio guest layout".into());
        }
        Ok(Self { source, translated: Some(key), order })
    }

    /// A creator also pins the source witness order. The original Studio
    /// uses a compiled-in order and retains its existing registration.
    pub fn drawing_pin(&self) -> Digest {
        digest50(b"solana-squared.studio.drawing/v1",
            &[&self.source.digest(), &self.source.run, self.circuit().digest50(), self.order])
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        self.translated.as_ref().unwrap_or(&self.source.key)
    }

    /// Delivery is already a word circuit. There is no ARX translation step.
    pub fn delivery() -> Result<WordGuest<'static>, String> {
        Ok(WordGuest { source: super::delivery_guest()?, translated: None, order: &[] })
    }

    pub(crate) fn run(&self, input: &[u64]) -> Result<Vec<u64>, String> {
        let base = self.source.key.run(&self.source.run, input).map_err(|e| format!("guest execution: {e:?}"))?;
        let Some(key) = &self.translated else { return Ok(base) };
        key.run(self.order, &base).map_err(|e| format!("word execution: {e:?}"))
    }

    pub fn prove(&self, input: &[u64], written: &[u8], binding: &Digest, seed: [u8; 32]) -> Result<Proof, String> {
        let w = self.run(input)?;
        let io: Vec<u64> = written.iter().copied().map(u64::from).collect();
        let mut rng = XofRng::bound(seed, b"solana-squared.studio.words/canopy/v1", &[binding, self.circuit().digest50()], &[&w]);
        machine::prove(self.circuit(), &io, &w, binding, &mut rng)
            .map_err(|e| format!("prove Studio words: {e:?}"))
    }

    /// Reconstruct the statement from the ordinary mint. Only the proof
    /// crosses the wire. Neither the output nor the context is chosen by
    /// the word prover independently of the collection record.
    pub fn mint_statement(&self, key: &super::CollectionKey, account: &Digest, piece: &super::NewPiece)
        -> Result<Digest, String>
    {
        if !std::ptr::eq(self.source, key.draws(piece.kind)?) {
            return Err("wrong Studio drawing program".into());
        }
        let (record, _) = super::minted(piece.kind, &piece.written, piece.shown, piece.holder);
        Ok(super::mint_binding(key, account, &record, &piece.envelope))
    }

    pub fn mint(&self, key: &super::CollectionKey, account: &Digest, piece: &super::NewPiece,
                secret: &super::Secret, seed: [u8; 32]) -> Result<Proof, String> {
        let context = self.mint_statement(key, account, piece)?;
        let [a,b,c,d] = secret.seed;
        self.prove(&[a,b,c,d,secret.settings], &piece.written[..], &context, seed)
    }

    /// Additional evidence for a free Studio handover under the bound
    /// account. The owner makes it at the same time as the ordinary proof.
    #[allow(clippy::too_many_arguments)]
    pub fn handover(&self, key: &super::CollectionKey, account: &Digest, piece: &super::Handover,
                    held: &super::Held, sk: &[u8; 32], to: &super::Payee, m: &[u8; 32],
                    seed: [u8; 32]) -> Result<HandoverProof, String> {
        if self.translated.is_some() || !std::ptr::eq(self.source, key.moves()?) {
            return Err("wrong Studio delivery guest".into());
        }
        let after = super::moved(&piece.before, piece.holder)?;
        let context = super::move_binding(key, account, &[0;50], piece.number, [&piece.before, &after], &piece.envelope);
        let public = piece.public_words().to_vec();
        let w = self.run(&super::move_envelope_input(sk, held, to, m))?;
        let mut rng = XofRng::bound(seed, b"solana-squared.studio.words/canopy/v1", &[&context, self.circuit().digest50()], &[&w]);
        let proof = machine::prove(self.circuit(), &public, &w, &context, &mut rng)
            .map_err(|e| format!("prove Studio delivery: {e:?}"))?;
        Ok(HandoverProof { proof, context, public })
    }

    pub fn verify_words(&self, io: &[u64], binding: &Digest, proof: &Proof) -> Result<(), String> {
        machine::record(self.circuit(), io, binding, proof).map(|_| ())
            .map_err(|e| format!("verify Studio words: {e:?}"))
    }

    pub fn verify(&self, written: &[u8], binding: &Digest, proof: &Proof) -> Result<(), String> {
        let io: Vec<u64> = written.iter().copied().map(u64::from).collect();
        machine::record(self.circuit(), &io, binding, proof).map(|_| ())
            .map_err(|e| format!("verify Studio words: {e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{piece_program};

    fn check(source: &Guest, name: &str, input: &[u64], key: &[u8], order: &[u8], prove: bool) {
        let pin = WordGuest::registration(source, key, order);
        assert!(WordGuest::load(source, key, &order[1..], &pin).is_err());
        let guest = WordGuest::load(source, key, order, &pin).unwrap();
        let original = source.key.run(&source.run, input).unwrap();
        let io: Vec<_> = source.key.pub_io_words().iter().map(|&i| original[i]).collect();
        source.key.check_witness(&io, &original).unwrap();
        let mut w = guest.run(input).unwrap();
        assert_eq!(&w[..source.words()], &original);
        let c = guest.circuit();
        let (words, rows, muls, reads, calls) = c.mosaic_cost_counts();
        println!("{name}: {words} words, {rows} rows");
        assert_eq!((muls, reads, calls), (0, 0, 0));
        c.check_witness(&io, &w).unwrap();
        // Even a prover who controls the original guest outputs and
        // publishes a matching changed value must satisfy the ARX rows.
        let out = c.pub_io_words()[0];
        w[out] ^= 1;
        let altered: Vec<_> = c.pub_io_words().iter().map(|&i| w[i]).collect();
        assert!(c.check_witness(&altered, &w).is_err());
        w[out] ^= 1;
        // WordRows aligns large drawing blocks to 128 words. Mutate
        // the first defined word, skipping any unused alignment gap.
        let first = if source.words() >= 128 { source.words().next_multiple_of(128) } else { source.words() };
        w[first] ^= 1;
        assert!(c.check_witness(&io, &w).is_err());
        if prove {
            let mut bytes: Vec<_> = io.into_iter().map(|x| u8::try_from(x).unwrap()).collect();
            let mut binding = [17; 50];
            let proof = guest.prove(input, &bytes, &binding, [91; 32]).unwrap();
            guest.verify(&bytes, &binding, &proof).unwrap();
            binding[49] ^= 1;
            assert!(guest.verify(&bytes, &binding, &proof).is_err());
            binding[49] ^= 1;
            bytes[0] ^= 1;
            assert!(guest.verify(&bytes, &binding, &proof).is_err());
        }
    }

    #[test]
    fn studio_words_match_the_registered_guests() {
        macro_rules! guest {
            ($src:expr, $name:literal, $input:expr, $prove:expr) => {
                check($src, $name, $input,
                    include_bytes!(concat!("../../../../panzk-zkvm/artifacts/rvlift_art/", $name, "/guest.words.slbc")),
                    include_bytes!(concat!("../../../../panzk-zkvm/artifacts/rvlift_art/", $name, "/guest.words.slrn")), $prove)
            };
        }
        let delivery = WordGuest::delivery().unwrap();
        assert_eq!(delivery.circuit().pub_io_words().len(), super::super::delivery::MOVE_ENVELOPE_PUB_WORDS);
        let input = [u64::MAX, 0, 1 << 63, 0x42de197c3ef8431, 0xff];
        guest!(piece_program(0).unwrap(), "gen_art_agate", &input, false);
        guest!(piece_program(1).unwrap(), "gen_art_bloom", &input, false);
        guest!(piece_program(2).unwrap(), "gen_art_weave", &input, false);
    }
}
