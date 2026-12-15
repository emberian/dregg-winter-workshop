// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Test vectors for the direct prime-field public-I/O check. The private rows
//! are committed, but their constraints are outside this sub-verifier.
//! To export the seeded opening fixtures set the output
//! JSP2_FIXTURES directory with cargo test -p dreggference-wire
//! --features evm-whir-fixtures --lib -- jsp2_whir::public_prefix.
use super::{tests::fixture, Relation, Schedule};
use dsig_field::{keccak::keccak256, poly::mle_eval_base, rng::XofRng, Ext5, Fp, WordChannel};
use dsig_whir::{
    commit_with,
    evm::{encode_calldata, label_word, vk_digest, EvmProfile, EvmTier, KeccakChannel},
    open, verify, Keccak256,
};

#[test]
fn public_prefix() {
    let (public, _, words) = fixture(0, 0).build_quarter_trace().unwrap();
    let relation = Relation::load(Schedule::Quarter);
    let (_, _, statement) = relation.plan(&public);
    assert_eq!(words.len(), 6176);
    assert_eq!(&words[..44], &public.public_words());
    let mut table = vec![Fp::ZERO; 1 << 16];
    // Each u64 occupies two u32 cells, least significant limb first.
    // Only the first 44 words and zero padding lie in the public subcube.
    for (i, &w) in words.iter().enumerate() {
        let offset = if i < 44 { 2 * i } else { 128 + 2 * (i - 44) };
        table[offset] = Fp::new(w & 0xffff_ffff);
        table[offset + 1] = Fp::new(w >> 32);
    }
    let p = EvmProfile {
        tier: EvmTier::Johnson128,
        num_vars: 16,
        zk: true,
    }
    .params()
    .unwrap();
    let ctx = keccak256(
        &[
            label_word(b"jsp2/u32/v1"),
            relation.digest,
            public.vault_spend_digest(),
            vk_digest(&p),
        ]
        .concat(),
    );
    let channel = || {
        let mut t = KeccakChannel::evm();
        t.absorb(b"dreggfi/statements", &ctx);
        t
    };
    let dir = std::env::var_os("JSP2_FIXTURES").map(std::path::PathBuf::from);
    // Compare to the committed reference independently of test order.
    assert_eq!(statement.as_slice(), include_bytes!("../../../evm/test/fixtures/jsp2-statement.bin"));
    if let Some(d) = &dir {
        std::fs::create_dir_all(d).unwrap();
    }
    let mut rng = XofRng::from_seed([37; 32]); // Test vector only.
    let expected = table[..128].to_vec();
    for (file, honest) in [("jsp2-whir.bin", true), ("jsp2-whir-wrong-io.bin", false)] {
        if !honest {
            table[0] += Fp::ONE;
        }
        let (commitment, state) = commit_with::<Keccak256>(&p, &table, &mut rng);
        let mut links = KeccakChannel::evm();
        links.absorb(
            b"jsp2/public",
            &[ctx, commitment.root, commitment.tree_nonce.unwrap()].concat(),
        );
        let mut z: Vec<Ext5> = (0..7).map(|_| links.challenge()).collect();
        let want = mle_eval_base(&expected, &z);
        z.resize(16, Ext5::ZERO);
        let got = mle_eval_base(&table, &z);
        assert_eq!(got == want, honest);
        let claims = [(z, got)];
        let proof = open(&p, state, &claims, &mut channel()).unwrap();
        verify(&p, &commitment, &claims, &proof, &mut channel()).unwrap();
        let bytes = encode_calldata(&p, &commitment, &claims, &proof);
        if let Some(d) = &dir {
            std::fs::write(d.join(file), bytes).unwrap();
        }
    }
}
