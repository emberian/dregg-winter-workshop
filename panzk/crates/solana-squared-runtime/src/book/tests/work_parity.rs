// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

/// The old candidate rule was to keep a complete copy only on success. Compare every prefix,
/// including a transaction refused after its leg and one refused after its proof was appended.
#[test]
fn staged_work_matches_clone_and_discard_across_rejections() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let pre = DeskState::genesis(&env, &m).unwrap();
    let mut actual = Draft::new(&mut env, &pre, &[]).unwrap().w;
    let signer = SigningKey::from_bytes(&[19; 32]);
    let desc = VkDesc::Signer(signer.verifying_key().to_bytes());
    let vk = vk_of(&desc);
    actual.batch.register(vk).unwrap();
    let key = actual.batch.create(vk, None, PLAIN, 0).unwrap();
    let mut expected = actual.clone();

    let state_bytes = |w: &Work| {
        let mut state = w.state.clone();
        state.ledger = w.batch.ledger().clone();
        w.history.clone().finish(&mut state);
        state.to_bytes()
    };
    let proof_bytes = |w: &Work| w.proofs.iter().flatten().map(|p| crate::wire::encode_claim_proof(p).unwrap()).collect::<Vec<_>>();

    // A second transaction with salt 1 fails at the done-tree write. Salt 2 is refused
    // by the recorded room check, then retried. It must still have its place and nonce.
    for (i, (salt, fits, accept)) in [(1, true, true), (1, true, false), (2, false, false), (2, true, true), (3, true, true)].into_iter().enumerate() {
        let change = |w: &mut Work| {
            let mark = i as u8;
            let held = Held { owner: [7; 32], data: vec![mark], mark: i as u64 };
            w.update_svm([8; 32], None);
            w.update_svm([8; 32], Some(held.clone()));
            w.update_svm([mark; 32], Some(held.clone()));
            w.state.records.pool.push(a_record(&[mark; 32]));
            w.gone.push(([mark; 32], held));
            w.unsigned = Some(format!("marker {i}"));
            w.history.spend([[mark; 32]], 0);
            let commitment = [salt, 0, 0, 0];
            let moves = Moves::lamports(0);
            let leg = StepLeg { key, commitment, moves, auth: Auth::Claimed };
            let t = Transaction { salt: [salt, 1, 2, 3], legs: vec![leg], ..Transaction::default() };
            let digest = w.batch.leg_digest(&t.digest(), &key, &commitment, &moves).unwrap();
            let signature = signer.sign(&wide(&digest)).to_bytes();
            w.run(&t, vec![Proof::Signed { desc: desc.clone(), signature }])
        };
        let mut copy = expected.clone();
        let changed = change(&mut copy);
        assert_eq!(changed.is_ok(), i != 1);
        if changed.is_ok() && fits {
            expected = copy;
        }
        // Replay supplies a successful isolated check, then the room result only if the
        // transaction reached it. A refusal must consume exactly those recorded answers.
        let mut answers = VecDeque::from([true]);
        if changed.is_ok() {
            answers.push_back(fits);
        }
        *env.checks.get_mut() = Checks::Told(answers);
        let got = tried(&mut env, &mut actual, |_, w| change(w));
        assert_eq!(got.is_ok(), accept, "candidate {i}: {got:?}");
        assert!(matches!(env.checks.get_mut(), Checks::Told(q) if q.is_empty()));
        let (a, b) = (actual.batch.proving_tape(), expected.batch.proving_tape());
        assert_eq!(a, b);
        assert_eq!(a.published(), b.published());
        assert_eq!(proof_bytes(&actual), proof_bytes(&expected));
        assert_eq!(state_bytes(&actual), state_bytes(&expected));
        assert_eq!(actual.state.records, expected.state.records);
        assert_eq!(actual.gone, expected.gone);
        assert_eq!(actual.unsigned, expected.unsigned);
        assert_eq!(actual.is_spent(&[i as u8; 32]), accept);
    }
    assert_eq!(actual.proofs.len(), 3);
}

#[path = "ledger_properties.rs"]
mod ledger_properties;
