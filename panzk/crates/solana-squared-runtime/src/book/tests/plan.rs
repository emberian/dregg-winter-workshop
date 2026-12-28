// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::book::plan::{Capacity, Refusal, Resource, Stage};
use panzk_zkvm::solana_squared::step::closing::Companion;
use crate::names::v2::{Op, Setup};

#[test]
fn configure_on_its_own() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut env = Env::new(&made.manifest, None, dir.path()).unwrap();
    let state = DeskState::genesis(&env, &made.manifest).unwrap();
    let auth = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let setup: Setup = serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap()).unwrap();
    let signature = hex::encode(auth.sign(&setup.message(state.names.here())).to_bytes());
    let payload = Op::Configure { signature, setup }.encode();
    let item = MempoolAction::Name { tx_hex: hex::encode(&payload) };
    let mut draft = Draft::new(&mut env, &state, &[]).unwrap();
    let result = draft.offer(&mut env, item.clone().into());
    println!("Configure standalone payload={} room={} result={result:?}", payload.len(), env.l1_room);
    // A successful draft must keep the same public reservation for every
    // opaque ticket. No private value is available to this measurement.
    let mut opaque = Vec::new();
    for pad in [0x33, 0x55] {
        let mut other = Draft::new(&mut env, &state, &[]).unwrap();
        let envelope = SingleUseTicketEnvelope {
            epoch: 1, slab_id: 0, ticket_j: 4, blind_token: None,
            ciphertext: vec![pad; 32], owned: None,
        };
        let action = MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(envelope.to_bytes()), payer_pubkey_hex: None,
            fee: 0, fee_signature_hex: None,
        };
        other.offer(&mut env, action.clone().into()).unwrap();
        let budget = other.proof_budget(&env).unwrap();
        assert!(budget.pending && budget.programs.is_empty());
        assert!(env.keeps_caps());
        assert_eq!(budget.reserved_claim_bytes, SPARE_CLAIMS);
        assert!(other.offer(&mut env, action.clone().into()).unwrap_err().contains("duplicate ticket"));
        assert_eq!(budget.item_bytes, item_size(&action.clone().into()).unwrap());
        let mut log = Vec::new();
        other.write_proof_budget(&env, false, &mut log).unwrap();
        assert_eq!(log, format!("proof budget pending, {SPARE_CLAIMS} claim bytes reserved\n").as_bytes());
        opaque.push((budget.item_bytes, budget.step.unwrap().used, log));
    }
    assert_eq!(opaque[0], opaque[1]);
    let mut w = Draft::new(&mut env, &state, &[]).unwrap().w;
    w.apply_v2_name(&env, &payload, false).unwrap();
    let raw = w.batch.tile_counts().unwrap();
    let mut sealed = w.batch.clone();
    w.book.preview_seal(&w.state.names, &w.state.studio, &mut sealed, &env.bound_names, w.state.seq).unwrap();
    let mut counts = sealed.tile_counts().unwrap();
    let words = 4 * w.book.advice_blocks();
    let published = 4 * w.book.published().len();
    assert_eq!(published - words, 4 * (payload.len() / 32));
    println!("full publication words={published}");
    println!("raw={raw:?} sealed={counts:?} extra={words}");
    counts.arena_words += words;
    for (name, limit) in [
        ("draft", env.room.clone().unwrap()),
        ("claims", crate::core::room("claims").unwrap()),
        ("recursive", panzk_zkvm::solana_squared::step::fold::room(crate::core::SPAN_ROOM).unwrap().counts().unwrap()),
    ] {
        println!("{name} fits={} left words={} hashes={} limit={limit:?}", counts.fits(&limit), limit.arena_words as i64 - counts.arena_words as i64, limit.hash_ops as i64 - counts.hash_ops as i64);
    }
    let limit = &env.room.clone().unwrap();
    assert!(raw.fits(limit));
    assert_eq!(result.is_ok(), counts.fits(limit));
    assert!(w.batch.claims().is_empty());
    assert_eq!(sealed.claims().len(), 1);
    let report = draft.proof_budget(&env).unwrap();
    assert!(!report.pending);
    let usage = report.step.unwrap();
    assert_eq!(usage.published_words, words);
    assert_eq!(usage.used, counts);
    assert_eq!(report.step_limit.as_ref(), Some(limit));
    assert_eq!(usage.shortage(Stage::Recursive, report.recursive_limit.as_ref().unwrap()), None);
    let mut short = counts.clone();
    short.hash_ops -= 1;
    assert_eq!(usage.shortage(Stage::Published, &short).unwrap().resource, Resource::Hashes);
    let i = short.activations.iter().position(|n| *n > 0).unwrap();
    short.activations[i] -= 1;
    assert_eq!(usage.shortage(Stage::Published, &short).unwrap().resource, Resource::Region(i));
    short.activations.pop();
    assert_eq!(usage.shortage(Stage::Published, &short).unwrap().resource, Resource::Regions);
    assert_eq!(report.programs.len(), 1);
    for (i, program) in report.programs.iter().enumerate() {
        let d = &program.demand;
        assert_eq!((program.at, program.left), (0, 0));
        assert_eq!(d.companion, Companion::Raw);
        assert!(!d.first);
        let free: [usize; 9] = std::array::from_fn(|j| d.limits.lanes[j] - d.pair.lanes[j]);
        println!("program {i} + {:?}, left={free:?} words={} wire={:?}",
            d.companion, d.limits.arena_words - d.pair.arena_words, d.wire);
    }
    let mut log = Vec::new();
    draft.write_proof_budget(&env, false, &mut log).unwrap();
    let text = String::from_utf8(log).unwrap();
    assert!(text.contains("claim 0 beside Raw, 0 Left"));
    assert!(text.contains(&format!("draft {} arena words", limit.arena_words - counts.arena_words)));
    let mut concealed = Vec::new();
    draft.write_proof_budget(&env, true, &mut concealed).unwrap();
    assert_eq!(concealed, opaque[0].2, "blind work outside the draft also suppresses detail");
    assert!(draft.write_proof_budget(&env, false, &mut &mut [][..]).is_err());
    assert_eq!(draft.w.batch.claims().len(), 0, "preview leaked the seal");
    assert_eq!(draft.w.batch.tile_counts().unwrap(), raw);
    let public = PublicPart { slot: 1, prices: [1, 1, 1_000], items: vec![item.clone().into()], ..Default::default() };
    let mut made = assemble(&mut env, &state, &public, &[], false).unwrap();
    assert!(made.results[0].is_ok());
    assert_eq!(made.tape.claims.len(), sealed.claims().len());
    let actual = SemTileCounts::of(&made.tape.run().unwrap());
    assert_eq!(actual.activations, counts.activations);
    assert_eq!(actual.hash_ops, counts.hash_ops);
    assert!(actual.arena_words <= counts.arena_words);
    println!("actual={} words, reserved={} words", actual.arena_words, counts.arena_words);
    // The producer now supplies DirectoryWork. Its installed descriptor,
    // binding and actual claim position must reproduce the draft prediction.
    let proved = assemble(&mut env, &state, &public, &[], true).unwrap();
    assert!(proved.results[0].is_ok());
    assert!(matches!(&proved.proofs[..], [Proof::Directory(_)]));
    let shown: Vec<_> = crate::core::taken_in(&proved.proofs).collect();
    let keys = crate::core::tree_keys().unwrap();
    let check = |inst: &Root| {
        let steps = crate::core::inside(&shown).unwrap();
        crate::core::plan::preflight(steps, inst, &proved.tape.claims, crate::core::SPAN_ROOM, &keys)
            .map(|plan| plan.programs)
    };
    let closed = check(&env.inst).unwrap();
    assert_eq!(closed.len(), 1);
    assert_eq!((closed[0].at, closed[0].left), (0, 0));
    assert_eq!(closed[0].demand, report.programs[0].demand);
    let mut other = env.inst;
    other[0] ^= 1;
    assert!(check(&other).is_err(), "a descriptor alone cannot bind another ledger");
    // Pin the actual measured boundary. One more deposit crowds out
    // exactly the same signed setup that fits an otherwise empty draft.
    assert!(counts.arena_words <= limit.arena_words);
    env.room.as_mut().unwrap().arena_words = counts.arena_words;
    let first = Entry { of: Deposit::value(1, solana_key(&[8; 32])), brings: vec![] };
    let mut full = Draft::new(&mut env, &state, &[first]).unwrap();
    let before = full.w.batch.tile_counts().unwrap();
    let e = full.offer(&mut env, item.clone().into()).unwrap_err();
    assert_eq!(full.capacity(&e), Some(Capacity::RetryAlone));
    assert_eq!(full.w.batch.tile_counts().unwrap(), before);
    let mut alone = Draft::new(&mut env, &state, &[]).unwrap();
    alone.offer(&mut env, item.clone().into()).unwrap();
    // One word less fails even alone. The raw edit and seal still fit.
    env.room.as_mut().unwrap().arena_words -= 1;
    let mut empty = Draft::new(&mut env, &state, &[]).unwrap();
    let e = empty.offer(&mut env, item.into()).unwrap_err();
    assert_eq!(empty.capacity(&e), Some(Capacity::TooLargeAlone));
    assert!(!e.contains("send it for the next"));
    assert!(empty.w.book.is_empty() && empty.w.batch.claims().is_empty());
    let Err(Refusal::Short(s)) = w.admission(&env, |_, _| ()) else { panic!("expected a publication shortage") };
    assert_eq!((s.stage, s.resource, s.needed, s.available),
        (Stage::Published, Resource::ArenaWords, counts.arena_words, counts.arena_words - 1));
    assert_eq!(w.batch.tile_counts().unwrap(), raw);
    assert!(empty.capacity("invalid signature").is_none());
    // Substituting a foreign registry cannot produce a budget.
    env.room.as_mut().unwrap().arena_words += 1;
    env.below.as_mut().unwrap().tree[0] ^= 1;
    assert!(matches!(alone.proof_budget(&env), Err(Refusal::Other(e)) if e.contains("descriptor tree")));
}
