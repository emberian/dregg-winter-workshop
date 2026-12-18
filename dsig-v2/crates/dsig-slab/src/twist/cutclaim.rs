//! Split the existing two-turn UMEM chain at a process boundary. The framing here is
//! test-only. Sharing the replay seed gives Bob **all** opening coins for the cut.

use super::*;
use crate::hidden::HiddenProof;
use crate::zk::ZkSlabOpening;
use dsig_binfield::BinZkProfile;
use dsig_binfield::wire::{Reader, Writer};
use dsig_twist::{
    BoundaryClaim, Op, TwistContinuationProof, UmemBoundary, UmemError, UmemOpening, UmemRoot, UmemUniformState,
    boundary_claim_holds, commit_umem_uniform, open_umem_uniform, umem_bit_vars, verify_umem_uniform,
};
use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

const PROFILE: BinZkProfile = BinZkProfile::Everyday80;

// Fixed shape, committed endpoints. The turn's redundant final_root is reconstructed
// from its boundary. Slab opening consumes the remainder of the turn.
fn encode_turn(turn: &UmemTurnProof) -> Vec<u8> {
    assert_eq!(turn.twist.final_root, turn.boundary.final_root);
    let mut w = Writer::new();
    w.part(&turn.boundary.to_bytes());
    for claim in [turn.twist.init_claim.as_ref().unwrap(), &turn.twist.final_claim] {
        w.exts(&claim.point);
        w.ext(claim.value);
    }
    let start = w.len();
    let proof = &turn.twist.twist;
    proof.write_with(&mut w, &proof.inner().to_bytes());
    let slab = turn.opening.to_bytes();
    eprintln!("turn: roots+claims={start} hidden={} slab={}", w.len() - start, slab.len());
    w.part(&slab);
    w.finish()
}

fn decode_turn(p: &TwistParams, bytes: &[u8]) -> Option<UmemTurnProof> {
    let mut r = Reader::new(bytes);
    let boundary = UmemBoundary { init_root: UmemRoot::read_from(&mut r)?, final_root: UmemRoot::read_from(&mut r)? };
    let mut claim = || Some(BoundaryClaim { point: r.exts(umem_bit_vars(p.log_k))?, value: r.ext()? });
    let init_claim = Some(claim()?);
    let final_claim = claim()?;
    let twist = HiddenProof::read_with(&mut r, |b| TwistContinuationProof::from_bytes(p, true, b))?;
    Some(UmemTurnProof {
        boundary,
        twist: UmemTwistSlabProof { twist, final_root: boundary.final_root, init_claim, final_claim },
        opening: ZkSlabOpening::from_bytes(r.rest())?,
    })
}

fn part<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let len = r.count()?;
    r.part(len)
}

// Public, fixed two-turn receipt. Derive roots from the turns and leave the
// redundant interior link for verify_umem_chain to check.
fn decode_receipt(p: &TwistParams, bytes: &[u8]) -> Option<UmemChainProof> {
    let mut r = Reader::new(bytes);
    let first = decode_turn(p, part(&mut r)?)?;
    let second = decode_turn(p, part(&mut r)?)?;
    let initial = UmemOpening::from_bytes(part(&mut r)?, PROFILE)?;
    let shared = UmemOpening::from_bytes(part(&mut r)?, PROFILE)?;
    let last = UmemOpening::from_bytes(r.rest(), PROFILE)?;
    Some(UmemChainProof {
        roots: vec![first.boundary.init_root, first.boundary.final_root, second.boundary.final_root],
        turns: vec![first, second],
        boundary_openings: vec![initial, shared, last],
    })
}

fn alice(layout: &Layout, p: &TwistParams) -> Result<(UmemBoundary, Vec<u8>), UmemChainError> {
    let start = Instant::now();
    let mut rng = XofRng::from_os().unwrap();
    let mut seed = [0; 32];
    XofRng::from_os().unwrap().fill(&mut seed);
    let data: Vec<_> = (0..32).map(|i| 0xabcd_0000 + i).collect();
    let ops: Vec<_> = (0..1 << p.log_t)
        .map(|i| if i < 32 { Op::Write(i, 0x1111_0000_0000_0000 | u64::from(i)) } else { Op::Read(i % 32) })
        .collect();
    let (trace, post) = TwistWitness::execute_ops(p, &Init::Image(data.clone()), &ops)?;
    let (init_root, initial) = commit_umem_uniform(p.log_k, data, PROFILE, dsig_binfield::Destination::Offchain, &mut rng)?;
    let (final_root, cut) = commit_umem_uniform(p.log_k, post, PROFILE, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed(seed))?;
    let turn = prove_umem_turn(layout, "ram", p, 0, &trace, &initial, &cut, PROFILE, dsig_binfield::Destination::Offchain, &mut rng)?;
    let claims = boundary_claims(std::slice::from_ref(&turn), 0)?;
    let opening = open_umem_uniform(initial, &claims, &mut boundary_opening_transcript(0, init_root))?;
    let elapsed = start.elapsed();

    let mut packet = Writer::new();
    packet.part(&seed);
    for &word in &cut.memory().data {
        packet.word(word);
    }
    assert_eq!(packet.len(), 288);
    drop(cut);
    let proof = encode_turn(&turn);
    packet.count(proof.len());
    packet.part(&proof);
    let opening = opening.to_bytes();
    packet.part(&opening);
    eprintln!("Alice {elapsed:?}: turn={} initial={} packet={}", proof.len(), opening.len(), packet.len());
    Ok((UmemBoundary { init_root, final_root }, packet.finish()))
}

fn restore(p: &TwistParams, pinned: UmemRoot, private: &[u8]) -> Result<UmemUniformState, UmemError> {
    let (seed, words) = private.split_first_chunk::<32>().ok_or(UmemError::Shape)?;
    if words.len() != 8 << p.log_k {
        return Err(UmemError::Shape);
    }
    let data = words.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
    let (root, state) = commit_umem_uniform(p.log_k, data, PROFILE, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed(*seed))?;
    if root != pinned {
        return Err(UmemError::BoundaryMismatch);
    }
    Ok(state)
}

fn bob(layout: &Layout, p: &TwistParams, pins: UmemBoundary, packet: &[u8]) -> Result<(), UmemChainError> {
    let start = Instant::now();
    let mut r = Reader::new(packet);
    let private = r.part(32 + (8 << p.log_k)).ok_or(UmemChainError::Shape)?;
    let first_bytes = part(&mut r).ok_or(UmemChainError::Shape)?;
    let first = decode_turn(p, first_bytes).ok_or(UmemChainError::Shape)?;
    let initial = UmemOpening::from_bytes(r.rest(), PROFILE).ok_or(UmemChainError::Shape)?;
    if first.boundary != pins {
        return Err(UmemChainError::BoundaryLinkMismatch { turn: 0 });
    }
    let replay = Instant::now();
    let cut = restore(p, pins.final_root, private)?;
    let replay = replay.elapsed();
    verify_umem_turn(layout, "ram", p, 0, &first, PROFILE, dsig_binfield::Destination::Offchain)?;
    let claims = boundary_claims(std::slice::from_ref(&first), 0)?;
    verify_umem_uniform(
        p.log_k,
        pins.init_root,
        &claims,
        &initial,
        PROFILE,
        dsig_binfield::Destination::Offchain,
        &mut boundary_opening_transcript(0, pins.init_root),
    )?;
    let mem = cut.memory();
    if !boundary_claim_holds(p.log_k, &mem.data, &mem.blind, &first.twist.final_claim) {
        return Err(UmemError::BoundaryMismatch.into());
    }
    eprintln!("Bob decode + replay + checks {:?} (replay {replay:?})", start.elapsed());

    // Negative controls: change one seed bit or one data bit, retaining the original pin.
    for i in [0, 32 + 8 * 13] {
        let mut bad = private.to_vec();
        bad[i] ^= 1;
        assert!(matches!(restore(p, pins.final_root, &bad), Err(UmemError::BoundaryMismatch)));
    }

    // Only now choose Bob's update, using the authenticated image and fresh local randomness.
    let start = Instant::now();
    let mut rng = XofRng::from_os().unwrap();
    let delta = rng.next_u64() | 1;
    let ops: Vec<_> = (0..1 << p.log_t)
        .map(|i| match i {
            32..64 => Op::Write(i - 32, mem.data[i as usize - 32] ^ delta),
            _ => Op::Read(i % 32),
        })
        .collect();
    let (trace, post) = TwistWitness::execute_ops(p, &Init::Image(mem.data.clone()), &ops)?;
    assert_eq!(&trace.rv[..32], &mem.data);
    let (end, last) = commit_umem_uniform(p.log_k, post, PROFILE, dsig_binfield::Destination::Offchain, &mut rng)?;
    let second = prove_umem_turn(layout, "ram", p, 1, &trace, &cut, &last, PROFILE, dsig_binfield::Destination::Offchain, &mut rng)?;
    let turns = vec![first, second];
    let prove = start.elapsed();
    let start = Instant::now();
    // No resampling pinned roots on BlindingSpan or GeneralPosition. One opening for both neighbors.
    let joint = boundary_claims(&turns, 1)?;
    assert_eq!(joint.len(), 2);
    let shared = open_umem_uniform(cut, &joint, &mut boundary_opening_transcript(1, pins.final_root))?;
    let finish = open_umem_uniform(last, &boundary_claims(&turns, 2)?, &mut boundary_opening_transcript(2, end))?;
    let openings = start.elapsed();

    let second = encode_turn(&turns[1]);
    let mut receipt = Writer::new();
    for bytes in [first_bytes, &second, &initial.to_bytes(), &shared.to_bytes()] {
        receipt.count(bytes.len());
        receipt.part(bytes);
    }
    receipt.part(&finish.to_bytes());
    let receipt = receipt.finish();
    let chain = decode_receipt(p, &receipt).ok_or(UmemChainError::Shape)?;
    assert_eq!(chain.roots, [pins.init_root, pins.final_root, end]);
    let start = Instant::now();
    verify_umem_chain(layout, "ram", p, &chain, PROFILE, dsig_binfield::Destination::Offchain)?;
    let verify = start.elapsed();
    let sizes: Vec<_> = chain.boundary_openings.iter().map(|o| o.to_bytes().len()).collect();
    eprintln!("Bob prove={prove:?} openings={openings:?} verify_chain={verify:?}");
    eprintln!("second={} boundaries={sizes:?} receipt={}", second.len(), receipt.len());
    Ok(())
}

#[test]
fn split_umem_handoff() {
    const CHILD: &str = "DSIG_TEST_CUTCLAIM_BOB";
    let p = params(5, 10).unwrap();
    let names = segments(&p).map(|(s, v)| (format!("ram/{s}"), v));
    let layout = Layout::new(&names.each_ref().map(|(name, v)| (name.as_str(), *v))).unwrap();
    if std::env::var_os(CHILD).is_some() {
        // Trusted test fixture (two tagged D48 pins), followed by the untrusted handoff.
        let mut input = Vec::new();
        std::io::stdin().read_to_end(&mut input).unwrap();
        let mut r = Reader::new(&input);
        let pins = UmemBoundary {
            init_root: UmemRoot::read_from(&mut r).unwrap(),
            final_root: UmemRoot::read_from(&mut r).unwrap(),
        };
        bob(&layout, &p, pins, r.rest()).unwrap();
        println!("cutclaim verified");
        return;
    }
    let (pins, packet) = alice(&layout, &p).unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "twist::cutclaim::split_umem_handoff", "--nocapture"])
        .env(CHILD, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut pipe = child.stdin.take().unwrap();
    pipe.write_all(&pins.to_bytes()).unwrap();
    pipe.write_all(&packet).unwrap();
    drop(pipe);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success() && String::from_utf8_lossy(&output.stdout).contains("cutclaim verified"));
}
