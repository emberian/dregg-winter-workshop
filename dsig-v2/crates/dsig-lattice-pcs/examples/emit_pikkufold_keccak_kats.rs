//! Emit real Rust-generated `Standard128` (`>= 128.2b` quantum Core-SVP) `PikkuFoldKeccak` (`PKFK`)
//! EVM KAT proof envelopes + lowercase hex fixtures into `dreggference/evm/artifacts/kats/` for
//! Foundry `vm.etch` verification against Lean-emitted `PikkuFoldVerifier.bin` & `DreggFiSpineBridge.bin`.

use std::fs;
use std::path::PathBuf;

use dsig_field::keccak::Keccak256;
use dsig_field::rng::SplitMix64;
use dsig_lattice_pcs::pikkufold::{
    build_evm_pikkufold_keccak_kat, encode_evm_pikkufold_proof, pikkufold_bytes_to_hex,
    pikkufold_keccak_vk_digest, verify_evm_pikkufold_keccak_envelope_with_scratch,
    PikkuFoldParams, PikkuFoldProverState, PikkuFoldScratch, SoftwareKeccak256,
};
use dsig_lattice_pcs::radix8_ajtai::{
    pack_ring256_q49, Radix8AjtaiCrs, Radix8Modulus, DEG256, RING256_Q49_BYTES,
};

fn keccak_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Keccak256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize()
}

fn commit_packed(crs: &Radix8AjtaiCrs, w_i8: &[i8]) -> Vec<u8> {
    let cm_rings = crs.commit_vector_ring_schoolbook(w_i8);
    let mut out = vec![0u8; crs.kappa * RING256_Q49_BYTES];
    for (r, poly) in cm_rings.iter().enumerate() {
        let dst: &mut [u8; RING256_Q49_BYTES] =
            (&mut out[r * RING256_Q49_BYTES..(r + 1) * RING256_Q49_BYTES])
                .try_into()
                .unwrap();
        pack_ring256_q49(poly, dst);
    }
    out
}

fn write_kat(dir: &PathBuf, name: &str, vk: &[u8; 32], stmt: &[u8; 32], env: &[u8]) {
    fs::write(dir.join(format!("{name}.bin")), env).unwrap();
    fs::write(dir.join(format!("{name}.hex")), format!("{}\n", pikkufold_bytes_to_hex(env))).unwrap();
    // Write 64-byte header file `vkDigest (32 B) || statementsRoot (32 B)` for zero-parsing Foundry loads!
    let mut meta = [0u8; 64];
    meta[0..32].copy_from_slice(vk);
    meta[32..64].copy_from_slice(stmt);
    fs::write(dir.join(format!("{name}.meta.bin")), meta).unwrap();
    println!(
        "{name}: proof={} B | vk=0x{} | stmt=0x{}",
        env.len(),
        pikkufold_bytes_to_hex(vk),
        pikkufold_bytes_to_hex(stmt),
    );
}

fn main() {
    let out_dir = std::env::args_os().nth(1).map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../dreggference/evm/artifacts/kats")
    });
    fs::create_dir_all(&out_dir).unwrap();

    // 1. Standard128 LRP (kappa = 4, v_rings = 4, 4,096 dense ternary weights, real Ajtai commitment)
    {
        let params = PikkuFoldParams::standard128_lrp_keccak(4);
        let crs_seed = [0x42u8; 32];
        let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << 4, crs_seed);
        let mut rng = SplitMix64::new(0x504B_464B_0001);
        let w: Vec<i8> = (0..(1 << 4) * DEG256)
            .map(|_| ((rng.next_u64() % 3) as i8) - 1)
            .collect();
        let cm = commit_packed(&crs, &w);
        let stmt = keccak_parts(&[b"DRGFI/KAT/S128_LRP_V4/v1"]);
        let kat = build_evm_pikkufold_keccak_kat(params, crs_seed, stmt, &w, &cm).unwrap();
        write_kat(&out_dir, "s128_lrp_v4", &kat.vk_digest, &kat.statements_root, &kat.proof_envelope);
    }

    // 2. Standard128 TTRP (kappa = 4, v_rings = 4, real Ajtai commitment)
    {
        let params = PikkuFoldParams::standard128_keccak(4);
        let crs_seed = [0x43u8; 32];
        let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << 4, crs_seed);
        let mut rng = SplitMix64::new(0x504B_464B_0002);
        let w: Vec<i8> = (0..(1 << 4) * DEG256)
            .map(|_| ((rng.next_u64() % 3) as i8) - 1)
            .collect();
        let cm = commit_packed(&crs, &w);
        let stmt = keccak_parts(&[b"DRGFI/KAT/S128_TTRP_V4/v1"]);
        let kat = build_evm_pikkufold_keccak_kat(params, crs_seed, stmt, &w, &cm).unwrap();
        write_kat(&out_dir, "s128_ttrp_v4", &kat.vk_digest, &kat.statements_root, &kat.proof_envelope);
    }

    // 3. Standard128 LRP N = 2^28 (kappa = 6), verifier transcript only.
    // The zero commitment is a placeholder. This fixture checks the envelope
    // and fold transcript, and cannot establish a checkpoint opening for the tile.
    {
        let params = PikkuFoldParams::standard128_lrp_keccak(20);
        let crs_seed = [0x28u8; 32];
        let mut rng = SplitMix64::new(0x28_4B4B);
        let tile: Vec<i8> = (0..16 * DEG256)
            .map(|_| match rng.next_u64() & 15 {
                0 => -1,
                1 => 1,
                _ => 0,
            })
            .collect();
        let cm_fresh = vec![0u8; params.cm_packed_bytes()];
        let stmt = keccak_parts(&[b"DRGFI/KAT/S128_LRP_N28/v1"]);
        let mut prover = PikkuFoldProverState::new([0u8; 32], crs_seed, params);
        let (proof, _) = prover
            .prove_fold_step_periodic_n28::<SoftwareKeccak256>(&tile, params.b_fresh, &cm_fresh, &stmt)
            .unwrap();
        let vk = pikkufold_keccak_vk_digest(&crs_seed, &params);
        let env = encode_evm_pikkufold_proof(&crs_seed, &cm_fresh, &proof);
        let mut scratch = Box::new(PikkuFoldScratch::zeroed());
        verify_evm_pikkufold_keccak_envelope_with_scratch(&vk, &stmt, &env, &mut scratch).unwrap();
        write_kat(&out_dir, "s128_lrp_n28", &vk, &stmt, &env);
    }

    // 4. End-to-end `DreggFiSpineBridge` height-1 upfront validity settlement fixture!
    // Mirrors `DreggFiSpineBridgeTest._buildBlock(1, MUT_NONE)` bit-for-bit (`sourceDomainId = 1`,
    // `payoutsTotal = 1.5 ether`, `block.timestamp = 1_700_000_000`)!
    {
        let spine_id = keccak_parts(&[b"dreggfi.layerless.spine.v1"]);
        let genesis_tip = keccak_parts(&[b"spine.genesis.tip.v1"]);
        let genesis_agent = keccak_parts(&[b"spine.genesis.agent.v1"]);
        let spine_scope = keccak_parts(&[b"DRGPOOL5/SPINE/SCOPE/v1", &spine_id, &genesis_tip]);

        let zero32 = [0u8; 32];
        let max32 = [0xffu8; 32];
        let mut nf_key = [0u8; 32];
        nf_key[29] = 0x12;
        nf_key[30] = 0x34;
        nf_key[31] = 0x56;
        let agent2 = keccak_parts(&[b"agent.2"]);
        let mut recipient = [0u8; 20];
        recipient[18] = 0x0b;
        recipient[19] = 0x0b;
        let mut solver = [0u8; 20];
        solver[18] = 0x50;
        solver[19] = 0x1f;
        let amount_15eth: u128 = 1_500_000_000_000_000_000;
        let ts: u64 = 1_700_000_000;

        let pay_nonce = keccak_parts(&[b"direct.payout.1"]);
        let fill_nonce = keccak_parts(&[b"xc.payout.1"]);
        let target_scope = keccak_parts(&[b"target.scope"]);
        let xc_intent = keccak_parts(&[b"xc.intent"]);
        let xc_fillkey = keccak_parts(&[b"xc.fillkey"]);

        let pay_leaf = keccak_parts(&[
            b"DRGSPV02/EVM/OUTBOX/v1",
            &spine_scope,
            &zero32,
            &zero32,
            &zero32,
            &zero32,
            &recipient,
            &amount_15eth.to_be_bytes(),
            &pay_nonce,
            &ts.to_be_bytes(),
            &zero32,
            &[0u8; 16],
        ]);
        let fill_leaf = keccak_parts(&[
            b"DRGSPV02/EVM/OUTBOX/v1",
            &spine_scope,
            &target_scope,
            &xc_intent,
            &xc_fillkey,
            &zero32,
            &solver,
            &0u128.to_be_bytes(),
            &fill_nonce,
            &ts.to_be_bytes(),
            &zero32,
            &[0u8; 16],
        ]);
        let mnode = |l: &[u8; 32], r: &[u8; 32]| keccak_parts(&[b"DRGSPV02/EVM/NODE/v1", l, r]);
        let empty_pair = mnode(&zero32, &zero32);
        let r2 = mnode(&mnode(&pay_leaf, &fill_leaf), &empty_pair);

        let nft_leaf = |lo: &[u8; 32], hi: &[u8; 32]| keccak_parts(&[b"DRGSPNFT/LEAF/v1", lo, hi]);
        let nft_node = |l: &[u8; 32], r: &[u8; 32]| keccak_parts(&[b"DRGSPNFT/NODE/v1", l, r]);
        let post_nft_tree = nft_node(&nft_leaf(&zero32, &nf_key), &nft_leaf(&nf_key, &max32));
        let post_nft = keccak_parts(&[b"DRGSPNFT/STATE/v1", &post_nft_tree, &2u64.to_be_bytes()]);

        let receipts_commit = keccak_parts(&[b"upfront.verified.receipts.1"]);
        let lane_vk_commit = keccak_parts(&[b"upfront.verified.lanes.1"]);
        let height: u64 = 1;
        let outbox_count: u64 = 2;
        let batch_count: u32 = 2;

        let tip_root = keccak_parts(&[
            b"DRGSPT04/EVM/TIP/v1",
            &height.to_be_bytes(),
            &genesis_tip,
            &r2,
            &post_nft,
            &receipts_commit,
            &lane_vk_commit,
            &genesis_agent,
            &agent2,
            &amount_15eth.to_be_bytes(),
            &outbox_count.to_be_bytes(),
            &batch_count.to_be_bytes(),
        ]);
        let source_domain_id: u64 = 1;
        let bridge_stmt = keccak_parts(&[
            b"DRGSPT05/EVM/VALIDITY/v1",
            &spine_scope,
            &height.to_be_bytes(),
            &genesis_tip,
            &tip_root,
            &r2,
            &post_nft,
            &receipts_commit,
            &lane_vk_commit,
            &genesis_agent,
            &agent2,
            &amount_15eth.to_be_bytes(),
            &outbox_count.to_be_bytes(),
            &batch_count.to_be_bytes(),
            &source_domain_id.to_be_bytes(),
        ]);

        let params = PikkuFoldParams::standard128_lrp_keccak(4);
        let crs_seed = [0x5Au8; 32];
        let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << 4, crs_seed);
        let mut rng = SplitMix64::new(0x504B_464B_0004);
        let w: Vec<i8> = (0..(1 << 4) * DEG256)
            .map(|_| ((rng.next_u64() % 3) as i8) - 1)
            .collect();
        let cm = commit_packed(&crs, &w);
        let kat = build_evm_pikkufold_keccak_kat(params, crs_seed, bridge_stmt, &w, &cm).unwrap();
        write_kat(
            &out_dir,
            "s128_bridge_tip_dom1",
            &kat.vk_digest,
            &kat.statements_root,
            &kat.proof_envelope,
        );
    }

    // 5. A fault-3 answer of the bridge's court: the receipt of the only lane of the tip in
    // `PikkuFoldVerifierTest.test_FaultCourtAcceptsRealPikkuFoldLaneReceipt`.
    {
        let spine_id = keccak_parts(&[b"dreggfi.layerless.spine.v1"]);
        let genesis_tip = keccak_parts(&[b"spine.genesis.tip.v1"]);
        let spine_scope = keccak_parts(&[b"DRGPOOL5/SPINE/SCOPE/v1", &spine_id, &genesis_tip]);
        let params = PikkuFoldParams::standard128_lrp_keccak(4);
        let crs_seed = [0x5Bu8; 32];
        let vk = pikkufold_keccak_vk_digest(&crs_seed, &params);
        let zero32 = [0u8; 32];
        let lane_leaf = keccak_parts(&[
            b"DRGSPT05/EVM/LANE/v1",
            &vk,
            &keccak_parts(&[b"pq.lane.nullifier"]),
            &genesis_tip,
            &keccak_parts(&[b"pq.lane.nft.prev"]),
            &keccak_parts(&[b"pq.lane.nft.post"]),
            &keccak_parts(&[b"spine.genesis.agent.v1"]),
            &keccak_parts(&[b"agent.2"]),
            &keccak_parts(&[b"pq.lane.outbox"]),
            &0u64.to_be_bytes(),
            &keccak_parts(&[b"pq.lane.outbox"]),
            &zero32,
            &0u128.to_be_bytes(),
            &0u128.to_be_bytes(),
        ]);
        let stmt = keccak_parts(&[b"DRGSPT05/EVM/LSTMT/v1", &spine_scope, &lane_leaf]);
        let crs = Radix8AjtaiCrs::setup(Radix8Modulus::Q49, params.kappa as usize, 1 << 4, crs_seed);
        let mut rng = SplitMix64::new(0x504B_464B_0005);
        let w: Vec<i8> = (0..(1 << 4) * DEG256)
            .map(|_| ((rng.next_u64() % 3) as i8) - 1)
            .collect();
        let cm = commit_packed(&crs, &w);
        let kat = build_evm_pikkufold_keccak_kat(params, crs_seed, stmt, &w, &cm).unwrap();
        assert_eq!(kat.vk_digest, vk);
        write_kat(&out_dir, "s128_bridge_lane", &kat.vk_digest, &kat.statements_root, &kat.proof_envelope);
    }
}
