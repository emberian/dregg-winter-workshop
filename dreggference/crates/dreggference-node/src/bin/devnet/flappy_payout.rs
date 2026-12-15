//! Offline sponsor of a Flappy run. The trusted quote comes from the sponsor,
//! separately from the portable game bundle. This host decides eligibility and
//! pays local lamports. It cannot redeem the game's advertised micro-DRG note.
use super::*;
use dreggference_node::chain::artifact_bounty::ArtifactBounty;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Quote {
    escrow_id_hex: String,
    dungeon_root_hex: String,
    prover_pk_commit_hex: String,
    winner_owner_root_hex: String,
    bounty_note_commitment_hex: String,
    bounty_micro_drg: u64,
    profile_id: u8,
    recipient: String,
    reward_lamports: u64,
}

#[derive(PartialEq, Eq)]
struct Anchors {
    escrow_id: [u8; 32],
    dungeon: [u8; 32],
    prover: [u8; 32],
    owner: [u8; 32],
    note: [u8; 32],
    micro_drg: u64,
    profile_id: u8,
}

impl Anchors {
    // The same economic job survives different run tapes, attestations,
    // nullifiers and randomized proof bytes. Each has a separate receipt.
    fn obligation(&self, recipient: Address, lamports: u64) -> [u8; 32] {
        keccak256_parts(&[
            b"FLAPPY_DREGGON/LITESVM_SPONSOR/v1",
            flappy_run_slbc_circuit().digest50(),
            &self.escrow_id,
            &self.dungeon,
            &self.prover,
            &self.owner,
            &self.note,
            &self.micro_drg.to_le_bytes(),
            &[self.profile_id],
            recipient.as_ref(),
            &lamports.to_le_bytes(),
        ])
    }
}

const MAX_TICKS: u64 = 1600;

// The SLBC verifies an attestation of the run facts. A sponsor additionally
// checks the actual play, using an opt-in public bit per frame. No game
// session key or causal-VOLE randomness leaves the player.
fn check_replay(
    grid: &dungeon::DungeonGrid,
    run: &DecodedFlappyRunProof,
    tape: &[u8],
) -> Result<(), String> {
    if run.ticks > MAX_TICKS
        || tape.len() != run.ticks.div_ceil(8) as usize
        || (run.ticks % 8 != 0 && tape[tape.len() - 1] >> (run.ticks % 8) != 0)
    {
        return Err("noncanonical replay tape".into());
    }
    let mut state = physics::PhysicsState::new(&run.dungeon_merkle_root);
    for tick in 0..run.ticks as usize {
        let flap = (tape[tick / 8] >> (tick % 8)) & 1 == 1;
        state
            .step(grid, flap)
            .ok_or("replay has inputs after the game ended")?;
    }
    if state.status != physics::RunStatus::Cleared
        || state.tick != run.ticks
        || state.score != run.final_score
        || state.crystals_collected != run.crystals
        || state.portals_used != run.portals
        || state.input_tape_commit(&run.dungeon_merkle_root) != run.input_tape_commit
    {
        return Err("replay does not match attested game".into());
    }
    Ok(())
}

pub(super) struct FundedGame {
    grid: dungeon::DungeonGrid,
    anchors: Anchors,
    recipient: Address,
    reward: u64,
    bank: ArtifactBounty,
}

impl FundedGame {
    pub(super) fn fund(quote: Quote) -> Result<Self, String> {
        let anchors = Anchors {
            escrow_id: hex_decode_fixed(&quote.escrow_id_hex)?,
            dungeon: hex_decode_fixed(&quote.dungeon_root_hex)?,
            prover: hex_decode_fixed(&quote.prover_pk_commit_hex)?,
            owner: hex_decode_fixed(&quote.winner_owner_root_hex)?,
            note: hex_decode_fixed(&quote.bounty_note_commitment_hex)?,
            micro_drg: quote.bounty_micro_drg,
            profile_id: quote.profile_id,
        };
        if anchors.micro_drg == 0 || MicroVoleithProfile::from_id(anchors.profile_id).is_none() {
            return Err("invalid game amount or profile".into());
        }
        let recipient = Address::from_str(&quote.recipient).map_err(|e| e.to_string())?;
        let key = ed25519_dalek::VerifyingKey::from_bytes(recipient.as_array())
            .map_err(|_| "recipient must be a wallet signing key")?;
        if key.is_weak() {
            return Err("weak recipient key".into());
        }
        let grid = (0..3)
            .map(dungeon::builtin_dungeon)
            .find(|grid| grid.merkle_root() == anchors.dungeon)
            .ok_or("sponsor accepts built-in dungeons only")?;
        let reward = quote.reward_lamports;
        let bank = ArtifactBounty::fund(anchors.obligation(recipient, reward), reward)?;
        Ok(Self {
            grid,
            anchors,
            recipient,
            reward,
            bank,
        })
    }

    /// The caller can submit proof bytes. No caller-selected recipient,
    /// payout amount or daemon acknowledgement enters the decision.
    pub(super) fn settle(&mut self, wire: &[u8], tape: &[u8]) -> Result<Value, String> {
        if self.bank.paid().is_some() {
            return Err("bounty already paid".into());
        }
        let run = decode_flappy_fdrp0002(wire)?;
        let proven = Anchors {
            escrow_id: run.bounty_app_tag,
            dungeon: run.dungeon_merkle_root,
            prover: run.prover_pk_commit,
            owner: run.winner_owner_root,
            note: run.bounty_note_commitment,
            micro_drg: run.bounty_amount,
            profile_id: run.profile.id(),
        };
        if self.anchors != proven || !run.claimable() {
            return Err("run does not match funded game".into());
        }
        check_replay(&self.grid, &run, tape)?;
        let (_, _, nf) = verify_flappy_fdrp0002_proof(&run)?;
        let obligation = proven.obligation(self.recipient, self.reward);
        let receipt =
            keccak256_parts(&[b"FLAPPY_DREGGON/SPONSOR_RECEIPT/v1", &obligation, &nf, wire]);
        self.bank.pay(obligation, receipt, self.recipient)?;
        if self.bank.paid() != Some((receipt, self.recipient))
            || self.bank.remaining() != 0
            || self.bank.balance(self.recipient) != self.reward
        {
            return Err("local bank payout could not be reconciled".into());
        }
        Ok(json!({
            "settlement": "local_litesvm_lamports",
            "obligation_hex": hex_encode(&obligation),
            "receipt_hex": hex_encode(&receipt),
            "bounty_nullifier_hex": hex_encode(&nf),
            "recipient": self.recipient.to_string(),
            "recipient_lamports": self.bank.balance(self.recipient),
            "retained_rent_lamports": self.bank.retained_rent(),
            "fees_lamports": self.bank.fees(),
            "compute_units": self.bank.cu(),
            "peak_cu": self.bank.peak_cu(),
            "signed_legacy_packet_bytes": self.bank.packet_bytes(),
            "wire_bytes": wire.len(),
            "replay_bytes": tape.len(),
            "replayed_ticks": run.ticks,
            "final_score": run.final_score,
        }))
    }

    #[cfg(test)]
    pub(super) fn bank(&mut self) -> &mut ArtifactBounty {
        &mut self.bank
    }
}

/// A fresh local bank per invocation. Sponsor funds first, then reads the
/// browser export. No RPC URL, wallet secret or daemon state is used.
pub(super) fn replay(args: &[String]) -> Result<(), String> {
    let read = |flag: &str| {
        let path = flag_val(args, flag).ok_or_else(|| format!("missing {flag}"))?;
        fs::read(path).map_err(|e| format!("{flag}: {e}"))
    };
    let quote = serde_json::from_slice(&read("--quote")?).map_err(|e| e.to_string())?;
    let mut game = FundedGame::fund(quote)?;
    let (wire, tape) = export_wire(&read("--bundle")?)?;
    println!("{}", game.settle(&wire, &tape)?);
    Ok(())
}

fn export_wire(bytes: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let bundle: Value = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    let wire = hex_decode_vec_bounded(
        bundle["proofHex"]
            .as_str()
            .ok_or("missing FDRP0002 proofHex")?,
        FLAPPY_MAX_PROOF_BYTES + 1024,
    )?;
    let tape = hex_decode_vec_bounded(
        bundle["flapsHex"]
            .as_str()
            .ok_or("missing public flapsHex")?,
        MAX_TICKS.div_ceil(8) as usize,
    )?;
    Ok((wire, tape))
}

#[test]
#[ignore = "runs the browser engine with Node"]
fn flappy_bounty_route_verifies_headless_wasm_payout() {
    let dir = tempfile::tempdir().unwrap();
    let run = dir.path().join("run");
    let winner = Keypair::new();
    // Keep the recipient secret outside the game. Use the same engine,
    // fog-limited autopilot, pre-run HUD and export as the browser.
    let runner =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../flappy-dreggon/scripts/funded-run.mjs");
    let status = std::process::Command::new("node")
        .arg(runner)
        .arg(&run)
        .arg(winner.pubkey().to_string())
        .arg("Qrom128")
        .status()
        .unwrap();
    assert!(status.success());
    let quote: Quote = serde_json::from_slice(&fs::read(run.join("quote.json")).unwrap()).unwrap();
    assert_eq!(quote.recipient, winner.pubkey().to_string());
    assert_eq!(quote.profile_id, MicroVoleithProfile::Qrom128.id());
    assert_eq!(quote.bounty_micro_drg, 250_000_000);
    assert_eq!(quote.reward_lamports, 2_500_000);
    let mut game = FundedGame::fund(quote).unwrap();
    let bundle = fs::read(run.join("bundle.json")).unwrap();
    let (wire, tape) = export_wire(&bundle).unwrap();
    let export: Value = serde_json::from_slice(&bundle).unwrap();
    let mut bad_tape = tape.clone();
    bad_tape[0] ^= 1;
    assert!(game.settle(&wire, &bad_tape).is_err());
    assert!(game.settle(&wire, &tape[..tape.len() - 1]).is_err());
    let mut bad_proof = wire.clone();
    let last = bad_proof.len() - 1;
    bad_proof[last] ^= 1;
    assert!(game.settle(&bad_proof, &tape).is_err());
    assert_eq!(game.bank.remaining(), 2_500_000);
    let paid = game.settle(&wire, &tape).unwrap();
    assert_eq!(
        game.settle(&wire, &tape).unwrap_err(),
        "bounty already paid"
    );
    assert_eq!(paid["bounty_nullifier_hex"], export["bountyNullifier"]);
    assert_eq!(paid["recipient_lamports"], 2_500_000);
    let destination = Keypair::new().pubkey();
    assert!(game.bank.respend(&Keypair::new(), destination).is_err());
    game.bank.respend(&winner, destination).unwrap();
    assert_eq!(game.bank.balance(winner.pubkey()), 0);
    assert_eq!(game.bank.balance(destination), 2_500_000);
    println!("WASM payout {paid}");
    println!(
        "after independent spend {} lamports fees={} CU={} peak={} signed_legacy_packets={:?}",
        game.bank.balance(destination),
        game.bank.fees(),
        game.bank.cu(),
        game.bank.peak_cu(),
        game.bank.packet_bytes()
    );
}
