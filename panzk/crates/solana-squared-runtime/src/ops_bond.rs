// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stake.so bond is indexed by voter. The independent operator funds it
//! and is the only authority that can unbond or collect it.
use super::*;

pub(super) fn register(by: &StakeKey, signer: &Path, amount: Option<u64>) -> Result<String, String> {
    let m = NetworkManifest::load(&by.manifest)?;
    m.proof_programs().ok_or("separate voter registration requires stake.so")?;
    let (client, owner) = by.open_with(&m)?;
    let key = load_ed25519_signing_key(signer)?;
    let voter = solana_keypair::Keypair::new_from_array(key.to_bytes());
    let address = voter.pubkey().to_bytes();
    if address == owner {
        return Err("the voter and funder must have different public keys".into());
    }
    let draw = crate::core::vrf_secret(&key).public().0;
    let (amount, vrf, candidate) = terms(&m, &client, address, amount, Some(draw))?;
    let units = client.bond_for(amount, &vrf, &voter)?;
    let status = if candidate { " outside the roster, no voting weight" } else { "" };
    Ok(format!("{} funded {amount} for voter {} ({units} units){status}", Pubkey::new_from_array(owner), voter.pubkey()))
}

fn terms(m: &NetworkManifest, client: &SolanaRpcL1Client, address: [u8; 32], amount: Option<u64>, draw: Option<[u64; 4]>) -> Result<(u64, [u64; 4], bool), String> {
    m.proof_programs().ok_or("separate voter registration requires stake.so")?;
    let existing = client.staker(&address)?;
    let seat = if let Some(roster) = &m.producers {
        roster.keys()?.iter().position(|k| k == &address).map(|index| &roster.list[index])
    } else {
        None
    };
    let candidate = m.producers.is_some() && seat.is_none();
    let (amount, vrf) = if let Some(seat) = seat {
        let vrf = dg(&decode_hex_exact::<32>("vrf_pubkey_hex", &seat.vrf_pubkey_hex)?);
        let missing = seat.stake.checked_sub(existing.as_ref().map_or(0, |s| s.bonded))
            .ok_or("voter already has more than its manifest stake")?;
        if amount.is_some_and(|n| n != missing) || missing == 0 {
            return Err(format!("this producer needs exactly {missing} more units in its bond"));
        }
        if draw.is_some_and(|key| key != vrf) {
            return Err("the draw key differs from this producer's manifest entry".into());
        }
        (missing, vrf)
    } else if candidate {
        // A new candidate can register its own draw key. Registration
        // cannot itself grant a seat or increase the voting total.
        let vrf = draw.filter(|k| *k != [0; 4]).ok_or("a candidate must supply its draw key")?;
        (amount.ok_or("give --amount to register outside the roster without voting weight")?, vrf)
    } else {
        // As for first_stake, a non-producing voter has no draw key.
        let n = match (amount, &existing) {
            (Some(n), _) => n,
            (None, None) => m.min_bond,
            _ => return Err("use --amount to add to an existing bond".into()),
        };
        (n, existing.as_ref().map_or([0; 4], |s| s.vrf))
    };
    if amount == 0 || existing.as_ref().is_some_and(|s| s.convicted || s.vrf != vrf || s.unbonding != 0) {
        return Err("need a positive bond and an eligible voter with the same registered draw key".into());
    }
    Ok((amount, vrf, candidate))
}

pub(super) fn approve(manifest: &Path, owner: Pubkey, signer: &Path, amount: Option<u64>, replace: Option<Pubkey>, out: &Path) -> Result<String, String> {
    use std::io::Write as _;
    let m = NetworkManifest::load(manifest)?;
    let key = load_ed25519_signing_key(signer)?;
    let voter = solana_keypair::Keypair::new_from_array(key.to_bytes());
    let client = SolanaRpcL1Client::from_manifest(&m, None, None)?;
    let draw = crate::core::vrf_secret(&key).public().0;
    let (n, vrf, candidate) = terms(&m, &client, voter.pubkey().to_bytes(), amount, Some(draw))?;
    let mut approval = client.approve_rebond(owner, &voter, n, &vrf, replace)?.to_vec();
    if candidate {
        approval.extend_from_slice(&bytes(&vrf));
    }
    std::fs::File::create_new(out).and_then(|mut f| f.write_all(&approval)).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(format!("{} approved {n} from {owner}. Submit before the blockhash expires.", voter.pubkey()))
}

pub(super) fn submit(manifest: &Path, funder: &Path, voter: Pubkey, amount: Option<u64>, replace: Option<Pubkey>, path: &Path) -> Result<String, String> {
    let m = NetworkManifest::load(manifest)?;
    let client = SolanaRpcL1Client::from_manifest(&m, None, Some(funder))?;
    let packet = std::fs::read(path).map_err(|e| e.to_string())?;
    // A candidate appends its draw key. Both signers commit to it in the
    // rebuilt instruction. A roster member must use the manifest's key.
    let draw = match packet.len() {
        96 => None,
        128 => Some(dg(&packet[96..])),
        _ => return Err("expected a voter approval of 96 or 128 bytes".into()),
    };
    let (n, vrf, candidate) = terms(&m, &client, voter.to_bytes(), amount, draw)?;
    if candidate != draw.is_some() {
        return Err("unexpected draw key for a registered seat".into());
    }
    let units = client.rebond_approved(voter, n, &vrf, packet[..96].try_into().unwrap(), replace)?;
    let status = if candidate { " outside the roster, no voting weight" } else { "" };
    Ok(format!("funded {n} for voter {voter} ({units} units){status}"))
}

pub(super) fn unbond(by: &StakeKey, voter: Option<Pubkey>, amount: Option<u64>) -> Result<String, String> {
    let m = NetworkManifest::load(&by.manifest)?;
    let (client, owner) = by.open_with(&m)?;
    let Some(voter) = voter else { return unstake(&client, &owner, amount) };
    m.proof_programs().ok_or("unbonding a separate voter requires stake.so")?;
    let key = voter.to_bytes();
    let s = staker(&client, &key)?;
    let amount = amount.unwrap_or(s.bonded);
    if amount == 0 || amount > s.bonded {
        return Err(format!("choose an amount between 1 and {}", s.bonded));
    }
    let left = s.bonded - amount;
    if left != 0 && left < client.observe_vault()?.min_bond {
        return Err("the remaining bond would be below the minimum".into());
    }
    let units = client.unbond_for(&key, amount)?;
    let s = staker(&client, &key)?;
    Ok(format!("{} unbonding for {voter} until slot {} ({units} units)", s.unbonding, s.release))
}

pub(super) fn collect(manifest: &Path, payer: &Path, voter: Pubkey, payee: Option<Pubkey>) -> Result<String, String> {
    let m = NetworkManifest::load(manifest)?;
    let authority = m.proof_programs().map(|_| payer);
    let client = SolanaRpcL1Client::from_manifest(&m, Some(payer), authority)?;
    if let Some(recipient) = payee {
        m.proof_programs().ok_or("--payee requires stake.so")?;
        let units = client.withdraw_to(voter.as_array(), Some(recipient.as_array()))?;
        return Ok(format!("released the unbonded stake of {voter} to {recipient} ({units} units)"));
    }
    release(&client, &voter.to_bytes())
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::cli::{Cli, KeygenOptions, generate_cluster_configs, run_cli};
    use crate::config::L1ExecutionKind;
    use crate::l1::{InMemoryLiteSvmL1, LiteSvmRpcServer};
    use crate::vault_program;
    use clap::Parser;

    #[test]
    fn split_stake_cli() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            drawn: Some([0x53; 32]), producers: vec![3, 2, 2, 1], seats: 8,
            pool: false, tickets: 0, max_seqs: 4, provers: 1, relays: Some(0), custody: true,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let mut m = made.manifest;
        let programs = m.custody.as_mut().unwrap();
        programs.batch_circuit = [0x61; 32];
        programs.escape_circuit = [0x62; 32];
        programs.epoch_key_hash = [0x63; 32];
        let key = |name: &str| load_solana_keypair(made.keys_dir.join(name)).unwrap();
        let verifier = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
        let l1 = InMemoryLiteSvmL1::open_with_verifier(
            &m, vault_program::LEAN, key("authority.key"), key("payer.key"), key("operator.key"), Some(&verifier),
        ).unwrap();
        let rpc = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").unwrap();
        m.l1_rpc_url = rpc.url.clone();
        assert_eq!(crate::l1::rpc_url(&m), rpc.url);
        let manifest = dir.path().join("net.toml");
        m.save(&manifest).unwrap();
        let cli = |cmd: &str, flags: &[&str]| {
            Cli::try_parse_from(["solana-squared", cmd, "--manifest", manifest.to_str().unwrap()].into_iter().chain(flags.iter().copied()))
        };
        let run = |cmd: &str, flags: &[&str]| run_cli(cli(cmd, flags).unwrap());
        let cold_path = made.keys_dir.join("operator.key");
        let hot_path = made.keys_dir.join("producer-2.key");
        let (cold, hot) = (cold_path.to_str().unwrap(), hot_path.to_str().unwrap());
        let owner = key("operator.key").pubkey().to_bytes();
        let voter = key("producer-2.key").pubkey();
        let addr = voter.to_string();
        let bond = 2 * m.min_bond;
        l1.airdrop(voter.as_array(), 1_000_000_000).unwrap();
        let balance = || l1.dregg(&owner).unwrap().unwrap();
        let seat = || l1.staker(voter.as_array()).unwrap().unwrap();
        let before = balance();
        assert!(cli("stake", &["--funder-key", cold]).is_err());
        assert!(cli("stake", &["--signer-key", hot]).is_err());
        assert!(cli("stake", &["--staker-key", hot]).is_ok());
        assert!(cli("stake", &["--funder-key", cold, "--signer-key", hot, "--behind", &addr]).is_err());
        assert!(run("stake", &["--funder-key", cold, "--signer-key", cold]).unwrap_err().contains("different"));
        assert!(run("stake", &["--funder-key", cold, "--signer-key", hot, "--amount", "1"]).is_err());
        run("stake", &["--cold-authority-key", cold, "--signer-key", hot]).unwrap();
        assert_eq!(seat().bonded, bond);
        assert_eq!(seat().payout, l1.tokens_of(&owner));
        assert_eq!(balance(), before - bond);
        assert_eq!(seat().vrf, crate::core::vrf_secret(&load_ed25519_signing_key(hot).unwrap()).public().0);
        assert!(run("unstake", &["--funder-key", hot, "--staker", &addr]).is_err());
        assert!(run("unstake", &["--staker-key", hot]).is_err());
        assert_eq!(seat().bonded, bond);
        run("unstake", &["--funder-key", cold, "--staker", &addr]).unwrap();
        assert_eq!(seat().unbonding, bond);
        assert!(run("release", &["--funder-key", cold, "--staker", &addr]).is_err());
        l1.warp_slots(seat().release + 1).unwrap();
        assert!(run("release", &["--payer-key", hot, "--staker", &addr]).is_err());
        assert_eq!(balance(), before - bond);
        run("release", &["--funder-key", cold, "--staker", &addr]).unwrap();
        assert_eq!(balance(), before);
        assert!(l1.staker(voter.as_array()).unwrap().is_none(), "the paid-out seat closes");
        // A second producer approves registration from a separate machine.
        let other = made.keys_dir.join("producer-3.key");
        let target = key("producer-3.key").pubkey();
        let packet = dir.path().join("approval");
        let file = packet.to_str().unwrap();
        run("stake-approve", &["--signer-key", other.to_str().unwrap(), "--funder", &Pubkey::new_from_array(owner).to_string(), "--out", file]).unwrap();
        let submit = ["--funder-key", cold, "--staker", &target.to_string(), "--approval", file];
        let bytes = std::fs::read(file).unwrap();
        assert_eq!(bytes.len(), 96);
        std::fs::write(file, [0; 96]).unwrap();
        assert!(run("stake-submit", &submit).unwrap_err().contains("did not approve"));
        std::fs::write(file, bytes).unwrap();
        run("stake-submit", &submit).unwrap();
        assert_eq!(l1.staker(target.as_array()).unwrap().unwrap().bonded, m.min_bond);
        assert_eq!(balance(), before - m.min_bond);

        // Go straight to stake.so with a real voter outside the manifest.
        // Even more than a third of the escrow must not dilute the voters.
        let initial = l1.observe_vault().unwrap();
        let guest = solana_keypair::Keypair::new_from_array([0x93; 32]);
        let extra = initial.staked + m.min_bond;
        assert!(initial.staked > 0);
        l1.bond_for(initial.staked, &[7; 4], &guest).unwrap();
        assert_eq!(l1.observe_vault().unwrap().tables, initial.tables);
        l1.bond_for(m.min_bond, &[7; 4], &guest).unwrap();
        let after = l1.observe_vault().unwrap();
        assert_eq!(after.staked, initial.staked + extra);
        assert_eq!(after.tables, initial.tables);
        assert_eq!(after.voters, initial.voters);
        assert_eq!(after.stood, initial.stood);
        assert_eq!(crate::l1::table_of(&after.stood[0].1).root(), after.tables[0].root);
        assert!(after.stakers.iter().any(|s| s.key == guest.pubkey().to_bytes() && s.bonded == extra));
        l1.unbond_for(guest.pubkey().as_array(), extra).unwrap();
        l1.warp_slots(l1.staker(guest.pubkey().as_array()).unwrap().unwrap().release + 1).unwrap();
        let guest_addr = guest.pubkey().to_string();
        let payee = key("producer-1.key").pubkey();
        let received = || l1.dregg(payee.as_array()).unwrap().unwrap();
        let had = received();
        let redirect = |by| run("release", &["--payer-key", by, "--staker", &guest_addr, "--payee", &payee.to_string()]);
        let guest_path = dir.path().join("guest.key");
        crate::config::write_secret_0600(&guest_path, &[0x93; 32]).unwrap();
        l1.airdrop(guest.pubkey().as_array(), 1_000_000_000).unwrap();
        assert!(redirect(guest_path.to_str().unwrap()).is_err());
        assert_eq!(received(), had);
        assert_eq!(l1.staker(guest.pubkey().as_array()).unwrap().unwrap().unbonding, extra);
        // These must be refusals by the program, even with the right signer.
        let ix = l1.withdrawal_ix(guest.pubkey().as_array(), Some(payee.as_array())).unwrap();
        let refuses = |data, check: u32| {
            let mut changed = ix.clone();
            changed.data = data;
            let err = l1.send(&[changed], &[&key("operator.key")], 1_400_000).unwrap_err();
            assert!(err.contains(&format!("Custom({})", check + 1)), "{err}");
            assert_eq!(received(), had);
            assert_eq!(l1.staker(guest.pubkey().as_array()).unwrap().unwrap().unbonding, extra);
        };
        for len in [2, 32, 34] {
            let mut data = ix.data.clone();
            data.resize(len, 1);
            refuses(data, 301);
        }
        let named = |who| dsig_solana_wire::bridge_vault::encode_stake_withdraw_to_v3(&who).to_vec();
        refuses(named([0; 32]), 316);
        refuses(named(owner), 313);
        refuses(vec![ix.data[0]], 313);
        redirect(cold).unwrap();
        assert_eq!(received(), had + extra);
        assert_eq!(balance(), before - m.min_bond - extra);
        assert!(l1.staker(guest.pubkey().as_array()).unwrap().is_none());

        // The cold owner can replace a lost hot key. The replacement voter
        // signs on its own machine. Neither machine uses the old voter key.
        let old = target.to_string();
        let funder = Pubkey::new_from_array(owner).to_string();
        let qty = m.min_bond.to_string();
        let approve = |out: &str| run("stake-approve", &["--funder", &funder, "--signer-key", guest_path.to_str().unwrap(),
            "--amount", &qty, "--replace", &old, "--out", out]);
        let replace = |approval: &str| run("stake-submit", &["--funder-key", cold, "--staker", &guest_addr,
            "--amount", &qty, "--replace", &old, "--approval", approval]);
        let early = dir.path().join("early");
        let early = early.to_str().unwrap();
        assert!(approve(early).is_err());
        run("unstake", &["--funder-key", cold, "--staker", &old]).unwrap();
        let release = l1.staker(target.as_array()).unwrap().unwrap().release;
        approve(early).unwrap();
        assert!(replace(early).unwrap_err().contains("Custom(311)"));
        assert_eq!(l1.staker(target.as_array()).unwrap().unwrap().unbonding, m.min_bond);
        assert!(l1.staker(guest.pubkey().as_array()).unwrap().is_none());
        l1.warp_slots(release + 1).unwrap();
        // A valid withdrawal and a missing signature on the *second*
        // instruction have no effect on either bond or the token balance.
        let liquid = balance();
        let was = l1.observe_vault().unwrap();
        let collect = l1.withdrawal_ix(target.as_array(), None).unwrap();
        let no_consent = l1.bond_ix(Pubkey::new_from_array(owner), guest.pubkey().as_array(), m.min_bond, &[3; 4]).unwrap();
        let err = l1.send(&[collect, no_consent], &[&key("operator.key")], 1_400_000).unwrap_err();
        assert!(err.contains("InstructionError(1, Custom(141))"), "{err}");
        assert_eq!(balance(), liquid);
        assert_eq!(l1.observe_vault().unwrap().staked, was.staked);
        assert_eq!(l1.staker(target.as_array()).unwrap().unwrap().unbonding, m.min_bond);
        assert!(l1.staker(guest.pubkey().as_array()).unwrap().is_none());
        let file = dir.path().join("rotate");
        let out = file.to_str().unwrap();
        approve(out).unwrap();
        let mut packet = std::fs::read(out).unwrap();
        assert_eq!(packet.len(), 128);
        packet[96] ^= 1;
        std::fs::write(out, &packet).unwrap();
        assert!(replace(out).unwrap_err().contains("did not approve"));
        packet[96] ^= 1;
        std::fs::write(out, &packet).unwrap();
        assert!(run("stake-submit", &["--funder-key", cold, "--staker", &guest_addr,
            "--amount", &qty, "--approval", out]).unwrap_err().contains("did not approve"));
        let available = balance();
        let was = l1.observe_vault().unwrap();
        replace(out).unwrap();
        assert!(replace(out).is_err());
        assert_eq!(balance(), available);
        assert!(l1.staker(target.as_array()).unwrap().is_none());
        let new = l1.staker(guest.pubkey().as_array()).unwrap().unwrap();
        assert_eq!((new.bonded, new.payout), (m.min_bond, l1.tokens_of(&owner)));
        assert_eq!(new.vrf, crate::core::vrf_secret(&load_ed25519_signing_key(&guest_path).unwrap()).public().0);
        let now = l1.observe_vault().unwrap();
        assert_eq!(now.staked, was.staked + m.min_bond);
        assert_eq!(now.tables[0].total, was.tables[0].total);
        assert!(!now.voters.iter().any(|v| v.key == guest.pubkey().to_bytes()));
    }
}
