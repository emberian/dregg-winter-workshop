// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stake.so bond is indexed by voter. The independent operator funds it
//! and is the only authority that can unbond or collect it.
use super::*;

pub(super) fn register(by: &StakeKey, signer: &Path, amount: Option<u64>) -> Result<String, String> {
    let m = NetworkManifest::load(&by.manifest)?;
    m.proof_programs().ok_or("separate voter registration requires stake.so")?;
    let (client, owner) = by.open_with(&m)?;
    let voter = load_solana_keypair(signer)?;
    let address = voter.pubkey().to_bytes();
    if address == owner {
        return Err("the voter and funder must have different public keys".into());
    }
    let (amount, vrf) = terms(&m, &client, address, amount)?;
    let units = client.bond_for(amount, &vrf, &voter)?;
    Ok(format!("{} funded {amount} for voter {} ({units} units)", Pubkey::new_from_array(owner), voter.pubkey()))
}

fn terms(m: &NetworkManifest, client: &SolanaRpcL1Client, address: [u8; 32], amount: Option<u64>) -> Result<(u64, [u64; 4]), String> {
    m.proof_programs().ok_or("separate voter registration requires stake.so")?;
    let existing = client.staker(&address)?;
    let (amount, vrf) = if let Some(roster) = &m.producers {
        let index = roster.keys()?.iter().position(|k| k == &address)
            .ok_or("the signer is not a producer in this manifest")?;
        let seat = &roster.list[index];
        let vrf = dg(&decode_hex_exact::<32>("vrf_pubkey_hex", &seat.vrf_pubkey_hex)?);
        let missing = seat.stake.checked_sub(existing.as_ref().map_or(0, |s| s.bonded))
            .ok_or("voter already has more than its manifest stake")?;
        if amount.is_some_and(|n| n != missing) || missing == 0 {
            return Err(format!("this producer needs exactly {missing} more units in its bond"));
        }
        (missing, vrf)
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
    Ok((amount, vrf))
}

pub(super) fn approve(manifest: &Path, owner: Pubkey, signer: &Path, amount: Option<u64>, out: &Path) -> Result<String, String> {
    use std::io::Write as _;
    let m = NetworkManifest::load(manifest)?;
    let voter = load_solana_keypair(signer)?;
    let client = SolanaRpcL1Client::from_manifest(&m, None, None)?;
    let (n, vrf) = terms(&m, &client, voter.pubkey().to_bytes(), amount)?;
    let approval = client.approve_bond(owner, &voter, n, &vrf)?;
    std::fs::File::create_new(out).and_then(|mut f| f.write_all(&approval)).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(format!("{} approved {n} from {owner}. Submit before the blockhash expires.", voter.pubkey()))
}

pub(super) fn submit(manifest: &Path, funder: &Path, voter: Pubkey, amount: Option<u64>, path: &Path) -> Result<String, String> {
    let m = NetworkManifest::load(manifest)?;
    let client = SolanaRpcL1Client::from_manifest(&m, None, Some(funder))?;
    let (n, vrf) = terms(&m, &client, voter.to_bytes(), amount)?;
    let approval = std::fs::read(path).map_err(|e| e.to_string())?.try_into().map_err(|_| "expected a 96-byte voter approval")?;
    let units = client.bond_approved(voter, n, &vrf, &approval)?;
    Ok(format!("funded {n} for voter {voter} ({units} units)"))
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

pub(super) fn collect(manifest: &Path, payer: &Path, voter: Pubkey) -> Result<String, String> {
    let m = NetworkManifest::load(manifest)?;
    let authority = m.proof_programs().map(|_| payer);
    let client = SolanaRpcL1Client::from_manifest(&m, Some(payer), authority)?;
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
    }
}
