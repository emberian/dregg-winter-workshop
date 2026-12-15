//! Explicit signed driver, independent of paid-inference and the daemon.
use dreggference_node::{
    chain::{
        load_keypair_file,
        payword::{Action, Progress, SponsorBook},
        RpcChainClient,
    },
    paid_service::SettlementPackage,
};
use solana_address::Address;
use std::{num::NonZeroUsize, path::Path, process::ExitCode};

const USAGE: &str = "payword-settlement verify PACKAGE\n\
payword-settlement (init|raise-limit) JOURNAL PAYER_ADDRESS SIGNATURE_FEE_LIMIT_LAMPORTS\n\
payword-settlement observe PACKAGE JOURNAL RPC PROGRAM VERIFIER\n\
payword-settlement status JOURNAL\n\
payword-settlement (settle|close-stage) PACKAGE JOURNAL RPC KEYPAIR PROGRAM VERIFIER POLLS";

fn run(args: &[String]) -> Result<(), String> {
    if matches!(args,[arg] if arg=="--help" || arg=="-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let package = match args {
        [cmd, file, public_key, limit] if cmd == "init" || cmd == "raise-limit" => {
            let payer: Address = public_key.parse().map_err(|_| "invalid payer address")?;
            let limit = limit
                .parse::<u64>()
                .map_err(|_| "invalid signature fee limit")?;
            let update = if cmd == "init" {
                SponsorBook::create
            } else {
                SponsorBook::raise_limit
            };
            return update(Path::new(file), payer, limit).map_err(|e| e.to_string());
        }
        [cmd, file] if cmd == "status" => {
            let book = SponsorBook::read(Path::new(file)).map_err(|e| e.to_string())?;
            println!("Payer {}. {} obligations, {} unresolved tickets. Signature fees in lamports, {} issued, {} reserved for cleanup, {} limit. Rent excluded.", book.payer(), book.obligations(), book.unresolved(), book.committed(), book.cleanup_reserve(), book.budget());
            return Ok(());
        }
        [cmd, file] if cmd == "verify" => file,
        [cmd, file, ..] if args.len() == 6 && cmd == "observe" => file,
        [cmd, file, ..] if args.len() == 8 && (cmd == "settle" || cmd == "close-stage") => file,
        _ => return Err(USAGE.into()),
    };
    let package = SettlementPackage::load(Path::new(package))?;
    let job = package.job;
    let r = job.route();
    let program = Address::from(r.program);
    let verifier = Address::from(r.verifier);
    if args[0] == "verify" {
        job.verify().map_err(|e| e.to_string())?;
        println!(
            "Obligation {}",
            job.obligation().map_err(|e| e.to_string())?
        );
        println!("Verified locally. Program {program}, verifier {verifier}, VK {}, recipient {}, {} envelopes.",Address::from(r.vk),Address::from(r.recipient),package.envelopes.len());
        return Ok(());
    }
    let pin = if args[0] == "observe" { 4 } else { 5 };
    if args[pin] != program.to_string() || args[pin + 1] != verifier.to_string() {
        return Err("program or verifier does not match local deployment pins".into());
    }
    if args[0] == "observe" {
        let mut client = RpcChainClient::new(&args[3]).map_err(|e| e.to_string())?;
        let progress = job
            .observe(&mut client, Path::new(&args[2]))
            .map_err(|e| e.to_string())?;
        let Some(Progress::Confirmed { signature, slot }) = progress else {
            return Err("no confirmed receipt for this exact package".into());
        };
        println!("Confirmed {signature} in slot {slot}. Journal unchanged.");
        return Ok(());
    }
    let polls = args[7]
        .parse::<NonZeroUsize>()
        .map_err(|_| "positive poll budget required")?;
    let action = if args[0] == "settle" {
        Action::Settle
    } else {
        Action::CloseStage
    };
    let mut client = RpcChainClient::new(&args[3]).map_err(|e| e.to_string())?;
    let payer = load_keypair_file(Path::new(&args[4])).map_err(|e| e.to_string())?;
    let progress = job
        .run(
            &mut client,
            &payer,
            Path::new(&args[2]),
            action,
            polls,
            |p| eprintln!("{p:?}"),
        )
        .map_err(|e| e.to_string())?;
    match (action, progress) {
        (Action::Settle, Progress::Confirmed { signature, slot }) => {
            println!("Confirmed {signature} in slot {slot}")
        }
        (Action::CloseStage, Progress::Closed) => {
            println!("Stage closed or absent. No channel refund asserted.")
        }
        (Action::CloseStage, Progress::Confirmed { .. }) => {
            return Err("settlement already confirmed".into())
        }
        (_, Progress::Closed) => return Err("stage previously closed".into()),
        (_, Progress::WaitingForExpiry(slot)) => {
            return Err(format!("refund unavailable before slot {slot}"))
        }
        _ => return Err("poll budget reached, resume the same package and journal".into()),
    }
    Ok(())
}
fn main() -> ExitCode {
    match run(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
#[cfg(test)]
mod tests {
    #[test]
    fn offline_fee_limit_survives_reopen_and_cannot_reset() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("book");
        let file = path.display().to_string();
        let payer = super::Address::from([5; 32]).to_string();
        let update = |cmd: &str, amount: &str| {
            super::run(&[cmd.into(), file.clone(), payer.clone(), amount.into()])
        };
        assert!(update("init", "4999").is_err());
        update("init", "5000").unwrap();
        assert!(update("init", "10000").is_err());
        update("raise-limit", "10000").unwrap();
        update("raise-limit", "10000").unwrap();
        assert!(update("raise-limit", "9999").is_err());
        super::run(&["status".into(), file]).unwrap();
        assert_eq!(super::SponsorBook::read(&path).unwrap().budget(), 10000);
    }

    #[test]
    fn requires_explicit_action_and_parameters() {
        for cmd in ["settle", "close-stage", "send", "verify"] {
            assert_eq!(super::run(&[cmd.into()]).unwrap_err(), super::USAGE);
        }
    }
}

#[test]
#[ignore = "full depth-12 timeout proof and encrypted delivery"]
fn offline_timeout_package_reopens_and_rejects_changed_delivery() {
    use dreggference_node::chain::payword::Route;
    use dreggference_sdk::dreggfi_router::DreggFiClientWallet;
    use dreggference_wire::{
        pool5::{pool5_scope, SparsePool5Tree},
        pool5_payword::{Pool5PayWordSettleWitness, ShieldedPayWordPayer},
    };
    use dsig_solana_wire::pcs::SolanaSecurityTier;
    use panzk_passkey::prf_custody::FaceIdPrfCustody;
    let route = Route {
        program: [4; 32],
        pool_id: [3; 32],
        verifier: [5; 32],
        vk: [6; 32],
        recipient: [7; 32],
        recipient_token: None,
        memo_hash: [0; 32],
    };
    let pool_scope = pool5_scope(&route.program, &[9; 32], &route.pool_id);
    let buyer = DreggFiClientWallet::from_webauthn_prf([42; 32], None)
        .unwrap()
        .descriptor();
    let custody = FaceIdPrfCustody::from_prf_secret([42; 32]).unwrap();
    let terms = *ShieldedPayWordPayer::new(
        [11; 32],
        pool_scope,
        14,
        10,
        500,
        [13; 32],
        buyer.owner_root,
    )
    .unwrap()
    .terms();
    let mut tree = SparsePool5Tree::new(12).unwrap();
    let (index, pool_root) = tree
        .insert(
            terms
                .channel_note([18; 32], 140, &[19; 32], [31; 24])
                .commitment(),
        )
        .unwrap();
    let w = Pool5PayWordSettleWitness {
        depth: 12,
        max_steps: 16,
        pool_root,
        pool_scope,
        asset_id: [18; 32],
        deposit_amt: 140,
        salt_in: [31; 24],
        leaf_idx: index.into(),
        chan_secret: [19; 32],
        terms,
        path: tree.opening(index).unwrap().0,
        k: 0,
        tick_preimage: terms.pay_root,
        payee_salt: [33; 24],
        auth_sk: *custody.sk_spend(),
        auth_guardian_policy_root: [0; 32],
        binding: [0; 32],
    };
    let mut package =
        SettlementPackage::timeout(route, &w, &buyer, 1, SolanaSecurityTier::Everyday80).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("refund.json");
    package.save_new(&path).unwrap();
    assert!(package.save_new(&path).is_err());
    let check = |p: &Path| run(&["verify".to_owned(), p.display().to_string()]);
    check(&path).unwrap();
    package.envelopes[0][0] ^= 1;
    let altered = dir.path().join("altered.json");
    package.save_new(&altered).unwrap();
    assert!(check(&altered).is_err());
}
