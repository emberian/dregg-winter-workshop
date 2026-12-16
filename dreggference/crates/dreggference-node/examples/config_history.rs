// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Capture two local SBF configuration histories with identical endpoint accounts.
//! The controlling process enumerates every write. No RPC or network ordering.
#[cfg(not(feature = "litesvm-harness"))]
fn main() {
    panic!("config_history requires --features litesvm-harness");
}

#[cfg(feature = "litesvm-harness")]
fn main() {
    use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
    use dreggference_sdk::{
        config_pda, dregg_mint_address, ix_init_config, ix_update_config,
        token_2022_program_address,
    };
    use dreggference_wire::protocol::{
        InitConfigArgs, ProtocolConfig, UpdateConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
    };
    use dreggference_wire::receipt::sha256;
    use serde_json::json;
    use solana_address::Address;
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use std::{fs, path::PathBuf};

    let args: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [program_file, court_file, out] = args.as_slice() else {
        panic!("usage: config_history PROGRAM_SO COURT_SO NEW_OUTPUT_DIRECTORY")
    };
    fs::create_dir(out).unwrap();
    let hex = |data: &[u8]| data.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let authority = Keypair::new();
    let delegate = Keypair::new();
    let program = Address::new_unique();
    let court = Address::new_unique();
    let treasury = Address::new_unique();
    let mint = dregg_mint_address();
    let (pda, bump) = config_pda(&program);
    let instance = sha256(&[
        b"dww/config-exercise/v1",
        pda.as_ref(),
        authority.pubkey().as_ref(),
        &sha256(&[&fs::read(program_file).unwrap()]),
        &sha256(&[&fs::read(court_file).unwrap()]),
    ]);
    let mut traces = Vec::new();
    for (label, window) in [("steady", 14_400u64), ("extended", 24_400)] {
        let mut chain = LiteSvmChainClient::new();
        chain.load_program_from_file(program, program_file).unwrap();
        chain.load_program_from_file(court, court_file).unwrap();
        chain
            .set_program_authority(&program, &authority.pubkey())
            .unwrap();
        chain
            .create_mint(mint, token_2022_program_address(), authority.pubkey(), 6)
            .unwrap();
        for payer in [&authority, &delegate] {
            chain
                .request_airdrop(&payer.pubkey(), 5_000_000_000)
                .unwrap();
        }
        let config = InitConfigArgs {
            col_dispute_program_id: court.to_bytes(),
            dregg_mint: mint.to_bytes(),
            builder_treasury: treasury.to_bytes(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: 100_000,
            challenge_window_slots: 14_400,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 1_000_000_000,
            dregg_decimals: 6,
        };
        let snapshot = |vm: &LiteSvmChainClient, index: u64, signer: &Keypair, slots: u64| {
            assert_eq!(vm.get_account_owner(&pda).unwrap(), Some(program));
            let data = vm.get_account_data(&pda).unwrap().unwrap();
            assert_eq!(data.len(), ProtocolConfig::LEN);
            let cfg = ProtocolConfig::unpack(&data).unwrap();
            assert_eq!(
                (cfg.authority, cfg.challenge_window_slots, cfg.bump),
                (signer.pubkey().to_bytes(), slots, bump)
            );
            json!({"state":hex(&data), "slot":vm.get_slot().unwrap(), "index":index})
        };
        chain.warp_to_slot(100);
        let init = ix_init_config(&program, &authority.pubkey(), &config);
        chain
            .send_and_confirm(&[init], &authority, &[&authority])
            .unwrap();
        let start = snapshot(&chain, 0, &authority, 14_400);
        let mut updates = Vec::new();
        for (slot, from, to, slots) in [
            (21_000, &authority, &delegate, window),
            (32_000, &delegate, &authority, 14_400),
        ] {
            chain.warp_to_slot(slot);
            let change = UpdateConfigArgs {
                new_authority: to.pubkey().to_bytes(),
                builder_treasury: treasury.to_bytes(),
                treasury_bps: config.treasury_bps,
                slash_bps: config.slash_bps,
                unbond_slots: config.unbond_slots,
                challenge_window_slots: slots,
                max_bond_cap: config.max_bond_cap,
                min_operator_bond: config.min_operator_bond,
            };
            let before = chain.get_account_data(&pda).unwrap();
            let wrong = ix_update_config(&program, &to.pubkey(), &change);
            assert!(chain.send_and_confirm(&[wrong], to, &[to]).is_err());
            assert_eq!(chain.get_account_data(&pda).unwrap(), before);
            let ix = ix_update_config(&program, &from.pubkey(), &change);
            let tx = chain.send_and_confirm(&[ix], from, &[from]).unwrap();
            assert_eq!(tx.slot, slot);
            println!(
                "{label} slot={slot} window={slots} units={} tx={}",
                tx.compute_units, tx.signature
            );
            updates.push(snapshot(&chain, updates.len() as u64 + 1, to, slots));
        }
        chain.warp_to_slot(65_000);
        let end = snapshot(&chain, 2, &authority, 14_400);
        assert_eq!(end["state"], start["state"]);
        let trace = json!({"program":hex(program.as_ref()), "instance":hex(&instance),
                           "start":start, "updates":updates, "through":chain.get_slot().unwrap()});
        fs::write(
            out.join(format!("{label}.json")),
            serde_json::to_vec(&trace).unwrap(),
        )
        .unwrap();
        traces.push(trace);
    }
    assert_eq!(traces[0]["start"], traces[1]["start"]);
    assert_eq!(traces[0]["updates"][1], traces[1]["updates"][1]);
    assert_ne!(traces[0]["updates"][0], traces[1]["updates"][0]);
}
