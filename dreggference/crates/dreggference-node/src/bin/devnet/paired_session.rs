// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Two browser spends on one funded bank. Public requests arrive on stdin.
use super::super::*;
use super::paired_sbf::Bank;
use std::{
    io::{Read, Write},
    path::Path,
    process::{Child, Command, Stdio},
    time::Duration,
};

fn receive(limit: usize) -> Vec<u8> {
    let mut len = [0; 4];
    std::io::stdin().read_exact(&mut len).unwrap();
    let size = u32::from_le_bytes(len) as usize;
    assert!((1..=limit).contains(&size));
    let mut bytes = vec![0; size];
    std::io::stdin().read_exact(&mut bytes).unwrap();
    bytes
}

fn wait(dir: &Path, child: &mut Child) -> Value {
    let file = dir.join("agave.json");
    for _ in 0..1800 {
        if file.exists() {
            return serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
        }
        if let Some(status) = child.try_wait().unwrap() {
            assert!(
                status.success() && file.exists(),
                "validator exited before observation: {status}"
            );
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    panic!("timed out waiting for local finalization");
}

#[test]
#[ignore = "scripts/check-pool5-preproduction wallet: deposit, memo and two Chrome requests on stdin"]
fn signed_wallet() {
    let temp = tempfile::tempdir().unwrap();
    let deposit = receive(135);
    let memo = receive(4096);
    let (home, state) = tests::test_daemon_state();
    let scope =
        hex_decode_fixed::<32>("704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034")
            .unwrap();
    let mut bank = Bank::funded(&deposit, scope);
    let cm = dreggference_wire::pool5::DrgPool5Note::from_preimage(
        deposit.as_slice().try_into().unwrap(),
    )
    .unwrap()
    .commitment();
    {
        let mut st = state.lock().unwrap();
        st.cfg.pool_scope_hex = hex_encode(&scope);
        st.relayer = Keypair::new_from_array([7; 32]);
        st.cfg.relayer_pubkey = st.relayer.pubkey().to_string();
        st.min_tier = SolanaSecurityTier::Everyday80;
        st.pair_enabled = super::enabled(Some(super::WIRE), 12, 6, true).unwrap();
        st.record_leaf(cm).unwrap();
        st.ledger.drgdisc2_memos_b64.push(BASE64.encode(memo));
    }
    let mut validator = None;
    let agave = std::env::var_os("DREGG_PAIR_AGAVE_RUNNER");
    let mut previous_slot = 0;
    for leg in 0..2 {
        let first = 1 + 2 * leg;
        let raw = receive(MAX_HTTP_BODY);
        let (body, spend, evidence) = joinsplit_wire::decode_pair(&raw, true).unwrap();
        let route = JoinSplitSettlement::DirectL1;
        let (req, envelopes) = parse_relay_request(&body, route, Some((spend, None))).unwrap();
        let (mut st, input) =
            verify_before_settlement(&state, &req, &body, route, Some(evidence)).unwrap();
        let (root, mut signature) = bank.execute(&req, first);
        let observation = if let Some(runner) = &agave {
            let dir = if leg == 0 {
                temp.path().to_path_buf()
            } else {
                temp.path().join("next")
            };
            std::fs::create_dir_all(&dir).unwrap();
            let write = |name: &str, b: &[u8]| std::fs::write(dir.join(name), b).unwrap();
            let (clean, gap) = st.association_roots_of(input);
            write("fixture-pins", &[st.tree.root(), clean, gap].concat());
            write("fixture-leaves", &cm);
            write("deposit.note", &deposit);
            write("request.pair", &raw);
            write("committed-root", &root);
            if leg == 0 {
                validator = Some(
                    Command::new(runner)
                        .env("DREGG_PAIR_CAPTURE", &dir)
                        .env("DREGG_PAIR_FOLLOW", "1")
                        .stdin(Stdio::null())
                        .spawn()
                        .unwrap(),
                );
            } else {
                write("ready", b"ready");
            }
            let obs = wait(&dir, validator.as_mut().unwrap());
            assert_eq!(obs["commitment"], "finalized");
            assert_eq!(obs["count"], first + 2);
            assert_eq!(obs["root"], hex_encode(&root));
            assert_eq!(obs["liability"], 25_000_000);
            assert_eq!(obs["backing"], 25_000_000);
            assert_eq!(obs["relayer"], st.relayer.pubkey().to_string());
            let slot = obs["slot"].as_u64().unwrap();
            assert!(slot > previous_slot);
            previous_slot = slot;
            let program =
                Address::from_str("4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a").unwrap();
            assert_eq!(obs["program"], program.to_string());
            assert_eq!(obs["pool"], "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc");
            let logs: Vec<String> = serde_json::from_value(obs["logs"].clone()).unwrap();
            assert!(
                confirmed_joinsplit_event(&logs, &program, first, &req.stmt, &req.memo_hash)
                    .unwrap()
            );
            for (i, nf) in [req.stmt.nf0, req.stmt.nf1].iter().enumerate() {
                let marker = &obs["burns"][i];
                assert_eq!(marker["spent"], true);
                assert_eq!(marker["nullifier"], hex_encode(nf));
                assert_eq!(marker["owner"], program.to_string());
                assert_eq!(marker["spentSlot"], slot);
            }
            signature = obs["signature"].as_str().unwrap().to_owned();
            assert_eq!(bs58::decode(&signature).into_vec().unwrap().len(), 64);
            obs
        } else {
            Value::Null
        };
        let (code, response) =
            publish_confirmed_joinsplit(&mut st, route, input, &req.stmt, envelopes, &signature);
        assert_eq!(code, 200, "{response}");
        assert_eq!(response["output_tree_root"], hex_encode(&root));
        let ledger = load_persisted_ledger_strict(home.path()).unwrap();
        let recovered =
            rebuild_state_from_ledger(&st.cfg, &ledger, &mut OnionBlindRelayerIngress::new(777))
                .unwrap();
        assert_eq!(recovered.tree.root(), root);
        st.ledger = ledger;
        st.tree = recovered.tree;
        st.known_roots = recovered.known_roots;
        st.clean_assoc = recovered.clean_assoc;
        st.bad_gap = recovered.bad_gap;
        st.spent_nullifiers = recovered.spent_nullifiers;
        st.cross_layer_spent_l1 = recovered.cross_layer_spent_l1;
        assert_eq!(st.spent_nullifiers.len(), (first + 1) as usize);
        assert_eq!(joinsplit_context(&st, &req, route).err().unwrap().0, 409);
        drop(st);
        let (code, sync) = handle_sync(&state, 0, 64);
        assert_eq!(code, 200);
        assert_eq!(sync["pool_root"], hex_encode(&root));
        println!(
            "DWW_RECEIPT {}",
            json!({"receipt":response,"sync":sync,"observation":observation})
        );
        std::io::stdout().flush().unwrap();
    }
    if let Some(mut child) = validator {
        assert!(child.wait().unwrap().success());
    }
}
