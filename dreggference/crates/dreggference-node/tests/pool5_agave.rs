//! Signed legacy packets against a fresh, loopback-only solana-test-validator.
//! The controller provides a synthetic Chrome public capture, never wallet keys.
use base64::{engine::general_purpose::STANDARD as B64, Engine};
use dreggference_sdk::{
    coreceipt_flash::*, ix_init_config, pool_tab::*, token_2022_program_address,
};
use dreggference_wire::{
    coreceipt_flash::{coreceipt_fill_d12_vk, DepositPool5NoteArgs, InitPool5Args},
    pool5::{DrgPool5Note, Pool5AssetVault, Pool5State},
    pool5_joinsplit::*,
    protocol::{InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS},
};
use dsig_solana_wire::wire::*;
use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
use serde_json::{json, Value};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction as Cu;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{fs, path::PathBuf, str::FromStr, thread, time::Duration};

const PROGRAM: &str = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a";
const VERIFIER: &str = "BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS";
const ID: &str = "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a";
const GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const SALT: [u8; 32] = [0xd1; 32];
fn hex(s: &str) -> [u8; 32] {
    assert_eq!(s.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}
fn rpc(method: &str, params: Value) -> Value {
    static AGENT: std::sync::OnceLock<ureq::Agent> = std::sync::OnceLock::new();
    let c = AGENT.get_or_init(|| {
        ureq::AgentBuilder::new()
            .timeout(Duration::from_secs(8))
            .redirects(0)
            .build()
    });
    let r: Value = c
        .post("http://127.0.0.1:18844")
        .send_json(json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))
        .unwrap()
        .into_json()
        .unwrap();
    assert!(r["error"].is_null(), "{method}: {}", r["error"]);
    r["result"].clone()
}
fn account(addr: Address, program: Address, limit: usize) -> Vec<u8> {
    account_at(addr, program, limit, "confirmed")
}
fn account_at(addr: Address, program: Address, limit: usize, commitment: &str) -> Vec<u8> {
    let r = rpc(
        "getAccountInfo",
        json!([addr.to_string(),{"commitment":commitment,"encoding":"base64","dataSlice":{"offset":0,"length":limit}}]),
    );
    let v = &r["value"];
    assert_eq!(v["owner"], program.to_string(), "account {addr}");
    B64.decode(v["data"][0].as_str().unwrap()).unwrap()
}
fn fixture(name: &str, addr: Address, owner: Address, data: Vec<u8>) {
    let obj = json!({"pubkey":addr.to_string(),"account":{"lamports":50_000_000_000u64,"owner":owner.to_string(),"executable":false,"rentEpoch":0,"data":[B64.encode(data),"base64"]}});
    fs::write(format!("{name}.json"), serde_json::to_vec(&obj).unwrap()).unwrap();
}
#[derive(Default, Debug)]
struct Cost {
    signatures: Vec<String>,
    bytes: usize,
    max: usize,
    fee: u64,
    cu: u64,
    peak: u64,
}
impl Cost {
    fn send(&mut self, k: &Keypair, ix: Instruction) {
        let p = k.pubkey();
        let mut tx = Transaction::new_with_payer(
            &[
                Cu::set_compute_unit_limit(1_400_000),
                Cu::set_compute_unit_price(1 + self.signatures.len() as u64),
                ix,
            ],
            Some(&p),
        );
        tx.message.recent_blockhash =
            rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))["value"]["blockhash"]
                .as_str()
                .unwrap()
                .parse()
                .unwrap();
        let m = tx.message_data();
        let sig = k.sign_message(&m);
        let raw = [&[1][..], sig.as_ref(), &m].concat();
        assert!(raw.len() <= 1232);
        let s = sig.to_string();
        let sent = rpc(
            "sendTransaction",
            json!([B64.encode(&raw),{"encoding":"base64","preflightCommitment":"confirmed"}]),
        );
        assert_eq!(sent, s);
        for _ in 0..500 {
            let r = rpc("getSignatureStatuses", json!([[s]]));
            let v = &r["value"][0];
            if !v.is_null() {
                assert!(v["err"].is_null(), "{s}: {v}");
                if matches!(
                    v["confirmationStatus"].as_str(),
                    Some("confirmed" | "finalized")
                ) {
                    self.signatures.push(s);
                    self.bytes += raw.len();
                    self.max = self.max.max(raw.len());
                    return;
                }
            }
            thread::sleep(Duration::from_millis(20));
        }
        panic!("confirmation timeout {s}");
    }
}
#[test]
#[ignore = "prepared by scripts/check-pool5-agave"]
fn agave_payment() {
    let program = Address::from_str(PROGRAM).unwrap();
    let verifier = Address::from_str(VERIFIER).unwrap();
    let relayer = Keypair::new_from_array([7; 32]);
    let p = relayer.pubkey();
    let id = hex(ID);
    let src = PathBuf::from(std::env::var_os("DREGG_PAIR_CAPTURE").unwrap());
    let read = |name: &str| fs::read(src.join(name)).unwrap();
    let note = DrgPool5Note::from_preimage(&read("deposit.note").try_into().unwrap()).unwrap();
    assert_eq!(note.commitment().as_slice(), read("fixture-leaves"));
    let tok = token_2022_program_address();
    let token = Address::new_from_array([41; 32]);
    let mint = Address::new_from_array(note.asset_id);
    let (key, digest) = pool5_joinsplit_sbf_vk(12, Pool5JoinSplitForm::Flat).unwrap();
    let vk = zk_vk_pda(&verifier, &p, &SALT);
    if std::env::var_os("DREGG_AGAVE_SETUP").is_some() {
        let mut m = vec![0u8; 82];
        m[36..44].copy_from_slice(&note.amount.to_le_bytes());
        m[44] = 6;
        m[45] = 1;
        fixture("mint", mint, tok, m);
        let mut t = vec![0u8; 165];
        t[..32].copy_from_slice(mint.as_ref());
        t[32..64].copy_from_slice(p.as_ref());
        t[64..72].copy_from_slice(&note.amount.to_le_bytes());
        t[108] = 1;
        fixture("source", token, tok, t);
        let mut v = vec![0u8; VK_HEADER_BYTES];
        v[..8].copy_from_slice(VK_MAGIC);
        v[VK_WRITER..VK_DIGEST].copy_from_slice(p.as_ref());
        v[VK_PHASE] = PHASE_WRITING;
        for offset in [VK_TOTAL_LEN, VK_WRITTEN] {
            v[offset..offset + 4].copy_from_slice(&(key.len() as u32).to_le_bytes());
        }
        v.extend_from_slice(key);
        fixture("vk", vk, verifier, v);
        fs::write("payer", p.to_string()).unwrap();
        println!("VK genesis bytes {}, unverified phase", key.len());
        return;
    }
    assert_ne!(rpc("getGenesisHash", json!([])), GENESIS);
    let mut cost = Cost::default();
    cost.send(
        &relayer,
        ix_init_config(
            &program,
            &p,
            &InitConfigArgs {
                col_dispute_program_id: verifier.to_bytes(),
                dregg_mint: note.asset_id,
                builder_treasury: p.to_bytes(),
                treasury_bps: DEFAULT_TREASURY_BPS,
                slash_bps: DEFAULT_SLASH_BPS,
                unbond_slots: MIN_UNBOND_SLOTS,
                challenge_window_slots: 16,
                max_bond_cap: 100_000_000_000,
                min_operator_bond: 1_000_000_000,
                dregg_decimals: 6,
            },
        ),
    );
    println!("Config initialized");
    let (_, spend) = pool5_spend_vk(Pool5DepthMode::ProductionD12);
    let (_, fill) = coreceipt_fill_d12_vk();
    cost.send(
        &relayer,
        ix_init_pool5(
            &program,
            &p,
            &InitPool5Args {
                pool_id: id,
                cluster_genesis: Address::from_str(GENESIS).unwrap().to_bytes(),
                verifier_program: verifier.to_bytes(),
                spend_vk_digest: *spend,
                coreceipt_fill_vk_digest: *fill,
                payword_vk_digest: payword::sbf_key_digest(),
                joinsplit_vk_digest: digest,
                association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(6).unwrap().1,
                depth: 12,
                min_security_tier: 1,
            },
        ),
    );
    cost.send(
        &relayer,
        ix_deposit_pool5_note(
            &program,
            &p,
            &id,
            &DepositPool5NoteArgs {
                note: note.clone(),
                decimals: 6,
            },
            Some((&token, &tok)),
        ),
    );
    let pool = pool5_pda(&program, &id).0;
    let state = || Pool5State::load(account(pool, program, 100_000)).unwrap();
    assert_eq!(state().depth(), 12);
    assert_eq!(state().current_root(), &read("fixture-pins")[..32]);
    println!("D12 deposit accepted");
    for _ in 0..32 {
        if zk_vk_frozen(&account(vk, verifier, VK_HEADER_BYTES)) {
            break;
        }
        cost.send(&relayer, ix_zk_freeze_vk(&verifier, &p, &SALT));
    }
    let frozen = account(vk, verifier, VK_HEADER_BYTES);
    assert!(zk_vk_frozen(&frozen));
    assert_eq!(&frozen[VK_DIGEST..VK_PHASE], &digest);
    println!(
        "D12 key frozen, {} setup transactions",
        cost.signatures.len()
    );
    let follow = std::env::var("DREGG_PAIR_FOLLOW").as_deref() == Ok("1");
    for leg in 0..=u8::from(follow) {
        let src = if leg == 0 {
            src.clone()
        } else {
            src.join("next")
        };
        if leg != 0 {
            let start = std::time::Instant::now();
            while !src.join("ready").exists() {
                assert!(
                    start.elapsed() < Duration::from_secs(150),
                    "follow capture timeout"
                );
                thread::sleep(Duration::from_millis(100));
            }
        }
        let read = |name: &str| fs::read(src.join(name)).unwrap();
        let before = 1 + 2 * u32::from(leg);
        assert_eq!(state().next_leaf_index(), before);
        assert_eq!(state().current_root(), &read("fixture-pins")[..32]);
        let frame = read("request.pair");
        assert_eq!(&frame[..8], b"DRGJSP01");
        let mut offset = 28;
        let pieces: [&[u8]; 5] = std::array::from_fn(|i| {
            let n = u32::from_le_bytes(frame[8 + 4 * i..12 + 4 * i].try_into().unwrap()) as usize;
            offset += n;
            &frame[offset - n..offset]
        });
        assert_eq!(offset, frame.len());
        let body: Value = serde_json::from_slice(pieces[0]).unwrap();
        let join = &body["joinsplit"];
        let s = &join["statement"];
        assert_eq!(join["security_tier"], "Everyday80");
        assert_eq!(join["depth"], 12);
        assert_eq!(hex(join["vk_digest"].as_str().unwrap()), digest);
        assert_eq!(hex(body["recipient"].as_str().unwrap()), p.to_bytes());
        let hash = |f: &str| hex(s[f].as_str().unwrap());
        let num = |f: &str| s[f].as_str().unwrap().parse::<u64>().unwrap();
        let memo = pool5_joinsplit_memo_hash(&[pieces[3], pieces[4]]);
        assert_eq!(memo, hex(body["memo_hash"].as_str().unwrap()));
        let stmt = Pool5JoinSplitPublic {
            pool_root: hash("pool_root"),
            pool_scope: hash("pool_scope"),
            nf0: hash("nf0"),
            nf1: hash("nf1"),
            cm_out0: hash("cm_out0"),
            cm_out1: hash("cm_out1"),
            pub_asset: hash("pub_asset"),
            public_withdraw_amount: num("public_withdraw_amount"),
            relayer_fee: num("relayer_fee"),
            relayer_recipient_binding: hash("relayer_recipient_binding"),
            poi_link_commit0: hash("poi_link_commit0"),
            poi_link_commit1: hash("poi_link_commit1"),
        };
        assert_eq!(stmt.pool_root, state().current_root());
        assert_eq!(stmt.pool_scope, state().pool_scope(program.as_array()));
        assert_eq!(
            (
                stmt.public_withdraw_amount,
                stmt.relayer_fee,
                stmt.pub_asset
            ),
            (0, 0, [0; 32])
        );
        let proof = pieces[1];
        let salt = [84u8 + leg; 32];
        let stage = zk_stage_pda(&verifier, &p, &salt);
        let mut cost = Cost::default();
        cost.send(
            &relayer,
            ix_zk_init_stage_with_tier(
                &verifier,
                &p,
                &vk,
                &salt,
                &hex(join["statements_root"].as_str().unwrap()),
                1,
                proof.len() as u32,
            ),
        );
        for _ in 0..2 {
            cost.send(&relayer, ix_zk_grow_stage(&verifier, &p, &stage));
        }
        let writes = ixs_zk_write_stage_with_chunk(&verifier, &p, &stage, proof, 940);
        println!("proof {} bytes: {} writes", proof.len(), writes.len());
        for (i, ix) in writes.into_iter().enumerate() {
            cost.send(&relayer, ix);
            if i % 50 == 0 {
                println!("stage write {i}");
            }
        }
        let view = dsig_solana_wire::wprg::VkView::parse(key).unwrap();
        let required = slab_stage_size(1, 0, proof.len(), slab_tail_len(&view, 1, 0)).unwrap();
        let stage_len = || {
            rpc("getAccountInfo",json!([stage.to_string(),{"commitment":"confirmed","encoding":"base64","dataSlice":{"offset":0,"length":0}}]))["value"]["space"].as_u64().unwrap() as usize
        };
        let mut size = stage_len();
        while size < required {
            cost.send(&relayer, ix_zk_grow_stage(&verifier, &p, &stage));
            let old = size;
            size = stage_len();
            assert!(size > old);
        }
        cost.send(&relayer, ix_zk_freeze_stage(&verifier, &p, &vk, &stage));
        let uploaded = cost.signatures.len();
        let header = || account(stage, verifier, STAGE_STATE_OFF + 16);
        for i in 0..160 {
            let data = header();
            if zk_stage_verified(&data) {
                break;
            }
            cost.send(
                &relayer,
                ix_zk_verify_crank_auto(&verifier, &vk, &stage, &data),
            );
            if i % 20 == 0 {
                println!("crank {i}");
            }
        }
        assert!(zk_stage_verified(&header()));
        let cranks = cost.signatures.len() - uploaded;
        cost.send(
            &relayer,
            ix_execute_pool5_joinsplit(
                &program,
                &p,
                &verifier,
                &stage,
                &id,
                &p,
                &ExecutePool5JoinSplitArgs::from_public(&stmt, memo, 0),
                None,
            ),
        );
        let sig = cost.signatures.last().unwrap();
        let mut slot = None;
        for _ in 0..200 {
            let r = rpc("getSignatureStatuses", json!([[sig]]));
            let v = &r["value"][0];
            assert!(v["err"].is_null());
            if v["confirmationStatus"] == "finalized" {
                slot = v["slot"].as_u64();
                break;
            }
            thread::sleep(Duration::from_millis(100));
        }
        let slot = slot.expect("finality timeout");
        let bank = Pool5State::load(account_at(pool, program, 100_000, "finalized")).unwrap();
        assert_eq!(bank.next_leaf_index(), before + 2);
        assert_eq!(bank.current_root().as_slice(), read("committed-root"));
        let hx = |x: [u8; 32]| x.iter().map(|v| format!("{v:02x}")).collect::<String>();
        let mut burns = vec![];
        for nf in [stmt.nf0, stmt.nf1] {
            let addr = pool5_nullifier_pda(&program, &id, &nf).0;
            let record = account_at(addr, program, 152, "finalized");
            let parsed =
                dreggference_wire::anon_pool::PoolNullifierRecord::unpack(&record).unwrap();
            assert_eq!(
                (parsed.nullifier, parsed.pool_id, parsed.spent_slot),
                (nf, id, slot)
            );
            burns.push(json!({"nullifier":hx(nf),"marker":addr.to_string(),"owner":program.to_string(),"spentSlot":slot,"spent":true}));
        }
        let vkey = pool5_asset_vault_pda(&program, &id, &note.asset_id).0;
        let totals = account_at(vkey, program, 200, "finalized");
        let vault = Pool5AssetVault::unpack(&totals).unwrap();
        assert_eq!(vault.liability, note.amount);
        let tkey = pool5_token_vault_pda(&program, &id, &note.asset_id).0;
        let tokvault = account_at(tkey, tok, 200, "finalized");
        assert_eq!(
            u64::from_le_bytes(tokvault[64..72].try_into().unwrap()),
            note.amount
        );
        println!("Paid opcode 103, both burns and resulting root match. Setup excluded.");
        for (i, sig) in cost.signatures.iter().enumerate() {
            let tx = rpc(
                "getTransaction",
                json!([sig,{"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":0}]),
            );
            let meta = &tx["meta"];
            assert!(meta["err"].is_null());
            cost.fee += meta["fee"].as_u64().unwrap();
            let cu = meta["computeUnitsConsumed"].as_u64().unwrap();
            cost.cu += cu;
            cost.peak = cost.peak.max(cu);
            if i + 1 == cost.signatures.len() {
                assert_eq!(tx["slot"], slot);
                let fields: [&[u8]; 9] = [
                    POOL5_JS_DISCOVERY_EVENT_TAG,
                    &memo,
                    &stmt.cm_out0,
                    &stmt.cm_out1,
                    &before.to_le_bytes(),
                    &stmt.nf0,
                    &stmt.nf1,
                    &stmt.poi_link_commit0,
                    &stmt.poi_link_commit1,
                ];
                let event = format!("Program data: {}", fields.map(|x| B64.encode(x)).join(" "));
                assert!(meta["logMessages"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v == &event));
                let observation = json!({"signature":sig,"slot":slot,"commitment":"finalized","logs":meta["logMessages"],"count":bank.next_leaf_index(),"liability":vault.liability,"backing":u64::from_le_bytes(tokvault[64..72].try_into().unwrap()),"root":hx(bank.current_root()),"burns":burns,"program":PROGRAM,"verifier":VERIFIER,"pool":pool.to_string(),"vault":vkey.to_string(),"tokenVault":tkey.to_string(),"relayer":p.to_string(),"cu":cost.cu,"peakCu":cost.peak,"finalCu":cu,"fees":cost.fee,"packets":cost.signatures.len(),"bytes":cost.bytes,"maxBytes":cost.max});
                let tmp = src.join("agave.json.tmp");
                let out = src.join("agave.json");
                fs::write(&tmp, serde_json::to_vec_pretty(&observation).unwrap()).unwrap();
                fs::rename(tmp, out).unwrap();
                println!("finalized slot {slot}, final CU {cu}, signature {sig}");
            }
        }
        println!("Payment: writes/init/freeze {uploaded} cranks {cranks} total {} packets {} bytes max {}, {} fees {} CU peak {} CU",
 cost.signatures.len(),cost.bytes,cost.max,cost.fee,cost.cu,cost.peak);
    }
}
