use serde_json::{json, Value};
use solana_address::Address;
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::TcpListener,
    thread,
};

/// Drive the real HTTP client, including ordered PDAs and the bank slot floor.
pub fn at_url<T>(
    expected_keys: &[String],
    response: Value,
    run: impl FnOnce(String) -> Result<T, String>,
) -> Result<T, String> {
    at_url_with_preflight(expected_keys, response, false, run)
}

/// A resumed CLI performs a deployment and clock check before the bank admission.
pub fn at_url_with_preflight<T>(
    expected_keys: &[String],
    response: Value,
    preflight: bool,
    run: impl FnOnce(String) -> Result<T, String>,
) -> Result<T, String> {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let server = thread::spawn(move || {
        let mut requests = Vec::new();
        let genesis = json!(Address::new_from_array([2; 32]).to_string());
        let header = [genesis, json!(15)];
        let extra = preflight.then(|| header.clone()).into_iter().flatten();
        for result in extra.chain(header).chain([json!(100), response]) {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
            let stream = loop {
                match listener.accept() {
                    Ok((s, _)) => break s,
                    Err(e)
                        if e.kind() == std::io::ErrorKind::WouldBlock
                            && std::time::Instant::now() < deadline =>
                    {
                        thread::sleep(std::time::Duration::from_millis(2))
                    }
                    Err(e) => panic!("bank request missing: {e}"),
                }
            };
            stream.set_nonblocking(false).unwrap();
            let mut reader = BufReader::new(stream);
            let mut len = 0;
            loop {
                let mut header = String::new();
                assert_ne!(reader.read_line(&mut header).unwrap(), 0);
                if header == "\r\n" {
                    break;
                }
                if let Some(v) = header.to_lowercase().strip_prefix("content-length:") {
                    len = v.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; len];
            reader.read_exact(&mut body).unwrap();
            requests.push(serde_json::from_slice::<Value>(&body).unwrap());
            let data = json!({"jsonrpc":"2.0","id":1,"result":result}).to_string();
            write!(reader.into_inner(), "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}", data.len(), data).unwrap();
        }
        requests
    });
    let result = run(url);
    let requests = server.join().unwrap();
    let requests = if preflight {
        assert_eq!(requests[0]["method"], "getGenesisHash");
        assert_eq!(requests[1]["method"], "getSlot");
        &requests[2..]
    } else {
        &requests[..]
    };
    assert_eq!(requests[0]["method"], "getGenesisHash");
    assert_eq!(requests[1]["method"], "getSlot");
    assert_eq!(requests[2]["method"], "getMinimumBalanceForRentExemption");
    assert_eq!(requests[3]["method"], "getMultipleAccounts");
    assert_eq!(
        requests[3]["params"],
        json!([expected_keys, {
            "encoding":"base64", "commitment":"confirmed", "minContextSlot":18
        }])
    );
    result
}
use base64::{engine::general_purpose::STANDARD, Engine};
use dreggference_sdk::coreceipt_flash::{pool5_asset_vault_pda, pool5_nullifier_pda, pool5_pda};
use dreggference_wire::{
    pool5::{
        pool5_nullifier, pool5_scope, Pool5AssetVault, Pool5Params, Pool5State, SparsePool5Tree,
    },
    pool5_payword::ShieldedPayWordPayer,
    protocol::NATIVE_SOL_MINT,
};

use super::{FaceIdPrfCustody, FundingPool};
use dreggference_wire::pool_spend::QuadStep;
pub struct Fixture {
    pub pool: FundingPool,
    pub channel: ShieldedPayWordPayer,
    pub path: Vec<QuadStep>,
    pub keys: [String; 3],
    pub good: Value,
    pub payer: FaceIdPrfCustody,
    pub worker: FaceIdPrfCustody,
    pub state: Pool5State<Box<[u8]>>,
    pub data: [u8; Pool5AssetVault::LEN],
    pub root: [u8; 32],
    pub nf: [u8; 32],
    pub leaf: [u8; 32],
    pub vault_key: Address,
}
pub fn fixture(payword_vk: [u8; 32]) -> Fixture {
    with_terms(payword_vk, None)
}
pub fn with_terms(
    payword_vk: [u8; 32],
    agreed: Option<dreggference_wire::pool5_payword::Pool5PayWordChannelTerms>,
) -> Fixture {
    let program = Address::new_from_array([1; 32]);
    let pool_id = [3; 32];
    let scope = pool5_scope(program.as_array(), &[2; 32], &pool_id);
    let pool = FundingPool {
        program,
        pool_id,
        scope,
        asset: NATIVE_SOL_MINT,
        verifier: Address::new_from_array([4; 32]),
        payword_vk,
    };
    let (pool_key, bump) = pool5_pda(&program, &pool_id);
    let (vault_key, vault_bump) = pool5_asset_vault_pda(&program, &pool_id, &pool.asset);
    let mut state = Pool5State::new_boxed(&Pool5Params {
        pool_id,
        cluster_genesis: [2; 32],
        verifier_program: pool.verifier.to_bytes(),
        spend_vk_digest: [6; 32],
        coreceipt_fill_vk_digest: [7; 32],
        payword_vk_digest: pool.payword_vk,
        joinsplit_vk_digest: [8; 32],
        association_vk_digest: [9; 32],
        depth: 12,
        bump,
        min_security_tier: 1,
    })
    .unwrap();
    let payer = FaceIdPrfCustody::from_prf_secret([11; 32]).unwrap();
    let worker = FaceIdPrfCustody::from_prf_secret([10; 32]).unwrap();
    let channel = ShieldedPayWordPayer::new(
        [9; 32],
        scope,
        5,
        2,
        25,
        worker.owner_root(&[0; 32]),
        payer.owner_root(&[0; 32]),
    )
    .unwrap();
    let terms = agreed.unwrap_or(*channel.terms());
    let amount = terms.max_ticks.checked_mul(terms.unit_price).unwrap();
    let leaf = terms
        .channel_note(pool.asset, amount, &[7; 32], [8; 24])
        .commitment();
    let nf = pool5_nullifier(&terms.channel_key(&[7; 32]), &leaf, 1, &scope);
    let keys = [
        pool_key,
        vault_key,
        pool5_nullifier_pda(&program, &pool_id, &nf).0,
    ]
    .map(|k| k.to_string());
    let mut tree = SparsePool5Tree::new(12).unwrap();
    for cm in [[12; 32], leaf] {
        assert_eq!(state.insert_leaf(cm).unwrap(), tree.insert(cm).unwrap());
    }
    let (path, root) = tree.opening(1).unwrap();
    // Another deposit does not invalidate a recognized historical root.
    state.insert_leaf([13; 32]).unwrap();
    let mut data = [0; Pool5AssetVault::LEN];
    Pool5AssetVault {
        pool_id,
        asset_mint: pool.asset,
        liability: amount,
        total_inflow: amount.checked_add(1).unwrap(),
        total_outflow: 1,
        decimals: 0,
        bump: vault_bump,
        token_vault_bump: 0,
    }
    .pack(&mut data)
    .unwrap();
    let account = |bytes: &[u8]| json!({"owner":program.to_string(),"lamports":amount.checked_add(100).unwrap(),"executable":false,"data":[STANDARD.encode(bytes),"base64"]});
    let good =
        json!({"context":{"slot":20},"value":[account(state.as_bytes()),account(&data),null]});

    Fixture {
        pool,
        channel,
        path,
        keys,
        good,
        payer,
        worker,
        state,
        data,
        root,
        nf,
        leaf,
        vault_key,
    }
}
