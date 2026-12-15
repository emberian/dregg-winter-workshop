use super::*;
use base64::{engine::general_purpose::STANDARD, Engine};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_scope, Pool5Params, Pool5State, SparsePool5Tree,
};
use serde_json::{json, Value};
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::TcpListener,
    thread,
};

/// Drive the real HTTP client, including ordered PDAs and the bank slot floor.
fn admit_at_bank(
    pool: FundingPool,
    terms: Pool5PayWordChannelTerms,
    path: &[QuadStep],
    expected_keys: &[String],
    response: Value,
) -> Result<u64, String> {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mut rpc =
        RpcChainClient::new(format!("http://{}", listener.local_addr().unwrap())).unwrap();
    let server = thread::spawn(move || {
        let mut requests = Vec::new();
        for result in [
            json!(Address::new_from_array([2; 32]).to_string()),
            json!(15),
            json!(100),
            response,
        ] {
            let mut reader = BufReader::new(listener.accept().unwrap().0);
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
    let result = pool.admit(&mut rpc, 18, 1, terms, [7; 32], [8; 24], path);
    let requests = server.join().unwrap();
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
    result.map(|(_, slot)| slot)
}

#[test]
fn confirmed_lease_requires_exact_unspent_opening_and_reserves() {
    let program = Address::new_from_array([1; 32]);
    let pool_id = [3; 32];
    let scope = pool5_scope(program.as_array(), &[2; 32], &pool_id);
    let pool = FundingPool {
        program,
        pool_id,
        scope,
        asset: NATIVE_SOL_MINT,
        verifier: Address::new_from_array([4; 32]),
        payword_vk: [5; 32],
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
        depth: 12,
        bump,
        min_security_tier: 1,
    })
    .unwrap();
    let terms =
        Pool5PayWordChannelTerms::open_from_seed(&[9; 32], 5, 2, 25, [10; 32], [11; 32]).unwrap();
    let leaf = terms
        .channel_note(pool.asset, 10, &[7; 32], [8; 24])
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
    let (mut path, _) = tree.opening(1).unwrap();
    // Another deposit does not invalidate a recognized historical root.
    state.insert_leaf([13; 32]).unwrap();
    let mut data = [0; Pool5AssetVault::LEN];
    Pool5AssetVault {
        pool_id,
        asset_mint: pool.asset,
        liability: 10,
        total_inflow: 11,
        total_outflow: 1,
        decimals: 0,
        bump: vault_bump,
        token_vault_bump: 0,
    }
    .pack(&mut data)
    .unwrap();
    let account = |bytes: &[u8]| json!({"owner":program.to_string(),"lamports":110,"executable":false,"data":[STANDARD.encode(bytes),"base64"]});
    let good =
        json!({"context":{"slot":20},"value":[account(state.as_bytes()),account(&data),null]});
    let check = |response| admit_at_bank(pool, terms, &path, &keys, response);
    assert_eq!(check(good.clone()), Ok(20));
    for (field, value) in [
        ("/context/slot", json!(17)),
        ("/context/slot", json!(25)),
        ("/value/1/lamports", json!(109)),
        ("/value/2", account(&[1])),
        ("/value/0/owner", json!(vault_key.to_string())),
        ("/value/1", Value::Null),
        ("/value", json!([null, null])),
    ] {
        let mut bad = good.clone();
        *bad.pointer_mut(field).unwrap() = value;
        assert!(check(bad).is_err(), "{field}");
    }
    assert!(pool.check_genesis(&[9; 32]).is_err());
    assert!(pool
        .check_opening(state.as_bytes(), &data, 1, &path, &[9; 32], 10)
        .is_err());
    assert!(pool
        .check_opening(state.as_bytes(), &data, 1, &path, &leaf, 11)
        .is_err());
    path[0].position |= 4;
    assert!(pool
        .check_opening(state.as_bytes(), &data, 1, &path, &leaf, 10)
        .is_err());
}

#[test]
fn token_reserves_bind_asset_authority_state_and_full_liability() {
    use solana_program_pack::Pack;
    let authority = Address::new_from_array([9; 32]);
    let vault = Pool5AssetVault {
        pool_id: [1; 32],
        asset_mint: [2; 32],
        liability: 30,
        total_inflow: 30,
        total_outflow: 0,
        decimals: 6,
        bump: 251,
        token_vault_bump: 252,
    };
    let token = Account {
        mint: Address::new_from_array(vault.asset_mint),
        owner: authority,
        state: AccountState::Initialized,
        amount: 30,
        ..Default::default()
    };
    let mut account = AccountInfoSummary {
        owner: spl_token_interface::id(),
        lamports: 100,
        executable: false,
        data: vec![0; Account::LEN],
    };
    Account::pack(token, &mut account.data).unwrap();
    assert!(check_tokens(&account, &vault, authority, 252).is_ok());
    account.owner = spl_token_2022_interface::id();
    assert!(check_tokens(&account, &vault, authority, 252).is_ok());
    assert!(check_tokens(&account, &vault, authority, 253).is_err());
    for wrong in [
        Account {
            state: AccountState::Frozen,
            ..token
        },
        Account {
            owner: Address::default(),
            ..token
        },
        Account {
            mint: Address::default(),
            ..token
        },
        Account {
            amount: 29,
            ..token
        },
    ] {
        Account::pack(wrong, &mut account.data).unwrap();
        assert!(check_tokens(&account, &vault, authority, 252).is_err());
    }
}
