use super::*;
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
#[path = "bank.rs"]
mod bank;
fn at_bank<T>(
    keys: &[String],
    response: Value,
    run: impl FnOnce(&mut RpcChainClient) -> Result<T, String>,
) -> Result<T, String> {
    bank::at_url(keys, response, |url| {
        run(&mut RpcChainClient::new(url).unwrap())
    })
}

#[test]
fn confirmed_lease_requires_exact_unspent_opening_and_reserves() {
    let bank::Fixture {
        pool,
        channel,
        mut path,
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
    } = bank::fixture([5; 32]);
    let terms = *channel.terms();
    let program = pool.program;
    let account = |bytes: &[u8]| json!({"owner":program.to_string(),"lamports":110,"executable":false,"data":[STANDARD.encode(bytes),"base64"]});
    let check = |response| {
        at_bank(&keys, response, |rpc| {
            pool.admit(rpc, 18, 1, terms, [7; 32], [8; 24], &path)
                .map(|(_, slot)| slot)
        })
    };
    assert_eq!(check(good.clone()), Ok(20));

    // Cold payer: only original opening and payer custody survive. The
    // getSlot lower bound (15) predates expiry in all these cases.
    let timeout = |response, who: &FaceIdPrfCustody| {
        at_bank(&keys, response, |rpc| {
            pool.timeout_witness(
                rpc, 18, 1, terms, [7; 32], [8; 24], &path, who, [0; 32], [0; 32],
            )
        })
    };
    let mut boundary = good.clone();
    boundary["context"]["slot"] = json!(24);
    assert!(timeout(boundary.clone(), &payer).is_err());
    assert_eq!(check(boundary.clone()), Ok(24));
    boundary["context"]["slot"] = json!(25);
    assert!(check(boundary.clone()).is_err());
    assert!(timeout(boundary.clone(), &worker).is_err());
    // Expiry prevents service but an earned tick may still win the race.
    assert!(at_bank(&keys, boundary.clone(), |rpc| pool
        .for_collection(rpc, 18, 1, terms, [7; 32], [8; 24], &path))
    .is_ok());
    let (witness, slot) = timeout(boundary.clone(), &payer).unwrap();
    assert_eq!((slot, witness.k, witness.pool_root), (25, 0, root));
    let (statement, _) = witness.build_statement_and_trace().unwrap();
    assert_eq!(statement.nf, nf);
    assert_eq!(statement.payee_proceeds_cm, [0; 32]);
    assert_eq!(
        statement.payer_refund_cm,
        terms
            .payer_refund_note(pool.asset, 10, [8; 24])
            .commitment()
    );
    for (field, value) in [
        ("/value/1/lamports", json!(109)),
        ("/value/2", account(&[1])),
        ("/value/0/owner", json!(vault_key.to_string())),
        ("/value/1", Value::Null),
    ] {
        let mut bad = boundary.clone();
        *bad.pointer_mut(field).unwrap() = value;
        assert!(timeout(bad, &payer).is_err(), "{field}");
    }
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
