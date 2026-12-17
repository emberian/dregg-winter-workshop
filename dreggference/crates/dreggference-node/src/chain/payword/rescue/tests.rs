use super::super::tests::mock;
use super::*;
use solana_keypair::Keypair;

const FLOOR: u64 = 890_880;
const CAPITAL: u64 = FLOOR + 2_979_000;
const GENESIS: [u8; 32] = [3; 32];

fn terms() -> [Assignment; 2] {
    [
        Assignment {
            job: [1; 32],
            destination: Address::from([7; 32]),
            amount: 895_880,
        },
        Assignment {
            job: [2; 32],
            destination: Address::from([8; 32]),
            amount: 2_073_120,
        },
    ]
}

fn genesis() -> (&'static str, Value) {
    ("getGenesisHash", json!(bs58::encode(GENESIS).into_string()))
}

fn bank(balance: u64, both: bool) -> (&'static str, Value) {
    let mut accounts = vec![
        json!({"lamports":balance,"owner":Address::default().to_string(),
                                "executable":false,"data":["","base64"]}),
        Value::Null,
    ];
    if both {
        accounts.push(Value::Null);
    }
    (
        "getMultipleAccounts",
        json!({"context":{"slot":5},"value":accounts}),
    )
}

fn fee_quote(value: u64) -> (&'static str, Value) {
    ("getFeeForMessage", json!({"value":value}))
}

fn saved(dir: &Path) -> (Address, [u8; 32]) {
    let (rpc, server) = mock(vec![
        genesis(),
        ("getMinimumBalanceForRentExemption", json!(FLOOR)),
        bank(CAPITAL, true),
        (
            "getLatestBlockhash",
            json!({"value":{"blockhash":
        Hash::new_from_array([4;32]).to_string(),"lastValidBlockHeight":250}}),
        ),
        fee_quote(FEE),
        fee_quote(FEE),
    ]);
    let payer = Keypair::new();
    let pair = Pair::prepare(&rpc, &payer, GENESIS, CAPITAL, terms()).unwrap();
    assert!(pair.step(&rpc, 0).is_err());
    let pin = pair.save(dir).unwrap();
    assert!(pair.save(dir).is_err());
    server.join().unwrap();
    (payer.pubkey(), pin)
}

fn confirmed(pair: &Pair, i: usize) -> (&'static str, Value) {
    let amount = terms()[i].amount;
    let pre = if i == 0 {
        CAPITAL
    } else {
        CAPITAL - terms()[0].amount - FEE
    };
    (
        "getTransaction",
        json!({"slot":5,"transaction":[pair.wires.bytes[i],"base64"],
        "meta":{"err":null,"fee":FEE,"preBalances":[pre,0,1],"postBalances":[pre-amount-FEE,amount,1]}}),
    )
}

#[test]
fn paired_wires_survive_signer_departure_and_exact_retries() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("pair");
    let (payer, pin) = saved(&path);
    let pair = Pair::open(&path, pin, payer, GENESIS, CAPITAL, terms()).unwrap();
    let unknown = ("getTransaction", Value::Null);
    let valid = ("isBlockhashValid", json!({"value":true}));
    let (rpc, server) = mock(vec![
        genesis(),
        unknown.clone(),
        genesis(),
        unknown.clone(),
        valid.clone(),
        bank(CAPITAL, false),
        fee_quote(FEE),
        ("sendTransaction", json!("echo")),
        genesis(),
        unknown.clone(),
        valid.clone(),
        bank(CAPITAL, false),
        fee_quote(FEE),
        ("sendTransaction", json!("echo")),
        genesis(),
        confirmed(&pair, 0),
        genesis(),
        confirmed(&pair, 0),
        unknown,
        valid,
        bank(CAPITAL - 900_880, false),
        fee_quote(FEE),
        ("sendTransaction", json!("echo")),
        genesis(),
        confirmed(&pair, 0),
        confirmed(&pair, 1),
    ]);
    assert!(pair.step(&rpc, 1).is_err());
    for _ in 0..2 {
        assert_eq!(
            pair.step(&rpc, 0).unwrap(),
            Progress::Pending(pair.signature(0).unwrap().to_string())
        );
    }
    assert!(matches!(
        pair.step(&rpc, 0).unwrap(),
        Progress::Confirmed { slot: 5, .. }
    ));
    assert!(matches!(pair.step(&rpc, 1).unwrap(), Progress::Pending(_)));
    let cold = Pair::open(&path, pin, payer, GENESIS, CAPITAL, terms()).unwrap();
    assert!(matches!(
        cold.step(&rpc, 1).unwrap(),
        Progress::Confirmed { slot: 5, .. }
    ));
    let calls = server.join().unwrap();
    assert_eq!(calls[7][0], pair.wires.bytes[0]);
    assert_eq!(calls[13][0], pair.wires.bytes[0]);
    assert_eq!(calls[22][0], pair.wires.bytes[1]);
}

#[test]
fn reject_repricing_expired_unknown_and_changed_settlement() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("pair");
    let (payer, pin) = saved(&path);
    let pair = Pair::open(&path, pin, payer, GENESIS, CAPITAL, terms()).unwrap();
    let mut changed = terms();
    changed[0].amount += 1;
    changed[1].amount -= 1;
    assert!(Pair::open(&path, pin, payer, GENESIS, CAPITAL, changed).is_err());
    assert!(Pair::open(&path, pin, payer, [7; 32], CAPITAL, terms()).is_err());
    assert!(Pair::open(
        &path,
        pin,
        terms()[1].destination,
        GENESIS,
        CAPITAL,
        terms()
    )
    .is_err());
    let mut wrong = confirmed(&pair, 0);
    wrong.1["transaction"][0] = json!(pair.wires.bytes[1]);
    let mut ahead = bank(CAPITAL - 900_880, false);
    ahead.1["value"][1] = json!({
        "lamports":terms()[0].amount,"owner":Address::default().to_string(),
        "executable":false,"data":["","base64"]
    });
    let absent = ("getTransaction", Value::Null);
    let invalid = ("isBlockhashValid", json!({"value":false}));
    let (rpc, server) = mock(vec![
        genesis(),
        absent.clone(),
        ("isBlockhashValid", json!({"value":true})),
        bank(CAPITAL, false),
        fee_quote(FEE + 1),
        genesis(),
        absent.clone(),
        ("isBlockhashValid", json!({"value":true})),
        ahead,
        genesis(),
        absent.clone(),
        invalid.clone(),
        ("getBlockHeight", json!(250)),
        genesis(),
        absent,
        invalid,
        ("getBlockHeight", json!(251)),
        genesis(),
        wrong,
        genesis(),
        confirmed(&pair, 0),
    ]);
    assert!(pair
        .step(&rpc, 0)
        .unwrap_err()
        .to_string()
        .contains("fee changed"));
    assert!(matches!(pair.step(&rpc, 0).unwrap(), Progress::Pending(_)));
    assert!(matches!(pair.step(&rpc, 0).unwrap(), Progress::Pending(_)));
    assert!(pair
        .step(&rpc, 0)
        .unwrap_err()
        .to_string()
        .contains("unknown outcome"));
    assert!(pair
        .step(&rpc, 0)
        .unwrap_err()
        .to_string()
        .contains("settlement differs"));
    assert!(matches!(
        pair.step(&rpc, 0).unwrap(),
        Progress::Confirmed { slot: 5, .. }
    ));
    server.join().unwrap();
    let mut bytes = std::fs::read(&path).unwrap();
    bytes[1] ^= 1;
    std::fs::write(&path, bytes).unwrap();
    assert!(Pair::open(&path, pin, payer, GENESIS, CAPITAL, terms()).is_err());
}
