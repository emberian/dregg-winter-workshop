//! Simulate a relay process lost before learning the send result. Only
//! public watch configuration, bank bytes and prior checkpoints cross the
//! process boundary. The parent represents the persistent effect consumer.
use super::*;
use recovery::{Next, OriginWatch};
use std::{
    io::{Read, Write},
    process::{Command, Stdio},
};

fn run(
    watch: &OriginWatch,
    escrow: Address,
    prior: &[u8],
    decided: &Account,
    mode: &str,
) -> String {
    let mut process = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "competing_at_deadline", "--nocapture"])
        .env("SOLANA_ORIGIN_RESTART", mode)
        .env_remove("SOLANA_EVIDENCE_DIR")
        .env_remove("SOLANA_FILL_EVIDENCE")
        .env_remove("SOLANA_FILL_BIN")
        .env_remove("SOLANA_FILL_PIN")
        .env_remove("SOLANA_OPENING_BIN")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut pipe = process.stdin.take().unwrap();
    for bytes in [
        &watch.genesis[..],
        watch.program.as_ref(),
        &watch.intent,
        watch.maker.as_ref(),
        watch.policy.adapter.as_ref(),
        &watch.policy.spine,
        &watch.policy.rule.word().to_be_bytes(),
        escrow.as_ref(),
        decided.owner.as_ref(),
        prior,
        &decided.data,
    ] {
        pipe.write_all(bytes).unwrap();
    }
    drop(pipe);
    let output = process.wait_with_output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{stdout}");
    stdout
}

/// The recipient has retained neither a snapshot nor a destination receipt.
/// The only input after its public watch configuration is a fresh bank read.
pub fn opening(watch: &OriginWatch, escrow: Address, decided: &Account) -> Vec<u8> {
    let stdout = run(watch, escrow, &[], decided, "opening");
    let hex = stdout
        .lines()
        .find_map(|l| l.strip_prefix("opening "))
        .unwrap();
    assert_eq!(hex.len(), 2 * (32 + 16 + 4 + 48 * 32));
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

pub fn retry(
    watch: &OriginWatch,
    escrow: Address,
    pending: &Account,
    decided: &Account,
    claimed: bool,
) {
    let mut prior = &pending.data;
    let mut consumer = std::collections::HashSet::new();
    for attempt in [1, 2] {
        let stdout = run(watch, escrow, prior, decided, &attempt.to_string());
        let published = stdout
            .lines()
            .find_map(|line| line.strip_prefix("effect "))
            .unwrap();
        let (id, result) = published.split_once(' ').unwrap();
        assert_eq!(id, Address::new_from_array(watch.id()).to_string());
        assert_eq!(result, claimed.to_string());
        assert_eq!(consumer.insert(id.to_owned()), attempt == 1);
        prior = &decided.data;
    }
}

pub fn child() {
    fn read<const N: usize>() -> [u8; N] {
        let mut b = [0; N];
        std::io::stdin().read_exact(&mut b).unwrap();
        b
    }
    let watch = OriginWatch {
        genesis: read(),
        program: Address::new_from_array(read()),
        intent: read(),
        maker: Address::new_from_array(read()),
        policy: OriginPolicy {
            adapter: Address::new_from_array(read()),
            spine: read(),
            rule: RefundRule::decode(u64::from_be_bytes(read())),
        },
    };
    let escrow = Address::new_from_array(read());
    let owner = Address::new_from_array(read());
    let mode = std::env::var("SOLANA_ORIGIN_RESTART").unwrap();
    if mode == "opening" {
        let mut account = Vec::new();
        std::io::stdin().read_to_end(&mut account).unwrap();
        let recovered = watch
            .resume(watch.genesis, escrow, owner, &account, None)
            .unwrap()
            .destination_opening()
            .unwrap();
        // Buyer interchange for the local Anvil runner. Level zero first,
        // sibling positions implied by the corresponding two bits of index.
        let mut bytes = recovered.root.to_vec();
        bytes.extend(recovered.note.amount.to_be_bytes());
        bytes.extend(recovered.index.to_be_bytes());
        for (level, step) in recovered.path.iter().enumerate() {
            assert_eq!(
                u32::from(step.position),
                (recovered.index >> (2 * level)) & 3
            );
            for sibling in step.siblings {
                bytes.extend(sibling);
            }
        }
        let mut hex = String::new();
        for b in bytes {
            use std::fmt::Write;
            write!(hex, "{b:02x}").unwrap();
        }
        println!("opening {hex}");
        return;
    }
    const N: usize = dreggference_wire::solana_fill::origin::Reservation::LEN;
    let prior = read::<N>();
    let current = read::<N>();
    let snapshot = watch
        .resume(watch.genesis, escrow, owner, &current, Some(&prior))
        .unwrap();
    let claimed = match snapshot.plan(0, None) {
        Some(Next::Terminal(EscrowLifecycle::SettledOpenSolana { .. })) => true,
        Some(Next::Terminal(EscrowLifecycle::RefundedToMaker)) => false,
        _ => panic!("unresolved escrow"),
    };
    let salt: u64 = mode.parse().unwrap();
    let source = snapshot.view();
    let mut lair = observer::observer(60);
    let reg = MembraneRegistry::new();
    let handle = lair
        .watch_escrow(
            &source,
            watch.intent,
            &reg,
            [9; 50],
            vec![],
            60,
            100,
            [salt; 4],
        )
        .unwrap();
    let outcome = lair
        .poll_escrow(handle, &source, &reg, 61, [salt + 10; 4])
        .unwrap()
        .unwrap();
    assert_eq!(
        outcome.resolved_port.schema,
        if claimed {
            SCHEMA_OPEN_SOLANA_PAYOUT_V1
        } else {
            SCHEMA_ESCROW_OUTCOME_V1
        }
    );
    assert!(lair
        .poll_escrow(handle, &source, &reg, 62, [salt + 20; 4])
        .is_err());
    println!("effect {} {claimed}", Address::new_from_array(watch.id()));
}
