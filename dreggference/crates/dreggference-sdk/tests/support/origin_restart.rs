//! Simulate a relay process lost before learning the send result. Only
//! public watch configuration, bank bytes and prior checkpoints cross the
//! process boundary. The parent represents the persistent effect consumer.
use super::*;
use recovery::{Next, OriginWatch};
use std::{
    io::{Read, Write},
    process::{Command, Stdio},
};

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
        let mut process = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "competing_at_deadline", "--nocapture"])
            .env("SOLANA_ORIGIN_RESTART", attempt.to_string())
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
    let salt: u64 = std::env::var("SOLANA_ORIGIN_RESTART")
        .unwrap()
        .parse()
        .unwrap();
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
