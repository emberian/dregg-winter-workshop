//! Independent signer processes for the loopback withdrawal test.
use super::*;
use dreggference_sdk::pool_tab::row::{
    market::{ExitLiquidity, ExitPlan},
    sweep_expired_stage,
};
const CHUNK: usize = 983;
const CHECKED_TURNS: u64 = 30; // Measured schedule, checked again on every successful run.

fn liquidity(marker_rent: u64) -> ExitLiquidity {
    println!("@floor");
    ExitLiquidity {
        fee: 5000,
        payer_floor: read().parse().unwrap(),
        marker_rent,
    }
}

pub(super) fn admit(marker: u64, writes: u64, turns: u64) {
    let l = liquidity(marker);
    let maximum = size(MAX_PROOF + STATEMENT).unwrap() + LEASE_HEADER - HEADER;
    println!(
        "@limits {maximum} {} {} {}",
        l.writer(writes, true).unwrap(),
        l.closer(turns).unwrap(),
        l.keeper().unwrap()
    );
    let line = read().parse().unwrap();
    let handoff = u64::from(std::env::var("AGAVE_RECOVERY").as_deref() == Ok("handoff"));
    let required = l
        .provision(line, writes, turns, handoff, 5 + handoff)
        .unwrap();
    println!("@required {required}");
    assert_eq!(read(), "ok");
}

fn fund(payer: &Keypair, who: Address, n: u64) {
    submit(payer, &[transfer(&payer.pubkey(), &who, n)]);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn drive(
    payer: &Keypair,
    vault: RowVault,
    stage: RowStage,
    quote: RowExitQuote,
    line: u64,
    stmt: &[u8],
    proof: &[u8],
    rent: u64,
    partial: bool,
) -> usize {
    let lease = stage.lease.unwrap();
    let writer = stage.writer;
    let reserve = lease.reserve(vault.verifier, writer);
    let l = liquidity(rent);
    let writes = (stmt.len() + proof.len()).div_ceil(CHUNK);
    let cash = l.writer(writes as u64 + 1, true).unwrap();
    println!(
        "@plan {} {reserve} {writer} {cash} {writes} {}",
        stage.address, lease.deadline
    );
    assert_eq!(read(), "ok");
    assert!(account(reserve).is_none());
    submit(
        payer,
        &[
            transfer(&payer.pubkey(), &writer, cash - 1),
            lease.fund(vault.verifier, writer, line),
        ],
    );
    println!(
        "@upload {} {} {} {} {}",
        vault.verifier,
        lease.sponsor,
        lease.deadline,
        hex(stmt),
        hex(proof)
    );
    if !partial {
        assert_eq!(read(), "topup");
        fund(payer, writer, 1);
        println!("@resume");
    }
    assert_eq!(read(), "gone");
    let (owner, data) = account(stage.address).unwrap();
    assert_eq!(stage.phase(owner, &data), Some(WRITING));
    let complete = data[LENGTH..LENGTH + 4] == data[WRITTEN..WRITTEN + 4];
    assert_eq!(complete, !partial);
    if std::env::var_os("AGAVE_DETACH").is_some() {
        return 0;
    }
    let written = u32::from_le_bytes(data[WRITTEN..WRITTEN + 4].try_into().unwrap()) as usize;
    let remaining = (stmt.len() + proof.len() - written).div_ceil(CHUNK) as u64;
    let finish = |count| match l.plan(remaining, false, count, false).unwrap() {
        ExitPlan::WaitForSweep if partial => l.keeper().unwrap(),
        ExitPlan::Finish { closer } if !partial => closer,
        other => panic!("unexpected recovery {other:?}"),
    };
    // Sole input to every replacement is public routing data. Its first
    // action is to read the confirmed stage and derive its next packet.
    let start_actor = |role: &str, capital: u64| {
        println!("@successor {role} {capital}");
        let successor: Address = read().parse().unwrap();
        assert_ne!(successor, writer);
        assert_ne!(successor, lease.sponsor);
        fund(payer, successor, capital - u64::from(role != "departing"));
        println!(
            "@rescue {} {} {} {} {} {} {} {}",
            vault.verifier,
            hex(&vault.genesis),
            stage.address,
            writer,
            lease.sponsor,
            lease.deadline,
            quote.recipient,
            partial
        );
        successor
    };
    let mut done = 0;
    if std::env::var("AGAVE_RECOVERY").as_deref() == Ok("handoff") {
        let cut = CHECKED_TURNS / 2;
        start_actor("departing", l.writer(cut, false).unwrap());
        assert_eq!(read(), "gone");
        done = cut;
    }
    let successor = start_actor(
        if partial { "keeper" } else { "closer" },
        finish(CHECKED_TURNS - done),
    );
    assert_eq!(read(), "topup");
    fund(payer, successor, 1);
    println!("@resume");
    let turns = done as usize + read().parse::<usize>().unwrap();
    assert!(account(stage.address).is_none());
    if !partial {
        assert_eq!(turns as u64, CHECKED_TURNS);
        submit(payer, &[lease.reclaim(vault.verifier, writer, true)]);
    }
    turns
}

fn address() -> Address {
    read().parse().unwrap()
}

#[test]
#[ignore = "separate ephemeral writer/closer for the private Agave harness"]
fn actor() {
    let key = Keypair::new();
    let who = key.pubkey();
    println!("@key {who}");
    let task = read();
    let program = address();
    if task == "upload" {
        let sponsor = address();
        let deadline = read().parse().unwrap();
        let stmt: [u8; STATEMENT] = bytes();
        let proof = decode(&read());
        let stage = RowStage::new(program, who, Schedule::Everyday80, &stmt)
            .unwrap()
            .leased(sponsor, deadline);
        let mut it = stage
            .packets(&stmt, &proof, false)
            .unwrap()
            .into_iter()
            .flatten();
        submit(&key, &[it.next().unwrap()]);
        let template = it.find(|ix| ix.data[0] == WRITE).unwrap();
        let payload = [&stmt[..], &proof].concat();
        for (page, b) in payload.chunks(CHUNK).enumerate() {
            if (page + 1) * CHUNK >= payload.len() {
                println!("@probe writer");
                assert_eq!(read(), "ok");
            }
            let data = [
                &[WRITE][..],
                &u32::try_from(page * CHUNK).unwrap().to_le_bytes(),
                b,
            ]
            .concat();
            submit(
                &key,
                &[Instruction {
                    data,
                    ..template.clone()
                }],
            );
        }
        println!("@uploaded");
        return;
    }
    let cold = task == "detached";
    assert!(cold || task == "rescue");
    let vault = RowVault {
        verifier: program,
        genesis: bytes(),
        schedule: Schedule::Everyday80,
    };
    let addr = address();
    let writer = address();
    let sponsor = address();
    let deadline: u64 = read().parse().unwrap();
    let recipient = address();
    let partial: bool = read().parse().unwrap();
    let (owner, data) = account(addr).unwrap();
    let start = payload_start(&data).unwrap();
    let stmt: &[u8; STATEMENT] = data
        .get(start..start + STATEMENT)
        .unwrap()
        .try_into()
        .unwrap();
    let stage = RowStage::new(program, writer, vault.schedule, stmt)
        .unwrap()
        .leased(sponsor, deadline);
    assert_eq!(stage.address, addr);
    let lease = stage.lease.unwrap();
    let quote = RowExitQuote {
        recipient,
        gross: 13_700_000,
        fee: RowFeeQuote {
            sponsor,
            writer,
            total: 2_700_000,
            capital_bps: 200,
            upload_bps: 2000,
        },
    };
    quote.check(&stage, stmt).unwrap();
    let snapshot = vault.snapshot(8, account).unwrap();
    if cold {
        assert_eq!(stage.phase(owner, &data), Some(WRITING));
        let complete = data[LENGTH..LENGTH + 4] == data[WRITTEN..WRITTEN + 4];
        assert_eq!(complete, !partial);
        if complete {
            assert!(quote
                .next_packet(
                    &vault,
                    &stage,
                    owner,
                    &data,
                    who,
                    snapshot.first,
                    snapshot.next()
                )
                .is_some());
        }
        println!("@checked");
        assert_eq!(read(), "funded");
    }
    if partial {
        assert!(quote
            .next_packet(
                &vault,
                &stage,
                owner,
                &data,
                who,
                snapshot.first,
                snapshot.next()
            )
            .is_none());
        println!("@slot");
        let now: u64 = read().parse().unwrap();
        if !cold || now < deadline {
            assert!(now < deadline);
            assert!(sweep_expired_stage(who, program, addr, owner, &data, now).is_none());
        }
        println!("@wait {deadline}");
        let slot = read().parse().unwrap();
        let sweep = sweep_expired_stage(who, program, addr, owner, &data, slot).unwrap();
        println!("@probe keeper");
        assert_eq!(read(), "ok");
        submit(&key, &[sweep]);
        submit(&key, &[lease.reclaim(program, writer, false)]);
        println!("@finished 2");
        return;
    }
    let mut turns = 0;
    while let Some((owner, data)) = account(addr) {
        let packet = quote
            .next_packet(
                &vault,
                &stage,
                owner,
                &data,
                who,
                snapshot.first,
                snapshot.next(),
            )
            .unwrap();
        if packet.last().unwrap().data[0] == v::SPEND {
            println!("@probe closer");
            assert_eq!(read(), "ok");
        }
        assert!(turns < CHECKED_TURNS);
        submit(&key, &packet);
        turns += 1;
    }
    if cold {
        // No sponsor signature is available. Only after expiry may an
        // independent payer return the line to its original sponsor.
        println!("@wait {deadline}");
        assert!(read().parse::<u64>().unwrap() >= deadline);
        submit(&key, &[lease.reclaim(program, writer, false)]);
    }
    println!("@finished {turns}");
}

#[test]
fn plans() {
    let l = ExitLiquidity {
        fee: 5000,
        payer_floor: 890880,
        marker_rent: 946560,
    };
    assert_eq!(l.writer(81, true), Some(1320880));
    assert_eq!(l.closer(30), Some(2043120));
    assert_eq!(l.keeper(), Some(895880));
    assert_eq!(l.plan(5, false, 30, false), Some(ExitPlan::WaitForSweep));
    assert_eq!(
        l.plan(0, false, 30, false),
        Some(ExitPlan::Finish { closer: 2043120 })
    );
    assert_eq!(
        l.plan(0, false, 30, true),
        Some(ExitPlan::Sweep { keeper: 895880 })
    );
    assert_eq!(
        l.plan(2, true, 30, false),
        Some(ExitPlan::Upload {
            writer: 900880,
            then_closer: 2043120
        })
    );
    let line = 1_676_392_560;
    assert_eq!(l.provision(line, 100, 36, 0, 5), Some(1_680_797_440));
    assert_eq!(l.provision(line, 100, 36, 1, 6), Some(1_681_693_320));
    assert_eq!(l.provision(line, 100, 36, 36, 6), None);
    assert_eq!(l.provision(u64::MAX, 100, 36, 1, 6), None);
    for prior in 1..30 {
        assert_eq!(
            l.writer(prior, false).unwrap() + l.closer(30 - prior).unwrap(),
            l.closer(30).unwrap() + l.payer_floor
        );
    }
    assert_eq!(l.closer(u64::MAX), None);
    assert_eq!(l.writer(u64::MAX, true), None);
    assert_eq!(ExitLiquidity { fee: 20000, ..l }.keeper(), Some(915880));
}
