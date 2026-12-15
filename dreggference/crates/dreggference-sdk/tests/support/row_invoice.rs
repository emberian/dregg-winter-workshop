//! Local PRF-only recovery. Each wallet starts in a fresh process.
//! It receives public records and any new payment request. No source
//! opening or source selection hint is sent to the wallet.
use super::*;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

const FEE: u64 = 3_500_000;
// Two markers and 30 signature fees leave a 168,240-lamport
// completion allowance. No publication account for a full exit.
const EXIT_CAPS: [u64; 3] = [40_000, 120_000, 1_700_000];
type Invoice = [u8; 169];

pub(super) fn decode(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

pub(super) fn marker(vm: &LiteSVM, vault: RowVault, nf: &str) -> bool {
    let key = vault.spent_marker(&decode(nf).try_into().unwrap());
    match vm.get_account(&key) {
        None => false,
        Some(a) if a.owner == Address::default() && a.data.is_empty() => false,
        Some(a) => {
            assert_eq!(a.owner, vault.verifier);
            assert_eq!(a.data, v::SPENT);
            true
        }
    }
}

/// Each call opens exactly one wallet, in its own Chrome process. Test
/// PRF seed, new payment request and public history arrive over stdin.
fn wallet(vm: &LiteSVM, vault: RowVault, request: &str) -> (Option<Vec<u8>>, usize) {
    let mut child = Command::new("node")
        .current_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../web"))
        .args([
            "scripts/solana-rows.mjs",
            "invoice",
            &hex(&vault.scope()),
            "quarter-everyday",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    assert_eq!(lines.next().unwrap().unwrap(), "ready");
    writeln!(input, "{request}").unwrap();
    let mut hits = 0;
    let out = loop {
        let line = lines.next().expect("missing wallet reply").unwrap();
        if let Some(nf) = line.strip_prefix('?') {
            let spent = marker(vm, vault, nf);
            hits += usize::from(spent);
            writeln!(input, "{}", u8::from(spent)).unwrap();
        } else {
            let s = line.strip_prefix('!').unwrap();
            break (s != "unavailable").then(|| decode(s));
        }
    };
    drop(input);
    assert!(child.wait().unwrap().success());
    (out, hits)
}

fn issue(vm: &LiteSVM, vault: RowVault, seed: u8, amount: u64) -> Invoice {
    let (bytes, reads) = wallet(vm, vault, &format!("{seed} {amount}"));
    assert_eq!(reads, 0);
    let inv: Invoice = bytes.unwrap().try_into().unwrap();
    assert_eq!(&inv[..8], b"DRGINV02");
    assert_eq!(inv[8], profile(vault.schedule));
    assert_eq!(&inv[9..41], &vault.scope());
    assert_eq!(&inv[41..49], &amount.to_le_bytes());
    inv
}

fn order(
    vm: &LiteSVM,
    vault: RowVault,
    owner: u8,
    payee: Option<&Invoice>,
    to: Address,
    exit: Option<RowExitQuote>,
) -> (Option<Vec<u8>>, usize) {
    let request = payment_request(vm, vault, payee, to, exit);
    wallet(vm, vault, &format!("{owner} {request}"))
}

/// Public part of the wallet request, independent of recipient custody.
pub(super) fn payment_request(
    vm: &LiteSVM,
    vault: RowVault,
    payee: Option<&Invoice>,
    to: Address,
    exit: Option<RowExitQuote>,
) -> String {
    let s = vault
        .snapshot(64, |key| vm.get_account(&key).map(|a| (a.owner, a.data)))
        .unwrap();
    let fee = if payee.is_some() {
        FEE
    } else {
        exit.map_or(0, |q| q.fee.total)
    };
    let terms = exit
        .map(|q| {
            format!(
                " {} {} {} {} {} {}",
                hex(vault.verifier.as_ref()),
                hex(q.fee.sponsor.as_ref()),
                hex(q.fee.writer.as_ref()),
                q.fee.capital_bps,
                q.fee.upload_bps,
                q.net().unwrap()
            )
        })
        .unwrap_or_default();
    let (recipient, pin) = payee
        .map(|x| (hex(x), hex(&HostKeccak256.keccak256(x))))
        .unwrap_or(("-".into(), "-".into()));
    let mut hints = Vec::new();
    for (index, capsule) in s.capsules {
        hints.extend_from_slice(&index.to_le_bytes());
        hints.extend_from_slice(&capsule);
    }
    format!(
        "{fee} - {recipient} {pin} {} {} {} {}{terms}",
        hex(to.as_ref()),
        hex(&s.root),
        hex(&s.leaves),
        hex(&hints)
    )
}

pub(super) fn exercise(paid_exits: bool) {
    let verifier = Address::new_unique();
    let vault = RowVault {
        verifier,
        genesis: [8; 32],
        schedule: Schedule::Everyday80,
    };
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(verifier, std::env::var("DSIG_SOLANA_SBF_SO").unwrap())
        .unwrap();
    let depositor = Keypair::new();
    let sponsor = Keypair::new();
    let writer = Keypair::new();
    let closer = Keypair::new();
    for (k, x) in [
        (&depositor, 200_000_000),
        (&sponsor, 2_000_000_000),
        (&writer, 10_000_000),
        (&closer, 30_000_000),
    ] {
        vm.airdrop(&k.pubkey(), x).unwrap();
    }
    let quote = RowFeeQuote {
        total: FEE,
        capital_bps: 200,
        upload_bps: 600,
        sponsor: sponsor.pubkey(),
        writer: writer.pubkey(),
    };
    // Both exits ask to keep at least gross minus 2,000,000. Reuse the
    // SDK's checked price interval before any user generates a proof.
    let exit_fee = if paid_exits {
        *exit_range(
            quote.capital_bps,
            quote.upload_bps,
            EXIT_CAPS,
            43_000_000,
            41_000_000,
        )
        .expect("no affordable exit")
        .start()
    } else {
        0
    };
    assert_eq!(exit_fee, if paid_exits { 2_000_000 } else { 0 });
    let pot = quote.destination(verifier).unwrap();
    let bob_exit = Keypair::new().pubkey();
    let carol_exit = Keypair::new().pubkey();
    let deposit = {
        let alice = issue(&vm, vault, 17, 50_000_000);
        let build = |i| {
            vault.deposit_with_capsule(
                depositor.pubkey(),
                i,
                50_000_000,
                alice[49..81].try_into().unwrap(),
                alice[81..105].try_into().unwrap(),
                alice[137..].try_into().unwrap(),
            )
        };
        [build(0), build(1)]
    };
    let bob1 = issue(&vm, vault, 23, 46_500_000);
    let bob2 = issue(&vm, vault, 23, 46_500_000);
    let carol = issue(&vm, vault, 37, 43_000_000);
    assert_ne!(bob1[105..137], bob2[105..137]);
    let mut setup = Price::default();
    send(&mut vm, &depositor, &deposit[..1], &mut setup);
    let rent = vm.get_balance(&vault.address()).unwrap() - 50_000_000;
    let deadline = vm.get_sysvar::<solana_clock::Clock>().slot + 2000;
    let mut all_nfs = std::collections::BTreeSet::<[u8; 32]>::new();
    for (leg, (owner, output, dest, balance, gross)) in [
        (17, Some(bob1), pot, 96_500_000, 0),
        (17, Some(bob2), pot, 93_000_000, 0),
        (23, Some(carol), pot, 89_500_000, 0),
        (23, None, bob_exit, 43_000_000, 46_500_000),
        (37, None, carol_exit, 0, 43_000_000),
    ]
    .into_iter()
    .enumerate()
    {
        let snapshot = |vm: &LiteSVM| {
            vault
                .snapshot(64, |k| vm.get_account(&k).map(|a| (a.owner, a.data)))
                .unwrap()
        };
        let start = snapshot(&vm);
        let exit = (paid_exits && output.is_none()).then(|| RowExitQuote {
            fee: RowFeeQuote {
                total: exit_fee,
                ..quote
            },
            recipient: dest,
            gross,
        });
        let (raw, hits) = order(&vm, vault, owner, output.as_ref(), dest, exit);
        assert_eq!(hits, usize::from(leg == 1 || leg == 3));
        let raw = raw.unwrap();
        let statement = v::statement(
            raw[..352].try_into().unwrap(),
            raw[352..384].try_into().unwrap(),
        );
        assert_eq!(&raw[32..64], &start.root);
        for nf in raw[64..128].chunks_exact(32) {
            let nf: [u8; 32] = nf.try_into().unwrap();
            assert!(all_nfs.insert(nf), "real or dummy nullifier reused");
            assert!(vm.get_account(&vault.spent_marker(&nf)).is_none());
        }
        if let Some(payee) = output {
            assert_eq!(raw[128..160], payee[105..137]);
        }
        let stage = RowStage::new(verifier, writer.pubkey(), vault.schedule, &statement)
            .unwrap()
            .leased(sponsor.pubkey(), deadline);
        let lease = stage.lease.unwrap();
        let reserve = lease.reserve(verifier, writer.pubkey());
        if leg == 0 {
            send(
                &mut vm,
                &sponsor,
                &[lease.fund(verifier, writer.pubkey(), 1_500_000_000)],
                &mut setup,
            );
        }
        let capsule: Option<[u8; 32]> = output.map(|x| x[137..].try_into().unwrap());
        if output.is_some() {
            assert!(quote.check(&stage, &statement).is_none());
            quote
                .check_send(&stage, &statement, capsule.as_ref())
                .unwrap();
        } else if let Some(q) = exit {
            let floor = q.gross - 2_000_000;
            assert!(q.covers(EXIT_CAPS, floor));
            assert!(!q.covers(EXIT_CAPS, floor + 1));
            assert!(!q.covers([40_000, 120_000, 1_840_001], floor));
            q.check(&stage, &statement).unwrap();
            let mut changed = q;
            changed.fee.upload_bps += 1;
            assert!(changed.check(&stage, &statement).is_none());
            let mut wrong = q;
            wrong.gross -= 1;
            assert!(wrong.check(&stage, &statement).is_none());
        }
        let mut cost = Price::default();
        let role = |vm: &LiteSVM, k: &Keypair| vm.get_balance(&k.pubkey()).unwrap();
        let capital = role(&vm, &sponsor);
        let upload = role(&vm, &writer);
        let finish = role(&vm, &closer);
        let packets = stage.packets(&statement, &raw[384..], true).unwrap();
        let uploads = packets.len();
        for packet in packets {
            send(&mut vm, &writer, &packet, &mut cost);
        }
        // The writer is done. A fresh payer needs just the public account
        // data, authenticated record key, public capsule and fee terms.
        let next = |vm: &LiteSVM, index| {
            let a = vm.get_account(&stage.address).unwrap();
            if output.is_some() {
                quote.next_send_packet(
                    &vault,
                    &stage,
                    a.owner,
                    &a.data,
                    closer.pubkey(),
                    start.first,
                    index,
                    capsule.as_ref(),
                )
            } else if let Some(q) = exit {
                q.next_packet(
                    &vault,
                    &stage,
                    a.owner,
                    &a.data,
                    closer.pubkey(),
                    start.first,
                    index,
                )
            } else {
                vault.next_packet_by(
                    closer.pubkey(),
                    &stage,
                    a.owner,
                    &a.data,
                    start.first,
                    index,
                )
            }
            .unwrap()
        };
        let mut end = loop {
            let packet = next(&vm, start.next());
            if packet.len() > 1 {
                break packet;
            }
            send(&mut vm, &closer, &packet, &mut cost);
            assert!(cost.packets < 100);
        };
        let mut retry_fee = 0;
        if leg == 0 {
            // A genuine second deposit repeats the commitment while the
            // old proof is in flight. Replay only the last packet.
            send(&mut vm, &depositor, &deposit[1..], &mut setup);
            let unchanged = vm.get_account(&stage.address);
            vm.expire_blockhash();
            let tx = build_zk_tx_v1(
                &end,
                &closer.pubkey(),
                &[&closer],
                vm.latest_blockhash(),
                Some(1_400_000),
            )
            .unwrap();
            let err = vm.send_transaction(tx).unwrap_err();
            assert!(format!("{:?}", err.err).contains("InstructionError(1,"));
            retry_fee = err.meta.fee;
            assert!(err.meta.compute_units_consumed < 1_400_000);
            assert_eq!(vm.get_account(&stage.address), unchanged);
            for nf in raw[64..128].chunks_exact(32) {
                assert!(vm
                    .get_account(&vault.spent_marker(nf.try_into().unwrap()))
                    .is_none());
            }
            let later = snapshot(&vm);
            assert_eq!(later.next(), 2);
            assert_eq!(&later.leaves[0..32], &later.leaves[32..64]);
            end = next(&vm, later.next());
            eprintln!(
                "invoice stale append rejected fee={} cu={}",
                err.meta.fee, err.meta.compute_units_consumed
            );
        }
        if let Some(c) = capsule {
            assert_eq!(end[1].data[1..], c);
            for strip in [false, true] {
                let mut invalid = end.clone();
                if strip {
                    invalid[1].data.truncate(1);
                } else {
                    invalid[1].data[1] ^= 1;
                }
                let mut fork = vm.clone();
                fork.expire_blockhash();
                let tx = build_zk_tx_v1(
                    &invalid,
                    &closer.pubkey(),
                    &[&closer],
                    fork.latest_blockhash(),
                    Some(1_400_000),
                )
                .unwrap();
                let err = fork.send_transaction(tx).unwrap_err();
                assert!(format!("{:?}", err.err).contains("InstructionError(1,"));
                assert!(err.meta.compute_units_consumed < 1_400_000);
                for account in &end[1].accounts[1..] {
                    assert_eq!(
                        fork.get_account(&account.pubkey),
                        vm.get_account(&account.pubkey)
                    );
                }
            }
        } else {
            // Synthetic capacity control. A real historical root funds
            // this exit. Only the append count is set to its limit.
            let mut fork = vm.clone();
            let mut pool = fork.get_account(&vault.address()).unwrap();
            pool.data[v::COUNT..v::COUNT + 8].copy_from_slice(&(1u64 << 32).to_le_bytes());
            fork.set_account(vault.address(), pool.clone()).unwrap();
            send(&mut fork, &closer, &end, &mut Price::default());
            let after = fork.get_account(&vault.address()).unwrap();
            assert_eq!(after.lamports, pool.lamports - gross);
            assert_eq!(after.data[..v::BALANCE], pool.data[..v::BALANCE]);
            assert_eq!(after.data[v::FRONTIER..], pool.data[v::FRONTIER..]);
        }
        if let Some(q) = exit {
            // Change only the high bytes of the Solana key. The low 20
            // still match the public recipient word in every branch.
            let mut redirect = q.recipient.to_bytes();
            redirect[0] ^= 1;
            let redirect = Address::new_from_array(redirect);
            let memo = Address::new_from_array(q.memo(verifier).unwrap());
            assert_ne!(memo.as_ref()[12..], q.recipient.as_ref()[12..]);
            assert_eq!(end.len(), 2);
            assert_eq!(end[1].data.len(), 13);
            for case in ["redirect", "split", "bare", "memo-as-address"] {
                let mut invalid = end.clone();
                let spend = &mut invalid[1];
                match case {
                    "redirect" => spend.accounts[7].pubkey = redirect,
                    "split" => spend.data[1] ^= 1,
                    _ => {
                        spend.data.truncate(1);
                        assert_eq!(spend.accounts.pop().unwrap().pubkey, sponsor.pubkey());
                        if case == "memo-as-address" {
                            spend.accounts[7].pubkey = memo;
                        }
                    }
                }
                let mut fork = vm.clone();
                fork.expire_blockhash();
                let tx = build_zk_tx_v1(
                    &invalid,
                    &closer.pubkey(),
                    &[&closer],
                    fork.latest_blockhash(),
                    Some(1_400_000),
                )
                .unwrap();
                let err = fork.send_transaction(tx).expect_err(case);
                assert!(
                    format!("{:?}", err.err).contains("InstructionError(1,"),
                    "{case}"
                );
                assert!(err.meta.compute_units_consumed < 1_400_000);
                assert_eq!(role(&fork, &closer) + err.meta.fee, role(&vm, &closer));
                for account in &end[1].accounts[1..] {
                    assert_eq!(
                        fork.get_account(&account.pubkey),
                        vm.get_account(&account.pubkey),
                        "{case}"
                    );
                }
                assert!(fork.get_account(&redirect).is_none());
                assert!(fork.get_account(&memo).is_none());
            }
        }
        send(&mut vm, &closer, &end, &mut cost);
        assert_eq!(vm.get_balance(&reserve), Some(1_500_000_000));
        assert!(vm.get_account(&stage.address).is_none());
        assert_eq!(vm.get_balance(&vault.address()), Some(rent + balance));
        assert!(vm.get_account(&pot).is_none());
        let durable: u64 = end[1].accounts[if output.is_some() { 4 } else { 5 }..7]
            .iter()
            .map(|a| vm.get_balance(&a.pubkey).unwrap())
            .sum();
        let [s, w, k] = if output.is_some() || exit.is_some() {
            exit.map_or(quote, |q| q.fee).shares().unwrap()
        } else {
            [0; 3]
        };
        assert_eq!(role(&vm, &sponsor), capital + s);
        assert_eq!(role(&vm, &writer), upload + w - uploads as u64 * 5000);
        assert_eq!(
            role(&vm, &closer),
            finish + k - durable - retry_fee - (cost.packets - uploads) as u64 * 5000
        );
        let after = snapshot(&vm);
        assert_eq!(after.next(), 3 + leg.min(2) as u64);
        assert_eq!(after.capsules.len() as u64, after.next());
        assert_eq!(after.next(), after.first + 1);
        if let Some(c) = capsule {
            assert_eq!(after.capsules.last(), Some(&(after.first, c)));
        } else {
            assert_eq!(after.root, start.root);
            assert_eq!(after.leaves, start.leaves);
            assert!(vm.get_account(&vault.record(start.next())).is_none());
        }
        eprintln!(
            "invoice leg={leg} proof={} uploads={uploads} durable={durable} {cost:?}",
            raw.len() - 384
        );
    }
    assert_eq!(vm.get_balance(&bob_exit), Some(46_500_000 - exit_fee));
    assert_eq!(vm.get_balance(&carol_exit), Some(43_000_000 - exit_fee));
    assert_eq!(all_nfs.len(), 10);
    let (retry, hits) = order(&vm, vault, 17, None, bob_exit, None);
    assert!(retry.is_none());
    assert_eq!(hits, 2, "both occurrences spent, no new proof");
    eprintln!("invoice setup (two deposits + lease) {setup:?}");
}
