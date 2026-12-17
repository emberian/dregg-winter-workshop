//! Local Agave recovery. Rust observes the bank and checks the Lean admission.
//! The existing browser invoice fixture produces Everyday80 proofs for two
//! freshly deposited notes. No EVM publisher or public network is involved.
use base64::{engine::general_purpose::STANDARD, Engine};
use dreggference_node::chain::{
    payword::{
        rescue::{Assignment, Pair},
        Progress,
    },
    ChainClient, RpcChainClient, TxReceipt,
};
use dreggference_sdk::{
    pool_tab::row::{
        market::ExitLiquidity,
        rescue::{Book, Ticket},
        sweep_expired_stage, RowExitQuote, RowFeeQuote, RowStage, RowVault, Schedule,
    },
    spine_vault::ix_fund_zk_spine_vault as transfer,
};
use dsig_solana_wire::{row_stage as row, row_vault};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{
    env, fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread::sleep,
    time::{Duration, Instant},
};

const RPC: &str = "http://127.0.0.1:18892";
const FEE: u64 = 5_000;
const FLOOR: u64 = 890_880;
const GROSS: u64 = 13_700_000;
const NET: u64 = 11_000_000;
const KEEP: u64 = 900_880;
const PAY: u64 = 2_078_120;
const CAP: u64 = KEEP + PAY;

fn hex(data: &[u8]) -> String {
    data.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0);
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        if self.0.try_wait().unwrap().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn launch(
    root: &Path,
    sponsor: Address,
    payer: Address,
    program: Address,
) -> (Process, RpcChainClient, RowVault) {
    let shim = root.join("loopback.so");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../consensus/agave/loopback.c");
    assert!(Command::new("cc")
        .args(["-fPIC", "-shared"])
        .arg(src)
        .args(["-ldl", "-o"])
        .arg(&shim)
        .status()
        .unwrap()
        .success());
    let account = root.join("payer.json");
    fs::write(
        &account,
        json!({"pubkey":payer.to_string(),"account":{
            "lamports":CAP+FLOOR,"data":["","base64"],"owner":Address::default().to_string(),
            "executable":false,"rentEpoch":0,"space":0
        }})
        .to_string(),
    )
    .unwrap();
    let mut validator = Process(
        Command::new("solana-test-validator")
            .current_dir(root)
            .env("LD_PRELOAD", shim)
            .args([
                "--alpenglow",
                "--quiet",
                "--ledger",
                "ledger",
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                "18892",
                "--faucet-port",
                "19892",
                "--gossip-port",
                "21492",
                "--dynamic-port-range",
                "21000-21100",
                "--mint",
                &sponsor.to_string(),
                "--account",
                &payer.to_string(),
            ])
            .arg(account)
            .args(["--bpf-program", &program.to_string()])
            .arg(fs::canonicalize(env::var_os("DSIG_SOLANA_SBF_SO").unwrap()).unwrap())
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let mut rpc = RpcChainClient::new(RPC).unwrap();
    rpc.set_compute_unit_price(None);
    let start = Instant::now();
    while rpc.get_slot().unwrap_or_default() < 2 {
        assert!(validator.0.try_wait().unwrap().is_none() && start.elapsed().as_secs() < 60);
        sleep(Duration::from_millis(200));
    }
    assert_eq!(rpc.get_lamports(&payer).unwrap(), CAP + FLOOR);
    assert!(rpc.get_lamports(&sponsor).unwrap() > 5_000_000_000);
    let genesis = rpc
        .verify_not_mainnet()
        .unwrap()
        .parse::<Address>()
        .unwrap()
        .to_bytes();
    (
        validator,
        rpc,
        RowVault {
            verifier: program,
            genesis,
            schedule: Schedule::Everyday80,
        },
    )
}

fn browser(rpc: &RpcChainClient, vault: RowVault, request: &str) -> Option<Vec<u8>> {
    let mut wallet = Process(
        Command::new("node")
            .current_dir(env::var_os("DEPARTURE_WEB").unwrap())
            .args([
                "scripts/solana-rows.mjs",
                "invoice",
                &hex(&vault.scope()),
                "quarter-everyday",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut input = wallet.0.stdin.take().unwrap();
    let mut lines = BufReader::new(wallet.0.stdout.take().unwrap()).lines();
    assert_eq!(lines.next().unwrap().unwrap(), "ready");
    writeln!(input, "{request}").unwrap();
    let answer = loop {
        let line = lines.next().unwrap().unwrap();
        if let Some(nf) = line.strip_prefix('?') {
            let addr = vault.spent_marker(&unhex(nf).try_into().unwrap());
            let marker = rpc.get_account_info(&addr).unwrap();
            if let Some(a) = &marker {
                assert_eq!(a.owner, vault.verifier);
                assert_eq!(a.data, row_vault::SPENT);
            }
            writeln!(input, "{}", u8::from(marker.is_some())).unwrap();
        } else {
            let value = line.strip_prefix('!').unwrap();
            break (value != "unavailable").then(|| unhex(value));
        }
    };
    drop(input);
    assert!(wallet.0.wait().unwrap().success());
    answer
}

fn send(rpc: &mut RpcChainClient, payer: &Keypair, mut packet: Vec<Instruction>) -> TxReceipt {
    packet.insert(
        0,
        ComputeBudgetInstruction::set_compute_unit_limit(1_400_000),
    );
    let receipt = rpc.send_and_confirm(&packet, payer, &[payer]).unwrap();
    // A client can fall back to its configured fee without metadata.
    // Require the actual confirmed fee and exact instruction bytes too.
    let response: Value = ureq::post(RPC)
        .send_json(json!({"jsonrpc":"2.0","id":1,"method":"getTransaction",
            "params":[receipt.signature,{"encoding":"base64","commitment":"confirmed"}]}))
        .unwrap()
        .into_json()
        .unwrap();
    let landed = &response["result"];
    assert_eq!(landed["slot"], receipt.slot);
    assert_eq!(landed["meta"].get("err"), Some(&Value::Null));
    assert_eq!(landed["meta"]["fee"], FEE);
    assert_eq!(landed["transaction"][1], "base64");
    let wire = STANDARD
        .decode(landed["transaction"][0].as_str().unwrap())
        .unwrap();
    assert!(wire.len() <= 1232);
    let tx: Transaction = wincode::deserialize(&wire).unwrap();
    tx.verify().unwrap();
    assert_eq!(tx.signatures.len(), 1);
    assert_eq!(tx.signatures[0].to_string(), receipt.signature);
    let expected =
        Message::new_with_blockhash(&packet, Some(&payer.pubkey()), &tx.message.recent_blockhash);
    assert_eq!(tx.message, expected);
    receipt
}

fn quote(
    seed: u8,
    sponsor: Address,
    writer: Address,
    recipient: Address,
    vault: RowVault,
    rpc: &RpcChainClient,
) -> (RowExitQuote, String) {
    let quote = RowExitQuote {
        recipient,
        gross: GROSS,
        fee: RowFeeQuote {
            sponsor,
            writer,
            total: GROSS - NET,
            capital_bps: 200,
            upload_bps: 2000,
        },
    };
    let snapshot = vault
        .snapshot(8, |k| {
            rpc.get_account_info(&k).unwrap().map(|a| (a.owner, a.data))
        })
        .unwrap();
    let mut hints = vec![];
    for (index, capsule) in snapshot.capsules {
        hints.extend(index.to_le_bytes());
        hints.extend(capsule);
    }
    let request = format!(
        "{seed} {} - - - {} {} {} {} {} {} {} 200 2000 {NET}",
        GROSS - NET,
        hex(recipient.as_ref()),
        hex(&snapshot.root),
        hex(&snapshot.leaves),
        hex(&hints),
        hex(vault.verifier.as_ref()),
        hex(sponsor.as_ref()),
        hex(writer.as_ref())
    );
    (quote, request)
}

struct Job {
    ticket: Ticket,
    stage: RowStage,
    quote: RowExitQuote,
    line: u64,
    request: String,
}

impl Job {
    fn deadline(&self) -> u64 {
        self.stage.lease.unwrap().deadline
    }
    fn check(&self, rpc: &RpcChainClient) -> bool {
        let a = rpc.get_account_info(&self.stage.address).unwrap().unwrap();
        assert_eq!(self.stage.phase(a.owner, &a.data), Some(row::WRITING));
        assert_eq!(a.lamports, self.line + row::WRITER_BOND);
        let stmt = &a.data[row::LEASE_HEADER..row::LEASE_HEADER + row::STATEMENT];
        self.quote
            .check(&self.stage, stmt.try_into().unwrap())
            .unwrap();
        let n = |at| u32::from_le_bytes(a.data[at..at + 4].try_into().unwrap());
        assert!(n(row::WRITTEN) >= row::STATEMENT as u32);
        n(row::WRITTEN) == n(row::LENGTH)
    }
}

fn upload(
    rpc: &mut RpcChainClient,
    vault: RowVault,
    sponsor: &Keypair,
    seed: u8,
    recipient: Address,
    complete: bool,
    book: &Book,
) -> Job {
    let writer = Keypair::new();
    let (quote, request) = quote(
        seed,
        sponsor.pubkey(),
        writer.pubkey(),
        recipient,
        vault,
        rpc,
    );
    let blob = browser(rpc, vault, &request).unwrap();
    let statement = row_vault::statement(
        blob[..352].try_into().unwrap(),
        blob[352..384].try_into().unwrap(),
    );
    let proof = &blob[384..];
    let deadline = rpc.get_slot().unwrap() + if complete { 250 } else { 150 };
    let stage = RowStage::new(vault.verifier, writer.pubkey(), vault.schedule, &statement)
        .unwrap()
        .leased(sponsor.pubkey(), deadline);
    quote.check(&stage, &statement).unwrap();
    let lease = stage.lease.unwrap();
    let size = row::size(statement.len() + proof.len()).unwrap() + row::LEASE_HEADER - row::HEADER;
    let line = rpc.minimum_balance_for_rent_exemption(size).unwrap();
    let mut ticket = Ticket {
        job: hash(&[b"paired/exit/v1", &vault.scope(), stage.address.as_ref()]),
        commitment: hash(&[
            b"paired/quote/v1",
            &statement,
            &deadline.to_le_bytes(),
            &line.to_le_bytes(),
        ]),
        amount: PAY,
    };
    if complete {
        assert!(book.reserve(ticket).is_err());
        assert_eq!(book.available().unwrap(), KEEP);
    } else {
        assert!(book.reserve(ticket).unwrap());
        ticket.amount = KEEP;
    }
    let signer = writer.pubkey();
    send(
        rpc,
        sponsor,
        vec![
            transfer(&sponsor.pubkey(), &signer, 2_000_000),
            lease.fund(vault.verifier, signer, line),
        ],
    );
    let mut frames = stage
        .packets(&statement, proof, false)
        .unwrap()
        .into_iter()
        .flatten();
    send(rpc, &writer, vec![frames.next().unwrap()]);
    let template = frames.find(|ix| ix.data[0] == row::WRITE).unwrap();
    for (page, data) in [&statement[..], proof].concat().chunks(983).enumerate() {
        let mut ix = template.clone();
        ix.data = [
            &[row::WRITE][..],
            &((page * 983) as u32).to_le_bytes(),
            data,
        ]
        .concat();
        send(rpc, &writer, vec![ix]);
        if !complete {
            break;
        }
    }
    let job = Job {
        ticket,
        stage,
        quote,
        line,
        request,
    };
    assert_eq!(job.check(rpc), complete);
    job
}

fn admit(root: &Path, scope: [u8; 32], rpc: &RpcChainClient, jobs: &[Job; 2], book: &Book) -> u64 {
    let now = rpc.get_slot().unwrap();
    let rows = jobs
        .iter()
        .map(|job| {
            json!([
                hex(&job.ticket.job),
                hex(&job.ticket.commitment),
                job.check(rpc),
                job.deadline(),
                job.ticket.amount,
                PAY
            ])
        })
        .collect::<Vec<_>>();
    let binary = PathBuf::from(env::var_os("DEPARTURE_COMPILER").unwrap()).join("departure");
    let path = root.join("decision.json");
    fs::write(
        &path,
        json!([
            hex(&scope),
            CAP + FLOOR,
            FLOOR,
            now,
            rows,
            book.available().unwrap()
        ])
        .to_string(),
    )
    .unwrap();
    let result = Command::new(binary)
        .arg("paired")
        .arg(path)
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    let report: Value = serde_json::from_slice(&result.stdout).unwrap();
    eprintln!("Lean departure {report}");
    assert_eq!(report["ordered"]["accepted"], true);
    assert_eq!(report["ordered"]["needed"], CAP + FLOOR);
    let latest = jobs[1].deadline().checked_sub(37 * 2 + 1).unwrap();
    assert_eq!(report["latest_start"], latest);
    assert!(now.max(jobs[0].deadline()) + 4 <= latest);
    latest
}

fn reply(lines: &mut impl Iterator<Item = std::io::Result<String>>) -> String {
    for line in lines {
        let line = line.unwrap();
        if let Some((_, s)) = line.split_once("@@") {
            return s.to_owned();
        }
    }
    panic!("lost funding authority before expected response")
}

fn child_process(root: &Path, test: &str) -> Process {
    Process(
        Command::new(env::current_exe().unwrap())
            .args(["--ignored", "--exact", test, "--nocapture"])
            .env("DWW_DEPARTURE_CHILD", root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    )
}

fn read_ticket(row: &Value) -> Ticket {
    Ticket {
        job: serde_json::from_value(row[0].clone()).unwrap(),
        commitment: serde_json::from_value(row[1].clone()).unwrap(),
        amount: row[2].as_u64().unwrap(),
    }
}

#[test]
#[ignore = "private child of signed_paired_departure"]
fn bind_controller() {
    let Some(dir) = env::var_os("DWW_DEPARTURE_CHILD") else {
        return;
    };
    let mut input = std::io::stdin().lines();
    let req: Value = serde_json::from_str(&input.next().unwrap().unwrap()).unwrap();
    let book = Book::open_at(
        &PathBuf::from(dir).join("book"),
        serde_json::from_value(req["scope"].clone()).unwrap(),
        CAP,
        serde_json::from_value(req["tip"].clone()).unwrap(),
    )
    .unwrap();
    let jobs = &req["jobs"];
    assert!(book
        .bind_pair(read_ticket(&jobs[0]), read_ticket(&jobs[1]), PAY)
        .unwrap());
    println!("@@{}", hex(&book.tip().unwrap()));
    let _ = input.next();
}

#[test]
#[ignore = "private child of signed_paired_departure"]
fn funding_authority() {
    let Some(dir) = env::var_os("DWW_DEPARTURE_CHILD") else {
        return;
    };
    let root = PathBuf::from(dir);
    let payer = Keypair::new();
    println!("@@{}", payer.pubkey());
    let mut input = std::io::stdin().lines();
    let request: Value = serde_json::from_str(&input.next().unwrap().unwrap()).unwrap();
    let word = |v: &Value| -> [u8; 32] { serde_json::from_value(v.clone()).unwrap() };
    let genesis = word(&request["genesis"]);
    let scope = word(&request["scope"]);
    assert_eq!(
        payer.pubkey().to_string(),
        request["payer"].as_str().unwrap()
    );
    let tickets: [Ticket; 2] = std::array::from_fn(|i| read_ticket(&request["jobs"][i]));
    let book = Book::open_at(&root.join("book"), scope, CAP, word(&request["tip"])).unwrap();
    book.check_pair(tickets[0], tickets[1], PAY).unwrap();
    let assignments = std::array::from_fn(|i| Assignment {
        job: tickets[i].job,
        amount: tickets[i].amount - FEE,
        destination: request["jobs"][i][3].as_str().unwrap().parse().unwrap(),
    });
    let rpc = RpcChainClient::new(RPC).unwrap();
    let pair = Pair::prepare(&rpc, &payer, genesis, CAP + FLOOR, assignments).unwrap();
    let path = root.join("pair");
    let pin = pair.save(&path).unwrap();
    println!("@@{}", hex(&pin));
    let index: usize = input.next().unwrap().unwrap().parse().unwrap();
    assert!(index < 2);
    assert_eq!(book.held(tickets[index].job).unwrap(), Some(tickets[index]));
    if index == 1 {
        assert_eq!(book.held(tickets[0].job).unwrap(), None);
    }
    let pair = Pair::open(
        &path,
        pin,
        payer.pubkey(),
        genesis,
        CAP + FLOOR,
        assignments,
    )
    .unwrap();
    assert!(matches!(
        pair.step(&rpc, index).unwrap(),
        Progress::Pending(_)
    ));
    // Give the test supervisor a kill point, not a settlement result.
    println!("@@cut");
    let _ = input.next();
}

fn reconcile(pair: &Pair, rpc: &RpcChainClient, index: usize) -> String {
    let start = Instant::now();
    loop {
        match pair.step(rpc, index).unwrap() {
            Progress::Pending(sig) => assert_eq!(sig, pair.signature(index).unwrap()),
            Progress::Confirmed { signature, slot } => {
                assert_eq!(signature, pair.signature(index).unwrap());
                eprintln!("confirmed funding {index} at {slot}");
                return signature;
            }
            _ => panic!("unrecognized funding progress"),
        }
        assert!(start.elapsed().as_secs() < 20);
        sleep(Duration::from_millis(500));
    }
}

fn complete(
    rpc: &mut RpcChainClient,
    vault: RowVault,
    job: &Job,
    actor: &Keypair,
    payment: bool,
    signature: &str,
) -> [u8; 32] {
    let stage = job.stage;
    let lease = stage.lease.unwrap();
    let reserve = lease.reserve(vault.verifier, stage.writer);
    let sponsor = rpc.get_lamports(&lease.sponsor).unwrap();
    let backing = rpc.get_lamports(&vault.address()).unwrap();
    assert_eq!(
        rpc.get_lamports(&actor.pubkey()).unwrap(),
        job.ticket.amount - FEE
    );
    assert_eq!(job.check(rpc), payment);
    let terminal = if payment {
        let snapshot = vault
            .snapshot(8, |k| {
                rpc.get_account_info(&k).unwrap().map(|a| (a.owner, a.data))
            })
            .unwrap();
        let mut turns = 0;
        loop {
            let a = rpc.get_account_info(&stage.address).unwrap().unwrap();
            let packet = job
                .quote
                .next_packet(
                    &vault,
                    &stage,
                    a.owner,
                    &a.data,
                    actor.pubkey(),
                    snapshot.first,
                    snapshot.next(),
                )
                .unwrap();
            let last = packet.last().unwrap().data[0] == row_vault::SPEND;
            assert!(turns < 36 && rpc.get_slot().unwrap() < lease.deadline);
            let sig = send(rpc, actor, packet);
            turns += 1;
            if last {
                eprintln!("paid in {turns} signed turns");
                break sig;
            }
        }
    } else {
        rpc.wait_for_slot(lease.deadline).unwrap();
        let a = rpc.get_account_info(&stage.address).unwrap().unwrap();
        let ix = sweep_expired_stage(
            actor.pubkey(),
            vault.verifier,
            stage.address,
            a.owner,
            &a.data,
            rpc.get_slot().unwrap(),
        )
        .unwrap();
        send(rpc, actor, vec![ix])
    };
    assert_eq!(rpc.get_lamports(&stage.address).unwrap(), 0);
    assert_eq!(
        rpc.get_lamports(&job.quote.recipient).unwrap(),
        if payment { NET } else { 0 }
    );
    assert_eq!(
        rpc.get_lamports(&vault.address()).unwrap(),
        backing - if payment { GROSS } else { 0 }
    );
    let residue = if payment {
        0
    } else {
        row::WRITER_BOND - row::SWEEP_REWARD
    };
    assert_eq!(rpc.get_lamports(&reserve).unwrap(), job.line + residue);
    rpc.wait_for_slot(lease.deadline).unwrap();
    let recall = send(
        rpc,
        actor,
        vec![lease.reclaim(vault.verifier, stage.writer, false)],
    );
    assert_eq!(terminal.slot < lease.deadline, payment);
    assert!(recall.slot >= lease.deadline && recall.slot >= terminal.slot);
    eprintln!(
        "terminal {} deadline {} recall {}",
        terminal.slot, lease.deadline, recall.slot
    );
    assert_eq!(rpc.get_lamports(&reserve).unwrap(), 0);
    assert_eq!(
        rpc.get_lamports(&lease.sponsor).unwrap(),
        sponsor + job.line + if payment { 54_000 } else { 10_000 }
    );
    hash(&[
        b"paired/terminal/v1",
        &job.ticket.commitment,
        actor.pubkey().as_ref(),
        signature.as_bytes(),
        terminal.signature.as_bytes(),
        recall.signature.as_bytes(),
    ])
}

#[test]
#[ignore = "private Agave, row-verifier SBF, Chrome invoice wallet and native Lean required"]
fn signed_paired_departure() {
    paired_departure(0);
}

#[test]
#[ignore = "same local fixture, drop the second funding acknowledgment"]
fn signed_paired_departure_second() {
    paired_departure(1);
}

fn paired_departure(cut: usize) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let mut child = child_process(root, "funding_authority");
    let mut lines = BufReader::new(child.0.stdout.take().unwrap()).lines();
    let mut input = child.0.stdin.take().unwrap();
    let payer: Address = reply(&mut lines).parse().unwrap();
    let sponsor = Keypair::new();
    let program = Address::from(hash(&[b"dww/private/settlement/E"]));
    let (_validator, mut rpc, vault) = launch(root, sponsor.pubkey(), payer, program);
    let scope = hash(&[b"paired/scope/v1", &vault.scope(), payer.as_ref()]);
    let book_path = root.join("book");
    let book = Book::create(&book_path, scope, CAP).unwrap();
    let liquidity = ExitLiquidity {
        fee: FEE,
        payer_floor: rpc.minimum_balance_for_rent_exemption(0).unwrap(),
        marker_rent: rpc.minimum_balance_for_rent_exemption(8).unwrap(),
    };
    assert_eq!(liquidity.keeper().unwrap() + FEE, KEEP);
    assert_eq!(liquidity.closer(36).unwrap() + FEE, PAY);
    for (index, seed) in [17, 23].into_iter().enumerate() {
        let inv = browser(&rpc, vault, &format!("{seed} {GROSS}")).unwrap();
        assert_eq!(inv.len(), 169);
        assert_eq!(&inv[..8], b"DRGINV02");
        assert_eq!(inv[8], row::profile(vault.schedule));
        assert_eq!(inv[9..41], vault.scope());
        assert_eq!(inv[41..49], GROSS.to_le_bytes());
        let ix = vault.deposit_with_capsule(
            sponsor.pubkey(),
            index as u64,
            GROSS,
            inv[49..81].try_into().unwrap(),
            inv[81..105].try_into().unwrap(),
            inv[137..].try_into().unwrap(),
        );
        send(&mut rpc, &sponsor, vec![ix]);
    }
    let recipients = [Keypair::new(), Keypair::new()];
    let jobs = [
        upload(
            &mut rpc,
            vault,
            &sponsor,
            17,
            recipients[0].pubkey(),
            false,
            &book,
        ),
        upload(
            &mut rpc,
            vault,
            &sponsor,
            23,
            recipients[1].pubkey(),
            true,
            &book,
        ),
    ];
    drop(sponsor);
    let latest = admit(root, scope, &rpc, &jobs, &book);
    let [a, b] = jobs.each_ref().map(|j| j.ticket);
    let prior = book.tip().unwrap();
    drop(book);
    let actors = [Keypair::new(), Keypair::new()];
    let assignments: [Assignment; 2] = std::array::from_fn(|i| Assignment {
        job: jobs[i].ticket.job,
        amount: jobs[i].ticket.amount - FEE,
        destination: actors[i].pubkey(),
    });
    let rows: Vec<_> = jobs
        .iter()
        .zip(assignments)
        .map(|(j, x)| {
            json!([
                x.job,
                j.ticket.commitment,
                j.ticket.amount,
                x.destination.to_string()
            ])
        })
        .collect();
    let mut binder = child_process(root, "bind_controller");
    writeln!(
        binder.0.stdin.as_mut().unwrap(),
        "{}",
        json!({"scope":scope,"tip":prior,"jobs":rows})
    )
    .unwrap();
    let mut journal = BufReader::new(binder.0.stdout.take().unwrap()).lines();
    let tip = unhex(&reply(&mut journal)).try_into().unwrap();
    binder.0.kill().unwrap();
    assert!(!binder.0.wait().unwrap().success());
    let book = Book::open_at(&book_path, scope, CAP, tip).unwrap();
    assert!(!book.bind_pair(a, b, PAY).unwrap());
    assert_eq!(book.tip().unwrap(), tip);
    assert_eq!(book.available().unwrap(), 0);
    assert!(book
        .reserve(Ticket {
            job: [9; 32],
            amount: 1,
            ..a
        })
        .is_err());
    // This cut is blocked without the enrolled signer. The held capital
    // alone cannot supply the missing wires or release either ticket.
    let path = root.join("pair");
    assert!(!path.try_exists().unwrap());
    assert!(Pair::open(
        &path,
        [0; 32],
        payer,
        vault.genesis,
        CAP + FLOOR,
        assignments
    )
    .is_err());
    assert_eq!(rpc.get_lamports(&payer).unwrap(), CAP + FLOOR);
    book.check_pair(a, b, PAY).unwrap();
    eprintln!("controller killed before signing, both holds replayed, no unsigned progress");
    assert!(!jobs[0].check(&rpc) && jobs[1].check(&rpc));
    assert!(rpc.get_slot().unwrap() <= latest);
    writeln!(input,"{}",json!({"genesis":vault.genesis,"payer":payer.to_string(),"scope":scope,"tip":tip,"jobs":rows})).unwrap();
    let pin = unhex(&reply(&mut lines)).try_into().unwrap();
    let mut changed = assignments;
    changed[1].destination = Address::new_unique();
    assert!(Pair::open(&path, pin, payer, vault.genesis, CAP + FLOOR, changed).is_err());
    let open = || Pair::open(&path, pin, payer, vault.genesis, CAP + FLOOR, assignments).unwrap();
    let original = open();
    assert!(original.step(&rpc, 1).is_err());
    drop(original);
    drop(book);
    let mut checkpoint = tip;
    for (i, job) in jobs.iter().enumerate() {
        assert_eq!(job.check(&rpc), i == 1);
        let held = Book::open_at(&book_path, scope, CAP, checkpoint).unwrap();
        assert_eq!(held.held(job.ticket.job).unwrap(), Some(job.ticket));
        if i == 1 {
            assert_eq!(held.held(a.job).unwrap(), None);
            assert!(rpc.get_slot().unwrap() <= latest);
        } else {
            held.check_pair(a, b, PAY).unwrap();
        }
        drop(held);
        if i == cut {
            writeln!(input, "{i}").unwrap();
            assert_eq!(reply(&mut lines), "cut");
            child.0.kill().unwrap();
            assert!(!child.0.wait().unwrap().success());
            eprintln!("signer killed after dispatch {i}, reopening both signed transfers");
        }
        let book = Book::open_at(&book_path, scope, CAP, checkpoint).unwrap();
        assert_eq!(book.held(job.ticket.job).unwrap(), Some(job.ticket));
        let funding = reconcile(&open(), &rpc, i);
        let receipt = complete(&mut rpc, vault, job, &actors[i], i == 1, &funding);
        assert!(book
            .release(job.ticket, receipt, job.ticket.amount)
            .unwrap());
        assert!(!book
            .release(job.ticket, receipt, job.ticket.amount)
            .unwrap());
        assert_eq!(reconcile(&open(), &rpc, i), funding);
        checkpoint = book.tip().unwrap();
    }
    let book = Book::open_at(&book_path, scope, CAP, checkpoint).unwrap();
    assert_eq!(book.held(a.job).unwrap(), None);
    assert_eq!(book.held(b.job).unwrap(), None);
    assert_eq!(rpc.get_lamports(&payer).unwrap(), FLOOR);
    assert_eq!(book.available().unwrap(), 0);
    // Confirm the complete history of the dedicated genesis account. Two
    // successful signatures, including all retries, must explain every debit.
    let response: Value = ureq::post(RPC)
        .send_json(
            json!({"jsonrpc":"2.0","id":1,"method":"getSignaturesForAddress",
            "params":[payer.to_string(),{"commitment":"confirmed","limit":3}]}),
        )
        .unwrap()
        .into_json()
        .unwrap();
    let history = response["result"].as_array().unwrap();
    assert_eq!(history.len(), 2);
    let pair = open();
    for i in 0..2 {
        let signature = pair.signature(i).unwrap();
        assert!(history
            .iter()
            .any(|tx| tx["signature"] == signature && tx.get("err") == Some(&Value::Null)));
    }
    let onward = Address::new_unique();
    send(
        &mut rpc,
        &recipients[1],
        vec![transfer(&recipients[1].pubkey(), &onward, 1_000_000)],
    );
    assert_eq!(rpc.get_lamports(&onward).unwrap(), 1_000_000);
    assert_eq!(
        rpc.get_lamports(&recipients[1].pubkey()).unwrap(),
        NET - 1_000_000 - FEE
    );
    assert!(browser(&rpc, vault, &jobs[0].request).is_some());
    assert!(browser(&rpc, vault, &jobs[1].request).is_none());
    eprintln!("two deposits; abandoned note recoverable, paid note spent. Net {NET}, onward 1000000, rescue debit {CAP}, floor {FLOOR}");
}
