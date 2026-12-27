//! Run a real Res repair against a Bushel reservation. The simulator is
//! a local editor, not a proof verifier, key holder, or authority source.
use super::*;
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
};

fn hex(id: &Digest50) -> String {
    id.iter().map(|b| format!("{b:02x}")).collect()
}

// The editor proposes a pair, never an unscoped amount.
fn proposals(res: &Path, id: &Digest50, other: &Digest50, units: u64) -> [(Digest50, u64); 4] {
    let demo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm")
        .join("../../../activities/res-bushel")
        .canonicalize()
        .unwrap();
    let read = |name: &str| fs::read_to_string(demo.join(name)).unwrap();
    let ticket = hex(id);
    let interactive = std::env::var_os("DWW_RES_LIVE").is_some();
    let mut arm =
        std::env::var("DWW_RES_AMOUNT").unwrap_or_else(|_| read("amount.res").trim().to_owned());
    let input = read("session.txt")
        .replace("@DESK@", demo.join("desk.res").to_str().unwrap())
        .replace("@ID@", &ticket)
        .replace("@OTHER@", &hex(other))
        .replace("@UNITS@", &units.to_string());
    let mut sim = Command::new("build/ressim")
        .current_dir(res)
        .args(["programs/system.res", "listener"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut send = sim.stdin.take().unwrap();
    let mut answers = BufReader::new(sim.stdout.take().unwrap()).lines();
    let mut plans = Vec::new();
    for template in input.lines() {
        // These particular listener expressions have single-line results.
        // The only multi-line command is the final :sound.
        let (line, reply) = loop {
            if template.contains("@ARM@") {
                if interactive {
                    print!("Fill ?price : int   [copies * n] > ");
                    std::io::stdout().flush().unwrap();
                    let mut edit = String::new();
                    assert_ne!(
                        std::io::stdin().read_line(&mut edit).unwrap(),
                        0,
                        "end of input"
                    );
                    arm = if edit.trim().is_empty() {
                        "copies * n".into()
                    } else {
                        edit.trim().into()
                    };
                }
                assert!(
                    !arm.contains(['\r', '\n']) && !arm.contains("|>"),
                    "expected one local Res expression"
                );
            }
            let line = template.replace("@ARM@", &arm);
            writeln!(send, "{line}").unwrap();
            let echo = answers.next().unwrap().unwrap();
            assert_eq!(echo, format!("> {line}"));
            let mut reply = answers.next().unwrap().unwrap();
            if line == ":sound" {
                for _ in 1..5 {
                    reply.push('\n');
                    reply.push_str(&answers.next().unwrap().unwrap());
                }
            }
            if std::env::var_os("DWW_RES_TRACE").is_some() {
                println!("{echo}\n{reply}");
            }
            if interactive && template.contains("@ARM@") && reply.starts_with("it = Err [") {
                println!("{reply}");
                continue;
            }
            break (line, reply);
        };
        let reply = reply.as_str();
        if line.starts_with("let live") {
            assert!(
                reply.contains(&format!(r#"("n", {units})"#)) && reply.contains(r#"("copies", 2)"#),
                "{reply}"
            );
            println!("Suspended at ?price : int with n = {units}, copies = 2. Owner approved 30.");
        } else if line.starts_with("let hole") {
            assert!(
                reply.contains(r#"detail = "price""#) && reply.contains(r#"kind = "hole""#),
                "{reply}"
            );
        } else if line.starts_with("ask good.meta.fill") {
            if template.contains("@ARM@") {
                assert_eq!(reply, "it = Ok ()  : (unit, str list) result");
            } else {
                assert!(reply.contains("expected int but found str"), "{reply}");
            }
        } else if line.starts_with("let strand") {
            assert!(
                reply.contains(&format!(r#"("copies", 2), ("key", "{ticket}")"#)),
                "{reply}"
            );
        } else if line.starts_with("let w =") {
            assert!(
                reply.contains(&format!("Ready {units}")) && reply.contains("parked"),
                "{reply}"
            );
        } else if line.starts_with("(ask ") {
            assert_eq!(reply, "it = True  : bool");
        } else if line == ":snap" {
            assert!(
                reply.ends_with(
                    "decoded images equal the originals; continuing from the decoded images"
                ),
                "{reply}"
            );
        } else if line.ends_with(".plan()") {
            let (key, amount) = reply
                .strip_prefix("it = (\"")
                .and_then(|v| v.strip_suffix(")  : str * int"))
                .and_then(|v| v.split_once("\", "))
                .unwrap_or_else(|| panic!("malformed proposal: {reply}"));
            let form = if key == ticket {
                *id
            } else if key == hex(other) {
                *other
            } else {
                panic!("unknown proposal target")
            };
            plans.push((form, amount.parse::<u64>().unwrap()));
        } else if line.contains(".install(") {
            if line.contains("let copies = \"two\"") {
                assert!(
                    reply.contains("the strand review#1") && reply.contains("would not be typed"),
                    "{reply}"
                );
            } else if line.ends_with("Ready of int |>])") {
                assert!(
                    reply.contains("review#1 is waiting and has no case for Ready"),
                    "{reply}"
                );
            } else {
                assert_eq!(reply, "it = Ok ()  : (unit, str list) result");
            }
        } else if line == ":sound" {
            assert_eq!(
                reply
                    .lines()
                    .filter(|line| line.ends_with(": typed"))
                    .count(),
                5
            );
        } else {
            assert!(
                !reply.contains("refused:") && !reply.contains("Err ["),
                "{reply}"
            );
        }
    }
    drop(send);
    assert!(answers.next().is_none());
    assert!(sim.wait().unwrap().success());
    println!(
        "Res captured copies=2, Ready {units}. Missing arm and incompatible captured local refused."
    );
    println!(
        "Fork proposals: {} and {}. Edited expression: {arm}",
        plans[0].1, plans[1].1
    );
    plans.try_into().unwrap()
}

#[test]
#[ignore = "requires Live Image ML res/build/ressim; see activities/res-bushel"]
fn repair() {
    let root = std::env::var_os("DWW_RES_ROOT").expect("absolute path to LIML res directory");
    let cap = membrane(1000);
    let (mut host, keys, genesis) = world(&cap);
    let method = MethodEntry {
        selector: 7,
        circuit: [8; 50],
        confluent: false,
        reads_era: true,
    };
    let first = form(
        genesis.framed(&[result_cell()]).unwrap(),
        kernel_spec(),
        b"review",
        Some((&cap, bounds(500))),
    );
    let mut sibling = form(
        genesis.clone(),
        kernel_spec(),
        b"review-again",
        Some((&cap, bounds(500))),
    );
    sibling.result_cell = BitPrefix::from_bits([false, false, true]);
    sibling.pre_boundary = genesis.framed(&[sibling.result_cell.clone()]).unwrap();
    let msg = agent_handler_message(&first, &method);
    let id = host
        .suspend_agent_for_method(
            &first,
            &method,
            &tag(&keys, &host, AGENT, &msg),
            &tag(&keys, &host, ADMIN, &msg),
        )
        .unwrap();
    let other = host
        .suspend_agent_turn(&sibling, &tag(&keys, &host, AGENT, &sibling.digest()))
        .unwrap();
    let evidence = kernel_evidence(&first, 9);
    assert!(
        host.park_agent_reply(AGENT_BUSHEL, 1, &other, &evidence)
            .is_err()
    );
    host.park_agent_reply(AGENT_BUSHEL, 1, &id, &evidence)
        .unwrap();
    // A different signed form with the same kernel, inputs and output words.
    host.park_agent_reply(AGENT_BUSHEL, 1, &other, &kernel_evidence(&sibling, 8))
        .unwrap();
    // Approval is fixed BEFORE running either fork. Never sign a proposal.
    let approved = tagged(&keys, &host, &first, evidence, Some(action(&cap, 30, 11)));
    assert_eq!(
        what(host.resume_agent_hole(AGENT_BUSHEL, 1, &id, &approved)),
        "pending handler unavailable"
    );
    let (image, pin) = host.export_checkpoint().unwrap();
    drop(host);
    let restore = |bytes: &[u8], expected: &Digest50| {
        Host::restore_checkpoint(&bare_host(&keys).0, bytes, expected).unwrap()
    };
    let mut host = restore(&image, &pin);
    let (_, missing, required) = host.missing_agent_handler(AGENT_BUSHEL, &[]).unwrap();
    assert_eq!((missing, required), (id, method));
    let Some(ToolEvidence::Kernel(receipt)) = host.agent_parked_reply(AGENT_BUSHEL, 1, &id) else {
        panic!("lost evidence")
    };
    let Val::W(units) = receipt.outputs[3] else {
        panic!("wrong result type")
    };
    println!(
        "Everyday80 Bushel: {} B checkpoint; parked form {}… requires selector {}",
        image.len(),
        &hex(&id)[..12],
        required.selector
    );
    let [(a, single), (b, edited), old, new] = proposals(Path::new(&root), &id, &other, units);
    assert_eq!((a, b), (id, id));
    assert_eq!(old, (other, 30));
    assert_eq!(new, (id, 30));
    println!(
        "After inserting an ask: parked → {}…, fresh → {}…. Both propose 30.",
        &hex(&old.0)[..12],
        &hex(&new.0)[..12]
    );
    assert_eq!(single, units);
    let mut call = SignedCall {
        caller: ADMIN,
        root: ADMIN,
        authority: CallAuthority::Chain(vec![]),
        evidence: CallEvidence::default(),
        bushel_id: META_BUSHEL_ID,
        instance_id: AGENT_BUSHEL,
        seq: 1,
        op: HostOp::Meta(MetaOp::UpgradeVk {
            new_table: vec![method],
            new_layout: [1; 50],
            cert: vec![3; 50],
        }),
        tag: vec![],
    };
    call.tag = tag(&keys, &host, ADMIN, &call.message());
    assert!(host.upgrade_bushel_vk(&call).unwrap().accepted().is_some());
    let (before, head) = host.export_checkpoint().unwrap();
    let submit = |h: &mut Host, ticket: &Digest50, amount| {
        h.resume_parked_agent(
            AGENT_BUSHEL,
            1,
            ticket,
            Some(action(&cap, amount, 11)),
            &approved.resume_tag,
        )
    };
    assert_eq!(what(submit(&mut host, &id, single)), "resume tag");
    assert_eq!(what(submit(&mut host, &old.0, old.1)), "resume tag");
    assert_eq!(host.export_checkpoint().unwrap().1, head);
    let mut revoked = restore(&before, &head);
    let op = CapTurn::Drop { slot: 0 };
    revoked
        .cap_turn(
            AGENT,
            0,
            &op,
            &tag(&keys, &revoked, AGENT, &cap_turn_message(AGENT, 0, &op)),
        )
        .unwrap();
    let after_drop = revoked.export_checkpoint().unwrap().1;
    assert!(submit(&mut revoked, &id, 30).is_err());
    assert_eq!(revoked.export_checkpoint().unwrap().1, after_drop);
    println!("Bushel refused the single-copy edit, sibling substitution and revoked grant.");
    assert!(
        (1..=300).contains(&edited),
        "outside this fixture's proposal range"
    );
    let submitted = submit(&mut host, &id, edited);
    if edited != 30 {
        assert_eq!(what(submitted), "resume tag");
        assert_eq!(host.export_checkpoint().unwrap().1, head);
        println!("Edited proposal refused; still parked, spent 0");
        return;
    }
    assert!(submitted.unwrap().accepted().is_some());
    let (done, latest) = host.export_checkpoint().unwrap();
    assert!(Host::restore_checkpoint(&bare_host(&keys).0, &before, &latest).is_err());
    let mut fresh = restore(&done, &latest);
    assert!(submit(&mut fresh, &new.0, new.1).is_err());
    assert_eq!(fresh.export_checkpoint().unwrap().1, latest);
    let status = fresh.agent_call_status(AGENT_BUSHEL, 1, &other).unwrap();
    assert_eq!((status.spent, status.grant_headroom), (90, Some(410)));
    assert!(status.parked_output.is_some());
    println!(
        "Accepted {edited} once. Debit {}, remaining grant {}. Sibling still parked; stale checkpoint and replay refused.",
        status.spent,
        status.grant_headroom.unwrap()
    );
}
