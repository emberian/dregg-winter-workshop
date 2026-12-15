//! One local order per process. Only public bytes cross the pipe. The
//! signature authenticates the maker's reserve instruction. The parent
//! trusts this local bank for its execution and injects the two alternative
//! destination checkpoints, exactly as for the offline adapter test.
use super::*;
use origin_adapter::Expected;
use std::io::{BufRead, Read, Write};

pub(super) fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(out, "{b:02x}").unwrap();
    }
    out
}

pub(super) fn decode_hex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0 && s.bytes().all(|c| c.is_ascii_hexdigit()));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn receive() -> String {
    let mut line = String::new();
    // At most two 65535-byte bundles plus checkpoint pins, hex encoded.
    std::io::stdin()
        .lock()
        .take(264_000)
        .read_line(&mut line)
        .unwrap();
    assert!(line.ends_with('\n'), "incomplete or oversized request");
    line
}

#[test]
#[ignore = "interactive local wallet, Anvil and two SBF binaries"]
fn signed_named_forward() {
    // Pin the route before accepting order bytes. These addresses identify
    // local deployments. The channel models independently trusted setup.
    let program = Keypair::new().pubkey();
    let genesis = Keypair::new().pubkey();
    let adapter = Keypair::new().pubkey();
    println!(
        "\ndeployment {} {} {}",
        hex(program.as_ref()),
        hex(genesis.as_ref()),
        hex(adapter.as_ref())
    );
    std::io::stdout().flush().unwrap();
    let reserve = receive();
    let words = reserve.split_ascii_whitespace().collect::<Vec<_>>();
    let ["reserve", fields @ ..] = &words[..] else {
        panic!("expected reserve");
    };
    assert_eq!(fields.len(), 8);
    let now = fields[4].parse::<u64>().unwrap();
    let maker = Keypair::new();
    let approved = named_forward::issue(maker.pubkey(), program, genesis, fields);
    let solver = Keypair::new();
    let payout = solver.pubkey();
    let opening = origin_adapter::exercise(
        approved.order(),
        maker,
        payout,
        adapter,
        RefundRule::ProvenEmpty,
        now,
        |signed| {
            // Start on a fresh line even when libtest has printed a prefix.
            println!(
                "\nfunded {} {} {} {}",
                hex(approved.wire()),
                hex(payout.as_ref()),
                hex(&approved.pin()),
                hex(signed)
            );
            std::io::stdout().flush().unwrap();

            let claim = receive();
            let words = claim.split_ascii_whitespace().collect::<Vec<_>>();
            let ["claim", pin, proof, empty_pin, empty_proof] = &words[..] else {
                panic!("expected claim and both branches");
            };
            let restored = named_forward::resume(&approved);
            assert_eq!(restored.pin(), approved.pin());
            assert_eq!(restored.wire(), approved.wire());
            vec![
                (Expected::Fill, decode_hex(pin), decode_hex(proof)),
                (
                    Expected::Empty,
                    decode_hex(empty_pin),
                    decode_hex(empty_proof),
                ),
            ]
        },
    )
    .unwrap();
    println!("\nopening {}", hex(&opening));
}
