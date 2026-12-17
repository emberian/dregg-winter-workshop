//! Sponsor side of the paid proof delivery in docs/notes/proof-delivery.md.
//! Keep an escrow alive across search, courier pickup and reconstruction:
//! it prints `funded`, then `awarded`, and waits for the courier to echo
//! each line on stdin before reading the next file. The repository CLI and
//! sponsor independently check the same pinned HOL request and public sizes.
use dreggference_node::chain::artifact_bounty::ArtifactBounty;
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::zolean::search::Claim;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::io::{self, Write};
use std::path::PathBuf;

#[path = "../../../../panzk/crates/panzk-zkvm/examples/repository/identity.rs"]
mod identity;
#[allow(dead_code)]
#[path = "../../../../panzk/crates/panzk-zkvm/examples/math_support/prime.rs"]
mod prime;

const PROOF: u64 = 4_000_000;
const RECOVERY: u64 = 1_000_000;

fn signal(event: &str) {
    println!("{event}");
    io::stdout().flush().unwrap();
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    assert_eq!(line.trim(), event);
}

fn accepted(request: &Claim, bytes: &[u8]) -> ([u8; 32], [u8; 32]) {
    request.verify(bytes).expect("unapproved realization");
    (identity::theorem(request), sha256(bytes))
}

fn spend(b: &mut ArtifactBounty, winner: &Keypair, amount: u64) -> Result<(), String> {
    assert_eq!(b.remaining(), 0);
    assert_eq!(b.balance(winner.pubkey()), amount);
    let destination = Keypair::new();
    b.respend(winner, destination.pubkey())?;
    assert_eq!(b.balance(winner.pubkey()), 0);
    assert_eq!(b.balance(destination.pubkey()), amount);
    Ok(())
}

fn write_policy(request: &Claim, policy: PathBuf) -> Result<(), String> {
    let mut file = std::fs::File::create_new(policy).map_err(|e| e.to_string())?;
    for bucket in &request.budgets {
        writeln!(
            file,
            "admit {} {}",
            request.profile.id(),
            identity::hex(&identity::permit(request, bucket))
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let [policy, direct, alternate, recovered]: [PathBuf; 4] = std::env::args_os()
        .skip(1)
        .map(PathBuf::from)
        .collect::<Vec<_>>()
        .try_into()
        .expect("proof_bounty POLICY DIRECT ALTERNATE RECOVERED");
    let request = prime::prime_claim(prime::requested_goal(&[2026]), &prime::budgets(1, true));
    let theorem = identity::theorem(&request);
    let producer = Keypair::new();
    let provider = Keypair::new();
    let retrieval = sha256(
        &[
            b"Dregg/recover-awarded-receipt/v1".as_slice(),
            &theorem,
            provider.pubkey().as_ref(),
        ]
        .concat(),
    );
    let mut prize = ArtifactBounty::fund_batch(&[(theorem, PROOF), (retrieval, RECOVERY)])?;
    let mut foreign = request.clone();
    foreign.root[0] ^= 1;
    write_policy(&foreign, policy.with_extension("foreign"))?;
    write_policy(&request, policy)?;
    signal("funded");
    let original = std::fs::read(direct).map_err(|e| e.to_string())?;
    let (first, digest) = accepted(&request, &original);
    assert!(foreign.verify(&original).is_err());
    assert_eq!(
        prize
            .pay(identity::theorem(&foreign), digest, provider.pubkey())
            .unwrap_err(),
        "wrong bounty obligation"
    );
    assert_eq!(prize.remaining(), PROOF);
    prize.pay(first, digest, producer.pubkey())?;
    let (second, other) = accepted(
        &request,
        &std::fs::read(alternate).map_err(|e| e.to_string())?,
    );
    assert_eq!(first, second);
    assert_ne!(digest, other, "need two distinct receipts");
    assert_eq!(
        prize.pay(second, other, provider.pubkey()).unwrap_err(),
        "bounty already paid"
    );
    assert_eq!(prize.balance(provider.pubkey()), 0);
    spend(&mut prize, &producer, PROOF)?;
    drop(original);
    prize.select(retrieval)?;
    assert_eq!(prize.remaining(), RECOVERY);
    prize.select(theorem)?;
    signal("awarded");
    let (claim, bytes) = accepted(
        &request,
        &std::fs::read(recovered).map_err(|e| e.to_string())?,
    );
    assert_eq!(claim, first);
    assert_eq!(
        prize.paid(),
        Some((bytes, producer.pubkey())),
        "wrong recovered realization"
    );
    assert_eq!(
        prize.pay(claim, bytes, provider.pubkey()).unwrap_err(),
        "bounty already paid"
    );
    prize.select(retrieval)?;
    prize.pay(retrieval, bytes, provider.pubkey())?;
    assert_eq!(
        prize.pay(retrieval, bytes, provider.pubkey()).unwrap_err(),
        "bounty already paid"
    );
    spend(&mut prize, &provider, RECOVERY)?;
    println!(
        "theorem={} witnesses={},{}",
        identity::hex(&theorem),
        identity::hex(&digest),
        identity::hex(&other)
    );
    println!("paid and re-spent: proof {PROOF}, recovery {RECOVERY} lamports; changed library, duplicate proof and repeat recovery refused");
    println!(
        "LiteSVM signed packet bytes {:?}: {} CU, {} peak CU, {} fees, {} retained rent (lamports)",
        prize.packet_bytes(),
        prize.cu(),
        prize.peak_cu(),
        prize.fees(),
        prize.retained_rent()
    );
    Ok(())
}
