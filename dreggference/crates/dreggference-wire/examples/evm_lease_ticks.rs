//! Wire fixture for the local Anvil inference escrow exercise. Read a fresh
//! 224-byte buyer opening and a simulated number of accepted groups on stdin.
//! Issue and verify the same DTIK frames as the native buyer and worker.
//! Do not use a live lease. This fixture deliberately skips model execution.
use dreggference_wire::pool5_payword::{ShieldedPayWordPayer, ShieldedPayWordVerifier};
use std::io::{self, Read, Write};

fn read<const N: usize>(r: &mut impl Read) -> [u8; N] {
    let mut bytes = [0; N];
    r.read_exact(&mut bytes).unwrap();
    bytes
}

fn main() {
    let mut input = io::stdin().lock();
    let seed = read(&mut input);
    let scope = read(&mut input);
    let channel: [u8; 32] = read(&mut input);
    let worker = read(&mut input);
    let refund = read(&mut input);
    let root = read(&mut input);
    let ticks = u64::from_le_bytes(read(&mut input));
    let price = u64::from_le_bytes(read(&mut input));
    let expiry = u64::from_le_bytes(read(&mut input));
    let now = u64::from_le_bytes(read(&mut input));
    let [groups] = read(&mut input);
    assert!(matches!(ticks, 4 | 8 | 12 | 16) && price == 1 && now < expiry);
    assert!(worker != refund && refund == scope && u64::from(groups) <= ticks);
    assert!(![seed, scope, channel, worker, root].contains(&[0; 32]));
    let mut payer =
        ShieldedPayWordPayer::new(seed, scope, ticks, price, expiry, worker, refund).unwrap();
    assert_eq!(payer.terms().pay_root, root);
    let mut verifier = ShieldedPayWordVerifier::new(*payer.terms(), scope, 1).unwrap();
    let mut output = io::stdout().lock();
    for tick in 1..=u32::from(groups) {
        let wire = payer.issue_tick(tick).unwrap().to_wire_bytes();
        assert_eq!(verifier.verify_wire_tick(&wire), Ok(1));
        assert!(verifier.verify_wire_tick(&wire).is_err());
        output.write_all(&wire).unwrap();
    }
}
