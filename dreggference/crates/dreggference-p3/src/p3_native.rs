//! Local direct Pool5 proof. One Plonky3 commitment, one opening. No
//! nested payment proof. Experimental blinding, not a proven ZK profile.
//! Use the test wallet only. No secret trace bytes are returned.
#[cfg(all(p3_salted, not(p3_folded)))]
compile_error!("S03 requires folding");
#[cfg(p3_salted)]
#[path = "p3_salted.rs"]
pub(crate) mod salted;
#[cfg(p3_salted)]
pub const ENVELOPE: &[u8; 8] = salted::MAGIC;
#[cfg(not(p3_salted))]
pub const ENVELOPE: &[u8; 8] = b"DWWP3N01";
#[path = "p3_native_gate.rs"]
pub(crate) mod p3_native_gate;
#[cfg(p3_rank_check)]
#[path = "p3_native_hiding.rs"]
pub(crate) mod p3_native_hiding;
#[path = "p3_native_pcs.rs"]
pub(crate) mod p3_native_pcs;
#[cfg(p3_folded)]
#[path = "p3_native_ring.rs"]
pub(crate) mod p3_native_ring;
#[path = "p3_native_trace.rs"]
pub(crate) mod p3_native_trace;
#[path = "p3_native_wire.rs"]
pub(crate) mod p3_native_wire;

use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_keccak::Keccak256Hash;
use p3_native_pcs::fields;
use p3_symmetric::CryptographicHasher;
#[cfg(not(workshop_p3))]
pub(crate) const PLAN: &[u8] = include_bytes!(env!("P3_NATIVE_PLAN"));
#[cfg(workshop_p3)]
pub(crate) const PLAN: &[u8] = include_bytes!("../graphs/s03.bin");
#[cfg(workshop_p3)]
#[path = "verify_transfer.rs"]
pub(crate) mod receiver;
const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
const HALF: usize = 65536;
const MASK: usize = 65024;
pub(crate) const RATE: usize = if cfg!(p3_rate8) { 8 } else { 5 };

fn hash(data: &[u8]) -> [u8; 32] {
    Keccak256Hash.hash_slice(data)
}
fn decode(bytes: &[u8]) -> F {
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap())
    }))
}

#[cfg(p3_salted)]
pub fn program() -> [u8; 32] {
    salted::program(PLAN, RATE)
}
#[cfg(not(p3_salted))]
pub fn program() -> [u8; 32] {
    let mut label = [0u8; 65];
    let tag = b"DREGG/P3/NATIVE/v1";
    label[..tag.len()].copy_from_slice(tag);
    label[32..64].copy_from_slice(&hash(PLAN));
    label[64] = RATE as u8 | if cfg!(p3_folded) { 128 } else { 0 };
    hash(&label)
}

fn draw(state: &mut [u8; 32], msg: &[F]) -> F {
    let mut bytes = state.to_vec();
    bytes.extend(fields(msg));
    #[cfg(not(p3_salted))]
    {
        *state = hash(&bytes);
    }
    #[cfg(p3_salted)]
    {
        *state = salted::digest::<5>(&bytes);
    }
    decode(state)
}

fn round(s: F, msg: &[F], t: F) -> F {
    let p = msg[1..].iter().rev().fold(ZERO, |a, &x| a * t + x);
    let c1 = msg[1..].iter().fold(s, |a, &x| a + x);
    msg[0] + t * (c1 + t * p)
}

// Randomness is private to the wallet, domain separated from public
// transcript challenges. Never reuse a seed or derive one from a packet.
fn blind(trace: &mut [u64], used: &[bool], entropy: &[u8; 32]) {
    let mut input = [0u8; 72];
    input[..16].copy_from_slice(b"DRG-P3-BLIND-v01");
    input[32..64].copy_from_slice(entropy);
    let mut bytes = [0; 32];
    for (j, x) in trace.iter_mut().enumerate() {
        if j % 4 == 0 {
            input[64..].copy_from_slice(&(j as u64 / 4).to_le_bytes());
            bytes = hash(&input);
        }
        if j >= HALF || !used[j] {
            *x = u64::from_le_bytes(bytes[8 * (j % 4)..8 * (j % 4 + 1)].try_into().unwrap());
        }
    }
    input.fill(0);
    bytes.fill(0);
}

pub fn prove(words: &[u64], statement: &[u8; 352], entropy: &[u8; 32]) -> Result<Vec<u8>, String> {
    let plan = p3_native_trace::Plan::parse(PLAN)?;
    let public: Vec<_> = statement
        .chunks_exact(8)
        .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
        .collect();
    let mut trace = plan.build(words)?;
    let used = plan.used_words();
    if used[MASK..MASK + 4 * 71].iter().any(|&v| v) {
        return Err("overlapping mask layout".into());
    }
    #[cfg(p3_salted)]
    let mask_seed = salted::digest::<6>(entropy);
    #[cfg(not(p3_salted))]
    let mask_seed = *entropy;
    blind(&mut trace, &used, &mask_seed);
    let mut gates = plan.gates(&trace, &public)?;
    let mut masks: [F; 71] =
        std::array::from_fn(|j| F::new(std::array::from_fn(|l| K::new(trace[MASK + 4 * j + l]))));
    for i in 0..HALF {
        trace[i] ^= trace[i + HALF];
    }
    // trace holds shares (X+S, S). Their XOR is the logical witness.
    let committed = p3_native_pcs::commit(
        &trace,
        RATE,
        #[cfg(p3_salted)]
        salted::digest::<7>(entropy),
        #[cfg(p3_salted)]
        [program().as_slice(), statement.as_slice()].concat(),
    )?;
    let root = committed.root();
    let mut proof = root.to_vec();
    let init = [program().as_slice(), statement.as_slice(), root.as_slice()].concat();
    #[cfg(not(p3_salted))]
    let mut s = hash(&init);
    #[cfg(p3_salted)]
    let mut s = salted::digest::<4>(&init);
    let r: [F; 22] = std::array::from_fn(|_| draw(&mut s, &[]));
    let mut u = Vec::new();
    let mut claim = ZERO;
    let abc = p3_native_gate::prove(&gates, &r, &masks, |msg| {
        proof.extend(fields(msg));
        let t = draw(&mut s, msg);
        claim = round(claim, msg, t);
        u.push(t);
        t
    })?;
    gates.fill([0; 3]);
    drop(gates);
    masks.fill(ZERO);
    if u.len() != 22 || proof.len() != 32 + 1632 {
        return Err("gate shape".into());
    }
    let eq = r
        .into_iter()
        .zip(&u)
        .fold(ONE, |z, (a, &b)| z * (ONE + a + b));
    let masked_sum = claim + eq * (abc[0] * abc[1] + abc[2]);
    proof.extend(fields(&abc));
    let gamma = draw(&mut s, &abc);
    let eta = draw(&mut s, &[]);
    let projected = abc[0] + gamma * (abc[1] + gamma * abc[2]) + eta * masked_sum;
    let mut base = projected;
    let mut scale = ONE;
    let mut v = Vec::new();
    let value = p3_native_wire::prove(&plan, &trace, &public, &u, gamma, eta, |msg| {
        proof.extend(fields(msg));
        let t = draw(&mut s, msg);
        base = round(base, msg, t);
        scale *= t;
        v.push(t);
        t
    })?;
    trace.fill(0);
    drop(trace);
    if v.len() != 23 || proof.len() != 32 + 1632 + 72 + 1080 {
        return Err("wiring shape".into());
    }
    // v[22] selects between the shares in the first round. The remaining
    // low bits follow, in ascending order. Plonky3 expects MSB first.
    v.rotate_left(1);
    let (constant, weight) = p3_native_wire::evaluate(&plan, &public, &u, gamma, eta, &v);
    if base + scale * constant != weight * value {
        return Err("wire terminal".into());
    }
    v.reverse();
    proof.extend(fields(&[value]));
    let opening = committed.open(&v, value)?;
    if opening.wire.len() != 3840
        || opening.trees.first().map(|tree| tree.root) != Some(root)
        || opening.wire[..32] != root
        || opening.wire[32..584] != fields(&v)
    {
        return Err("opening binding".into());
    }
    // Root and point are deduced from the same transcript by the verifier.
    proof.extend_from_slice(&opening.wire[584..]);
    #[cfg(p3_folded)]
    {
        let mut input = fields(&[value]);
        input.extend_from_slice(&opening.wire[32..2120]);
        input.extend(p3_native_ring::first_draws(&opening.trace, RATE));
        let advice = p3_native_ring::advice(&input, hash).ok_or("ring advice")?;
        if advice.len() != 3624 {
            return Err("wrong ring advice size".into());
        }
        proof.extend(advice);
    }
    for tree in &opening.trees {
        proof.extend_from_slice(&tree.rows);
    }
    #[cfg(p3_salted)]
    for tree in &opening.trees {
        proof.extend_from_slice(&tree.salts);
    }
    for tree in &opening.trees {
        proof.extend_from_slice(&tree.siblings);
    }
    // Optional local disclosure check. It sees only the proposed public
    // transcript. It cannot grant payment authority. Never retry with
    // the same seed or expose any packet on failure.
    #[cfg(p3_rank_check)]
    {
        drop(opening);
        p3_native_hiding::prepublication(
            PLAN,
            &program(),
            statement,
            &proof,
            RATE,
            cfg!(p3_folded),
        )
        .map_err(|why| format!("mask rank check refused this packet: {why:?}"))?;
    }
    Ok(proof)
}
