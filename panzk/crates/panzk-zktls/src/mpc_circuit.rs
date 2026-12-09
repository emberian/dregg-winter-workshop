//! Boolean circuits and their evaluation on XOR shares (Goldreich-Micali-Wigderson with Beaver
//! triples), as far as the dealerless handshake ([`crate::distributed_handshake`]) needs them:
//! `SHA-256` compression and addition modulo the `P-256` prime.
//!
//! A circuit is a list of `XOR`, `NOT` and `AND` gates over wires. Every wire has a level, the
//! number of `AND` gates on the longest path to it. A seat ([`GmwSeat`]) holds one bit per wire,
//! its XOR share. `XOR` and `NOT` are local. All `AND` gates of one level are evaluated in one
//! round: each seat broadcasts, for every gate, its shares of the two inputs masked by its shares
//! of a fresh triple's `a` and `b`; the XOR of the broadcasts opens the masked inputs `d` and `e`,
//! and the seat's share of the output is `c XOR (d AND b) XOR (e AND a)`, plus `d AND e` at seat 0.
//! So a circuit of depth `D` takes `D` rounds of `2` bits per gate and seat, and the only values a
//! seat ever sees opened are those uniformly masked `d` and `e` and the outputs it is told to open.
//!
//! The adders are parallel-prefix (Sklansky) behind carry-save compressors, which keeps one
//! `SHA-256` round at ten levels; a ripple-carry adder would spend a third of the gates and four
//! times the rounds.
//!
//! Security is that of the triples ([`crate::mpc_ot`]): private against seats that follow the
//! protocol, up to all but one of them. A seat that deviates can flip any wire.

use dsig_realcrypto::sha256::{H0, K};

use crate::mpc_ot::SeatTriples;

/// A wire of a circuit. [`FALSE`] and [`TRUE`] are the constants.
pub type Wire = u32;
pub const FALSE: Wire = 0;
pub const TRUE: Wire = 1;
/// A 32-bit word of wires, least significant bit first.
pub type Word = [Wire; 32];
/// A 64-bit `Keccak` lane of wires, least significant bit first.
pub type KeccakLane = [Wire; 64];

#[derive(Clone, Copy, Debug)]
enum Gate {
    Input,
    Xor(Wire, Wire),
    Not(Wire),
    And(Wire, Wire),
}

/// The gates one round evaluates: the free gates that became computable, then one batch of `AND`s.
#[derive(Default)]
struct Layer {
    free: Vec<u32>,
    ands: Vec<u32>,
}

/// A circuit under construction. Constants are folded as gates are added.
#[derive(Default)]
pub struct CircuitBuilder {
    gates: Vec<Gate>,
    /// The level of every wire, the two constants included.
    levels: Vec<u32>,
    inputs: Vec<Wire>,
}

impl CircuitBuilder {
    pub fn new() -> Self {
        Self { gates: Vec::new(), levels: vec![0, 0], inputs: Vec::new() }
    }

    fn push(&mut self, gate: Gate, level: u32) -> Wire {
        self.gates.push(gate);
        self.levels.push(level);
        (self.levels.len() - 1) as Wire
    }

    /// The next input wire. Inputs are numbered in the order they are made.
    pub fn input(&mut self) -> Wire {
        let wire = self.push(Gate::Input, 0);
        self.inputs.push(wire);
        wire
    }

    pub fn input_word(&mut self) -> Word {
        core::array::from_fn(|_| self.input())
    }

    pub fn not(&mut self, a: Wire) -> Wire {
        match a {
            FALSE => TRUE,
            TRUE => FALSE,
            _ => self.push(Gate::Not(a), self.levels[a as usize]),
        }
    }

    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        match (a, b) {
            (FALSE, x) | (x, FALSE) => x,
            (TRUE, x) | (x, TRUE) => self.not(x),
            _ if a == b => FALSE,
            _ => self.push(Gate::Xor(a, b), self.levels[a as usize].max(self.levels[b as usize])),
        }
    }

    pub fn and(&mut self, a: Wire, b: Wire) -> Wire {
        match (a, b) {
            (FALSE, _) | (_, FALSE) => FALSE,
            (TRUE, x) | (x, TRUE) => x,
            _ if a == b => a,
            _ => self.push(Gate::And(a, b), self.levels[a as usize].max(self.levels[b as usize]) + 1),
        }
    }

    /// `if choose { one } else { zero }`.
    pub fn mux(&mut self, choose: Wire, one: Wire, zero: Wire) -> Wire {
        let differ = self.xor(one, zero);
        let picked = self.and(choose, differ);
        self.xor(zero, picked)
    }

    /// The majority of three bits, with one `AND`.
    fn majority(&mut self, a: Wire, b: Wire, c: Wire) -> Wire {
        let (ac, bc) = (self.xor(a, c), self.xor(b, c));
        let both = self.and(ac, bc);
        self.xor(both, c)
    }

    /// `a + b` as integers, least significant bit first: the `a.len()` sum bits and, if asked for,
    /// the carry out (otherwise [`FALSE`]). A Sklansky parallel-prefix adder: `log2` of the width
    /// levels after the one that forms the generate bits.
    pub fn adder(&mut self, a: &[Wire], b: &[Wire], want_carry: bool) -> (Vec<Wire>, Wire) {
        assert_eq!(a.len(), b.len());
        let n = a.len();
        let propagate: Vec<Wire> = a.iter().zip(b).map(|(&x, &y)| self.xor(x, y)).collect();
        // Carries are wanted into bits 1..n, and out of bit n - 1 only if asked for.
        let m = if want_carry { n } else { n.saturating_sub(1) };
        let mut g: Vec<Wire> = (0..m).map(|k| self.and(a[k], b[k])).collect();
        let mut p: Vec<Wire> = propagate[..m].to_vec();
        let mut d = 0;
        while (1usize << d) < m {
            for i in 0..m {
                if (i >> d) & 1 == 1 {
                    let j = ((i >> d) << d) - 1;
                    let carried = self.and(p[i], g[j]);
                    let generate = self.xor(g[i], carried);
                    // The propagate of a prefix is only read by a later level, as the upper half.
                    if (i >> (d + 1)) != 0 {
                        p[i] = self.and(p[i], p[j]);
                    }
                    g[i] = generate;
                }
            }
            d += 1;
        }
        let sum = (0..n).map(|k| if k == 0 { propagate[0] } else { self.xor(propagate[k], g[k - 1]) }).collect();
        (sum, if want_carry && n > 0 { g[n - 1] } else { FALSE })
    }

    /// `(a + b) mod modulus` for `a, b < modulus` of the same width, all least significant bit
    /// first, the modulus as little-endian limbs with the top bit of that width set.
    pub fn add_mod(&mut self, a: &[Wire], b: &[Wire], modulus: &[u64; 4]) -> Vec<Wire> {
        let width = a.len();
        assert!(width == b.len() && (1..=255).contains(&width));
        assert!((modulus[(width - 1) / 64] >> ((width - 1) % 64)) & 1 == 1 && (width..256).all(|k| (modulus[k / 64] >> (k % 64)) & 1 == 0));
        let (mut sum, carry) = self.adder(a, b, true);
        sum.push(carry);
        // 2^(width + 1) - modulus as width + 1 constant bits: adding it to the sum carries out
        // exactly when the sum is at least the modulus, and then leaves the reduced sum.
        let mut negated = [0u64; 4];
        let mut borrow = 0u64;
        for (i, limb) in negated.iter_mut().enumerate() {
            let top = if i == (width + 1) / 64 { 1u64 << ((width + 1) % 64) } else { 0 };
            let (d1, b1) = top.overflowing_sub(modulus[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *limb = d2;
            borrow = (b1 | b2) as u64;
        }
        let constant: Vec<Wire> = (0..=width).map(|k| if (negated[k / 64] >> (k % 64)) & 1 == 1 { TRUE } else { FALSE }).collect();
        let (reduced, at_least) = self.adder(&sum, &constant, true);
        (0..width).map(|k| self.mux(at_least, reduced[k], sum[k])).collect()
    }

    /// Whether the integer `bits` (least significant first) is at least the constant `bound`,
    /// `0 < bound < 2^bits.len()`.
    pub fn at_least(&mut self, bits: &[Wire], bound: u64) -> Wire {
        let width = bits.len();
        assert!(width < 64 && bound > 0 && bound < 1 << width);
        let negated = (1u64 << width) - bound;
        let constant: Vec<Wire> = (0..width).map(|k| if (negated >> k) & 1 == 1 { TRUE } else { FALSE }).collect();
        self.adder(bits, &constant, true).1
    }

    /// The `Keccak-f[1600]` permutation (FIPS 202 §3.3) on 25 lanes of 64 wires, lane `x + 5 y`,
    /// least significant bit first: 1600 `AND` gates and one level per round.
    pub fn keccak_f(&mut self, state: &mut [KeccakLane; 25]) {
        const RHO: [[usize; 5]; 5] =
            [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]];
        const ROUND_CONSTANTS: [u64; 24] = [
            0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808A, 0x8000_0000_8000_8000, 0x0000_0000_0000_808B,
            0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009, 0x0000_0000_0000_008A, 0x0000_0000_0000_0088,
            0x0000_0000_8000_8009, 0x0000_0000_8000_000A, 0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089,
            0x8000_0000_0000_8003, 0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
            0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
        ];
        let rotl = |lane: &KeccakLane, by: usize| -> KeccakLane { core::array::from_fn(|z| lane[(z + 64 - by) % 64]) };
        for constant in ROUND_CONSTANTS {
            let mut columns = [[FALSE; 64]; 5];
            for (x, column) in columns.iter_mut().enumerate() {
                for y in 0..5 {
                    *column = core::array::from_fn(|z| self.xor(column[z], state[x + 5 * y][z]));
                }
            }
            for x in 0..5 {
                let shifted = rotl(&columns[(x + 1) % 5], 1);
                for y in 0..5 {
                    state[x + 5 * y] = core::array::from_fn(|z| {
                        let d = self.xor(columns[(x + 4) % 5][z], shifted[z]);
                        self.xor(state[x + 5 * y][z], d)
                    });
                }
            }
            let mut moved = [[FALSE; 64]; 25];
            for x in 0..5 {
                for y in 0..5 {
                    moved[y + 5 * ((2 * x + 3 * y) % 5)] = rotl(&state[x + 5 * y], RHO[x][y]);
                }
            }
            for x in 0..5 {
                for y in 0..5 {
                    state[x + 5 * y] = core::array::from_fn(|z| {
                        let inverted = self.not(moved[(x + 1) % 5 + 5 * y][z]);
                        let masked = self.and(inverted, moved[(x + 2) % 5 + 5 * y][z]);
                        self.xor(moved[x + 5 * y][z], masked)
                    });
                }
            }
            for z in 0..64 {
                if (constant >> z) & 1 == 1 {
                    state[0][z] = self.not(state[0][z]);
                }
            }
        }
    }

    pub fn const_word(&self, value: u32) -> Word {
        core::array::from_fn(|i| if (value >> i) & 1 == 1 { TRUE } else { FALSE })
    }

    fn xor3_word(&mut self, a: &Word, b: &Word, c: &Word) -> Word {
        core::array::from_fn(|i| {
            let ab = self.xor(a[i], b[i]);
            self.xor(ab, c[i])
        })
    }

    /// A carry-save step: three words to two with the same sum modulo `2^32`, one `AND` per bit.
    fn carry_save(&mut self, a: &Word, b: &Word, c: &Word) -> (Word, Word) {
        let sum = self.xor3_word(a, b, c);
        let mut carry = [FALSE; 32];
        for i in 0..31 {
            carry[i + 1] = self.majority(a[i], b[i], c[i]);
        }
        (sum, carry)
    }

    fn add_word(&mut self, a: &Word, b: &Word) -> Word {
        self.adder(a, b, false).0.try_into().unwrap()
    }

    /// One `SHA-256` compression (FIPS 180-4 §6.2.2) of `block` into `state`.
    pub fn sha256_compress(&mut self, state: &[Word; 8], block: &Sha256Block) -> [Word; 8] {
        let rotr = |w: &Word, r: usize| -> Word { core::array::from_fn(|i| w[(i + r) % 32]) };
        let shr = |w: &Word, r: usize| -> Word { core::array::from_fn(|i| if i + r < 32 { w[i + r] } else { FALSE }) };
        // Per round, the operands that carry the message word and the round constant.
        let mut schedule: Vec<Word> = Vec::new();
        if let Sha256Block::Words(words) = block {
            schedule.extend_from_slice(words);
            for t in 16..64 {
                let (w15, w2) = (schedule[t - 15], schedule[t - 2]);
                let s0 = self.xor3_word(&rotr(&w15, 7), &rotr(&w15, 18), &shr(&w15, 3));
                let s1 = self.xor3_word(&rotr(&w2, 17), &rotr(&w2, 19), &shr(&w2, 10));
                let (s, c) = self.carry_save(&schedule[t - 16], &schedule[t - 7], &s0);
                let (s, c) = self.carry_save(&s, &c, &s1);
                schedule.push(self.add_word(&s, &c));
            }
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for t in 0..64 {
            let sigma1 = self.xor3_word(&rotr(&e, 6), &rotr(&e, 11), &rotr(&e, 25));
            let sigma0 = self.xor3_word(&rotr(&a, 2), &rotr(&a, 13), &rotr(&a, 22));
            let choose: Word = core::array::from_fn(|i| self.mux(e[i], f[i], g[i]));
            let major: Word = core::array::from_fn(|i| self.majority(a[i], b[i], c[i]));
            // T1 = h + K + W + Sigma1(e) + Ch(e, f, g), kept in carry-save form, the operands that
            // depend on this round's `e` joining last.
            let (s, cy) = match block {
                Sha256Block::Words(_) => {
                    let (s, cy) = self.carry_save(&h, &self.const_word(K[t]), &schedule[t]);
                    self.carry_save(&s, &cy, &sigma1)
                }
                Sha256Block::Scheduled(constant_plus_word) => self.carry_save(&h, &constant_plus_word[t], &sigma1),
            };
            let (t1s, t1c) = self.carry_save(&s, &cy, &choose);
            let (es, ec) = self.carry_save(&t1s, &t1c, &d);
            let next_e = self.add_word(&es, &ec);
            let (s, cy) = self.carry_save(&t1s, &t1c, &sigma0);
            let (s, cy) = self.carry_save(&s, &cy, &major);
            let next_a = self.add_word(&s, &cy);
            (h, g, f, e, d, c, b, a) = (g, f, e, next_e, c, b, a, next_a);
        }
        let out = [a, b, c, d, e, f, g, h];
        core::array::from_fn(|i| self.add_word(&state[i], &out[i]))
    }

    /// The `SHA-256` initial value as constant words.
    pub fn sha256_iv(&self) -> [Word; 8] {
        H0.map(|w| self.const_word(w))
    }

    pub fn finish(self) -> Circuit {
        let depth = self.levels.iter().copied().max().unwrap_or(0) as usize;
        let mut layers: Vec<Layer> = (0..=depth).map(|_| Layer::default()).collect();
        let mut and_gates = 0;
        for (index, gate) in self.gates.iter().enumerate() {
            let level = self.levels[index + 2] as usize;
            match gate {
                Gate::Input => {}
                Gate::Xor(..) | Gate::Not(_) => layers[level].free.push(index as u32),
                Gate::And(..) => {
                    layers[level - 1].ands.push(index as u32);
                    and_gates += 1;
                }
            }
        }
        Circuit { gates: self.gates, levels: self.levels, inputs: self.inputs, layers, and_gates }
    }
}

/// The message block of a compression: sixteen words whose schedule is computed in the circuit, or
/// for a block every seat knows, the sixty-four sums `K_t + W_t` it computed itself.
pub enum Sha256Block {
    Words([Word; 16]),
    Scheduled([Word; 64]),
}

/// `K_t + W_t` for every round of the compression of a public `block`: the bits a seat feeds a
/// [`Sha256Block::Scheduled`] with.
pub fn scheduled_block_bits(block: &[u8; 64]) -> Vec<bool> {
    let schedule = dsig_realcrypto::sha256::schedule(block);
    let mut bits = Vec::with_capacity(64 * 32);
    for (w, k) in schedule.iter().zip(K) {
        let sum = w.wrapping_add(k);
        bits.extend((0..32).map(|i| (sum >> i) & 1 == 1));
    }
    bits
}

/// A finished circuit, its gates grouped into rounds.
pub struct Circuit {
    gates: Vec<Gate>,
    levels: Vec<u32>,
    inputs: Vec<Wire>,
    layers: Vec<Layer>,
    and_gates: usize,
}

impl Circuit {
    pub fn and_gates(&self) -> usize {
        self.and_gates
    }

    pub fn gates(&self) -> usize {
        self.gates.len()
    }

    pub fn inputs(&self) -> usize {
        self.inputs.len()
    }

    /// The number of rounds: the layers that hold an `AND`.
    pub fn rounds(&self) -> usize {
        self.layers.iter().filter(|l| !l.ands.is_empty()).count()
    }

    /// The number of rounds after which `wire` is known.
    pub fn level(&self, wire: Wire) -> usize {
        self.levels[wire as usize] as usize
    }

    /// Every wire's value on plain inputs: the function the shared evaluation computes.
    pub fn evaluate(&self, inputs: &[bool]) -> Vec<bool> {
        assert_eq!(inputs.len(), self.inputs.len());
        let mut values = vec![false; self.levels.len()];
        values[TRUE as usize] = true;
        let mut next_input = inputs.iter();
        for (index, gate) in self.gates.iter().enumerate() {
            values[index + 2] = match *gate {
                Gate::Input => *next_input.next().unwrap(),
                Gate::Xor(a, b) => values[a as usize] ^ values[b as usize],
                Gate::Not(a) => !values[a as usize],
                Gate::And(a, b) => values[a as usize] & values[b as usize],
            };
        }
        values
    }
}

/// One seat's side of the shared evaluation of a circuit.
pub struct GmwSeat<'a> {
    circuit: &'a Circuit,
    /// Seat 0 holds the constant one and flips at a `NOT`.
    first: u8,
    shares: Vec<u8>,
    triples: &'a SeatTriples,
    /// The index of the next unused triple.
    next_triple: usize,
}

impl<'a> GmwSeat<'a> {
    /// Seat `seat` with its share of every input wire, using its triples from `first_triple` on.
    /// A value one seat knows is shared by that seat entering it and every other entering zero.
    pub fn new(circuit: &'a Circuit, seat: usize, input_shares: &[bool], triples: &'a SeatTriples, first_triple: usize) -> Self {
        assert_eq!(input_shares.len(), circuit.inputs.len());
        assert!(first_triple + circuit.and_gates <= 64 * triples.a.len(), "not enough preprocessed triples");
        let first = (seat == 0) as u8;
        let mut shares = vec![0u8; circuit.levels.len()];
        shares[TRUE as usize] = first;
        for (&wire, &share) in circuit.inputs.iter().zip(input_shares) {
            shares[wire as usize] = share as u8;
        }
        Self { circuit, first, shares, triples, next_triple: first_triple }
    }

    fn triple_bit(words: &[u64], index: usize) -> u8 {
        ((words[index / 64] >> (index % 64)) & 1) as u8
    }

    /// Evaluate the free gates of `layer` and return this seat's broadcast for its `AND` gates:
    /// two bits per gate, its shares of the inputs masked by its triple shares.
    pub fn open_layer(&mut self, layer: usize) -> Vec<u64> {
        let layer = &self.circuit.layers[layer];
        for &index in &layer.free {
            self.shares[index as usize + 2] = match self.circuit.gates[index as usize] {
                Gate::Xor(a, b) => self.shares[a as usize] ^ self.shares[b as usize],
                Gate::Not(a) => self.shares[a as usize] ^ self.first,
                Gate::Input | Gate::And(..) => unreachable!("only free gates are scheduled as free"),
            };
        }
        let mut message = vec![0u64; (2 * layer.ands.len()).div_ceil(64)];
        for (k, &index) in layer.ands.iter().enumerate() {
            let Gate::And(a, b) = self.circuit.gates[index as usize] else { unreachable!("only ANDs are scheduled as ANDs") };
            let triple = self.next_triple + k;
            let d = self.shares[a as usize] ^ Self::triple_bit(&self.triples.a, triple);
            let e = self.shares[b as usize] ^ Self::triple_bit(&self.triples.b, triple);
            message[k / 32] |= (d as u64 | (e as u64) << 1) << (2 * (k % 32));
        }
        message
    }

    /// Finish the `AND` gates of `layer` from the XOR of every seat's broadcast.
    pub fn close_layer(&mut self, layer: usize, opened: &[u64]) {
        let layer = &self.circuit.layers[layer];
        for (k, &index) in layer.ands.iter().enumerate() {
            let triple = self.next_triple + k;
            let d = ((opened[k / 32] >> (2 * (k % 32))) & 1) as u8;
            let e = ((opened[k / 32] >> (2 * (k % 32) + 1)) & 1) as u8;
            self.shares[index as usize + 2] = Self::triple_bit(&self.triples.c, triple)
                ^ (d & Self::triple_bit(&self.triples.b, triple))
                ^ (e & Self::triple_bit(&self.triples.a, triple))
                ^ (self.first & d & e);
        }
        self.next_triple += layer.ands.len();
    }

    /// This seat's share of a wire.
    pub fn share(&self, wire: Wire) -> bool {
        self.shares[wire as usize] == 1
    }

    /// This seat's shares of a word, as an integer.
    pub fn share_word(&self, word: &Word) -> u32 {
        word.iter().enumerate().fold(0, |acc, (i, &w)| acc | (self.shares[w as usize] as u32) << i)
    }
}

/// What a shared evaluation put on the wire.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GmwStats {
    pub and_gates: usize,
    /// Rounds of simultaneous broadcast.
    pub rounds: usize,
    /// Bytes broadcast, over all seats.
    pub bytes_sent: usize,
}

/// Run every round of `circuit` among `seats`, this function being the broadcast channel: it
/// XORs the seats' messages of a round and hands every seat the result.
pub fn run_gmw(circuit: &Circuit, seats: &mut [GmwSeat<'_>]) -> GmwStats {
    let mut stats = GmwStats { and_gates: circuit.and_gates, ..Default::default() };
    for layer in 0..circuit.layers.len() {
        let mut opened: Vec<u64> = Vec::new();
        for seat in seats.iter_mut() {
            let message = seat.open_layer(layer);
            if opened.is_empty() {
                opened = message;
            } else {
                for (o, m) in opened.iter_mut().zip(&message) {
                    *o ^= m;
                }
            }
        }
        let ands = circuit.layers[layer].ands.len();
        if ands != 0 {
            stats.rounds += 1;
            stats.bytes_sent += seats.len() * (2 * ands).div_ceil(8);
        }
        for seat in seats.iter_mut() {
            seat.close_layer(layer, &opened);
        }
    }
    stats
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mpc_ot::CommitteeOt;
    use dsig_field::rng::XofRng;
    use dsig_realcrypto::sha256::compress;

    fn word_bits(value: u32) -> impl Iterator<Item = bool> {
        (0..32).map(move |i| (value >> i) & 1 == 1)
    }

    fn word_value(values: &[bool], word: &Word) -> u32 {
        word.iter().enumerate().fold(0, |acc, (i, &w)| acc | (values[w as usize] as u32) << i)
    }

    #[test]
    fn the_prefix_adder_adds_at_every_width() {
        let mut rng = XofRng::from_seed([3; 32]);
        for width in [1usize, 2, 3, 7, 32, 33, 64] {
            let mut b = CircuitBuilder::new();
            let x: Vec<Wire> = (0..width).map(|_| b.input()).collect();
            let y: Vec<Wire> = (0..width).map(|_| b.input()).collect();
            let (sum, carry) = b.adder(&x, &y, true);
            let (wrapped, none) = b.adder(&x, &y, false);
            assert_eq!(none, FALSE);
            let circuit = b.finish();
            for case in 0..40 {
                let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
                let (p, q) = match case {
                    0 => (mask, 1),
                    1 => (mask, mask),
                    _ => (rng.next_u64() & mask, rng.next_u64() & mask),
                };
                let inputs: Vec<bool> = (0..width).map(|i| (p >> i) & 1 == 1).chain((0..width).map(|i| (q >> i) & 1 == 1)).collect();
                let values = circuit.evaluate(&inputs);
                let total = p as u128 + q as u128;
                for i in 0..width {
                    assert_eq!(values[sum[i] as usize], (total >> i) & 1 == 1, "width {width}, bit {i}");
                    assert_eq!(values[wrapped[i] as usize], (total >> i) & 1 == 1);
                }
                assert_eq!(values[carry as usize], (total >> width) & 1 == 1, "width {width}, carry");
            }
        }
    }

    #[test]
    fn the_compression_circuit_is_sha256_for_both_kinds_of_block() {
        let mut rng = XofRng::from_seed([4; 32]);
        let mut b = CircuitBuilder::new();
        let state: [Word; 8] = core::array::from_fn(|_| b.input_word());
        let block: [Word; 16] = core::array::from_fn(|_| b.input_word());
        let scheduled: [Word; 64] = core::array::from_fn(|_| b.input_word());
        let out_words = b.sha256_compress(&state, &Sha256Block::Words(block));
        let out_scheduled = b.sha256_compress(&state, &Sha256Block::Scheduled(scheduled));
        // With a constant state the first rounds fold; the result must not change.
        let iv = b.sha256_iv();
        let out_iv = b.sha256_compress(&iv, &Sha256Block::Words(block));
        let circuit = b.finish();
        for _ in 0..3 {
            let h: [u32; 8] = core::array::from_fn(|_| rng.next_u64() as u32);
            let mut bytes = [0u8; 64];
            rng.fill(&mut bytes);
            let mut inputs: Vec<bool> = h.iter().flat_map(|&w| word_bits(w)).collect();
            for chunk in bytes.chunks(4) {
                inputs.extend(word_bits(u32::from_be_bytes(chunk.try_into().unwrap())));
            }
            inputs.extend(scheduled_block_bits(&bytes));
            let values = circuit.evaluate(&inputs);
            let mut expected = h;
            compress(&mut expected, &bytes);
            let mut expected_iv = H0;
            compress(&mut expected_iv, &bytes);
            for i in 0..8 {
                assert_eq!(word_value(&values, &out_words[i]), expected[i]);
                assert_eq!(word_value(&values, &out_scheduled[i]), expected[i]);
                assert_eq!(word_value(&values, &out_iv[i]), expected_iv[i]);
            }
        }
    }

    #[test]
    fn modular_addition_reduces_exactly_when_it_must_at_both_widths() {
        // 2^255 - 19 at 255 bits, and the ML-KEM modulus at 12 bits.
        let p = crate::fe25519::PRIME;
        let q = [3329u64, 0, 0, 0];
        for (width, modulus) in [(255usize, p), (12, q)] {
            let mut b = CircuitBuilder::new();
            let x: Vec<Wire> = (0..width).map(|_| b.input()).collect();
            let y: Vec<Wire> = (0..width).map(|_| b.input()).collect();
            let sum = b.add_mod(&x, &y, &modulus);
            let circuit = b.finish();
            let bits = |v: &[u64; 4]| -> Vec<bool> { (0..width).map(|k| (v[k / 64] >> (k % 64)) & 1 == 1).collect() };
            let sub = |v: [u64; 4], by: u64| -> [u64; 4] {
                let mut out = v;
                let (d, mut borrow) = out[0].overflowing_sub(by);
                out[0] = d;
                for limb in out.iter_mut().skip(1) {
                    let (d, b) = limb.overflowing_sub(borrow as u64);
                    *limb = d;
                    borrow = b;
                }
                out
            };
            let (m1, m2) = (sub(modulus, 1), sub(modulus, 2));
            let (zero, one, two) = ([0u64; 4], [1, 0, 0, 0], [2, 0, 0, 0]);
            // m-1 + 1 = 0, m-1 + m-1 = m-2, m-2 + 1 = m-1, 0 + 0 = 0, 1 + 1 = 2.
            for (a, c, expected) in [(m1, one, zero), (m1, m1, m2), (m2, one, m1), (zero, zero, zero), (one, one, two)] {
                let values = circuit.evaluate(&[bits(&a), bits(&c)].concat());
                let got: Vec<bool> = sum.iter().map(|&w| values[w as usize]).collect();
                assert_eq!(got, bits(&expected), "width {width}");
            }
        }
    }

    #[test]
    fn a_comparison_with_a_constant_is_exact_around_the_bound() {
        let mut b = CircuitBuilder::new();
        let x: Vec<Wire> = (0..12).map(|_| b.input()).collect();
        let (low, high) = (b.at_least(&x, 833), b.at_least(&x, 2497));
        let circuit = b.finish();
        for v in 0u64..4096 {
            let values = circuit.evaluate(&(0..12).map(|k| (v >> k) & 1 == 1).collect::<Vec<_>>());
            assert_eq!((values[low as usize], values[high as usize]), (v >= 833, v >= 2497), "{v}");
        }
    }

    #[test]
    fn the_keccak_circuit_is_sha3_512_on_one_block() {
        let mut rng = XofRng::from_seed([6; 32]);
        let mut b = CircuitBuilder::new();
        // A 64-byte message in the 72-byte rate: eight input lanes, the padding lane, zeros.
        let mut state: [KeccakLane; 25] = core::array::from_fn(|lane| match lane {
            0..=7 => core::array::from_fn(|_| b.input()),
            8 => core::array::from_fn(|z| if (0x8000_0000_0000_0006u64 >> z) & 1 == 1 { TRUE } else { FALSE }),
            _ => [FALSE; 64],
        });
        b.keccak_f(&mut state);
        let circuit = b.finish();
        assert_eq!((circuit.and_gates(), circuit.rounds()), (24 * 1600, 24));
        for _ in 0..3 {
            let mut message = [0u8; 64];
            rng.fill(&mut message);
            let inputs: Vec<bool> = message.iter().flat_map(|&byte| (0..8).map(move |i| (byte >> i) & 1 == 1)).collect();
            let values = circuit.evaluate(&inputs);
            let digest: Vec<u8> = (0..64)
                .map(|m| (0..8).fold(0u8, |acc, i| acc | (values[state[m / 8][8 * (m % 8) + i] as usize] as u8) << i))
                .collect();
            assert_eq!(digest, dsig_field::keccak::sha3_512_parts(&[&message]).to_vec());
        }
    }

    #[test]
    fn shared_evaluation_agrees_with_plain_evaluation_and_opens_only_masked_bits() {
        let mut b = CircuitBuilder::new();
        let state: [Word; 8] = core::array::from_fn(|_| b.input_word());
        let block: [Word; 16] = core::array::from_fn(|_| b.input_word());
        let out = b.sha256_compress(&state, &Sha256Block::Words(block));
        let circuit = b.finish();
        assert!(circuit.rounds() < 64 * 11, "one compression is {} rounds", circuit.rounds());
        for n in [2usize, 3] {
            let mut rngs: Vec<XofRng> = (0..n).map(|i| XofRng::from_seed([0x50 + i as u8; 32])).collect();
            let mut ot = CommitteeOt::setup(b"gmw", &mut rngs).unwrap();
            let (triples, _) = ot.generate_triples(circuit.and_gates(), 0, &mut rngs).unwrap();
            let plain: Vec<bool> = (0..circuit.inputs()).map(|_| rngs[0].next_u64() & 1 == 1).collect();
            // Random XOR shares of every input.
            let mut shares = vec![plain.clone()];
            for seat in 1..n {
                let mask: Vec<bool> = (0..plain.len()).map(|_| rngs[seat].next_u64() & 1 == 1).collect();
                for (s0, m) in shares[0].iter_mut().zip(&mask) {
                    *s0 ^= m;
                }
                shares.push(mask);
            }
            let mut seats: Vec<GmwSeat<'_>> = (0..n).map(|i| GmwSeat::new(&circuit, i, &shares[i], &triples[i], 0)).collect();
            let stats = run_gmw(&circuit, &mut seats);
            assert_eq!(stats.rounds, circuit.rounds());
            assert_eq!(stats.and_gates, circuit.and_gates());
            let values = circuit.evaluate(&plain);
            for word in &out {
                let opened = seats.iter().fold(0u32, |acc, s| acc ^ s.share_word(word));
                assert_eq!(opened, word_value(&values, word));
                // No single seat's share is the value on all eight words (checked below as a whole).
            }
            let digest: Vec<u32> = out.iter().map(|w| word_value(&values, w)).collect();
            for seat in &seats {
                assert_ne!(out.iter().map(|w| seat.share_word(w)).collect::<Vec<_>>(), digest);
            }
        }
    }
}
