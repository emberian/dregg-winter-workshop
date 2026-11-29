//! The first vertical slice of the semantic zkVM (`docs/SEMANTIC_ZKVM.md`).
//!
//! **Program.** A Pancake function reads a fixed-format message from `Ram`,
//!
//! ```text
//! cell 0      magic            u64, "panzkv01"
//! cell 1      payload length   u64, must be 32
//! cells 2..6  payload          32 bytes
//! cells 6..10 digest buffer    32 bytes, written by the call
//! ```
//!
//! calls `@sha256(base + 16, 32, base + 48, 32)`, loads the four digest words and returns `0`
//! iff the magic, the length and the digest match (the digest against four `pub` words).
//!
//! **Statement.** For public `base` and `digest`: there is a message whose magic and length are
//! right and whose payload hashes to `digest`. The message is secret.
//!
//! **Proof.** One `BinPcs` bit table ([`dsig_spine`]) with four coprocessors:
//!
//! * `prog`: the boolean circuit the verified compiler (`lean/PanZk/Compile`) produces for the
//!   function with its effects externalized, as the binary gate table
//!   (`PanZk.Zkvm.BinaryCircuit`, emitted by `panzk-zkvm-emit gates`), checked over `GF(2)` by
//!   [`dsig_spine::circuit`]. Every load is a *request* variable holding the address and a
//!   *response* variable holding the value; the call is eight request variables. The program's
//!   input and output state are the wires of the circuit's input and output rows.
//! * `sha`: the pinned SHA-256 compression descriptor of `dsig-realcrypto`, with `H_out`
//!   deferred.
//! * `ram`: Twist on 16 cells and 32 cycles. Cycles `0..6` write the message into zeroed memory
//!   (the secret input), then one cycle per event of the program, in program order.
//! * wiring: a response variable is the read value of its cycle; a request variable's cell bits
//!   are the cycle's address bits and its other bits are those of `base`; the message schedule
//!   of the compression is the bytes the call's cycles read, followed by the padding of a
//!   32-byte message; `H_out` is the bytes its cycles write; every `pub` bit is a constant; and
//!   every gate's operands are the wires it names.
//!
//! This crate authors no gates: the gate table and the SHA-256 descriptor come from Lean. It does
//! author the wiring ([`System::wiring`]), which is the statement's connection of the parts and
//! is tested, not proved. What the gate table means is `binary_region_sound`; what `sha` means is
//! `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound`. The program's wires are computed here, by
//! running the gate table forward on the input state ([`System::wires`]), for any message.

#![deny(warnings)]

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, pad};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE as SHA_TABLE};
use dsig_spine::circuit::{CircuitCo, CircuitProof, CircuitTable, Wire};
use dsig_spine::piop::{PiopMap, PiopProver, PiopSpineProof, PiopVerifier};
use dsig_spine::twist::{self, TwistCo};
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::{Layout, SpineOpening, SpineProver, SpineVerifier};
use dsig_twist::{ColumnId, Cycle, Init, TwistProof, TwistWitness};

pub mod program;

use program::*;

const PROTOCOL: &[u8] = b"panzk-zkvm/sha-msg/v1";
const TARGET: BinTarget = BinTarget::Qrom128;

/// The columns of a `.wit` file written by `panzk-emit`, in order.
const WIT_COLUMNS: [&str; 6] = ["pub", "o", "x", "y", "mx", "my"];

/// The public statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    /// Address of cell 0. A multiple of `8 * CELLS`.
    pub base: u64,
    pub digest: [u8; 32],
}

/// The secret message, as the ten words of memory before the program runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub magic: u64,
    pub length: u64,
    pub payload: [u8; 32],
}

impl Message {
    pub fn well_formed(payload: [u8; 32]) -> Self {
        Self { magic: MAGIC, length: 32, payload }
    }

    fn words(&self) -> [u64; INPUT_CELLS] {
        let p = le_words(&self.payload);
        [self.magic, self.length, p[0], p[1], p[2], p[3]]
    }
}

/// Four little-endian words of 32 bytes: how Pancake memory holds a byte array.
pub fn le_words(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|c| u64::from_le_bytes(bytes[8 * c..8 * c + 8].try_into().unwrap()))
}

/// The columns of a `.wit` file written by the Lean emitter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Columns {
    pub rows: usize,
    pub gates: usize,
    pub inputs: usize,
    pub outputs: usize,
    /// `pub`, then `o, x, y, mx, my`.
    pub columns: Vec<Vec<u64>>,
}

/// Parse a `.wit` file: `rows N gates G inputs I outputs O`, then one line per column.
pub fn parse_columns(text: &str) -> Result<Columns, String> {
    let mut lines = text.lines();
    let count = |v: &str| v.parse::<usize>().map_err(|e| e.to_string());
    let (rows, gates, inputs, outputs) = match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()).as_deref() {
        Some(["rows", n, "gates", g, "inputs", i, "outputs", o]) => (count(n)?, count(g)?, count(i)?, count(o)?),
        _ => return Err("the first line must be `rows N gates G inputs I outputs O`".into()),
    };
    if gates > rows || inputs + outputs > gates {
        return Err("inconsistent header counts".into());
    }
    let mut columns = Vec::new();
    for name in WIT_COLUMNS {
        let line = lines.next().ok_or_else(|| format!("missing column {name}"))?;
        let mut fields = line.split_whitespace();
        if fields.next() != Some(name) {
            return Err(format!("expected column {name}"));
        }
        let values = fields.map(|v| v.parse::<u64>().map_err(|e| e.to_string())).collect::<Result<Vec<_>, _>>()?;
        if values.len() != rows {
            return Err(format!("column {name} has {} values, expected {rows}", values.len()));
        }
        columns.push(values);
    }
    Ok(Columns { rows, gates, inputs, outputs, columns })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SliceError {
    Artifact(String),
    /// The message, the statement and the program do not fit together: no honest run exists.
    WitnessMismatch(&'static str),
    Prove(String),
    /// The named coprocessor rejected.
    Rejected { coprocessor: &'static str, reason: String },
    /// The batched opening does not prove the collected claims.
    Opening(String),
}

/// Everything fixed by the program: the gate table, the SHA-256 map, the layout.
pub struct System {
    circuit: CircuitTable,
    sha_map: PiopMap,
    layout: Layout,
    ram: TwistCo,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceProof {
    pub opening: SpineOpening,
    /// Absent only under [`Checks`] with `prog` off.
    pub prog: Option<CircuitProof>,
    pub sha: PiopSpineProof,
    /// Absent only under [`Checks`] with `ram` off.
    pub ram: Option<TwistProof>,
    pub wiring: WiringProof,
}

impl SliceProof {
    /// `(total, [opening, prog, sha, ram, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 5]) {
        let parts = [
            self.opening.byte_len(),
            self.prog.as_ref().map_or(0, CircuitProof::byte_len),
            self.sha.byte_len(),
            self.ram.as_ref().map_or(0, |p| p.to_bytes().len()),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// Wall-clock time of each phase of [`System::prove_table`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    pub commit: std::time::Duration,
    pub prog: std::time::Duration,
    pub sha: std::time::Duration,
    pub ram: std::time::Duration,
    pub wiring: std::time::Duration,
    pub open: std::time::Duration,
}

/// What a verifier checks beyond the SHA-256 descriptor. [`System::checks`] is the real set;
/// the tests weaken it to show what each part is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checks {
    pub wiring: Wiring,
    /// Whether the program's gate rows are checked.
    pub prog: bool,
    /// Whether the memory trace is checked by Twist.
    pub ram: bool,
}

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") => 32,
        _ => 1,
    }
}

impl System {
    /// The system of the embedded gate table.
    pub fn embedded() -> Result<Self, SliceError> {
        Self::new(include_str!("../artifacts/sha_msg.gates"))
    }

    /// The columns `panzk-emit` wrote for the embedded instance: the honest run that the
    /// `F_p` descriptor of the same program is proved with. The tests compare them with
    /// [`System::wires`].
    pub fn embedded_columns() -> Result<Columns, SliceError> {
        parse_columns(include_str!("../artifacts/sha_msg.wit")).map_err(SliceError::Artifact)
    }

    /// The system of a gate table emitted by `panzk-zkvm-emit gates`.
    pub fn new(gates: &str) -> Result<Self, SliceError> {
        let err = |e: String| SliceError::Artifact(e);
        let circuit = CircuitTable::parse(gates).map_err(|e| err(format!("{e:?}")))?;
        if circuit.inputs() != 64 * IO_WORDS || circuit.outputs() != 64 * IO_WORDS {
            return Err(err("the gate table does not have the program's interface".into()));
        }
        let sha = Sha256Circuit::get();
        let hout: Vec<String> = (0..8).map(|i| format!("hout{i}")).collect();
        let deferred: Vec<(&str, &str)> = hout.iter().map(|c| (SHA_TABLE, c.as_str())).collect();
        let sha_map = PiopMap::new(sha.descriptor(), "sha", &deferred, sha_width).map_err(|e| err(format!("{e:?}")))?;
        let params = twist::params(LOG_CELLS, LOG_CYCLES).map_err(|e| err(format!("{e:?}")))?;
        let ram_names: Vec<(String, usize)> = twist::segments(&params).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let mut specs = vec![("prog", circuit.segment_vars())];
        specs.extend(sha_map.segments());
        specs.extend(ram_names.iter().map(|(n, v)| (n.as_str(), *v)));
        let layout = Layout::new(&specs).map_err(|e| err(format!("{e:?}")))?;
        let ram = TwistCo::new(&layout, "ram", params, Init::Zero).map_err(|e| err(format!("{e:?}")))?;
        Ok(Self { circuit, sha_map, layout, ram })
    }

    fn prog(&self) -> CircuitCo<'_> {
        CircuitCo::new(&self.layout, "prog", &self.circuit).expect("the layout has the circuit's segment")
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Number of gates of the compiled program.
    pub fn gates(&self) -> usize {
        self.circuit.rows().len()
    }

    /// Table position of bit `bit` of word `word` of the program's input state.
    fn input_bit(&self, word: usize, bit: usize) -> usize {
        self.prog().position(&self.layout, Wire::O, 64 * word + bit)
    }

    /// Table position of bit `bit` of word `word` of the program's output state.
    fn output_bit(&self, word: usize, bit: usize) -> usize {
        let first = self.gates() - 64 * IO_WORDS;
        self.prog().position(&self.layout, Wire::O, first + 64 * word + bit)
    }

    fn ram_bit(&self, column: ColumnId, cycle: usize, bit: usize) -> usize {
        self.ram.position(&self.layout, column, cycle, bit)
    }

    fn sha_bit(&self, column: &str, bit: usize, row: usize) -> usize {
        self.sha_map.position(&self.layout, SHA_TABLE, column, bit, row).expect("sha column")
    }

    /// Every copy and constant constraint of the statement. This is the whole of the verifier's
    /// knowledge of how the coprocessors are connected and of which bits are public.
    pub fn wiring(&self, stmt: &Statement) -> Wiring {
        let mut w = Wiring::default();
        let digest = le_words(&stmt.digest);
        self.prog().copies(&self.layout, &mut w);

        // The program's input state: `pub` words are constants, response variables are the
        // read values of their cycles.
        for word in 0..IO_WORDS {
            let p = self.input_bit(word, 0);
            match input_role(word) {
                Input::Base => w.fix_word(p, stmt.base, 64),
                Input::Digest(i) => w.fix_word(p, digest[i], 64),
                Input::Zero => w.fix_word(p, 0, 64),
                Input::Ok => w.fix_word(p, 1, 64),
                Input::Response(cycle) => w.equal_run(p, self.ram_bit(ColumnId::Rv, cycle, 0), 64),
            }
        }
        // The program's output state: the result is 0 and the run ended normally; a request
        // variable is an address inside the memory, whose cell index is its cycle's address.
        w.fix_word(self.output_bit(VAR_RESULT, 0), 0, 64);
        w.fix_word(self.output_bit(WORD_OK, 0), 1, 64);
        for (cycle, event) in SCHEDULE.iter().enumerate() {
            let (request, write) = match *event {
                Event::Input(cell) => {
                    for i in 0..LOG_CELLS {
                        w.fix(self.ram_bit(ColumnId::Wa(i), cycle, 0), (cell >> i) & 1 == 1);
                    }
                    continue;
                }
                Event::Idle => (None, false),
                Event::Load { request, .. } | Event::CallRead { request, .. } => (Some(request), false),
                Event::CallWrite { request, .. } => (Some(request), true),
            };
            if let Some(var) = request {
                let p = self.output_bit(var, 0);
                w.fix_word(p, 0, 3);
                w.fix_word(p + 3 + LOG_CELLS, stmt.base >> (3 + LOG_CELLS), 64 - 3 - LOG_CELLS);
                for i in 0..LOG_CELLS {
                    w.equal(p + 3 + i, self.ram_bit(ColumnId::Wa(i), cycle, 0));
                }
            }
            if !write {
                // A read-only cycle writes back what it read, to the cell it read.
                for i in 0..LOG_CELLS {
                    w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
                }
                w.equal_run(self.ram_bit(ColumnId::Rv, cycle, 0), self.ram_bit(ColumnId::Wv, cycle, 0), 64);
            }
        }

        // The call. Message schedule word `t`, bit `j`, is bit `j % 8` of byte `4t + 3 - j / 8`
        // of the block (FIPS 180-4 words are big-endian); byte `d` of a byte array in memory is
        // byte `d % 8` of its word `d / 8` (little-endian words).
        let byte_bit = |first_cycle: usize, column: ColumnId, word: usize, j: usize| {
            let d = 4 * word + 3 - j / 8;
            self.ram_bit(column, first_cycle + d / 8, 8 * (d % 8) + j % 8)
        };
        let padding = pad(&[0u8; 32])[0];
        for t in 0..16 {
            for j in 0..32 {
                let p = self.sha_bit(&format!("w{j}"), 0, t);
                if t < 8 {
                    w.equal(p, byte_bit(CALL_READS, ColumnId::Rv, t, j));
                } else {
                    let word = u32::from_be_bytes(padding[4 * t..4 * t + 4].try_into().unwrap());
                    w.fix(p, (word >> j) & 1 == 1);
                }
            }
        }
        let rows = Sha256Circuit::get().rows();
        for i in 0..8 {
            let column = format!("hout{i}");
            for j in 0..32 {
                w.equal(self.sha_bit(&column, j, FIN_ROW), byte_bit(CALL_WRITES, ColumnId::Wv, i, j));
                for row in (0..rows).filter(|&r| r != FIN_ROW) {
                    w.fix(self.sha_bit(&column, j, row), false);
                }
            }
        }
        w
    }

    /// The memory trace of the program on `msg`: the input cycles, then one cycle per event.
    pub fn trace(&self, msg: &Message) -> Result<TwistWitness, SliceError> {
        let words = msg.words();
        let digest = le_words(&dsig_realcrypto::sha256::sha256(&msg.payload));
        let mut mem = [0u64; CELLS];
        let mut cycles = Vec::with_capacity(CYCLES);
        for event in SCHEDULE {
            let (cell, value) = match event {
                Event::Input(cell) => (cell, Some(words[cell])),
                Event::Load { cell, .. } | Event::CallRead { cell, .. } => (cell, None),
                Event::CallWrite { cell, word, .. } => (cell, Some(digest[word])),
                Event::Idle => (CELLS - 1, None),
            };
            let wv = value.unwrap_or(mem[cell]);
            mem[cell] = wv;
            cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
        }
        TwistWitness::execute(&self.ram.params, &self.ram.init, &cycles).map(|(w, _)| w).map_err(|e| SliceError::Prove(format!("{e:?}")))
    }

    /// The program's input state on a run: the statement's words, zeros, the responses as
    /// the memory trace reads them, and `ok = 1`.
    pub fn input_words(&self, stmt: &Statement, trace: &TwistWitness) -> [u64; IO_WORDS] {
        let digest = le_words(&stmt.digest);
        core::array::from_fn(|word| match input_role(word) {
            Input::Base => stmt.base,
            Input::Digest(i) => digest[i],
            Input::Zero => 0,
            Input::Ok => 1,
            Input::Response(cycle) => trace.rv[cycle],
        })
    }

    /// The program's wires on an input state: the gate table run forward.
    pub fn wires(&self, input: &[u64; IO_WORDS]) -> Vec<bool> {
        let bits: Vec<bool> = (0..64 * IO_WORDS).map(|i| (input[i / 64] >> (i % 64)) & 1 == 1).collect();
        self.circuit.eval(&bits)
    }

    /// The program's output state in `wires`.
    pub fn output_words(&self, wires: &[bool]) -> [u64; IO_WORDS] {
        let first = self.gates() - 64 * IO_WORDS;
        core::array::from_fn(|w| (0..64).fold(0u64, |acc, b| acc | ((wires[first + 64 * w + b] as u64) << b)))
    }

    /// The committed table for an honest run of `msg`.
    pub fn table(&self, stmt: &Statement, msg: &Message) -> Result<Vec<u64>, SliceError> {
        let trace = self.trace(msg)?;
        let wires = self.wires(&self.input_words(stmt, &trace));
        self.table_from(msg, &trace, &wires)
    }

    /// The committed table from its parts, honest or not: the program's wires, the compression
    /// of `msg`'s padded payload, and the memory trace.
    pub fn table_from(&self, msg: &Message, trace: &TwistWitness, wires: &[bool]) -> Result<Vec<u64>, SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        let mut words = vec![0u64; self.layout.words()];
        self.prog().fill(&self.layout, wires, &mut words);
        let sha = Sha256Circuit::get();
        let block = pad(&msg.payload)[0];
        self.sha_map
            .fill(&self.layout, &sha.witness(&sha.trace(&H0, &block)), &mut words)
            .map_err(|e| fail(format!("{e:?}")))?;
        self.ram.fill(&self.layout, trace, &mut words).map_err(|e| fail(format!("{e:?}")))?;
        Ok(words)
    }

    /// Table position of bit 0 of word `word` of the program's input state (its 64 bits are
    /// consecutive).
    pub fn wiring_input_position(&self, word: usize) -> usize {
        self.input_bit(word, 0)
    }

    /// Table positions of the 256 message-schedule bits that are wired to the call's reads.
    pub fn wiring_schedule_positions(&self) -> Vec<usize> {
        (0..8).flat_map(|t| (0..32).map(move |j| (t, j))).map(|(t, j)| self.sha_bit(&format!("w{j}"), 0, t)).collect()
    }

    /// Whether `words` satisfies the wiring of `checks`.
    pub fn wiring_holds(&self, checks: &Checks, words: &[u64]) -> bool {
        checks.wiring.holds(&dsig_spine::Bits { layout: &self.layout, words })
    }

    /// The checks of the real verifier.
    pub fn checks(&self, stmt: &Statement) -> Checks {
        Checks { wiring: self.wiring(stmt), prog: true, ram: true }
    }

    /// Prove the statement for the run of the program on `msg`. If that run does not end with
    /// the result `0` (a wrong magic, length or digest) there is nothing to prove, and this
    /// returns [`SliceError::WitnessMismatch`].
    pub fn prove(&self, stmt: &Statement, msg: &Message, seed: [u8; 32]) -> Result<SliceProof, SliceError> {
        let words = self.table(stmt, msg)?;
        let checks = self.checks(stmt);
        if !checks.wiring.holds(&dsig_spine::Bits { layout: &self.layout, words: &words }) {
            return Err(SliceError::WitnessMismatch("the program does not accept this message for this statement"));
        }
        self.prove_table(stmt, msg, words, &checks, seed)
    }

    /// Run the provers on an arbitrary table. A table that does not satisfy the relations gives
    /// an error or a proof that the verifier with the same `checks` rejects.
    pub fn prove_table(
        &self,
        stmt: &Statement,
        msg: &Message,
        words: Vec<u64>,
        checks: &Checks,
        seed: [u8; 32],
    ) -> Result<SliceProof, SliceError> {
        self.prove_table_timed(stmt, msg, words, checks, seed).map(|(proof, _)| proof)
    }

    /// [`System::prove_table`], also returning how long each phase took.
    pub fn prove_table_timed(
        &self,
        stmt: &Statement,
        msg: &Message,
        words: Vec<u64>,
        checks: &Checks,
        seed: [u8; 32],
    ) -> Result<(SliceProof, Timings), SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        if !stmt.base.is_multiple_of(8 * CELLS as u64) {
            return Err(fail("base is not a multiple of 8 * CELLS".into()));
        }
        let mut times = Timings::default();
        let mut clock = std::time::Instant::now();
        let mut lap = |slot: &mut std::time::Duration| {
            *slot = clock.elapsed();
            clock = std::time::Instant::now();
        };
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL);
        let sha = Sha256Circuit::get();
        let sha_witness = sha.witness(&sha.trace(&H0, &pad(&msg.payload)[0]));
        lap(&mut times.commit);
        let mut p = SpineProver::commit(self.layout.clone(), words, TARGET, &statement_bytes(stmt), &mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.commit);
        let prog = match checks.prog {
            true => Some(p.run(&self.prog(), &mut rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?),
            false => None,
        };
        lap(&mut times.prog);
        let sha = p.run(&PiopProver { map: &self.sha_map, witness: &sha_witness }, &mut rng, &mut t).map_err(|e| fail(format!("sha: {e:?}")))?;
        lap(&mut times.sha);
        let ram = match checks.ram {
            true => Some(p.run(&self.ram, &mut rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?),
            false => None,
        };
        lap(&mut times.ram);
        let wiring = p.run(&checks.wiring, &mut rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        lap(&mut times.wiring);
        let opening = p.open(&mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.open);
        Ok((SliceProof { opening, prog, sha, ram, wiring }, times))
    }

    /// Verify `proof` for `stmt`.
    pub fn verify(&self, stmt: &Statement, proof: &SliceProof) -> Result<(), SliceError> {
        self.verify_with(stmt, proof, &self.checks(stmt))
    }

    /// [`System::verify`] with the checks given explicitly.
    pub fn verify_with(&self, stmt: &Statement, proof: &SliceProof, checks: &Checks) -> Result<(), SliceError> {
        if !stmt.base.is_multiple_of(8 * CELLS as u64) {
            return Err(SliceError::Rejected { coprocessor: "statement", reason: "base is not a multiple of 8 * CELLS".into() });
        }
        let rejected = |coprocessor: &'static str| move |reason: String| SliceError::Rejected { coprocessor, reason };
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SpineVerifier::new(self.layout.clone(), &proof.opening.commitment, TARGET, &statement_bytes(stmt), &mut t)
            .map_err(|e| SliceError::Opening(format!("{e:?}")))?;
        match (checks.prog, &proof.prog) {
            (true, Some(prog)) => v.run(&self.prog(), prog, &mut t).map_err(|e| rejected("prog")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(SliceError::Rejected { coprocessor: "prog", reason: "proof presence".into() }),
        }
        let sha = Sha256Circuit::get();
        let sha_public = sha.public_inputs(&H0, &[0; 8]);
        v.run(&PiopVerifier { map: &self.sha_map, public: &sha_public }, &proof.sha, &mut t).map_err(|e| rejected("sha")(format!("{e:?}")))?;
        match (checks.ram, &proof.ram) {
            (true, Some(ram)) => v.run(&self.ram, ram, &mut t).map_err(|e| rejected("ram")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(SliceError::Rejected { coprocessor: "ram", reason: "proof presence".into() }),
        }
        v.run(&checks.wiring, &proof.wiring, &mut t).map_err(|e| rejected("wiring")(format!("{e:?}")))?;
        v.finish(&proof.opening.pcs, &mut t).map_err(|e| SliceError::Opening(format!("{e:?}")))
    }
}

fn statement_bytes(stmt: &Statement) -> Vec<u8> {
    let mut out = stmt.base.to_le_bytes().to_vec();
    out.extend_from_slice(&stmt.digest);
    out
}
