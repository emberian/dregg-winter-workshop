//! Proofs, in the clear, that a public model generated tokens.
//!
//! A model here is a file Lean emits (`lean/Dsig/Infer`, `lake exe infer-emit`): the forward pass
//! and the sampling rule of one token as an integer program (`Dsig.Infer.stepProg`), compiled to
//! an open hypergraph with advice (`Dsig.Infer.compile`), and the same step unrolled over a block
//! of tokens from a fresh session (`Dsig.Infer.blockProg`). The weights are constants of the
//! program, so the file's `TurboSHAKE256` pin is the model commitment a statement names.
//!
//! The arithmetic is the program's: integers, power-of-two rescales that round down, saturation,
//! table lookups, one integer square root and one integer division per norm. There is no
//! floating point, so a host that holds the file recomputes a step bit for bit
//! ([`Model::replay_step`], [`Model::replay_block`]), and a proof is about the same circuit the
//! host evaluated.
//!
//! * A **step** takes the token, the position, the draw of the step, the inverse temperature and
//!   the recurrent state, and gives the next state and the sampled token. All of them are public
//!   in a step proof; [`State::digest`] names a state in a statement that does not carry it.
//! * A **block** takes the prompt and one draw per sampled token and gives the sampled tokens.
//!   The state between its steps is inside the circuit. One `Optic + Shout` proof covers the
//!   block; because every register of the compiled program is a linear function of table outputs,
//!   the circuit's depth, and so the number of sumchecks in the proof, does not grow with the
//!   number of tokens.
//!
//! What a proof establishes: the outputs are the outputs of `Dsig.Infer.Prog.run` of the named
//! program on the stated public inputs. It hides nothing (prompt, tokens and, in a step proof, the
//! state are public; the weights are in the model file), and it says nothing about which machine
//! ran the model or when.
//!
//! A receiver's work is one pass over the circuit, as [`verify_optic_with_shout`] does for any
//! hypergraph: it holds the model file, and its time grows with the circuit.

use dsig_field::dcbor::Cbor;
use dsig_field::ext5::EXT_BYTES;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirProof};

use crate::open_hypergraph::loader::{self, LoadError};
use crate::open_hypergraph::{HgError, OpenHypergraph, Sort};
use crate::optic_adjoint::LevelProof;
use crate::optic_shout::{
    OpticShoutError, OpticShoutProof, prove_optic_with_shout_from_wires, verify_optic_with_shout,
};
use crate::shout_lookup::{ShoutParams, ShoutProof};

/// `Dsig.Infer.inferBundle Cfg.nano 0x57A91ED1 2 3`, written by `lake exe infer-emit`:
/// `descriptors/clear_infer_nano.dsig.cbor`.
pub const CLEAR_INFER_NANO_PIN: &str = "321552ba992c45b2db0aea2a1b7b1cbc49e5de29ac56eeba78917972fe6f63fd";

const PIN_DOMAIN: u8 = 0x21;
const MAX_MODEL_BYTES: usize = 1 << 30;
const PROOF_MAGIC: &[u8; 8] = b"DSGCINF1";
const TRANSCRIPT: &[u8] = b"dsig-hypergraph/clear-infer/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClearError {
    /// The file is not the canonical encoding `Dsig.Infer.inferBundle` writes.
    Load(LoadError),
    Shape,
    /// The file is not the one the caller pinned.
    Pin,
    /// Public inputs of the wrong number, or input `index` outside its declared interval.
    Admit { index: usize },
    /// Advice limb `advice` has no value on these inputs.
    Hint { advice: usize },
    Eval(HgError),
    /// Zero wire `index` is not zero: the inputs are outside what the program admits.
    ZeroWire { index: usize },
    /// A token, position or count outside what the model's circuits take.
    Statement,
    /// The proof bytes are not an encoding of a proof.
    Encoding,
    Proof(OpticShoutError),
}

impl From<LoadError> for ClearError {
    fn from(e: LoadError) -> Self {
        Self::Load(e)
    }
}

/// How a prover computes one advice limb (`Dsig.Infer.Hint`): bits `[sh, sh + m)` of a
/// nonnegative integer read off wires already evaluated. A wrong limb fails a zero wire or a
/// lookup, so hints carry no soundness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Hint {
    Limb { src: u32, sh: u8, m: u8 },
    ShrLimb { src: u32, s: u8, bias: u64, sh: u8, m: u8 },
    ClampLimb { src: u32, lo: i64, hi: i64, sh: u8, m: u8 },
    FlagGt { src: u32, c: i64 },
    FlagLt { src: u32, c: i64 },
    SqrtLimb { src: u32, sh: u8, m: u8 },
    DivLimb { a: u32, b: u32, sh: u8, m: u8 },
}

/// A run of public inputs with one declared interval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub name: String,
    pub count: usize,
    pub lo: i64,
    pub hi: i64,
}

/// One compiled program: the hypergraph, how its inputs and outputs are laid out, and the hints.
pub struct Circuit {
    hg: OpenHypergraph,
    ins: Vec<Segment>,
    outs: Vec<(String, usize)>,
    hints: Vec<Hint>,
    /// Per wire: `1 +` the index of its hint, or `0`.
    hint_of: Vec<u32>,
    n_pub: usize,
    n_out: usize,
}

/// The recurrent state between two steps, by segment. A segment that is absent is zero: the
/// state of a fresh session is `State::default()`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State(Vec<(String, Vec<i64>)>);

impl State {
    fn get(&self, name: &str) -> Option<&[i64]> {
        self.0.iter().find(|(n, _)| n == name).map(|(_, v)| v.as_slice())
    }

    /// Words in the state.
    pub fn len(&self) -> usize {
        self.0.iter().map(|(_, v)| v.len()).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `TurboSHAKE256` over the segments of `circuit` in input order, an absent segment hashed
    /// as zeros: two states a step cannot tell apart have one digest.
    pub fn digest(&self, circuit: &Circuit) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(8 * circuit.n_pub);
        for seg in circuit.ins.iter().filter(|s| s.name.starts_with("state:")) {
            bytes.extend_from_slice(&(seg.name.len() as u64).to_le_bytes());
            bytes.extend_from_slice(seg.name.as_bytes());
            bytes.extend_from_slice(&(seg.count as u64).to_le_bytes());
            match self.get(&seg.name) {
                Some(v) if v.len() == seg.count => v.iter().for_each(|x| bytes.extend_from_slice(&x.to_le_bytes())),
                _ => bytes.resize(bytes.len() + 8 * seg.count, 0),
            }
        }
        let mut out = [0u8; 32];
        turboshake256(&bytes, 0x22, &mut out);
        out
    }
}

/// The known-answer run Lean wrote beside the circuits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kat {
    pub inv_t: u32,
    pub prompt: Vec<u32>,
    pub draws: Vec<u32>,
    pub tokens: Vec<u32>,
}

/// A model file: the step, a block, and its pin.
pub struct Model {
    step: Circuit,
    block: Circuit,
    kat: Kat,
    commitment: [u8; 32],
}

/// Everything a circuit computed on one input.
pub struct Trace {
    inputs: Vec<Fp>,
    wires: Vec<Fp>,
    outputs: Vec<i64>,
}

impl Trace {
    /// The program's outputs.
    pub fn outputs(&self) -> &[i64] {
        &self.outputs
    }
}

fn fp_of_int(x: i64) -> Fp {
    if x >= 0 { Fp::new(x as u64) } else { Fp::ZERO - Fp::new(x.unsigned_abs()) }
}

/// The integer of least absolute value `x` is the residue of.
fn centered(x: Fp) -> i128 {
    let v = x.value() as i128;
    if 2 * v < dsig_field::fp::P as i128 { v } else { v - dsig_field::fp::P as i128 }
}

fn bits_at(v: u128, sh: u8, m: u8) -> u64 {
    ((v >> sh) & ((1u128 << m) - 1)) as u64
}

/// `floor(sqrt(n))` (`Dsig.Infer.floorSqrt`).
fn floor_sqrt(n: u64) -> u64 {
    let mut r = 0u64;
    for k in (0..32).rev() {
        let c = r + (1 << k);
        if (c as u128) * (c as u128) <= n as u128 {
            r = c;
        }
    }
    r
}

fn int_of(c: &Cbor) -> Result<i64, ClearError> {
    match c {
        Cbor::Uint(n) => i64::try_from(*n).map_err(|_| ClearError::Shape),
        Cbor::Nint(n) => i64::try_from(*n).map(|v| -1 - v).map_err(|_| ClearError::Shape),
        _ => Err(ClearError::Shape),
    }
}

fn text_of(c: &Cbor) -> Result<String, ClearError> {
    match c {
        Cbor::Text(b) => String::from_utf8(b.clone()).map_err(|_| ClearError::Shape),
        _ => Err(ClearError::Shape),
    }
}

fn u32_of(c: &Cbor) -> Result<u32, ClearError> {
    u32::try_from(loader::uint(c)?).map_err(|_| ClearError::Shape)
}

fn u8_of(c: &Cbor, max: u8) -> Result<u8, ClearError> {
    let v = loader::uint(c)?;
    if v <= max as u64 { Ok(v as u8) } else { Err(ClearError::Shape) }
}

/// The value of key `key` in a canonical map.
fn field<'a>(c: &'a Cbor, key: &str) -> Result<&'a Cbor, ClearError> {
    let Cbor::Map(kvs) = c else { return Err(ClearError::Shape) };
    kvs.iter()
        .find(|(k, _)| matches!(k, Cbor::Text(t) if t == key.as_bytes()))
        .map(|(_, v)| v)
        .ok_or(ClearError::Shape)
}

fn hint_of(c: &Cbor, wires: usize) -> Result<Hint, ClearError> {
    let f = loader::array(c)?;
    let src = |i: usize| -> Result<u32, ClearError> {
        let w = u32_of(f.get(i).ok_or(ClearError::Shape)?)?;
        if (w as usize) < wires { Ok(w) } else { Err(ClearError::Shape) }
    };
    let at = |i: usize| f.get(i).ok_or(ClearError::Shape);
    let limb = |i: usize| -> Result<(u8, u8), ClearError> { Ok((u8_of(at(i)?, 120)?, u8_of(at(i + 1)?, 61)?)) };
    let hint = match (loader::uint(at(0)?)?, f.len()) {
        (0, 4) => {
            let (sh, m) = limb(2)?;
            Hint::Limb { src: src(1)?, sh, m }
        }
        (1, 6) => {
            let (sh, m) = limb(4)?;
            Hint::ShrLimb { src: src(1)?, s: u8_of(at(2)?, 63)?, bias: loader::uint(at(3)?)?, sh, m }
        }
        (2, 6) => {
            let (sh, m) = limb(4)?;
            Hint::ClampLimb { src: src(1)?, lo: int_of(at(2)?)?, hi: int_of(at(3)?)?, sh, m }
        }
        (3, 3) => Hint::FlagGt { src: src(1)?, c: int_of(at(2)?)? },
        (4, 3) => Hint::FlagLt { src: src(1)?, c: int_of(at(2)?)? },
        (5, 4) => {
            let (sh, m) = limb(2)?;
            Hint::SqrtLimb { src: src(1)?, sh, m }
        }
        (6, 5) => {
            let (sh, m) = limb(3)?;
            Hint::DivLimb { a: src(1)?, b: src(2)?, sh, m }
        }
        _ => return Err(ClearError::Shape),
    };
    Ok(hint)
}

impl Circuit {
    fn of(c: &Cbor) -> Result<Self, ClearError> {
        let hg = loader::hypergraph_of(field(c, "net")?)?;
        let ins = loader::array(field(c, "in")?)?
            .iter()
            .map(|s| {
                let f = loader::array(s)?;
                if f.len() != 4 {
                    return Err(ClearError::Shape);
                }
                let (lo, hi) = (int_of(&f[2])?, int_of(&f[3])?);
                if lo > hi {
                    return Err(ClearError::Shape);
                }
                Ok(Segment { name: text_of(&f[0])?, count: loader::uint(&f[1])? as usize, lo, hi })
            })
            .collect::<Result<Vec<_>, ClearError>>()?;
        let outs = loader::array(field(c, "out")?)?
            .iter()
            .map(|s| {
                let f = loader::array(s)?;
                if f.len() != 2 {
                    return Err(ClearError::Shape);
                }
                Ok((text_of(&f[0])?, loader::uint(&f[1])? as usize))
            })
            .collect::<Result<Vec<_>, ClearError>>()?;
        let hints = loader::array(field(c, "hints")?)?
            .iter()
            .map(|h| hint_of(h, hg.num_wires()))
            .collect::<Result<Vec<_>, ClearError>>()?;
        let n_pub: usize = ins.iter().map(|s| s.count).sum();
        let n_out: usize = outs.iter().map(|o| o.1).sum();
        if n_pub + hints.len() != hg.inputs().len() || n_out > hg.outputs().len() {
            return Err(ClearError::Shape);
        }
        // Public inputs are field wires; advice is index wires, each with one hint.
        let sorts = hg.wires();
        if hg.inputs()[..n_pub].iter().any(|w| sorts[*w as usize] != Sort::Field)
            || hg.inputs()[n_pub..].iter().any(|w| sorts[*w as usize] != Sort::Index)
        {
            return Err(ClearError::Shape);
        }
        let mut hint_of = vec![0u32; hg.num_wires()];
        for (i, w) in hg.inputs()[n_pub..].iter().enumerate() {
            if hint_of[*w as usize] != 0 {
                return Err(ClearError::Shape);
            }
            hint_of[*w as usize] = i as u32 + 1;
        }
        Ok(Self { hg, ins, outs, hints, hint_of, n_pub, n_out })
    }

    pub fn hypergraph(&self) -> &OpenHypergraph {
        &self.hg
    }

    /// Public input segments, in input order.
    pub fn inputs(&self) -> &[Segment] {
        &self.ins
    }

    /// Output segments, in output order.
    pub fn outputs(&self) -> &[(String, usize)] {
        &self.outs
    }

    /// Advice limbs: one table lookup each.
    pub fn advice_len(&self) -> usize {
        self.hints.len()
    }

    /// Wires a receiver requires to be zero.
    pub fn zero_wires(&self) -> usize {
        self.hg.outputs().len() - self.n_out
    }

    fn segment(&self, name: &str) -> Result<&Segment, ClearError> {
        self.ins.iter().find(|s| s.name == name).ok_or(ClearError::Statement)
    }

    /// `public` has one value per public input, each inside its segment's interval.
    fn admit(&self, public: &[i64]) -> Result<(), ClearError> {
        if public.len() != self.n_pub {
            return Err(ClearError::Admit { index: public.len() });
        }
        let mut at = 0;
        for seg in &self.ins {
            if let Some(i) = public[at..at + seg.count].iter().position(|x| *x < seg.lo || *x > seg.hi) {
                return Err(ClearError::Admit { index: at + i });
            }
            at += seg.count;
        }
        Ok(())
    }

    fn hint(&self, i: usize, wires: &[Fp]) -> Result<Fp, ClearError> {
        let err = ClearError::Hint { advice: i };
        let nonneg = |v: i128| u128::try_from(v).map_err(|_| err);
        let v = match self.hints[i] {
            Hint::Limb { src, sh, m } => bits_at(wires[src as usize].value() as u128, sh, m),
            Hint::ShrLimb { src, s, bias, sh, m } => {
                bits_at(nonneg((centered(wires[src as usize]) >> s) + bias as i128)?, sh, m)
            }
            Hint::ClampLimb { src, lo, hi, sh, m } => {
                let x = centered(wires[src as usize]).clamp(lo as i128, hi as i128);
                bits_at(nonneg(x - lo as i128)?, sh, m)
            }
            Hint::FlagGt { src, c } => (centered(wires[src as usize]) > c as i128) as u64,
            Hint::FlagLt { src, c } => (centered(wires[src as usize]) < (c as i128)) as u64,
            Hint::SqrtLimb { src, sh, m } => bits_at(floor_sqrt(wires[src as usize].value()) as u128, sh, m),
            Hint::DivLimb { a, b, sh, m } => {
                let d = wires[b as usize].value();
                if d == 0 {
                    return Err(err);
                }
                bits_at((wires[a as usize].value() / d) as u128, sh, m)
            }
        };
        Ok(Fp::new(v))
    }

    /// Evaluate the circuit on admissible public inputs, computing each advice limb when the first
    /// edge that reads it is reached. This is the canonical computation: `Dsig.Infer.Prog.run`.
    pub fn evaluate(&self, public: &[i64]) -> Result<Trace, ClearError> {
        self.admit(public)?;
        let hg = &self.hg;
        let mut wires = vec![Fp::ZERO; hg.num_wires()];
        let mut known = vec![false; hg.num_wires()];
        for (w, x) in hg.inputs().iter().zip(public) {
            wires[*w as usize] = fp_of_int(*x);
            known[*w as usize] = true;
        }
        let (mut ins, mut outs) = (Vec::new(), Vec::new());
        for (e, op) in hg.ops().iter().enumerate() {
            ins.clear();
            for s in hg.sources(e) {
                let s = *s as usize;
                if !known[s] {
                    let h = self.hint_of[s].checked_sub(1).ok_or(ClearError::Shape)? as usize;
                    wires[s] = self.hint(h, &wires)?;
                    known[s] = true;
                }
                ins.push(wires[s]);
            }
            let tgts = hg.targets(e);
            outs.clear();
            outs.resize(tgts.len(), Fp::ZERO);
            op.eval(hg.payload(e), &ins, &mut outs, e).map_err(ClearError::Eval)?;
            for (t, x) in tgts.iter().zip(&outs) {
                wires[*t as usize] = *x;
                known[*t as usize] = true;
            }
        }
        if known.iter().any(|k| !k) {
            return Err(ClearError::Shape);
        }
        let out_wires = hg.outputs();
        if let Some(i) = out_wires[self.n_out..].iter().position(|w| wires[*w as usize] != Fp::ZERO) {
            return Err(ClearError::ZeroWire { index: i });
        }
        let outputs = out_wires[..self.n_out]
            .iter()
            .map(|w| i64::try_from(centered(wires[*w as usize])).map_err(|_| ClearError::Shape))
            .collect::<Result<Vec<_>, _>>()?;
        let inputs = hg.inputs().iter().map(|w| wires[*w as usize]).collect();
        Ok(Trace { inputs, wires, outputs })
    }

    fn transcript(&self, context: &[u8; 32]) -> Transcript {
        let mut t = Transcript::new(TRANSCRIPT);
        t.absorb(b"clear-infer/context", context);
        t
    }

    /// The outputs as the hypergraph's output vector: the program's, then the zero wires.
    fn output_vector(&self, outs: &[i64]) -> Result<Vec<Fp>, ClearError> {
        if outs.len() != self.n_out {
            return Err(ClearError::Statement);
        }
        let mut v: Vec<Fp> = outs.iter().map(|x| fp_of_int(*x)).collect();
        v.resize(self.hg.outputs().len(), Fp::ZERO);
        Ok(v)
    }

    /// Prove that the trace's outputs are `run` of its public inputs. `context` is absorbed
    /// first: a statement digest, so the proof is of that statement only.
    pub fn prove(&self, trace: &Trace, context: &[u8; 32]) -> Result<Vec<u8>, ClearError> {
        let outputs = self.output_vector(&trace.outputs)?;
        // The commitments are not hiding, so the prover's randomness is fixed by the statement.
        let mut seed = [0u8; 32];
        turboshake256(context, 0x23, &mut seed);
        let proof = prove_optic_with_shout_from_wires(
            &self.hg,
            &trace.inputs,
            &trace.wires,
            self.n_pub,
            &outputs,
            &mut self.transcript(context),
            &mut XofRng::from_seed(seed),
        )
        .map_err(ClearError::Proof)?;
        Ok(encode_proof(&proof))
    }

    /// Check a proof that `outs = run(public)` under `context`.
    pub fn verify(&self, public: &[i64], outs: &[i64], proof: &[u8], context: &[u8; 32]) -> Result<(), ClearError> {
        self.admit(public)?;
        let proof = decode_proof(proof)?;
        let outputs = self.output_vector(outs)?;
        let public: Vec<Fp> = public.iter().map(|x| fp_of_int(*x)).collect();
        let zeros: Vec<usize> = (self.n_out..outputs.len()).collect();
        verify_optic_with_shout(&self.hg, &public, &outputs, &zeros, &proof, &mut self.transcript(context))
            .map_err(ClearError::Proof)
    }
}

/// One step: what goes in beside the state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepInput {
    /// The token fed at this position.
    pub tok: u32,
    pub pos: u32,
    /// The public 32-bit randomness of this step's sample.
    pub draw: u32,
    /// Inverse temperature in units of `1 / 256`.
    pub inv_t: u32,
}

fn one_hot(n: usize, i: u32) -> impl Iterator<Item = i64> {
    (0..n).map(move |j| (j == i as usize) as i64)
}

impl Model {
    /// Load a model file. Its pin is the model commitment.
    pub fn load(bytes: &[u8]) -> Result<Self, ClearError> {
        // A model file holds its weights, so it is not held to the loader's fixture limit.
        if bytes.len() > MAX_MODEL_BYTES {
            return Err(ClearError::Load(LoadError::Cbor));
        }
        let item = dsig_field::dcbor::decode(bytes).ok_or(ClearError::Load(LoadError::Cbor))?;
        if dsig_field::dcbor::encode_to_vec(&item) != bytes {
            return Err(ClearError::Load(LoadError::Cbor));
        }
        if loader::uint(field(&item, "version")?)? != 1 {
            return Err(ClearError::Shape);
        }
        let k = loader::array(field(&item, "kat")?)?;
        if k.len() != 4 {
            return Err(ClearError::Shape);
        }
        let u32s = |c: &Cbor| loader::array(c)?.iter().map(u32_of).collect::<Result<Vec<u32>, ClearError>>();
        let kat = Kat { inv_t: u32_of(&k[0])?, prompt: u32s(&k[1])?, draws: u32s(&k[2])?, tokens: u32s(&k[3])? };
        let step = Circuit::of(field(&item, "step")?)?;
        let block = Circuit::of(field(&item, "block")?)?;
        for name in ["tok", "pos", "mask", "draw", "invT"] {
            step.segment(name)?;
        }
        if step.outs.last().map(|o| (o.0.as_str(), o.1)) != Some(("tok", 1))
            || step.segment("pos")?.count != step.segment("mask")?.count
            || block.segment("prompt")?.count % step.segment("tok")?.count != 0
            || block.outs.len() != 1
            || block.outs[0].1 != block.segment("draw")?.count
        {
            return Err(ClearError::Shape);
        }
        let mut commitment = [0u8; 32];
        turboshake256(bytes, PIN_DOMAIN, &mut commitment);
        Ok(Self { step, block, kat, commitment })
    }

    /// [`Model::load`] of the file with pin `pin_hex`.
    pub fn load_pinned(bytes: &[u8], pin_hex: &str) -> Result<Self, ClearError> {
        let model = Self::load(bytes)?;
        let hex: String = model.commitment.iter().map(|b| format!("{b:02x}")).collect();
        if hex != pin_hex { Err(ClearError::Pin) } else { Ok(model) }
    }

    /// `TurboSHAKE256` of the model file: program, tables and weights.
    pub fn commitment(&self) -> [u8; 32] {
        self.commitment
    }

    pub fn step(&self) -> &Circuit {
        &self.step
    }

    pub fn block(&self) -> &Circuit {
        &self.block
    }

    pub fn kat(&self) -> &Kat {
        &self.kat
    }

    pub fn vocab(&self) -> usize {
        self.step.ins.iter().find(|s| s.name == "tok").map_or(0, |s| s.count)
    }

    /// Positions a session can hold.
    pub fn context(&self) -> usize {
        self.step.ins.iter().find(|s| s.name == "pos").map_or(0, |s| s.count)
    }

    /// `(prompt tokens, sampled tokens)` of the block circuit.
    pub fn block_shape(&self) -> (usize, usize) {
        let prompt = self.block.ins.iter().find(|s| s.name == "prompt").map_or(0, |s| s.count);
        (prompt / self.vocab().max(1), self.block.outs[0].1)
    }

    fn step_public(&self, input: &StepInput, state: &State) -> Result<Vec<i64>, ClearError> {
        if input.tok as usize >= self.vocab() || input.pos as usize >= self.context() {
            return Err(ClearError::Statement);
        }
        let mut public = Vec::with_capacity(self.step.n_pub);
        for seg in &self.step.ins {
            match seg.name.as_str() {
                "tok" => public.extend(one_hot(seg.count, input.tok)),
                "pos" => public.extend(one_hot(seg.count, input.pos)),
                "mask" => public.extend((0..seg.count).map(|j| (j <= input.pos as usize) as i64)),
                "draw" => public.push(input.draw as i64),
                "invT" => public.push(input.inv_t as i64),
                name => match state.get(name) {
                    Some(v) if v.len() == seg.count => public.extend_from_slice(v),
                    Some(_) => return Err(ClearError::Statement),
                    None => public.resize(public.len() + seg.count, 0),
                },
            }
        }
        Ok(public)
    }

    fn step_outputs(&self, state: &State, token: u32) -> Result<Vec<i64>, ClearError> {
        let mut outs = Vec::with_capacity(self.step.n_out);
        for (name, count) in &self.step.outs {
            match (name.as_str(), state.get(name)) {
                ("tok", _) => outs.push(token as i64),
                (_, Some(v)) if v.len() == *count => outs.extend_from_slice(v),
                _ => return Err(ClearError::Statement),
            }
        }
        Ok(outs)
    }

    fn split_step(&self, outs: &[i64]) -> Result<(State, u32), ClearError> {
        let (mut state, mut at, mut token) = (Vec::new(), 0, 0);
        for (name, count) in &self.step.outs {
            let v = &outs[at..at + count];
            at += count;
            if name == "tok" {
                token = u32::try_from(v[0]).map_err(|_| ClearError::Shape)?;
            } else {
                state.push((name.clone(), v.to_vec()));
            }
        }
        Ok((State(state), token))
    }

    /// The digest a step proof is bound to: the model and every public value of the step.
    pub fn step_statement(&self, input: &StepInput, state_in: &State, state_out: &State, token: u32) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(160);
        bytes.extend_from_slice(b"dsig/clear-infer/step/v1");
        bytes.extend_from_slice(&self.commitment);
        for x in [input.tok, input.pos, input.draw, input.inv_t, token] {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
        bytes.extend_from_slice(&state_in.digest(&self.step));
        bytes.extend_from_slice(&state_out.digest(&self.step));
        let mut out = [0u8; 32];
        turboshake256(&bytes, 0x24, &mut out);
        out
    }

    /// The digest a block proof is bound to.
    pub fn block_statement(&self, inv_t: u32, prompt: &[u32], draws: &[u32], tokens: &[u32]) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(96 + 4 * (prompt.len() + draws.len() + tokens.len()));
        bytes.extend_from_slice(b"dsig/clear-infer/block/v1");
        bytes.extend_from_slice(&self.commitment);
        bytes.extend_from_slice(&inv_t.to_le_bytes());
        for part in [prompt, draws, tokens] {
            bytes.extend_from_slice(&(part.len() as u64).to_le_bytes());
            part.iter().for_each(|x| bytes.extend_from_slice(&x.to_le_bytes()));
        }
        let mut out = [0u8; 32];
        turboshake256(&bytes, 0x24, &mut out);
        out
    }

    /// Recompute one step: the next state and the sampled token.
    pub fn replay_step(&self, input: &StepInput, state: &State) -> Result<(State, u32), ClearError> {
        let trace = self.step.evaluate(&self.step_public(input, state)?)?;
        self.split_step(&trace.outputs)
    }

    /// Prove one step. Returns the next state, the sampled token and the proof.
    pub fn prove_step(&self, input: &StepInput, state: &State) -> Result<(State, u32, Vec<u8>), ClearError> {
        let trace = self.step.evaluate(&self.step_public(input, state)?)?;
        let (next, token) = self.split_step(trace.outputs())?;
        let proof = self.step.prove(&trace, &self.step_statement(input, state, &next, token))?;
        Ok((next, token, proof))
    }

    /// Check a proof that the step on `(input, state_in)` gives `(state_out, token)`.
    pub fn verify_step(
        &self,
        input: &StepInput,
        state_in: &State,
        state_out: &State,
        token: u32,
        proof: &[u8],
    ) -> Result<(), ClearError> {
        let public = self.step_public(input, state_in)?;
        let outs = self.step_outputs(state_out, token)?;
        self.step.verify(&public, &outs, proof, &self.step_statement(input, state_in, state_out, token))
    }

    fn block_public(&self, inv_t: u32, prompt: &[u32], draws: &[u32]) -> Result<Vec<i64>, ClearError> {
        let (k, n) = self.block_shape();
        let vocab = self.vocab();
        if prompt.len() != k || draws.len() != n || prompt.iter().any(|t| *t as usize >= vocab) {
            return Err(ClearError::Statement);
        }
        let mut public = Vec::with_capacity(self.block.n_pub);
        for seg in &self.block.ins {
            match seg.name.as_str() {
                "invT" => public.push(inv_t as i64),
                "prompt" => prompt.iter().for_each(|t| public.extend(one_hot(vocab, *t))),
                "draw" => public.extend(draws.iter().map(|d| *d as i64)),
                _ => return Err(ClearError::Shape),
            }
        }
        Ok(public)
    }

    fn tokens_of(outs: &[i64]) -> Result<Vec<u32>, ClearError> {
        outs.iter().map(|t| u32::try_from(*t).map_err(|_| ClearError::Shape)).collect()
    }

    /// Recompute a block from a fresh session: the sampled tokens.
    pub fn replay_block(&self, inv_t: u32, prompt: &[u32], draws: &[u32]) -> Result<Vec<u32>, ClearError> {
        Self::tokens_of(self.block.evaluate(&self.block_public(inv_t, prompt, draws)?)?.outputs())
    }

    /// Prove a block from a fresh session. Returns the sampled tokens and one proof.
    pub fn prove_block(&self, inv_t: u32, prompt: &[u32], draws: &[u32]) -> Result<(Vec<u32>, Vec<u8>), ClearError> {
        let trace = self.block.evaluate(&self.block_public(inv_t, prompt, draws)?)?;
        let tokens = Self::tokens_of(trace.outputs())?;
        let proof = self.block.prove(&trace, &self.block_statement(inv_t, prompt, draws, &tokens))?;
        Ok((tokens, proof))
    }

    /// Check a proof that the prompt and the draws give `tokens`.
    pub fn verify_block(
        &self,
        inv_t: u32,
        prompt: &[u32],
        draws: &[u32],
        tokens: &[u32],
        proof: &[u8],
    ) -> Result<(), ClearError> {
        let public = self.block_public(inv_t, prompt, draws)?;
        let outs: Vec<i64> = tokens.iter().map(|t| *t as i64).collect();
        self.block.verify(&public, &outs, proof, &self.block_statement(inv_t, prompt, draws, tokens))
    }
}

// ---------------------------------------------------------------------------------------------
// A step claim and the evidence against it.
// ---------------------------------------------------------------------------------------------

/// What a worker asserts about one step of this integer model without proving it: the fields a
/// replay receipt of the step carries. States are named by [`State::digest`]. Who signed it, and
/// how, is the caller's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepReceipt {
    pub model: [u8; 32],
    pub input: StepInput,
    pub state_in: [u8; 32],
    pub state_out: [u8; 32],
    pub token: u32,
}

impl Model {
    /// The receipt an honest worker issues for the step on `(input, state)`.
    pub fn step_receipt(&self, input: &StepInput, state: &State) -> Result<StepReceipt, ClearError> {
        let (next, token) = self.replay_step(input, state)?;
        Ok(StepReceipt {
            model: self.commitment,
            input: *input,
            state_in: state.digest(&self.step),
            state_out: next.digest(&self.step),
            token,
        })
    }

    /// Whether a step proof contradicts `receipt`: `state_in` is the state the receipt names, the
    /// proof shows that the step on the receipt's own input and that state gives
    /// `(state_out, token)`, and the receipt says otherwise. `Ok(true)` is evidence that the
    /// receipt is wrong that needs no recomputation of the model; `Ok(false)` means the proof
    /// confirms the receipt. An error means the evidence itself does not check.
    pub fn step_contradicts(
        &self,
        receipt: &StepReceipt,
        state_in: &State,
        state_out: &State,
        token: u32,
        proof: &[u8],
    ) -> Result<bool, ClearError> {
        if receipt.model != self.commitment || receipt.state_in != state_in.digest(&self.step) {
            return Err(ClearError::Statement);
        }
        self.verify_step(&receipt.input, state_in, state_out, token, proof)?;
        Ok(receipt.token != token || receipt.state_out != state_out.digest(&self.step))
    }
}

// ---------------------------------------------------------------------------------------------
// Session certificates.
// ---------------------------------------------------------------------------------------------

const CERT_BLOCK: u8 = 0;
const CERT_STEPS: u8 = 1;

impl Model {
    fn state_words(&self) -> usize {
        self.step.n_out - 1
    }

    /// Prove a session from a fresh state: `prompt` fed at positions `0..`, then one sampled token
    /// per draw, each fed back. Returns the sampled tokens and a certificate
    /// [`Model::verify_session`] checks.
    ///
    /// A session of the block circuit's shape is one block proof. Any other shape that fits the
    /// context is one step proof per position with the state after each step, so that
    /// certificate grows with the session.
    pub fn prove_session(&self, inv_t: u32, prompt: &[u32], draws: &[u32]) -> Result<(Vec<u32>, Vec<u8>), ClearError> {
        if (prompt.len(), draws.len()) == self.block_shape() {
            let (tokens, proof) = self.prove_block(inv_t, prompt, draws)?;
            let mut cert = vec![CERT_BLOCK];
            cert.extend_from_slice(&proof);
            return Ok((tokens, cert));
        }
        let k = prompt.len();
        if k == 0 || draws.is_empty() || k + draws.len() - 1 > self.context() {
            return Err(ClearError::Statement);
        }
        let mut w = Writer(vec![CERT_STEPS]);
        let (mut state, mut last, mut tokens) = (State::default(), 0, Vec::new());
        for t in 0..k + draws.len() - 1 {
            let sampling = t + 1 >= k;
            let input = StepInput {
                tok: if t < k { prompt[t] } else { last },
                pos: t as u32,
                draw: if sampling { draws[t + 1 - k] } else { 0 },
                inv_t,
            };
            let (next, token, proof) = self.prove_step(&input, &state)?;
            for (_, v) in &next.0 {
                v.iter().for_each(|x| w.0.extend_from_slice(&x.to_le_bytes()));
            }
            w.len(token as usize);
            w.blob(&proof);
            (state, last) = (next, token);
            if sampling {
                tokens.push(token);
            }
        }
        Ok((tokens, w.0))
    }

    /// Check that `tokens` are the tokens the model samples after `prompt` under `draws` and
    /// `inv_t`, from a fresh state.
    pub fn verify_session(
        &self,
        inv_t: u32,
        prompt: &[u32],
        draws: &[u32],
        tokens: &[u32],
        certificate: &[u8],
    ) -> Result<(), ClearError> {
        let (tag, body) = certificate.split_first().ok_or(ClearError::Encoding)?;
        let k = prompt.len();
        if tokens.len() != draws.len() {
            return Err(ClearError::Statement);
        }
        match *tag {
            CERT_BLOCK => self.verify_block(inv_t, prompt, draws, tokens, body),
            CERT_STEPS => {
                if k == 0 || draws.is_empty() || k + draws.len() - 1 > self.context() {
                    return Err(ClearError::Statement);
                }
                let mut r = Reader(body);
                let (mut state, mut last) = (State::default(), 0);
                for t in 0..k + draws.len() - 1 {
                    let sampling = t + 1 >= k;
                    let input = StepInput {
                        tok: if t < k { prompt[t] } else { last },
                        pos: t as u32,
                        draw: if sampling { draws[t + 1 - k] } else { 0 },
                        inv_t,
                    };
                    let words = r.take(8 * self.state_words())?;
                    let mut words = words.chunks_exact(8).map(|c| i64::from_le_bytes(c.try_into().unwrap()));
                    let next = State(
                        self.step
                            .outs
                            .iter()
                            .filter(|(name, _)| name != "tok")
                            .map(|(name, count)| (name.clone(), words.by_ref().take(*count).collect()))
                            .collect(),
                    );
                    let token = r.u32()?;
                    // The token a sampling step outputs is the one the statement lists.
                    if sampling && token != tokens[t + 1 - k] {
                        return Err(ClearError::Statement);
                    }
                    self.verify_step(&input, &state, &next, token, r.blob()?)?;
                    (state, last) = (next, token);
                }
                if r.0.is_empty() { Ok(()) } else { Err(ClearError::Encoding) }
            }
            _ => Err(ClearError::Encoding),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The wire form of a proof.
// ---------------------------------------------------------------------------------------------

struct Writer(Vec<u8>);

impl Writer {
    fn len(&mut self, n: usize) {
        self.0.extend_from_slice(&(n as u32).to_le_bytes());
    }
    fn ext(&mut self, e: Ext5) {
        self.0.extend_from_slice(&e.to_bytes());
    }
    fn exts(&mut self, es: &[Ext5]) {
        self.len(es.len());
        es.iter().for_each(|e| self.ext(*e));
    }
    fn rounds(&mut self, rs: &[Vec<Ext5>]) {
        self.len(rs.len());
        rs.iter().for_each(|r| self.exts(r));
    }
    fn blob(&mut self, b: &[u8]) {
        self.len(b.len());
        self.0.extend_from_slice(b);
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ClearError> {
        if self.0.len() < n {
            return Err(ClearError::Encoding);
        }
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(head)
    }
    fn u32(&mut self) -> Result<u32, ClearError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    /// A count of items of at least `size` bytes each: bounded by what is left to read.
    fn len(&mut self, size: usize) -> Result<usize, ClearError> {
        let n = self.u32()? as usize;
        if n.checked_mul(size).is_none_or(|b| b > self.0.len()) { Err(ClearError::Encoding) } else { Ok(n) }
    }
    fn ext(&mut self) -> Result<Ext5, ClearError> {
        Ext5::from_bytes(self.take(EXT_BYTES)?.try_into().unwrap()).ok_or(ClearError::Encoding)
    }
    fn exts(&mut self) -> Result<Vec<Ext5>, ClearError> {
        (0..self.len(EXT_BYTES)?).map(|_| self.ext()).collect()
    }
    fn rounds(&mut self) -> Result<Vec<Vec<Ext5>>, ClearError> {
        (0..self.len(4)?).map(|_| self.exts()).collect()
    }
    fn blob(&mut self) -> Result<&'a [u8], ClearError> {
        let n = self.len(1)?;
        self.take(n)
    }
    fn commitment(&mut self) -> Result<Commitment, ClearError> {
        Commitment::from_bytes(self.blob()?).map_err(|_| ClearError::Encoding)
    }
    fn whir(&mut self) -> Result<WhirProof, ClearError> {
        WhirProof::from_bytes(self.blob()?).map_err(|_| ClearError::Encoding)
    }
}

/// The canonical bytes of an `Optic + Shout` proof.
pub fn encode_proof(p: &OpticShoutProof) -> Vec<u8> {
    let mut w = Writer(PROOF_MAGIC.to_vec());
    w.blob(&p.cut_commitment.to_bytes());
    match (&p.shout_params, &p.seam_evals, &p.shout_proof) {
        (Some(sp), Some((val, addr)), Some(s)) => {
            w.0.push(1);
            w.0.extend_from_slice(&[sp.d as u8, sp.log_b as u8, sp.log_n as u8]);
            w.ext(*val);
            w.ext(*addr);
            w.blob(&s.commitment.to_bytes());
            w.rounds(&s.address_rounds);
            w.ext(s.f);
            w.rounds(&s.cycle_rounds);
            w.exts(&s.read_evals);
            w.rounds(&s.bool_rounds);
            w.exts(&s.bool_evals);
            w.blob(&s.whir.to_bytes());
        }
        _ => w.0.push(0),
    }
    w.len(p.levels.len());
    for l in &p.levels {
        w.len(l.level as usize);
        w.ext(l.h);
        w.rounds(&l.rounds);
        w.ext(l.a);
        w.ext(l.b);
    }
    w.rounds(&p.input_rounds);
    w.ext(p.input_value);
    w.blob(&p.whir.to_bytes());
    w.0
}

/// The proof `bytes` encode. Accepts only what [`encode_proof`] writes.
pub fn decode_proof(bytes: &[u8]) -> Result<OpticShoutProof, ClearError> {
    let mut r = Reader(bytes);
    if r.take(PROOF_MAGIC.len())? != PROOF_MAGIC {
        return Err(ClearError::Encoding);
    }
    let cut_commitment = r.commitment()?;
    let (shout_params, seam_evals, shout_proof) = match r.take(1)?[0] {
        0 => (None, None, None),
        1 => {
            let p = r.take(3)?;
            let sp = ShoutParams { d: p[0] as usize, log_b: p[1] as usize, log_n: p[2] as usize };
            let seam = (r.ext()?, r.ext()?);
            let proof = ShoutProof {
                commitment: r.commitment()?,
                address_rounds: r.rounds()?,
                f: r.ext()?,
                cycle_rounds: r.rounds()?,
                read_evals: r.exts()?,
                bool_rounds: r.rounds()?,
                bool_evals: r.exts()?,
                whir: r.whir()?,
            };
            (Some(sp), Some(seam), Some(proof))
        }
        _ => return Err(ClearError::Encoding),
    };
    let levels = (0..r.len(4 + 3 * EXT_BYTES)?)
        .map(|_| Ok(LevelProof { level: r.u32()?, h: r.ext()?, rounds: r.rounds()?, a: r.ext()?, b: r.ext()? }))
        .collect::<Result<Vec<_>, ClearError>>()?;
    let proof = OpticShoutProof {
        cut_commitment,
        shout_params,
        seam_evals,
        shout_proof,
        levels,
        input_rounds: r.rounds()?,
        input_value: r.ext()?,
        whir: r.whir()?,
    };
    if !r.0.is_empty() || encode_proof(&proof) != bytes {
        return Err(ClearError::Encoding);
    }
    Ok(proof)
}
