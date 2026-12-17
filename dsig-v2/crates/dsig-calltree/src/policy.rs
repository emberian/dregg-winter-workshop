//! Hop 2: the organisation's refund policy, a 100%-public canonical dCBOR manifest
//! `{"v": 1, "cap": <uint < 2^24>, "kinds": ["refund" | "webhook", ...], "same_customer": 1}`,
//! accepted by the Lean-emitted `calltree_policy` hedge automaton (`zkPolicyAut`).
//!
//! Because Hop 2 has zero private segments, the receipt carries NO ZK proof for Hop 2. The
//! verifier checks the pinned manifest digest, decodes canonical RFC 8949 §4.2 dCBOR, runs
//! [`PolicyRun::honest`] directly against the pinned Lean-emitted `aut_delta` table, and extracts
//! the [`Manifest`] via [`read_manifest`]. Lean's `callTreePolicy_sat_iff` says the pinned
//! descriptor is satisfiable on a tree's public columns iff `acceptsCbor zkPolicyAut` accepts the
//! tree. This verifier evaluates no descriptor: its linearization and its table walk are Rust,
//! checked against Lean on the sample manifest by `tests/lean_kat.rs`, with no theorem about them.

use dsig_field::Fp;
use dsig_field::keccak::turboshake256;
use dsig_field::dcbor::{self, Cbor};
use dsig_piop::{PiopDescriptor, Witness, WitnessError};

use crate::{CALLTREE_DOMAIN, fixed};

pub const LOG_STEPS: usize = 5;
pub const STEP_ROWS: usize = 1 << LOG_STEPS;
/// The policy automaton's cap bound (`zkPolicyCapBound`), which `public::cap_ok` decides; fixtures build manifests at it.
pub const CAP_BOUND: u64 = 1 << 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hop2Error {
    /// Not canonical RFC 8949 §4.2 dCBOR.
    NonCanonical,
    TooManySteps { steps: usize },
    /// The automaton has no transition for a step, or the root state is not accepting.
    Rejected { step: usize },
    /// Accepted by the automaton but not readable as a manifest (cannot happen for accepted
    /// trees; kept as a hard error rather than a silent default).
    Shape,
    Witness(WitnessError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionKind {
    Refund,
    Webhook,
}

impl ActionKind {
    pub fn tag(self) -> &'static [u8] {
        match self {
            ActionKind::Refund => b"refund",
            ActionKind::Webhook => b"webhook",
        }
    }
}

/// The values a verifier reads off an accepted manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub cap: u64,
    pub kinds: Vec<ActionKind>,
    pub same_customer: bool,
}

/// `zkPolicyLeafClass`.
pub fn leaf_class(v: &Cbor) -> u64 {
    match v {
        Cbor::Text(b) => match b.as_slice() {
            b"v" => 1,
            b"cap" => 2,
            b"kinds" => 3,
            b"same_customer" => 4,
            b"refund" => 5,
            b"webhook" => 6,
            _ => 7,
        },
        Cbor::Uint(1) => 9,
        Cbor::Uint(n) if crate::public::cap_ok(*n) => 8,
        _ => 10,
    }
}

/// One postorder step (`CborStepSpec`): `in*` are indices of earlier steps whose output it reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub tag: u64,
    pub sym: u64,
    pub in1: Option<usize>,
    pub in2: Option<usize>,
    pub in3: Option<usize>,
}

impl Step {
    fn plain(tag: u64) -> Self {
        Self { tag, sym: 0, in1: None, in2: None, in3: None }
    }
}

/// `linearizeCborFrom A base v`.
pub fn linearize(v: &Cbor) -> Vec<Step> {
    linearize_from(v, 0)
}

fn linearize_from(v: &Cbor, base: usize) -> Vec<Step> {
    match v {
        Cbor::Array(xs) => {
            let (mut cur, mut h) = (base + 1, base);
            let mut ops = vec![Step::plain(1)];
            for x in xs {
                let sub = linearize_from(x, cur);
                let q = cur + sub.len() - 1;
                let step = cur + sub.len();
                ops.extend(sub);
                ops.push(Step { in1: Some(h), in2: Some(q), ..Step::plain(2) });
                h = step;
                cur = step + 1;
            }
            ops.push(Step { in1: Some(h), ..Step::plain(3) });
            ops
        }
        Cbor::Map(kvs) => {
            let (mut cur, mut h) = (base + 1, base);
            let mut ops = vec![Step::plain(4)];
            for (k, val) in kvs {
                let sub_k = linearize_from(k, cur);
                let qk = cur + sub_k.len() - 1;
                let cur_v = cur + sub_k.len();
                let sub_v = linearize_from(val, cur_v);
                let qv = cur_v + sub_v.len() - 1;
                let step = cur_v + sub_v.len();
                ops.extend(sub_k);
                ops.extend(sub_v);
                ops.push(Step { in1: Some(h), in2: Some(qk), in3: Some(qv), ..Step::plain(5) });
                h = step;
                cur = step + 1;
            }
            ops.push(Step { in1: Some(h), ..Step::plain(6) });
            ops
        }
        leaf => vec![Step { sym: leaf_class(leaf), ..Step::plain(0) }],
    }
}

/// The transition rows `[tag, a1, a2, a3, out_val, out_acc]` of the descriptor's `aut_delta`.
fn transition_rows(desc: &PiopDescriptor) -> Vec<[u64; 6]> {
    let cols: Vec<Vec<u64>> =
        ["tag", "a1", "a2", "a3", "out_val", "out_acc"].iter().map(|c| fixed(desc, "aut_delta", c)).collect();
    (0..cols[0].len()).map(|k| core::array::from_fn(|c| cols[c][k])).collect()
}

/// The deterministic automaton run (`evalStepOps`): per step its arguments, its output, and the
/// transition row used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyRun {
    pub steps: Vec<Step>,
    pub args: Vec<[u64; 3]>,
    pub out_val: Vec<u64>,
    pub out_acc: Vec<u64>,
    pub m: Vec<u64>,
}

impl PolicyRun {
    pub fn honest(desc: &PiopDescriptor, steps: Vec<Step>) -> Result<Self, Hop2Error> {
        if steps.len() > STEP_ROWS {
            return Err(Hop2Error::TooManySteps { steps: steps.len() });
        }
        let rows = transition_rows(desc);
        let mut run = Self { args: Vec::new(), out_val: Vec::new(), out_acc: Vec::new(), m: vec![0; rows.len()], steps };
        for (i, s) in run.steps.iter().enumerate() {
            let get = |src: Option<usize>, default: u64| src.map_or(default, |j| run.out_val[j]);
            let args = [get(s.in1, s.sym), get(s.in2, 0), get(s.in3, 0)];
            let (k, row) = rows
                .iter()
                .enumerate()
                .find(|(_, r)| r[0] == s.tag && r[1..4] == args)
                .ok_or(Hop2Error::Rejected { step: i })?;
            run.m[k] += 1;
            run.args.push(args);
            run.out_val.push(row[4]);
            run.out_acc.push(row[5]);
        }
        if run.out_acc.last() != Some(&1) {
            return Err(Hop2Error::Rejected { step: run.steps.len().saturating_sub(1) });
        }
        Ok(run)
    }

    /// Descriptor witness representation (used by cross-language `dsig-satkat` verification).
    pub fn witness<'d>(&self, desc: &'d PiopDescriptor) -> Result<Witness<'d>, WitnessError> {
        let mut w = Witness::new(desc);
        set_public(&self.steps, |t, c, v| w.set(t, c, v))?;
        let col = |f: &dyn Fn(usize) -> u64| -> Vec<Fp> {
            (0..STEP_ROWS).map(|i| if i < self.steps.len() { Fp::new(f(i)) } else { Fp::ZERO }).collect()
        };
        w.set("cbor_step", "arg1", col(&|i| self.args[i][0]))?;
        w.set("cbor_step", "arg2", col(&|i| self.args[i][1]))?;
        w.set("cbor_step", "arg3", col(&|i| self.args[i][2]))?;
        w.set("cbor_step", "out_val", col(&|i| self.out_val[i]))?;
        w.set("cbor_step", "out_acc", col(&|i| self.out_acc[i]))?;
        w.set("aut_delta", "m", self.m.iter().map(|&x| Fp::new(x)).collect())?;
        Ok(w)
    }
}

/// `cborTreePub`: the public `cbor_step` columns of a linearized tree.
fn set_public(
    steps: &[Step],
    mut set: impl FnMut(&str, &str, Vec<Fp>) -> Result<(), WitnessError>,
) -> Result<(), WitnessError> {
    let n = steps.len();
    let col = |f: &dyn Fn(usize, &Step) -> u64| -> Vec<Fp> {
        (0..STEP_ROWS).map(|i| if i < n { Fp::new(f(i, &steps[i])) } else { Fp::ZERO }).collect()
    };
    let flag = |o: Option<usize>| o.is_some() as u64;
    let src = |o: Option<usize>| o.unwrap_or(0) as u64;
    set("cbor_step", "live", col(&|_, _| 1))?;
    set("cbor_step", "is_root", col(&|i, _| (i + 1 == n) as u64))?;
    set("cbor_step", "push_wire", col(&|i, _| (i + 1 < n) as u64))?;
    set("cbor_step", "tag", col(&|_, s| s.tag))?;
    set("cbor_step", "sym", col(&|_, s| s.sym))?;
    set("cbor_step", "has1", col(&|_, s| flag(s.in1)))?;
    set("cbor_step", "src1", col(&|_, s| src(s.in1)))?;
    set("cbor_step", "has2", col(&|_, s| flag(s.in2)))?;
    set("cbor_step", "src2", col(&|_, s| src(s.in2)))?;
    set("cbor_step", "has3", col(&|_, s| flag(s.in3)))?;
    set("cbor_step", "src3", col(&|_, s| src(s.in3)))?;
    Ok(())
}

/// Decode a manifest, refusing anything that is not canonical dCBOR.
pub fn decode_manifest(bytes: &[u8]) -> Result<Cbor, Hop2Error> {
    let v = dcbor::decode(bytes).ok_or(Hop2Error::NonCanonical)?;
    let mut re = Vec::new();
    dcbor::encode(&v, &mut re);
    if re != bytes {
        return Err(Hop2Error::NonCanonical);
    }
    Ok(v)
}

/// Read the values of an accepted manifest.
pub fn read_manifest(v: &Cbor) -> Result<Manifest, Hop2Error> {
    let Cbor::Map(kvs) = v else { return Err(Hop2Error::Shape) };
    let [(Cbor::Text(k0), Cbor::Uint(1)), (Cbor::Text(k1), Cbor::Uint(cap)), (Cbor::Text(k2), Cbor::Array(kinds)), (Cbor::Text(k3), Cbor::Uint(1))] =
        kvs.as_slice()
    else {
        return Err(Hop2Error::Shape);
    };
    if (k0.as_slice(), k1.as_slice(), k2.as_slice(), k3.as_slice()) != (b"v", b"cap", b"kinds", b"same_customer") || !crate::public::cap_ok(*cap) {
        return Err(Hop2Error::Shape);
    }
    let mut out = Vec::new();
    for k in kinds {
        let kind = match k {
            Cbor::Text(t) if t == b"refund" => ActionKind::Refund,
            Cbor::Text(t) if t == b"webhook" => ActionKind::Webhook,
            _ => return Err(Hop2Error::Shape),
        };
        if out.contains(&kind) {
            return Err(Hop2Error::Shape);
        }
        out.push(kind);
    }
    if out.is_empty() {
        return Err(Hop2Error::Shape);
    }
    Ok(Manifest { cap: *cap, kinds: out, same_customer: true })
}

/// Canonical encoding of a manifest with these values.
pub fn encode_manifest(cap: u64, kinds: &[ActionKind]) -> Vec<u8> {
    let v = Cbor::Map(vec![
        (Cbor::Text(b"v".to_vec()), Cbor::Uint(1)),
        (Cbor::Text(b"cap".to_vec()), Cbor::Uint(cap)),
        (Cbor::Text(b"kinds".to_vec()), Cbor::Array(kinds.iter().map(|k| Cbor::Text(k.tag().to_vec())).collect())),
        (Cbor::Text(b"same_customer".to_vec()), Cbor::Uint(1)),
    ]);
    let mut out = Vec::new();
    dcbor::encode(&v, &mut out);
    out
}

/// The digest a verifier pins a manifest by.
pub fn manifest_digest(bytes: &[u8]) -> [u8; 32] {
    let mut input = b"dsig-calltree/policy-manifest/v1".to_vec();
    input.extend_from_slice(bytes);
    let mut out = [0u8; 32];
    turboshake256(&input, CALLTREE_DOMAIN, &mut out);
    out
}
