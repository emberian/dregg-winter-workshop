//! An operatorless agent's tool calls in one episode (`PanZk.ToolCall.Episode`).
//!
//! The agent has no key. Its tool grant is its own ([`ToolPlan::grant`]: root and holder the
//! agent, the plan's scope, operations and slice, expiring with the epoch), and the calls of an
//! episode are a function of its thought: each thought token that indexes an intent of the plan
//! is one call of that intent, with every slot value shown ([`ToolPlan::calls`],
//! [`Episode::planned`]). The keeper that carries them to the broker chooses none of them
//! (`sealedEpisode_determined`). The episode's witnessed calls form the run whose identifier is
//! [`Episode::run`], the Keccak-256 of its canonical prompt digest and beacon seed.
//!
//! Every byte layout and digest here is pinned to Lean's by the known answers of
//! `PanZk.ToolCall.Episode.Kat` (`tests` of this crate).

use dregg_authmesh::{AuthGrant, GrantScope, SCOPE_BYTES};

use crate::capability::{Capability, HoleView};
use crate::record::{CallAuth, Clause, call_clause};
use crate::wire::{Reader, WireError, framed, le8};
use crate::keccak;

/// Where a slot's value comes from in an episode (`Source`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// A literal the plan fixes.
    Lit(Vec<u8>),
    /// The text of the episode's sealed mail message `k` (empty when there is none).
    Mail(u64),
    /// The text of the episode's thought.
    Thought,
}

/// One intent of an agent's plan: a capability and the source of each of its slots (`Intent`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Intent {
    pub capability: Capability,
    pub slots: Vec<(Vec<u8>, Source)>,
}

/// An operatorless agent's tools (`ToolPlan`): its intents, and the terms of its tool grant in
/// each epoch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolPlan {
    pub intents: Vec<Intent>,
    pub scope: GrantScope,
    pub ops: u64,
    /// Units of the slice one epoch's tool calls may spend.
    pub cap: u64,
}

/// Tokens as text: their decimal forms separated by single spaces (`tokenText`).
pub fn token_text(tokens: &[u32]) -> Vec<u8> {
    use core::fmt::Write as _;
    let mut text = String::with_capacity(tokens.len() * 2);
    for (i, token) in tokens.iter().enumerate() {
        if i != 0 {
            text.push(' ');
        }
        write!(text, "{token}").expect("formatting into a String");
    }
    text.into_bytes()
}

impl Source {
    /// `Source.value`.
    pub fn value(&self, thought: &[u32], mail: &[Vec<u32>]) -> Vec<u8> {
        match self {
            Source::Lit(v) => v.clone(),
            Source::Mail(k) => token_text(usize::try_from(*k).ok().and_then(|k| mail.get(k)).map_or(&[][..], |m| &m[..])),
            Source::Thought => token_text(thought),
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Source::Lit(v) => {
                out.push(0);
                framed(out, v);
            }
            Source::Mail(k) => {
                out.push(1);
                le8(out, *k);
            }
            Source::Thought => out.push(2),
        }
    }

    fn read(r: &mut Reader<'_>) -> Result<Self, WireError> {
        Ok(match r.byte()? {
            0 => Source::Lit(r.framed()?),
            1 => Source::Mail(r.u64()?),
            2 => Source::Thought,
            _ => return Err(WireError::BadTag("source")),
        })
    }
}

impl Intent {
    /// `Intent.args`: the slot fills of the intent in an episode, every value shown.
    pub fn args(&self, thought: &[u32], mail: &[Vec<u32>]) -> Vec<(Vec<u8>, HoleView)> {
        self.slots.iter().map(|(n, s)| (n.clone(), HoleView::Shown(s.value(thought, mail)))).collect()
    }
}

impl ToolPlan {
    /// `ToolPlan.calls`: the intents a thought calls, in order.
    pub fn calls(&self, thought: &[u32]) -> Vec<&Intent> {
        thought.iter().filter_map(|t| self.intents.get(*t as usize)).collect()
    }

    /// `ToolPlan.grant`: the agent's own tool grant in `epoch`.
    pub fn grant(&self, agent: u64, epoch: u64) -> AuthGrant {
        AuthGrant {
            root: agent,
            holder: agent,
            scope: self.scope,
            ops_mask: self.ops,
            offset: 0,
            cap: self.cap,
            expiry_era: epoch,
            caveats: Vec::new(),
        }
    }

    /// `ToolPlan.bytes`.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        le8(&mut out, self.intents.len() as u64);
        for i in &self.intents {
            framed(&mut out, &i.capability.bytes());
            le8(&mut out, i.slots.len() as u64);
            for (n, s) in &i.slots {
                framed(&mut out, n);
                s.write(&mut out);
            }
        }
        out.extend_from_slice(&self.scope.bytes());
        le8(&mut out, self.ops);
        le8(&mut out, self.cap);
        out
    }

    /// Read the bytes [`ToolPlan::bytes`] writes. Only the canonical encoding reads.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = Reader(bytes);
        let n = r.count()?;
        let mut intents = Vec::with_capacity(n);
        for _ in 0..n {
            let capability = Capability::from_bytes(&r.framed()?)?;
            let m = r.count()?;
            let mut slots = Vec::with_capacity(m);
            for _ in 0..m {
                let name = r.framed()?;
                slots.push((name, Source::read(&mut r)?));
            }
            intents.push(Intent { capability, slots });
        }
        let scope: &[u8; SCOPE_BYTES] = r.take(SCOPE_BYTES)?.try_into().expect("SCOPE_BYTES bytes");
        let scope = GrantScope::from_bytes(scope).ok_or(WireError::BadTag("scope"))?;
        let ops = r.u64()?;
        let cap = r.u64()?;
        r.finish()?;
        let plan = ToolPlan { intents, scope, ops, cap };
        if plan.bytes() != bytes {
            return Err(WireError::NotCanonical);
        }
        Ok(plan)
    }

    /// `ToolPlan.digest`: what the agent's spec pins (`CommonsMindSpec::tool_plan`).
    pub fn digest(&self) -> [u8; 32] {
        keccak(b"toolcall/plan/v1", &self.bytes())
    }
}

/// One episode of an operatorless agent, as its accepted keeper step fixes it (`Episode`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Episode {
    pub agent: u64,
    /// The canonical prompt digest.
    pub canonical: [u8; 50],
    /// The beacon seed.
    pub seed: [u8; 50],
    pub thought: Vec<u32>,
    pub mail: Vec<Vec<u32>>,
    pub epoch: u64,
    /// The tool grant's meter before the episode.
    pub start: u64,
    pub era: u64,
}

/// One call of an episode: the capability called, its authorization, and the admission's
/// verdict (`Ok` admits it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlannedCall {
    pub capability: Capability,
    pub auth: CallAuth,
    pub clause: Result<(), Clause>,
}

impl Episode {
    /// `Episode.run`: Keccak-256 of the canonical prompt digest and the seed.
    pub fn run(&self) -> [u8; 32] {
        let mut msg = Vec::with_capacity(100);
        msg.extend_from_slice(&self.canonical);
        msg.extend_from_slice(&self.seed);
        keccak(b"toolcall/episode/v1", &msg)
    }

    /// `Episode.planned`: the thought's calls from the episode's meter, each one's authorization
    /// and admission; a refused call spends nothing. With [`Episode::spent`] (`spentFrom`), the
    /// meter after them.
    pub fn planned(&self, plan: &ToolPlan) -> Vec<PlannedCall> {
        let grant = plan.grant(self.agent, self.epoch);
        let mut m = self.start;
        plan.calls(&self.thought)
            .into_iter()
            .map(|i| {
                let auth = CallAuth {
                    agent: self.agent,
                    root: self.agent,
                    grant: grant.clone(),
                    discharges: vec![],
                    capability: i.capability.digest(),
                    args: i.args(&self.thought, &self.mail),
                    spent: m,
                    era: self.era,
                };
                let clause = call_clause(&i.capability, &auth);
                if clause.is_ok() {
                    m = m.wrapping_add(i.capability.price);
                }
                PlannedCall { capability: i.capability.clone(), auth, clause }
            })
            .collect()
    }

    /// `Episode.spent`: the meter the episode leaves.
    pub fn spent(&self, plan: &ToolPlan) -> u64 {
        self.planned(plan).iter().filter(|p| p.clause.is_ok()).fold(self.start, |m, p| m.wrapping_add(p.capability.price))
    }
}
