//! Local receiver pins bind an ordered log, including the exact program and instance.
//! The producer must authenticate the actual writes and their completeness through
//! the horizon. A locally enrolled capture does not establish Solana finality.
use super::Result;
use dreggference_wire::protocol::{
    ProtocolConfig, BPS_DENOM, COURT_WINDOW_SLOTS as COURT, DEFAULT_DISPUTE_OPEN_SLOTS,
    MAX_RECEIPT_FUTURE_SKEW_SLOTS as SKEW, MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

const RETAIN: u64 = COURT + DEFAULT_DISPUTE_OPEN_SLOTS;
type Digest32 = [u8; 32];
type Scope = [u8; 64];
pub type Pins = [String; 2];

fn fixed<const N: usize>(text: &str) -> Result<[u8; N]> {
    if text.bytes().any(|c| c.is_ascii_uppercase()) {
        return Err("noncanonical hex".into());
    }
    let mut raw = [0; N];
    hex::decode_to_slice(text, &mut raw)?;
    Ok(raw)
}

fn hash(label: &[u8], parts: &[&[u8]]) -> Digest32 {
    let mut digest = Sha256::new();
    digest.update(b"dww/worker-config-history/v1\0");
    digest.update(label);
    digest.update([0]);
    for part in parts {
        digest.update(part);
    }
    digest.finalize().into()
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Row {
    pub slot: u64,
    pub index: u64,
    pub state: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cursor: Option<String>,
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Document {
    pub program: String,
    pub instance: String,
    pub start: Row,
    pub updates: Vec<Row>,
    pub through: u64,
}

fn validate(state: &[u8; ProtocolConfig::LEN]) -> Result<ProtocolConfig> {
    let cfg = ProtocolConfig::unpack(state).ok_or("invalid config wire")?;
    if cfg.authority == [0; 32]
        || cfg.builder_treasury == [0; 32]
        || cfg.col_dispute_program_id == [0; 32]
        || u64::from(cfg.treasury_bps) > BPS_DENOM
        || cfg.slash_bps == 0
        || u64::from(cfg.slash_bps) > BPS_DENOM
        || cfg.min_operator_bond == 0
        || cfg.min_operator_bond > cfg.max_bond_cap
        || cfg.challenge_window_slots < MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS
        || ProtocolConfig::min_required_unbond_slots(cfg.challenge_window_slots)
            .is_none_or(|minimum| cfg.unbond_slots < minimum)
    {
        return Err("invalid config identity or bounds".into());
    }
    Ok(cfg)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Point {
    slot: u64,
    index: u64,
    state: [u8; ProtocolConfig::LEN],
    cursor: Digest32,
    window: u64,
}

impl Point {
    fn seal(&self, scope: &Scope, through: u64) -> Digest32 {
        hash(
            b"checkpoint",
            &[
                scope,
                &through.to_le_bytes(),
                &self.index.to_le_bytes(),
                &self.state,
                &self.cursor,
            ],
        )
    }

    fn pin(&self, scope: &Scope, through: u64) -> String {
        hex::encode(self.seal(scope, through))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct History {
    scope: Scope,
    // Always nonempty. First point is the receiver's prior checkpoint.
    points: Vec<Point>,
    pub through: u64,
}

impl Document {
    pub fn check(&self, expected: &Pins) -> Result<History> {
        let history = self.replay()?;
        if history.pins() != *expected {
            return Err("wrong policy checkpoints".into());
        }
        Ok(history)
    }

    /// Only for an independently acquired local capture. Never enroll from
    /// the proposed history as part of verification.
    pub fn enroll(&self) -> Result<Pins> {
        Ok(self.replay()?.pins())
    }

    fn replay(&self) -> Result<History> {
        let mut scope = [0u8; 64];
        scope[..32].copy_from_slice(&fixed::<32>(&self.program)?);
        scope[32..].copy_from_slice(&fixed::<32>(&self.instance)?);
        let mut points: Vec<Point> = Vec::with_capacity(1 + self.updates.len());
        let mut identity = None;
        for row in std::iter::once(&self.start).chain(&self.updates) {
            let state = fixed(&row.state)?;
            let cfg = validate(&state)?;
            let immutable = (
                cfg.dregg_mint,
                cfg.col_dispute_program_id,
                cfg.dregg_decimals,
                cfg.bump,
            );
            if *identity.get_or_insert(immutable) != immutable {
                return Err("update changed immutable config fields".into());
            }
            if row.slot > self.through {
                return Err("history extends past observation".into());
            }
            let slot = row.slot.to_le_bytes();
            let index = row.index.to_le_bytes();
            let cursor = match points.last() {
                None => match row.cursor.as_deref() {
                    Some(value) => fixed(value)?,
                    None => hash(b"origin", &[&scope, &slot, &index, &state]),
                },
                Some(prev) => {
                    if row.cursor.is_some()
                        || prev.index.checked_add(1) != Some(row.index)
                        || row.slot < prev.slot
                    {
                        return Err("missing, reordered or re-anchored update".into());
                    }
                    hash(
                        b"update",
                        &[&scope, &prev.cursor, &prev.state, &slot, &index, &state],
                    )
                }
            };
            points.push(Point {
                slot: row.slot,
                index: row.index,
                state,
                cursor,
                window: cfg.challenge_window_slots,
            });
        }
        Ok(History {
            scope,
            points,
            through: self.through,
        })
    }
}

/// Local fixed-horizon reduction. Never accept a peer's scalar in lieu of replay.
#[derive(Debug, PartialEq, Eq)]
pub struct Reduction {
    pins: Pins,
    first: u64,
    through: u64,
    horizon: u64,
    minimum: u64,
}

impl Reduction {
    pub fn join(self, right: Self) -> Result<Self> {
        if self.horizon != right.horizon
            || self.through != right.first
            || self.pins[1] != right.pins[0]
        {
            return Err("disconnected policy reductions".into());
        }
        let [start, _] = self.pins;
        let [_, end] = right.pins;
        Ok(Self {
            pins: [start, end],
            first: self.first,
            through: right.through,
            horizon: self.horizon,
            minimum: self.minimum.min(right.minimum),
        })
    }

    pub fn cutoff(&self) -> Option<u64> {
        (self.through == self.horizon && self.first <= self.horizon.saturating_sub(COURT))
            .then_some(self.minimum)
    }
}

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Decision {
    pub through: u64,
    pub index: u64,
    pub window: u64,
    pub latest_open: Option<u64>,
    pub deadline: Option<u64>,
    pub cutoff: Option<u64>,
    pub watermark: Option<u64>,
    pub live: Option<bool>,
}

impl History {
    pub fn seals(&self) -> impl ExactSizeIterator<Item = ([u8; 32], u64, u64, u64)> + '_ {
        self.points
            .iter()
            .map(|p| (p.seal(&self.scope, p.slot), p.slot, p.index, p.window))
    }

    /// A resumed reader receives just the suffix plus its prior cursor. The
    /// receiver keeps both pins independently of this retransmitted document.
    pub fn document(&self) -> Document {
        let row = |p: &Point| Row {
            slot: p.slot,
            index: p.index,
            state: hex::encode(p.state),
            cursor: None,
        };
        let mut start = row(&self.points[0]);
        start.cursor = Some(hex::encode(self.points[0].cursor));
        Document {
            program: hex::encode(&self.scope[..32]),
            instance: hex::encode(&self.scope[32..]),
            start,
            updates: self.points[1..].iter().map(row).collect(),
            through: self.through,
        }
    }

    fn end(&self) -> &Point {
        self.points.last().expect("checked start")
    }

    pub fn pins(&self) -> Pins {
        [
            self.points[0].pin(&self.scope, self.points[0].slot),
            self.end().pin(&self.scope, self.through),
        ]
    }

    pub fn same_state(&self, other: &Self) -> bool {
        self.end().state == other.end().state
    }

    pub fn split(&self, index: u64) -> Result<(Self, Self)> {
        let pivot = self
            .points
            .binary_search_by_key(&index, |p| p.index)
            .map_err(|_| "split outside segment")?;
        let left = Self {
            scope: self.scope,
            points: self.points[..=pivot].to_vec(),
            through: self.points[pivot].slot,
        };
        let right = Self {
            scope: self.scope,
            points: self.points[pivot..].to_vec(),
            through: self.through,
        };
        Ok((left, right))
    }

    pub fn join(mut self, right: Self) -> Result<Self> {
        if self.pins()[1] != right.pins()[0] {
            return Err("disconnected policy segments".into());
        }
        self.points.extend(right.points.into_iter().skip(1));
        self.through = right.through;
        Ok(self)
    }

    // Both policies may apply in the update slot, including same-slot bursts.
    pub fn spans(&self) -> impl DoubleEndedIterator<Item = (u64, u64, u64)> + '_ {
        self.points.iter().enumerate().map(|(i, p)| {
            let last = self
                .points
                .get(i + 1)
                .map_or(self.through, |next| next.slot);
            (p.slot, last, p.window)
        })
    }

    pub fn reduce(&self, horizon: u64) -> Result<Reduction> {
        if self.through > horizon {
            return Err("history beyond reduction horizon".into());
        }
        let earliest = horizon.saturating_sub(COURT);
        let minimum = self
            .spans()
            .filter(|(_, b, _)| *b >= earliest)
            .map(|(a, _, w)| a.max(earliest).saturating_sub(w))
            .min()
            .unwrap_or(u64::MAX);
        Ok(Reduction {
            pins: self.pins(),
            first: self.points[0].slot,
            through: self.through,
            horizon,
            minimum,
        })
    }

    pub fn query(&self, issued: u64) -> Result<Decision> {
        let latest_open = self.spans().rev().find_map(|(a, b, w)| {
            let t = b.min(issued.saturating_add(w));
            (a <= t && issued <= t.saturating_add(SKEW)).then_some(t)
        });
        let cutoff = self.reduce(self.through)?.cutoff();
        if cutoff.is_some() && issued > self.through.saturating_add(SKEW) {
            return Err("future issue".into());
        }
        Ok(Decision {
            through: self.through,
            index: self.end().index,
            window: self.end().window,
            latest_open,
            deadline: latest_open.map(|t| t.saturating_add(COURT)),
            cutoff,
            watermark: cutoff.map(|n| self.through.min(n.saturating_add(RETAIN))),
            live: cutoff.map(|n| issued >= n),
        })
    }
}
