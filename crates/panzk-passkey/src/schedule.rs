//! The glue program's memory schedule, as `panzk-passkey-emit schedule` prints it from the
//! program's plan (`PanZk.Passkey.Shape.plan` in `lean/PanZk/Passkey/Program.lean`).
//!
//! The variable numbering here is read from that output, not restated: which variable a load
//! fills, which request variable holds each event's address, which response variable a load reads
//! from the memory trace, and the cells every call reads and writes.

use crate::statement::{Statement, le_words};

/// The shape line: `shape CDJLEN PREFIXLEN cdjCells pw nvars firstReq firstResp cellsUsed inputCells`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShapeInfo {
    pub cdj_len: usize,
    pub prefix_len: usize,
    pub cdj_cells: usize,
    pub pw: usize,
    pub nvars: usize,
    pub first_req: usize,
    pub first_resp: usize,
    pub cells_used: usize,
    pub input_cells: usize,
}

/// One memory event of the program, in program order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// `x := Load cell`, through request `q` and response `r`.
    Load { x: usize, q: usize, r: usize, cell: usize },
    /// `Store cell qv`, through request `q`.
    Store { q: usize, qv: usize, cell: usize },
    /// Coprocessor `f` reads `cell`; `q` holds its address.
    Read { f: usize, q: usize, cell: usize },
    /// Coprocessor `f` writes its output word `word` to `cell`; `q` holds its address.
    Write { f: usize, q: usize, cell: usize, word: usize },
}

impl Event {
    /// The request variable holding the event's address.
    pub fn request(&self) -> usize {
        match *self {
            Event::Load { q, .. } | Event::Store { q, .. } | Event::Read { q, .. } | Event::Write { q, .. } => q,
        }
    }

    pub fn cell(&self) -> usize {
        match *self {
            Event::Load { cell, .. } | Event::Store { cell, .. } | Event::Read { cell, .. } | Event::Write { cell, .. } => cell,
        }
    }
}

/// The `pub` line: the public variables of the program's input state, `Shape.vBase`, `vR 0`,
/// `vKC 0`, `vStored`, `vUV`, `vResult`, `vP 0` (the words of a multi-word one are consecutive).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PubVars {
    pub base: usize,
    pub rp_id_hash: usize,
    pub key_commitment: usize,
    pub stored: usize,
    pub require_uv: usize,
    pub result: usize,
    pub prefix: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    pub shape: ShapeInfo,
    pub vars: PubVars,
    pub events: Vec<Event>,
}

impl Schedule {
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut lines = text.lines().filter(|l| !l.trim().is_empty());
        let head: Vec<usize> = match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()) {
            Some(f) if f.first() == Some(&"shape") && f.len() == 10 => {
                f[1..].iter().map(|v| v.parse::<usize>().map_err(|e| e.to_string())).collect::<Result<_, _>>()?
            }
            _ => return Err("the first line must be `shape` with nine numbers".into()),
        };
        let shape = ShapeInfo {
            cdj_len: head[0],
            prefix_len: head[1],
            cdj_cells: head[2],
            pw: head[3],
            nvars: head[4],
            first_req: head[5],
            first_resp: head[6],
            cells_used: head[7],
            input_cells: head[8],
        };
        let vars: Vec<usize> = match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()) {
            Some(f) if f.first() == Some(&"pub") && f.len() == 8 => {
                f[1..].iter().map(|v| v.parse::<usize>().map_err(|e| e.to_string())).collect::<Result<_, _>>()?
            }
            _ => return Err("the second line must be `pub` with seven numbers".into()),
        };
        let vars = PubVars {
            base: vars[0],
            rp_id_hash: vars[1],
            key_commitment: vars[2],
            stored: vars[3],
            require_uv: vars[4],
            result: vars[5],
            prefix: vars[6],
        };
        let mut events = Vec::new();
        for line in lines {
            let f: Vec<&str> = line.split_whitespace().collect();
            let n = |i: usize| f.get(i).ok_or_else(|| format!("short line `{line}`"))?.parse::<usize>().map_err(|e| e.to_string());
            events.push(match f.first().copied() {
                Some("load") if f.len() == 5 => Event::Load { x: n(1)?, q: n(2)?, r: n(3)?, cell: n(4)? },
                Some("store") if f.len() == 4 => Event::Store { q: n(1)?, qv: n(2)?, cell: n(3)? },
                Some("read") if f.len() == 4 => Event::Read { f: n(1)?, q: n(2)?, cell: n(3)? },
                Some("write") if f.len() == 5 => Event::Write { f: n(1)?, q: n(2)?, cell: n(3)?, word: n(4)? },
                _ => return Err(format!("unrecognised line `{line}`")),
            });
        }
        let s = Schedule { shape, vars, events };
        s.check()?;
        Ok(s)
    }

    /// Structural checks: requests are numbered consecutively from `first_req`, responses from
    /// `first_resp`, every variable and cell is in range.
    fn check(&self) -> Result<(), String> {
        let sh = &self.shape;
        let mut resp = sh.first_resp;
        for (i, e) in self.events.iter().enumerate() {
            if e.request() != sh.first_req + i {
                return Err(format!("event {i} has request {}, expected {}", e.request(), sh.first_req + i));
            }
            if e.cell() >= sh.cells_used {
                return Err(format!("event {i} names cell {} of {}", e.cell(), sh.cells_used));
            }
            if let Event::Load { r, x, .. } = *e {
                if r != resp {
                    return Err(format!("event {i} has response {r}, expected {resp}"));
                }
                if x >= sh.first_req {
                    return Err(format!("event {i} loads into request or response variable {x}"));
                }
                resp += 1;
            }
            if let Event::Store { qv, .. } = *e
                && qv >= sh.first_req
            {
                return Err(format!("event {i} stores from request or response variable {qv}"));
            }
        }
        if sh.first_resp != sh.first_req + self.events.len() || resp != sh.nvars {
            return Err("the request and response counts do not match the shape".into());
        }
        Ok(())
    }

    /// The events of call `f` that read, in order.
    pub fn reads(&self, f: usize) -> Vec<(usize, Event)> {
        self.events.iter().copied().enumerate().filter(|(_, e)| matches!(e, Event::Read { f: g, .. } if *g == f)).collect()
    }

    /// The events of call `f` that write, in order.
    pub fn writes(&self, f: usize) -> Vec<(usize, Event)> {
        self.events.iter().copied().enumerate().filter(|(_, e)| matches!(e, Event::Write { f: g, .. } if *g == f)).collect()
    }
}

/// The coprocessor ids of `PanZk.Passkey.calls`.
pub const CALL_SHA_CDJ: usize = 0;
pub const CALL_SHA_MSG: usize = 1;
pub const CALL_SHA_KEY: usize = 2;
pub const CALL_P256: usize = 3;
pub const CALL_JSON: usize = 4;

/// The public words of the program's input state for `stmt`: `(variable, value)`.
pub(crate) fn public_words(sched: &Schedule, stmt: &Statement) -> Vec<(usize, u64)> {
    let v = sched.vars;
    let mut out = vec![(v.base, stmt.base), (v.stored, stmt.stored_sign_count as u64), (v.require_uv, stmt.require_uv as u64), (v.result, 0)];
    out.extend(le_words(&stmt.rp_id_hash(), 4).into_iter().enumerate().map(|(i, w)| (v.rp_id_hash + i, w)));
    out.extend(le_words(&stmt.key_commitment, 4).into_iter().enumerate().map(|(i, w)| (v.key_commitment + i, w)));
    out.extend(le_words(&stmt.prefix(), sched.shape.pw).into_iter().enumerate().map(|(i, w)| (v.prefix + i, w)));
    out
}
