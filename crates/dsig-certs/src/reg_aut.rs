//! Register automata over data words, with fresh-name guards (`Dsig.Automata.RegAut`).
//!
//! A run certificate is the list of moves taken (`checkRegAutRun`, sound by
//! `checkRegAutRun_sound`). The checker keeps the history as a strictly decreasing list of
//! the distinct data seen, so `globalMax` is a check of its head and `globalGap` a scan that
//! stops at the first smaller entry; both are exact on any totally ordered data domain, so the
//! mirror here is generic in the datum (`u64` counters, 256-bit nullifiers as big-endian
//! `[u8; 32]`).

/// `Dsig.Automata.Guard`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Guard {
    Any,
    /// The datum equals register `r`.
    Equal(usize),
    /// The datum is in no register.
    LocalFresh,
    /// The datum exceeds every datum seen so far.
    GlobalMax,
    /// The datum was never seen before.
    GlobalGap,
}

/// `Dsig.Automata.Move`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Move {
    pub target: usize,
    pub guard: Guard,
    pub write: Option<usize>,
}

/// `Dsig.Automata.RegAut Sym k` with `Sym = usize`.
#[derive(Clone, Debug)]
pub struct RegAut {
    pub registers: usize,
    pub initial: usize,
    pub finals: Vec<usize>,
    /// `(state, letter, move)`: `moves q c` is every entry with that state and letter, in order.
    pub moves: Vec<(usize, usize, Move)>,
}

impl RegAut {
    pub fn moves_from(&self, q: usize, c: usize) -> impl Iterator<Item = &Move> {
        self.moves.iter().filter(move |(p, x, _)| *p == q && *x == c).map(|(_, _, m)| m)
    }

    pub fn is_final(&self, q: usize) -> bool {
        self.finals.contains(&q)
    }
}

/// Mirrors the private `insertSeen`: insert into a strictly decreasing list, without duplicates.
pub fn insert_seen<D: Ord + Clone>(d: &D, seen: &[D]) -> Vec<D> {
    let pos = seen.iter().position(|x| d >= x).unwrap_or(seen.len());
    let mut out = seen.to_vec();
    if out.get(pos) != Some(d) {
        out.insert(pos, d.clone());
    }
    out
}

/// Mirrors the private `freshGap`.
pub fn fresh_gap<D: Ord>(d: &D, seen: &[D]) -> bool {
    for x in seen {
        if x < d {
            return true;
        }
        if x == d {
            return false;
        }
    }
    true
}

/// Mirrors the private `okGuard`.
pub fn ok_guard<D: Ord>(rs: &[Option<D>], seen: &[D], d: &D, g: Guard) -> bool {
    match g {
        Guard::Any => true,
        Guard::Equal(r) => rs.get(r).is_some_and(|v| v.as_ref() == Some(d)),
        Guard::LocalFresh => rs.iter().all(|v| v.as_ref() != Some(d)),
        Guard::GlobalMax => seen.first().is_none_or(|h| h < d),
        Guard::GlobalGap => fresh_gap(d, seen),
    }
}

fn valid_move(a: &RegAut, m: &Move) -> bool {
    m.write.is_none_or(|r| r < a.registers) && !matches!(m.guard, Guard::Equal(r) if r >= a.registers)
}

/// Mirrors `Dsig.Automata.checkRegAutRun` (`regRows` from the initial state, empty registers,
/// empty history).
pub fn check_reg_aut_run<D: Ord + Clone>(a: &RegAut, w: &[(usize, D)], trace: &[Move]) -> bool {
    if w.len() != trace.len() {
        return false;
    }
    let mut q = a.initial;
    let mut rs: Vec<Option<D>> = vec![None; a.registers];
    let mut seen: Vec<D> = Vec::new();
    for ((c, d), m) in w.iter().zip(trace) {
        if !valid_move(a, m) || !a.moves_from(q, *c).any(|x| x == m) || !ok_guard(&rs, &seen, d, m.guard) {
            return false;
        }
        if let Some(r) = m.write {
            rs[r] = Some(d.clone());
        }
        seen = insert_seen(d, &seen);
        q = m.target;
    }
    a.is_final(q)
}

/// A run certificate for `w`, found by depth-first search over the nondeterministic moves, or
/// `None` when `w` has no accepting run.
pub fn synthesize<D: Ord + Clone>(a: &RegAut, w: &[(usize, D)]) -> Option<Vec<Move>> {
    fn go<D: Ord + Clone>(a: &RegAut, w: &[(usize, D)], q: usize, rs: &[Option<D>], seen: &[D], out: &mut Vec<Move>) -> bool {
        let Some(((c, d), rest)) = w.split_first() else { return a.is_final(q) };
        for m in a.moves_from(q, *c) {
            if !valid_move(a, m) || !ok_guard(rs, seen, d, m.guard) {
                continue;
            }
            let mut rs2 = rs.to_vec();
            if let Some(r) = m.write {
                rs2[r] = Some(d.clone());
            }
            out.push(*m);
            if go(a, rest, m.target, &rs2, &insert_seen(d, seen), out) {
                return true;
            }
            out.pop();
        }
        false
    }
    let mut out = Vec::with_capacity(w.len());
    go(a, w, a.initial, &vec![None; a.registers], &[], &mut out).then_some(out)
}

/// One-state, one-register automaton whose only move requires a never-seen datum: it accepts
/// exactly the data words with pairwise distinct data (nullifier uniqueness).
pub fn distinct_data() -> RegAut {
    RegAut {
        registers: 1,
        initial: 0,
        finals: vec![0],
        moves: vec![(0, 0, Move { target: 0, guard: Guard::GlobalGap, write: Some(0) })],
    }
}

/// Accepts exactly the strictly increasing data words (monotone session counters).
pub fn strictly_increasing() -> RegAut {
    RegAut {
        registers: 1,
        initial: 0,
        finals: vec![0],
        moves: vec![(0, 0, Move { target: 0, guard: Guard::GlobalMax, write: Some(0) })],
    }
}

/// Session protocol over letters `0 = open`, `1 = use`, `2 = close`: `open` binds a session id
/// that was never used before to register 0, `use` must present the bound id, `close` must
/// present it and returns to idle. Sessions never reuse an id.
pub fn session_protocol() -> RegAut {
    let m = |target, guard, write| Move { target, guard, write };
    RegAut {
        registers: 1,
        initial: 0,
        finals: vec![0],
        moves: vec![
            (0, 0, m(1, Guard::GlobalGap, Some(0))),
            (1, 1, m(1, Guard::Equal(0), None)),
            (1, 2, m(0, Guard::Equal(0), None)),
        ],
    }
}
