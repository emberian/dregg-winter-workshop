//! Byte regexes to ε-free NFAs (Glushkov position automata) over a computed byte-class
//! alphabet, for [`crate::nfa_absence`].
//!
//! Syntax (Python `re` bytes semantics): literals, `.`, `[...]` / `[^...]` with ranges, `\d \w \s \xHH` and escaped
//! metacharacters, grouping, `|`, `* + ?`, `{m}`, `{m,}`, `{m,n}`. [`compile_search`] builds the
//! automaton of "some substring matches": state 0 loops on every class and accepting states
//! are sticky, so `w ∉ L` is exactly "no substring of `w` matches".
//!
//! The NFA has one state per pattern position plus one; determinising it can need
//! exponentially many states (e.g. `(a|b)*a(a|b){k}`), which the absence proof never builds.

use crate::nfa_absence::Nfa;

#[derive(Clone, Debug)]
enum Ast {
    Empty,
    Set(Box<[bool; 256]>),
    Cat(Vec<Ast>),
    Alt(Vec<Ast>),
    Star(Box<Ast>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegexError {
    Unexpected(usize),
    UnclosedGroup,
    UnclosedClass,
    BadEscape(usize),
    BadRepeat(usize),
    TooLarge,
}

const MAX_POSITIONS: usize = 1500;

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

fn set_of(f: impl Fn(u8) -> bool) -> Ast {
    let mut s = [false; 256];
    for b in 0..=255u8 {
        s[b as usize] = f(b);
    }
    Ast::Set(Box::new(s))
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.get(self.i).copied()
    }

    fn alt(&mut self) -> Result<Ast, RegexError> {
        let mut arms = vec![self.cat()?];
        while self.peek() == Some(b'|') {
            self.i += 1;
            arms.push(self.cat()?);
        }
        Ok(if arms.len() == 1 { arms.pop().expect("one arm") } else { Ast::Alt(arms) })
    }

    fn cat(&mut self) -> Result<Ast, RegexError> {
        let mut xs = Vec::new();
        while let Some(c) = self.peek() {
            if c == b'|' || c == b')' {
                break;
            }
            xs.push(self.repeat()?);
        }
        Ok(match xs.len() {
            0 => Ast::Empty,
            1 => xs.pop().expect("one"),
            _ => Ast::Cat(xs),
        })
    }

    fn number(&mut self) -> Option<usize> {
        let start = self.i;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.i += 1;
        }
        std::str::from_utf8(&self.s[start..self.i]).ok()?.parse().ok()
    }

    fn repeat(&mut self) -> Result<Ast, RegexError> {
        let mut a = self.atom()?;
        loop {
            match self.peek() {
                Some(b'*') => {
                    self.i += 1;
                    a = Ast::Star(Box::new(a));
                }
                Some(b'+') => {
                    self.i += 1;
                    a = Ast::Cat(vec![a.clone(), Ast::Star(Box::new(a))]);
                }
                Some(b'?') => {
                    self.i += 1;
                    a = Ast::Alt(vec![a, Ast::Empty]);
                }
                Some(b'{') => {
                    let at = self.i;
                    self.i += 1;
                    let m = self.number().ok_or(RegexError::BadRepeat(at))?;
                    let n = if self.peek() == Some(b',') {
                        self.i += 1;
                        if self.peek() == Some(b'}') { None } else { Some(self.number().ok_or(RegexError::BadRepeat(at))?) }
                    } else {
                        Some(m)
                    };
                    if self.peek() != Some(b'}') || n.is_some_and(|n| n < m) || m.max(n.unwrap_or(0)) > MAX_POSITIONS {
                        return Err(RegexError::BadRepeat(at));
                    }
                    self.i += 1;
                    let mut parts: Vec<Ast> = (0..m).map(|_| a.clone()).collect();
                    match n {
                        None => parts.push(Ast::Star(Box::new(a.clone()))),
                        Some(n) => parts.extend((m..n).map(|_| Ast::Alt(vec![a.clone(), Ast::Empty]))),
                    }
                    a = Ast::Cat(parts);
                }
                _ => return Ok(a),
            }
        }
    }

    fn escape(&mut self) -> Result<[bool; 256], RegexError> {
        let at = self.i;
        let c = self.peek().ok_or(RegexError::BadEscape(at))?;
        self.i += 1;
        let mut s = [false; 256];
        let mut mark = |f: &dyn Fn(u8) -> bool| {
            for b in 0..=255u8 {
                s[b as usize] = f(b);
            }
        };
        match c {
            b'd' => mark(&|b| b.is_ascii_digit()),
            b'w' => mark(&|b| b.is_ascii_alphanumeric() || b == b'_'),
            b's' => mark(&|b| b" \t\n\r\x0b\x0c".contains(&b)),
            b'n' => mark(&|b| b == b'\n'),
            b't' => mark(&|b| b == b'\t'),
            b'x' => {
                let h = self.s.get(self.i..self.i + 2).ok_or(RegexError::BadEscape(at))?;
                let v = u8::from_str_radix(std::str::from_utf8(h).map_err(|_| RegexError::BadEscape(at))?, 16)
                    .map_err(|_| RegexError::BadEscape(at))?;
                self.i += 2;
                mark(&|b| b == v);
            }
            c if c.is_ascii_punctuation() => mark(&|b| b == c),
            _ => return Err(RegexError::BadEscape(at)),
        }
        Ok(s)
    }

    fn class(&mut self) -> Result<Ast, RegexError> {
        let neg = self.peek() == Some(b'^');
        if neg {
            self.i += 1;
        }
        let mut s = [false; 256];
        let mut first = true;
        loop {
            let c = self.peek().ok_or(RegexError::UnclosedClass)?;
            if c == b']' && !first {
                self.i += 1;
                break;
            }
            first = false;
            self.i += 1;
            let lo = if c == b'\\' {
                let e = self.escape()?;
                let single: Vec<u8> = (0..=255u8).filter(|&b| e[b as usize]).collect();
                if single.len() != 1 {
                    s.iter_mut().zip(e.iter()).for_each(|(a, b)| *a |= *b);
                    continue;
                }
                single[0]
            } else {
                c
            };
            if self.peek() == Some(b'-') && self.s.get(self.i + 1).is_some_and(|&d| d != b']') {
                self.i += 1;
                let hi = self.peek().ok_or(RegexError::UnclosedClass)?;
                self.i += 1;
                if hi < lo {
                    return Err(RegexError::Unexpected(self.i));
                }
                (lo..=hi).for_each(|b| s[b as usize] = true);
            } else {
                s[lo as usize] = true;
            }
        }
        if neg {
            s.iter_mut().for_each(|x| *x = !*x);
        }
        Ok(Ast::Set(Box::new(s)))
    }

    fn atom(&mut self) -> Result<Ast, RegexError> {
        let at = self.i;
        let c = self.peek().ok_or(RegexError::Unexpected(at))?;
        self.i += 1;
        match c {
            b'(' => {
                let a = self.alt()?;
                if self.peek() != Some(b')') {
                    return Err(RegexError::UnclosedGroup);
                }
                self.i += 1;
                Ok(a)
            }
            b'[' => self.class(),
            b'.' => Ok(set_of(|b| b != b'\n')),
            b'\\' => Ok(Ast::Set(Box::new(self.escape()?))),
            b'*' | b'+' | b'?' | b'{' | b')' | b'|' => Err(RegexError::Unexpected(at)),
            c => Ok(set_of(|b| b == c)),
        }
    }
}

/// Glushkov sets of one sub-expression.
struct Glu {
    nullable: bool,
    first: Vec<usize>,
    last: Vec<usize>,
}

fn glushkov(a: &Ast, sets: &mut Vec<[bool; 256]>, follow: &mut Vec<Vec<usize>>) -> Glu {
    match a {
        Ast::Empty => Glu { nullable: true, first: vec![], last: vec![] },
        Ast::Set(s) => {
            sets.push(**s);
            follow.push(Vec::new());
            let p = sets.len() - 1;
            Glu { nullable: false, first: vec![p], last: vec![p] }
        }
        Ast::Alt(xs) => {
            let mut g = Glu { nullable: false, first: vec![], last: vec![] };
            for x in xs {
                let h = glushkov(x, sets, follow);
                g.nullable |= h.nullable;
                g.first.extend(h.first);
                g.last.extend(h.last);
            }
            g
        }
        Ast::Cat(xs) => {
            let mut g = Glu { nullable: true, first: vec![], last: vec![] };
            for x in xs {
                let h = glushkov(x, sets, follow);
                for &l in &g.last {
                    follow[l].extend(&h.first);
                }
                if g.nullable {
                    g.first.extend(&h.first);
                }
                g.last = if h.nullable { g.last.iter().chain(&h.last).copied().collect() } else { h.last };
                g.nullable &= h.nullable;
            }
            g
        }
        Ast::Star(x) => {
            let h = glushkov(x, sets, follow);
            for &l in &h.last {
                follow[l].extend(&h.first);
            }
            Glu { nullable: true, first: h.first, last: h.last }
        }
    }
}

/// A partition of the 256 byte values into the alphabet of a compiled regex.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByteClasses {
    class: [u8; 256],
    count: usize,
}

impl ByteClasses {
    pub fn count(&self) -> usize {
        self.count
    }

    pub fn of(&self, b: u8) -> usize {
        self.class[b as usize] as usize
    }

    pub fn classify(&self, doc: &[u8]) -> Vec<usize> {
        doc.iter().map(|&b| self.of(b)).collect()
    }
}

/// The search automaton of `pattern` and its byte classes.
pub fn compile_search(pattern: &str) -> Result<(Nfa, ByteClasses), RegexError> {
    let mut p = Parser { s: pattern.as_bytes(), i: 0 };
    let ast = p.alt()?;
    if p.i != p.s.len() {
        return Err(RegexError::Unexpected(p.i));
    }
    let (mut sets, mut follow) = (Vec::new(), Vec::new());
    let g = glushkov(&ast, &mut sets, &mut follow);
    if sets.len() > MAX_POSITIONS {
        return Err(RegexError::TooLarge);
    }
    // Byte classes: bytes with the same membership signature across all positions.
    let mut sig_ids: Vec<Vec<bool>> = Vec::new();
    let mut class = [0u8; 256];
    for b in 0..256 {
        let sig: Vec<bool> = sets.iter().map(|s| s[b]).collect();
        let id = sig_ids.iter().position(|x| *x == sig).unwrap_or_else(|| {
            sig_ids.push(sig.clone());
            sig_ids.len() - 1
        });
        if id > 255 {
            return Err(RegexError::TooLarge);
        }
        class[b] = id as u8;
    }
    let count = sig_ids.len();
    let rep: Vec<usize> = (0..count).map(|c| (0..256).find(|&b| class[b] as usize == c).expect("class member")).collect();
    let n = sets.len() + 1;
    let accepting = |q: usize| if q == 0 { g.nullable } else { g.last.contains(&(q - 1)) };
    let edge = |q: usize, x: usize, r: usize| {
        if accepting(q) {
            return r == q;
        }
        let into = r >= 1 && sets[r - 1][rep[x]];
        (q == 0 && r == 0) || (into && if q == 0 { g.first.contains(&(r - 1)) } else { follow[q - 1].contains(&(r - 1)) })
    };
    Ok((Nfa::new(n, count, |q| q == 0, accepting, edge), ByteClasses { class, count }))
}
