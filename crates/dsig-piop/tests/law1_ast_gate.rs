//! The Law #1 tripwire: no crate under `crates/` hand-constructs constraints in Rust.
//!
//! Type privacy in `dsig_piop::ir` is the enforcement (no IR value exists that did not come
//! from a pinned descriptor); this scanner is the CI tripwire for the ways around it. Rules see
//! code with comments and string literals lexed out, so prose and test data do not trip code
//! rules and code does not hide in strings.
//!
//! Most rules look at the SHAPE of types and code, not at names, so renaming a builder does not
//! get it past the gate (`shape_teeth_bite_where_names_do_not` plants builders with innocuous
//! names that the old name-only rules accepted). A small item parser over the token stream finds:
//! * `recursive-expression-type`: an enum (or struct) recursive through its own type, directly or
//!   through other items of the file, with a sum/product-shaped node (two recursive children, or a
//!   vector of them), a scalar leaf (an integer, a field element, or a generic parameter bounded
//!   by an arithmetic trait), and either a second such node or a scalar-times-child node;
//! * `index-arena-expression-type`: an enum with a two-index node and a field-element leaf;
//! * `sparse-row-type`: a struct with three sparse linear forms (`Vec<(index, F)>`,
//!   `BTreeMap<index, F>`, or a struct or alias holding one), or a tuple `(L, L, L)` / array
//!   `[L; 3]` of them anywhere in a type: an R1CS row;
//! * `returns-constraint-value` / `mutates-constraint-value`: a function returning such a type,
//!   a raw A/B/C row tuple, or any type holding one (propagated to a fixpoint through fields, per
//!   crate and through `use`), or taking one by `&mut` (including `&mut self` in its `impl`);
//! * `gate-polynomial-fn` / `gate-polynomial-closure`: a function from a field-element row to a
//!   field element, or a closure, whose body multiplies two fixed positions `w[i] * w[j]`;
//! * `ir-constructed-outside-loader` also through `use ..::ir::X as Y` and `type Y = X`;
//! * `descriptor-dcbor-built-in-rust`: a dCBOR value built (not matched) in a file that loads
//!   descriptors.
//!
//! The name rules of the earlier gate (AST words in type names, builder verbs, polynomial
//! names), descriptor text, pins and `transmute` rules remain.
//!
//! Exemptions are explicit lists (no globs; every entry must exist and must actually need its
//! exemption, so adding one is a visible, tested diff):
//! * [`IR_HOME`]: the IR and its loader, the only place IR types are defined and constructed.
//!   It is held to stricter rules instead: private fields, no public constructors, no
//!   `Default`/`Clone`/`From` builders.
//! * [`AUTHORING_ALLOWLIST`]: files that evaluate fixed polynomials as part of a generic
//!   protocol (the descriptor interpreters, the FIPS 202 `Keccak-f[1600]` coprocessor, the LogUp
//!   GKR layer, ring switching) and the pinned R1CS-tape loader. Exempt only from the authoring
//!   rules.
//! * [`ENGINE_TEST_FIXTURES`]: generic engines whose `#[cfg(test)]` modules check random
//!   relations against brute force; only lines inside those modules are exempt.
//! * [`VALUE_TYPES`]: exact `(file, type)` pairs of generic value trees (the dCBOR value).
//! * [`FFI_TRANSMUTE_ALLOWLIST`]: the raw Vulkan dynamic loader, whose `dlsym` ABI requires
//!   converting a data pointer to the function-pointer type named by the Vulkan registry. It is
//!   exempt only from the `transmute` rule, not from descriptor-pin or IR-construction checks.
//!
//! [`OPEN_MOVES`] is not an exemption: it names the files that still author relations in Rust
//! (`notes/law1-inventory.md`), which `open_moves_are_still_open` reports and checks are still
//! open.
//!
//! Known blind spot: a relation that exists only as specialized prover arithmetic, with no
//! expression, row or closure value (the GF(2) wiring sumcheck of `dsig-agg/src/wiring.rs`,
//! inventory M17), has no shape to find. It is tracked in the inventory only.

use std::path::{Path, PathBuf};

/// Where IR types live. Relative to `crates/`.
const IR_HOME: &[&str] = &["dsig-piop/src/ir.rs", "dsig-piop/src/ir/loader.rs", "dsig-piop/src/ir/loader/tests.rs"];

/// Files allowed to contain fixed constraint polynomials, with the reason. Relative to `crates/`.
const AUTHORING_ALLOWLIST: &[(&str, &str)] = &[
    ("dsig-dark-coord/src/tape_loader.rs", "pinned loader of the Lean-emitted R1CS tape: builds rows only from the pinned bytes"),
    ("dsig-keccak-gkr/src/layers.rs", "fixed FIPS 202 Keccak-f[1600] round layers of the GKR coprocessor"),
    ("dsig-piop/src/logup.rs", "fixed fractional-sum layer (p0 q1 + p1 q0, q0 q1) of the generic LogUp GKR argument"),
    ("dsig-piop/src/protocol.rs", "descriptor interpreter: batches descriptor gates, authors none"),
    ("dsig-piop/src/zk.rs", "descriptor interpreter (zero-knowledge path): evaluates the loaded descriptor's bus terms"),
    ("dsig-ring-switch/src/prover.rs", "fixed relation of the ring-switching protocol"),
];

/// Files whose `#[cfg(test)]` modules may hold relations as test data for a generic engine
/// (random relations checked against brute force; no verifier accepts them). Code outside
/// those modules is scanned normally. Relative to `crates/`.
const ENGINE_TEST_FIXTURES: &[(&str, &str)] = &[
    ("dsig-binfield/src/ext.rs", "binary-field product sumcheck self-tests"),
    ("dsig-field/src/sumcheck.rs", "multivariate sumcheck self-tests"),
    ("dsig-piop/src/sumcheck.rs", "PIOP sumcheck self-tests"),
];

/// Generic value types that have the shape of an expression tree without its meaning, as exact
/// `(file, type)` pairs.
const VALUE_TYPES: &[(&str, &str, &str)] = &[
    ("dsig-field/src/dcbor.rs", "Cbor", "dCBOR codec value: maps and arrays of values"),
    ("dsig-piop/src/dcbor.rs", "Cbor", "dCBOR codec value: maps and arrays of values"),
];

/// Law #1 violations not yet moved to Lean: Rust files that author a relation, by
/// `notes/law1-inventory.md` row. These are not exemptions: the files are scanned, their
/// authoring violations are reported by `open_moves_are_still_open`, and every other rule
/// applies to them in full. An entry is deleted when its move lands; the gate fails on an entry
/// whose file no longer violates. Relative to `crates/`.
const OPEN_MOVES: &[(&str, &str)] = &[
    ("dsig-dark-coord/src/dark_dispatch.rs", "M5, M6: dispatch local and balance relations"),
    ("dsig-dark-coord/src/dark_fba.rs", "M4: batch-auction clearing relation"),
    ("dsig-dark-coord/src/gadgets.rs", "M3: bit, boolean, is-zero and range gadgets"),
    ("dsig-dark-coord/src/proof.rs", "M1, M2: R1CS row builder, Poseidon2 and seal rows"),
    ("dsig-hypergraph/examples/bench.rs", "M16: bench circuits"),
    ("dsig-hypergraph/src/catena_lowering.rs", "M9: Catena lowering gadgets"),
    ("dsig-hypergraph/src/chained_training.rs", "M14: training link circuit"),
    ("dsig-hypergraph/src/cospan_hexpr.rs", "M10: hexpr front end"),
    ("dsig-hypergraph/src/open_hypergraph.rs", "M7: hypergraph circuit IR and builder"),
    ("dsig-hypergraph/src/optic_adjoint.rs", "M8: reverse-mode adjoint circuit"),
    ("dsig-hypergraph/src/pancake_catena_weld.rs", "M11: Pancake/RVSDG region lowering"),
    ("dsig-hypergraph/src/reverse_ad_grad.rs", "M13: SGD step circuit"),
    ("dsig-hypergraph/src/slotted_egraph.rs", "M15: e-graph extraction to a circuit"),
    ("dsig-hypergraph/src/ternary_bonsai.rs", "M12: Hadamard and trit circuits"),
    ("dsig-hypergraph/tests/chained_training.rs", "M16: test circuits"),
    ("dsig-hypergraph/tests/common/mod.rs", "M16: test circuits"),
];

/// Rules about authoring relations. Only these are covered by [`AUTHORING_ALLOWLIST`],
/// [`ENGINE_TEST_FIXTURES`] and [`OPEN_MOVES`].
const AUTHORING_RULES: &[&str] = &[
    "ast-type-outside-ir",
    "constraint-builder-fn",
    "hand-written-constraint-polynomial",
    "recursive-expression-type",
    "index-arena-expression-type",
    "sparse-row-type",
    "returns-constraint-value",
    "mutates-constraint-value",
    "gate-polynomial-fn",
    "gate-polynomial-closure",
];

/// Files whose platform ABI requires converting dynamic symbols to function pointers.
const FFI_TRANSMUTE_ALLOWLIST: &[(&str, &str)] = &[(
    "dsig-vulkan/src/ffi.rs",
    "POSIX dlsym returns a data pointer; vkGetInstanceProcAddr must be converted to its registry-declared function-pointer type",
)];

/// This file: it holds planted violations as test data.
const SELF: &str = "dsig-piop/tests/law1_ast_gate.rs";

const AST_WORDS: &[&str] =
    &["Expr", "Expression", "Gate", "Gates", "Constraint", "Constraints", "Lookup", "Lookups", "Bus", "Buses", "Air", "Polynomial"];
const BUILD_VERBS: &[&str] = &["add", "push", "build", "make", "new", "emit", "define", "declare", "register"];
const BUILD_NOUNS: &[&str] = &["gate", "gates", "constraint", "constraints", "lookup", "lookups", "bus", "expr", "air"];
const POLY_NAME_WORDS: &[&str] = &["gate", "gates", "constraint", "constraints", "composite", "transition", "vanishing", "air"];
const POLY_DOC_WORDS: &[&str] = &["composite", "constraint", "gate polynomial", "transition polynomial", "vanish"];
const DESCRIPTOR_KEYS: &[&str] =
    &["poly_gates", "logup_pulls", "linmem_buses", "before_bounds", "keccak_gkr_calls", "source_tuple", "target_tuple"];
const DESCRIPTOR_OPS: &[&str] = &["[\"col\",", "[\"const\",", "[\"add\",", "[\"mul\",", "[\"sub\",", "[\"neg\",", "[\"pow\","];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    pub path: String,
    pub line: usize,
    pub rule: &'static str,
}

#[derive(Default, Debug)]
struct Line {
    code: String,
    strs: Vec<String>,
    doc: String,
}

/// Split source into per-line code (literals replaced by `""`), string contents (at the line
/// the literal starts) and comment text.
fn lex(src: &str) -> Vec<Line> {
    let b: Vec<char> = src.chars().collect();
    let mut lines = vec![Line::default()];
    let mut i = 0;
    let at = |k: usize| b.get(k).copied().unwrap_or('\0');
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    while i < b.len() {
        let c = b[i];
        let last = lines.len() - 1;
        if c == '\n' {
            lines.push(Line::default());
            i += 1;
        } else if c == '/' && at(i + 1) == '/' {
            while i < b.len() && b[i] != '\n' {
                lines[last].doc.push(b[i]);
                i += 1;
            }
        } else if c == '/' && at(i + 1) == '*' {
            let mut depth = 0;
            loop {
                if i >= b.len() {
                    break;
                }
                if b[i] == '/' && at(i + 1) == '*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == '*' && at(i + 1) == '/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if b[i] == '\n' {
                        lines.push(Line::default());
                    } else {
                        let l = lines.len() - 1;
                        lines[l].doc.push(b[i]);
                    }
                    i += 1;
                }
            }
        } else if (c == 'r' || (c == 'b' && at(i + 1) == 'r')) && (i == 0 || !ident(b[i - 1])) && {
            let mut k = i + if c == 'b' { 2 } else { 1 };
            while at(k) == '#' {
                k += 1;
            }
            at(k) == '"'
        } {
            let mut k = i + if c == 'b' { 2 } else { 1 };
            let mut hashes = 0;
            while at(k) == '#' {
                hashes += 1;
                k += 1;
            }
            k += 1;
            let mut content = String::new();
            while k < b.len() && !(b[k] == '"' && (1..=hashes).all(|h| at(k + h) == '#')) {
                if b[k] == '\n' {
                    lines.push(Line::default());
                }
                content.push(b[k]);
                k += 1;
            }
            lines[last].strs.push(content);
            lines[last].code.push_str("\"\"");
            i = k + 1 + hashes;
        } else if c == '"' {
            let mut k = i + 1;
            let mut content = String::new();
            while k < b.len() && b[k] != '"' {
                if b[k] == '\\' {
                    content.push(b[k]);
                    k += 1;
                }
                if b[k] == '\n' {
                    lines.push(Line::default());
                }
                content.push(b[k]);
                k += 1;
            }
            lines[last].strs.push(content);
            lines[last].code.push_str("\"\"");
            i = k + 1;
        } else if c == '\'' && at(i + 1) == '\\' {
            let mut k = i + 2;
            while k < b.len() && b[k] != '\'' {
                k += 1;
            }
            lines[last].code.push_str("' '");
            i = k + 1;
        } else if c == '\'' && at(i + 2) == '\'' {
            lines[last].code.push_str("' '");
            i += 3;
        } else {
            lines[last].code.push(c);
            i += 1;
        }
    }
    lines
}

fn words_of(code: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start = None;
    for (k, c) in code.char_indices().chain([(code.len(), ' ')]) {
        let w = c.is_alphanumeric() || c == '_';
        match (w, start) {
            (true, None) => start = Some(k),
            (false, Some(s)) => {
                out.push((s, &code[s..k]));
                start = None;
            }
            _ => {}
        }
    }
    out
}

fn camel_words(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for c in name.chars() {
        if c.is_uppercase() || out.is_empty() {
            out.push(String::new());
        }
        out.last_mut().unwrap().push(c);
    }
    out
}

/// The `pub struct` names of the IR home files.
fn ir_types(files: &[(String, String)]) -> Vec<String> {
    let mut out = Vec::new();
    for (path, text) in files {
        if IR_HOME.contains(&path.as_str()) {
            for line in lex(text) {
                let w = words_of(&line.code);
                for k in 1..w.len() {
                    if w[k - 1].1 == "struct" && k >= 2 && w[k - 2].1 == "pub" {
                        out.push(w[k].1.to_string());
                    }
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The text from `->` to the body of the fn whose signature starts at `lines[at]`.
fn return_type(lines: &[Line], at: usize) -> Option<String> {
    let mut sig = String::new();
    for l in &lines[at..lines.len().min(at + 12)] {
        sig.push_str(&l.code);
        sig.push(' ');
        if l.code.contains('{') || l.code.contains(';') {
            break;
        }
    }
    let head = &sig[..sig.find(['{', ';']).unwrap_or(sig.len())];
    let after = &sig[head.rfind("->")? + 2..];
    let end = [after.find('{'), after.find(';'), after.find(" where ")].into_iter().flatten().min().unwrap_or(after.len());
    Some(after[..end].trim().to_string())
}

fn preceding_doc(lines: &[Line], at: usize) -> String {
    let mut doc = String::new();
    let mut k = at;
    while k > 0 {
        k -= 1;
        let code = lines[k].code.trim();
        if (code.is_empty() && !lines[k].doc.is_empty()) || code.starts_with("#[") {
            doc.push_str(&lines[k].doc.to_lowercase());
            doc.push(' ');
        } else {
            break;
        }
    }
    doc
}

// ---------------------------------------------------------------------------------------------
// Shape rules. These look at what a type or function IS, not what it is called: a recursive
// arithmetic expression type, an index arena of field-valued nodes, a sparse `(index, field)`
// linear form used as the A/B/C of a quadratic row, a function or closure that multiplies
// fixed positions of a field-element row, and functions returning any of those. A minimal
// item parser over the lexed token stream (comments and literals already removed) suffices:
// it splits `struct`/`enum`/`type` items into fields and variants, and `fn`/closures into
// parameters, return type and body.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Tok {
    s: String,
    line: usize,
}

fn tokens(lines: &[Line]) -> Vec<Tok> {
    let mut out = Vec::new();
    for (n, l) in lines.iter().enumerate() {
        let c: Vec<char> = l.code.chars().collect();
        let mut i = 0;
        while i < c.len() {
            let ch = c[i];
            if ch.is_whitespace() {
                i += 1;
            } else if ch.is_alphanumeric() || ch == '_' {
                let s = i;
                while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                out.push(Tok { s: c[s..i].iter().collect(), line: n });
            } else if ch == '\'' && c.get(i + 1).is_some_and(|x| x.is_alphabetic() || *x == '_') && c.get(i + 2) != Some(&'\'') {
                let s = i;
                i += 1;
                while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                    i += 1;
                }
                out.push(Tok { s: c[s..i].iter().collect(), line: n });
            } else {
                let two: String = c[i..c.len().min(i + 2)].iter().collect();
                if ["->", "::", "=>"].contains(&two.as_str()) {
                    out.push(Tok { s: two, line: n });
                    i += 2;
                } else {
                    out.push(Tok { s: ch.to_string(), line: n });
                    i += 1;
                }
            }
        }
    }
    out
}

fn is_ident(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
}

fn is_num(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_ascii_digit())
}

/// Index just past the bracket group opening at `t[i]` (`(`, `[`, `{` or `<`).
fn close(t: &[Tok], i: usize) -> usize {
    let (open, shut) = match t[i].s.as_str() {
        "(" => ("(", ")"),
        "[" => ("[", "]"),
        "{" => ("{", "}"),
        _ => ("<", ">"),
    };
    let mut depth = 0i32;
    let mut k = i;
    while k < t.len() {
        let s = t[k].s.as_str();
        if s == open {
            depth += 1;
        } else if s == shut {
            depth -= 1;
            if depth == 0 {
                return k + 1;
            }
        } else if open == "<" && [";", "{", "}"].contains(&s) {
            return k;
        }
        k += 1;
    }
    t.len()
}

/// Split `t[lo..hi]` at commas that are outside every bracket.
fn split_top(t: &[Tok], lo: usize, hi: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, lo);
    for k in lo..hi {
        match t[k].s.as_str() {
            "(" | "[" | "{" | "<" => depth += 1,
            ")" | "]" | "}" | ">" => depth -= 1,
            "," if depth == 0 => {
                out.push((start, k));
                start = k + 1;
            }
            _ => {}
        }
    }
    if start < hi {
        out.push((start, hi));
    }
    out
}

/// Skip leading `#[..]` attributes and a visibility.
fn skip_attrs_vis(t: &[Tok], mut k: usize, hi: usize) -> usize {
    loop {
        if k + 1 < hi && t[k].s == "#" && t[k + 1].s == "[" {
            k = close(t, k + 1);
        } else if k < hi && t[k].s == "pub" {
            k += 1;
            if k < hi && t[k].s == "(" {
                k = close(t, k);
            }
        } else {
            return k;
        }
    }
}

#[derive(Debug)]
enum Kind {
    Struct,
    Enum,
    Alias,
}

/// One `struct`/`enum`/`type` item: its generic parameters (name, bound tokens) and, per
/// variant (a struct is one variant), the type token ranges of its positions.
#[derive(Debug)]
struct Item {
    kind: Kind,
    name: String,
    line: usize,
    generics: Vec<(String, Vec<String>)>,
    variants: Vec<Vec<Vec<String>>>,
}

fn generics_of(t: &[Tok], lo: usize, hi: usize) -> Vec<(String, Vec<String>)> {
    split_top(t, lo + 1, hi - 1)
        .into_iter()
        .filter_map(|(a, b)| {
            let mut k = a;
            if t[k].s == "const" {
                k += 1;
            }
            let name = &t.get(k)?.s;
            (is_ident(name) && !name.starts_with('\'')).then(|| (name.clone(), t[k + 1..b].iter().map(|x| x.s.clone()).collect()))
        })
        .collect()
}

/// The types of `name: Type` fields (braced) or of `Type` positions (tuple) in `t[lo..hi]`.
fn positions(t: &[Tok], lo: usize, hi: usize, braced: bool) -> Vec<Vec<String>> {
    split_top(t, lo, hi)
        .into_iter()
        .filter_map(|(a, b)| {
            let mut k = skip_attrs_vis(t, a, b);
            if braced {
                k = (k..b).find(|&j| t[j].s == ":")? + 1;
            }
            (k < b).then(|| t[k..b].iter().map(|x| x.s.clone()).collect())
        })
        .collect()
}

fn items(t: &[Tok]) -> Vec<Item> {
    let mut out = Vec::new();
    for i in 0..t.len() {
        let kw = t[i].s.as_str();
        let kind = match kw {
            "struct" => Kind::Struct,
            "enum" => Kind::Enum,
            "type" => Kind::Alias,
            _ => continue,
        };
        if i > 0 && [".", "::"].contains(&t[i - 1].s.as_str()) {
            continue;
        }
        let Some(name) = t.get(i + 1).filter(|x| is_ident(&x.s)).map(|x| x.s.clone()) else { continue };
        let mut k = i + 2;
        let mut generics = Vec::new();
        if t.get(k).is_some_and(|x| x.s == "<") {
            let e = close(t, k);
            generics = generics_of(t, k, e);
            k = e;
        }
        let mut where_from = None;
        let mut skip_where = |k: &mut usize| {
            if t.get(*k).is_some_and(|x| x.s == "where") {
                let s = *k + 1;
                while *k < t.len() && !["{", ";"].contains(&t[*k].s.as_str()) {
                    *k += 1;
                }
                where_from = Some((s, *k));
            }
        };
        skip_where(&mut k);
        let variants = match (&kind, t.get(k).map(|x| x.s.as_str())) {
            (Kind::Alias, Some("=")) => {
                let e = (k..t.len()).find(|&j| t[j].s == ";").unwrap_or(t.len());
                vec![vec![t[k + 1..e].iter().map(|x| x.s.clone()).collect()]]
            }
            (Kind::Struct, Some("{")) => vec![positions(t, k + 1, close(t, k) - 1, true)],
            (Kind::Struct, Some("(")) => {
                let e = close(t, k);
                let p = positions(t, k + 1, e - 1, false);
                let mut j = e;
                skip_where(&mut j);
                vec![p]
            }
            (Kind::Enum, Some("{")) => {
                let e = close(t, k) - 1;
                split_top(t, k + 1, e)
                    .into_iter()
                    .filter_map(|(a, b)| {
                        let v = skip_attrs_vis(t, a, b);
                        if v >= b {
                            return None;
                        }
                        Some(match t.get(v + 1).map(|x| x.s.as_str()) {
                            Some("(") if v + 1 < b => positions(t, v + 2, close(t, v + 1) - 1, false),
                            Some("{") if v + 1 < b => positions(t, v + 2, close(t, v + 1) - 1, true),
                            _ => Vec::new(),
                        })
                    })
                    .collect()
            }
            _ => continue,
        };
        if let Some((s, e)) = where_from {
            for (a, b) in split_top(t, s, e) {
                if let Some(g) = generics.iter_mut().find(|g| g.0 == t[a].s) {
                    g.1.extend(t[a + 1..b].iter().map(|x| x.s.clone()));
                }
            }
        }
        out.push(Item { kind, name, line: t[i].line, generics, variants });
    }
    out
}

const PRIM_INTS: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
const INDEX_INTS: &[&str] = &["u16", "u32", "u64", "usize"];

/// Field-element types of the workspace: every type in the field crates that implements `Mul`.
fn field_types(files: &[(String, String)]) -> Vec<String> {
    let mut out = Vec::new();
    for (path, text) in files {
        if !(path.starts_with("dsig-field/src/") || path.starts_with("dsig-binfield/src/")) {
            continue;
        }
        let t = tokens(&lex(text));
        for i in 0..t.len() {
            if t[i].s != "impl" {
                continue;
            }
            let end = (i..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";").unwrap_or(t.len());
            let head = &t[i..end];
            let target = head.iter().position(|x| x.s == "for").and_then(|f| head.get(f + 1));
            if let Some(n) = target.filter(|x| head.iter().any(|h| h.s == "Mul") && is_ident(&x.s)) {
                out.push(n.s.clone());
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Per-file context: the field types, plus generic parameters bounded by arithmetic traits.
struct Ctx<'a> {
    fields: &'a [String],
}

impl Ctx<'_> {
    fn field_param(bounds: &[String]) -> bool {
        bounds.iter().any(|b| b == "Mul" || b == "MulAssign" || b.ends_with("Field") || b == "Scalar")
    }
    fn is_field(&self, s: &str, generics: &[(String, Vec<String>)]) -> bool {
        self.fields.iter().any(|f| f == s) || generics.iter().any(|(g, b)| g == s && Self::field_param(b))
    }
    fn is_scalar(&self, ty: &[String], generics: &[(String, Vec<String>)]) -> bool {
        let core: Vec<&String> = ty.iter().filter(|s| *s != "&" && !s.starts_with('\'') && *s != "mut").collect();
        core.len() == 1 && (PRIM_INTS.contains(&core[0].as_str()) || self.is_field(core[0], generics))
    }
}

/// `(I, F)` inside `<..>` or `[..]`, or `BTreeMap<I, F>`/`HashMap<I, F>`: a sparse linear form.
fn sparse_form(ty: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], index_newtypes: &[String]) -> bool {
    let idx = |s: &str| INDEX_INTS.contains(&s) || index_newtypes.iter().any(|n| n == s);
    (0..ty.len()).any(|k| {
        let tuple = k >= 1
            && ["<", "["].contains(&ty[k - 1].as_str())
            && ty[k] == "("
            && ty.get(k + 2).is_some_and(|c| c == ",")
            && ty.get(k + 4).is_some_and(|c| c == ")")
            && idx(&ty[k + 1])
            && ctx.is_field(&ty[k + 3], generics);
        let map = (ty[k] == "BTreeMap" || ty[k] == "HashMap")
            && ty.get(k + 1).is_some_and(|c| c == "<")
            && ty.get(k + 3).is_some_and(|c| c == ",")
            && ty.get(k + 2).is_some_and(|c| idx(c))
            && ty.get(k + 4).is_some_and(|c| ctx.is_field(c, generics));
        tuple || map
    })
}

/// The type token range `ty` is exactly one sparse-form type (no outer container).
fn is_form(ty: &[String], forms: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], nt: &[String]) -> bool {
    let core: Vec<&String> = ty.iter().filter(|s| *s != "&" && !s.starts_with('\'') && *s != "mut").collect();
    (core.len() == 1 && forms.iter().any(|f| f == core[0]))
        || (core.first().is_some_and(|c| *c == "Vec" || *c == "BTreeMap" || *c == "HashMap")
            && core.get(1).is_some_and(|c| *c == "<")
            && core.last().is_some_and(|c| *c == ">")
            && sparse_form(ty, ctx, generics, nt)
            && core.iter().filter(|c| **c == "<").count() == 1)
}

/// A tuple `(A, B, C)` or array `[A; 3]` in `ty` whose three components are sparse forms: an
/// R1CS row written as a type.
fn row_triple(ty: &[String], forms: &[String], ctx: &Ctx, generics: &[(String, Vec<String>)], nt: &[String]) -> bool {
    let toks: Vec<Tok> = ty.iter().map(|s| Tok { s: s.clone(), line: 0 }).collect();
    (0..toks.len()).any(|k| {
        if toks[k].s == "(" {
            let e = close(&toks, k);
            let parts = split_top(&toks, k + 1, e - 1);
            parts.len() == 3 && parts.iter().all(|&(a, b)| is_form(&ty[a..b], forms, ctx, generics, nt))
        } else if toks[k].s == "[" {
            let e = close(&toks, k);
            let semi = (k + 1..e).find(|&j| toks[j].s == ";");
            semi.is_some_and(|s| ty[s + 1] == "3" && is_form(&ty[k + 1..s], forms, ctx, generics, nt))
        } else {
            false
        }
    })
}

/// Names of the item types of one file that are constraint-shaped, with the rule each meets.
fn shaped_items(its: &[Item], ctx: &Ctx) -> Vec<(String, usize, &'static str)> {
    let names: Vec<&str> = its.iter().map(|i| i.name.as_str()).collect();
    let mentions = |ty: &[String], set: &[&str]| ty.iter().any(|s| set.contains(&s.as_str()) || s == "Self");
    // Type-reference graph restricted to this file's items; `scc(x)` is everything that
    // reaches `x` and is reached from it.
    let edges: Vec<Vec<usize>> = its
        .iter()
        .map(|it| {
            (0..its.len())
                .filter(|&j| it.variants.iter().flatten().any(|ty| ty.iter().any(|s| *s == its[j].name || (s == "Self" && its[j].name == it.name))))
                .collect()
        })
        .collect();
    let reach = |from: usize| {
        let mut seen = vec![false; its.len()];
        let mut stack = edges[from].clone();
        while let Some(x) = stack.pop() {
            if !seen[x] {
                seen[x] = true;
                stack.extend(edges[x].iter().copied());
            }
        }
        seen
    };
    let reaches: Vec<Vec<bool>> = (0..its.len()).map(reach).collect();
    let index_newtypes: Vec<String> = its
        .iter()
        .filter(|i| matches!(i.kind, Kind::Struct))
        .filter(|i| i.variants.len() == 1 && i.variants[0].len() == 1)
        .filter(|i| {
            let ty: Vec<&String> = i.variants[0][0].iter().collect();
            ty.len() == 1 && INDEX_INTS.contains(&ty[0].as_str())
        })
        .map(|i| i.name.clone())
        .collect();
    // Sparse linear forms: an alias of one, or a struct holding one.
    let forms: Vec<String> = its
        .iter()
        .filter(|i| !matches!(i.kind, Kind::Enum))
        .filter(|i| i.variants.iter().flatten().any(|ty| sparse_form(ty, ctx, &i.generics, &index_newtypes)))
        .map(|i| i.name.clone())
        .collect();
    let mut out = Vec::new();
    for (x, it) in its.iter().enumerate() {
        let scc: Vec<&str> = (0..its.len()).filter(|&j| j == x || (reaches[x][j] && reaches[j][x])).map(|j| names[j]).collect();
        let recursive = reaches[x][x];
        let g = &it.generics;
        let rec_count = |v: &Vec<Vec<String>>| v.iter().filter(|ty| mentions(ty, &scc)).count();
        let nary = |v: &Vec<Vec<String>>| {
            v.iter().any(|ty| mentions(ty, &scc) && ty.iter().any(|s| s == "Vec" || s == "[" || s == "VecDeque" || s == "SmallVec"))
        };
        let scalars = |v: &Vec<Vec<String>>| v.iter().filter(|ty| ctx.is_scalar(ty, g)).count();
        if recursive {
            let wide = |v: &Vec<Vec<String>>| rec_count(v) >= 2 || nary(v);
            let (wide_n, leaf, mixed) = match it.kind {
                // A struct is one node shape; its scalar fields are its leaf data.
                Kind::Struct => {
                    let v = &it.variants[0];
                    (usize::from(wide(v)) * 2, scalars(v) > 0, scalars(v) > 0 && rec_count(v) > 0)
                }
                _ => (
                    it.variants.iter().filter(|v| wide(v)).count(),
                    it.variants.iter().any(|v| rec_count(v) == 0 && scalars(v) > 0),
                    it.variants.iter().any(|v| rec_count(v) > 0 && scalars(v) > 0),
                ),
            };
            if wide_n >= 1 && leaf && (wide_n >= 2 || mixed) {
                out.push((it.name.clone(), it.line, "recursive-expression-type"));
            }
        }
        if matches!(it.kind, Kind::Enum) && !recursive {
            let idx = |ty: &Vec<String>| ty.len() == 1 && (INDEX_INTS.contains(&ty[0].as_str()) || index_newtypes.contains(&ty[0]));
            let binary_index = it.variants.iter().any(|v| v.iter().filter(|ty| idx(ty)).count() >= 2);
            let field_leaf = it.variants.iter().any(|v| v.len() == 1 && v[0].len() == 1 && ctx.is_field(&v[0][0], g));
            if binary_index && field_leaf {
                out.push((it.name.clone(), it.line, "index-arena-expression-type"));
            }
        }
        let row = match it.kind {
            Kind::Struct => it.variants[0].iter().filter(|ty| is_form(ty, &forms, ctx, g, &index_newtypes)).count() >= 3,
            _ => false,
        } || it.variants.iter().flatten().any(|ty| row_triple(ty, &forms, ctx, g, &index_newtypes));
        if row {
            out.push((it.name.clone(), it.line, "sparse-row-type"));
        }
    }
    out
}

/// Parameter names and types of the `(..)` group at `t[lo]`.
fn fn_params(t: &[Tok], lo: usize, hi: usize) -> Vec<(String, Vec<String>)> {
    split_top(t, lo + 1, hi - 1)
        .into_iter()
        .filter_map(|(a, b)| {
            let colon = (a..b).find(|&j| t[j].s == ":")?;
            let name = t[a..colon].iter().rev().find(|x| is_ident(&x.s) && x.s != "mut")?.s.clone();
            Some((name, t[colon + 1..b].iter().map(|x| x.s.clone()).collect()))
        })
        .collect()
}

/// `p[<lit>] * q[<lit>]` with `p`, `q` among `params`: a product of two fixed row positions.
fn fixed_position_product(t: &[Tok], lo: usize, hi: usize, params: &[String]) -> bool {
    let read = |k: usize| {
        k + 3 < hi && params.contains(&t[k].s) && t[k + 1].s == "[" && is_num(&t[k + 2].s) && t[k + 3].s == "]"
    };
    (lo..hi).any(|k| read(k) && t.get(k + 4).is_some_and(|x| x.s == "*") && read(k + 5))
}

/// Function and closure rules over one file's tokens. `shaped` is every constraint-shaped type
/// name in the tree.
fn shaped_code(t: &[Tok], ctx: &Ctx, shaped: &[String], flag: &mut dyn FnMut(usize, &'static str)) {
    // `impl [Trait for] Target { .. }` token ranges.
    let mut impls: Vec<(usize, usize, String)> = Vec::new();
    for i in 0..t.len() {
        if t[i].s == "impl" && (i == 0 || ["}", ";", "]", "{"].contains(&t[i - 1].s.as_str())) {
            let Some(open) = (i..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";") else { continue };
            let head = &t[i + 1..open];
            let mut k = 0;
            if head.first().is_some_and(|x| x.s == "<") {
                let hs: Vec<Tok> = head.to_vec();
                k = close(&hs, 0);
            }
            let tail = head[k..].iter().position(|x| x.s == "for").map_or(k, |f| k + f + 1);
            let target = head[tail..].iter().rev().filter(|x| is_ident(&x.s) && x.s != "where").find(|x| shaped.contains(&x.s));
            let first = head[tail..].iter().find(|x| is_ident(&x.s) && x.s != "dyn" && x.s != "mut");
            if let Some(n) = target.or(first).filter(|_| t[open].s == "{") {
                impls.push((open, close(t, open), n.s.clone()));
            }
        }
    }
    for i in 0..t.len() {
        if t[i].s == "fn" && t.get(i + 1).is_some_and(|x| is_ident(&x.s)) {
            let mut k = i + 2;
            let mut generics = Vec::new();
            if t.get(k).is_some_and(|x| x.s == "<") {
                let e = close(t, k);
                generics = generics_of(t, k, e);
                k = e;
            }
            if !t.get(k).is_some_and(|x| x.s == "(") {
                continue;
            }
            let pe = close(t, k);
            let params = fn_params(t, k, pe);
            let body = (pe..t.len()).find(|&j| t[j].s == "{" || t[j].s == ";").unwrap_or(t.len());
            let ret: Vec<String> = if t.get(pe).is_some_and(|x| x.s == "->") {
                let end = (pe + 1..body).find(|&j| t[j].s == "where").unwrap_or(body);
                t[pe + 1..end].iter().map(|x| x.s.clone()).collect()
            } else {
                Vec::new()
            };
            if ret.iter().any(|s| shaped.contains(s)) {
                flag(t[i].line, "returns-constraint-value");
            }
            // `&mut Shaped` parameters, and `&mut self` methods of a shaped type: builders.
            let mut_shaped = (k + 1..pe).any(|j| {
                t[j].s == "&"
                    && {
                        let mut m = j + 1;
                        if t.get(m).is_some_and(|x| x.s.starts_with('\'')) {
                            m += 1;
                        }
                        t.get(m).is_some_and(|x| x.s == "mut") && t.get(m + 1).is_some_and(|x| shaped.contains(&x.s) || (x.s == "self" && {
                            impls.iter().any(|(a, b, n)| *a < i && i < *b && shaped.contains(n))
                        }))
                    }
            });
            if mut_shaped {
                flag(t[i].line, "mutates-constraint-value");
            }
            let row_ret = row_triple(&ret, &[], ctx, &generics, &[]);
            if row_ret {
                flag(t[i].line, "returns-constraint-value");
            }
            let field_row = |ty: &Vec<String>| {
                ty.iter().any(|s| s == "[" || s == "Vec") && ty.iter().any(|s| ctx.is_field(s, &generics))
            };
            let names: Vec<String> = params.iter().filter(|(_, ty)| field_row(ty)).map(|(n, _)| n.clone()).collect();
            if !names.is_empty()
                && ctx.is_scalar(&ret, &generics)
                && t.get(body).is_some_and(|x| x.s == "{")
                && fixed_position_product(t, body, close(t, body), &names)
            {
                flag(t[i].line, "gate-polynomial-fn");
            }
        }
        // Closure heads: `|..|` after a token that can precede an expression.
        if t[i].s == "|"
            && i > 0
            && ["(", ",", "=", "{", ";", "move", "return", "=>", ":"].contains(&t[i - 1].s.as_str())
            && !t.get(i + 1).is_some_and(|x| x.s == "|")
        {
            let Some(pend) = (i + 1..t.len().min(i + 64)).find(|&j| t[j].s == "|") else { continue };
            let names: Vec<String> = t[i + 1..pend]
                .iter()
                .filter(|x| is_ident(&x.s) && x.s.starts_with(|c: char| c.is_lowercase() || c == '_') && x.s != "mut")
                .filter(|x| !ctx.fields.contains(&x.s) && !PRIM_INTS.contains(&x.s.as_str()))
                .map(|x| x.s.clone())
                .collect();
            let mut b = pend + 1;
            if t.get(b).is_some_and(|x| x.s == "->") {
                b = (b..t.len()).find(|&j| t[j].s == "{").unwrap_or(t.len());
            }
            let end = if t.get(b).is_some_and(|x| x.s == "{") {
                close(t, b)
            } else {
                let mut depth = 0i32;
                let mut j = b;
                while j < t.len() {
                    match t[j].s.as_str() {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" if depth == 0 => break,
                        ")" | "]" | "}" => depth -= 1,
                        "," | ";" if depth == 0 => break,
                        _ => {}
                    }
                    j += 1;
                }
                j
            };
            if fixed_position_product(t, b, end, &names) {
                flag(t[i].line, "gate-polynomial-closure");
            }
        }
    }
}

/// Every constraint-shaped type in the tree as `(file, name)`: the shaped items themselves, then
/// (to a fixpoint) every item whose fields hold a shaped type visible to it. `Tape { rows:
/// Vec<QuadRow> }` and a circuit holding `Vec<(Op, ..)>` are constraint values too, so returning
/// or mutating one is building constraints.
fn shaped_types(files: &[(String, String)], ctx: &Ctx, values: &[(&str, &str)]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut parsed = Vec::new();
    for (path, text) in files {
        if path == SELF || IR_HOME.contains(&path.as_str()) {
            continue;
        }
        let toks = tokens(&lex(text));
        let its = items(&toks);
        for (name, _, _) in shaped_items(&its, ctx) {
            if !values.contains(&(path.as_str(), name.as_str())) {
                out.push((path.clone(), name));
            }
        }
        parsed.push((path.clone(), uses(&toks, path.split('/').next().unwrap_or("")), its));
    }
    loop {
        let before = out.len();
        for (path, used, its) in &parsed {
            let seen = visible(&out, path, used);
            for it in its {
                let holds = it.variants.iter().flatten().any(|ty| ty.iter().any(|s| seen.contains(s)));
                if holds && !out.iter().any(|(p, n)| p == path && *n == it.name) {
                    out.push((path.clone(), it.name.clone()));
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// `(crate directory, identifier)` for every identifier named in the file's `use` items; the
/// crate is the path root (`dsig_twist::..` is `dsig-twist`; `crate`/`self`/`super` are `own`).
fn uses(t: &[Tok], own: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        if t[k].s == "use" && (k == 0 || [";", "{", "}", "]", "pub", ")"].contains(&t[k - 1].s.as_str())) {
            let body: Vec<&Tok> = t[k + 1..].iter().take_while(|x| x.s != ";").collect();
            let Some(root) = body.iter().find(|x| is_ident(&x.s)) else { continue };
            let krate = if ["crate", "self", "super"].contains(&root.s.as_str()) { own.to_string() } else { root.s.replace('_', "-") };
            out.extend(body.iter().filter(|x| is_ident(&x.s)).map(|x| (krate.clone(), x.s.clone())));
        }
    }
    out
}

/// The shaped type names a file can name: those of its own crate, and imported ones.
fn visible(shaped: &[(String, String)], path: &str, used: &[(String, String)]) -> Vec<String> {
    let krate = path.split('/').next().unwrap_or("");
    shaped
        .iter()
        .filter(|(p, n)| {
            let from = p.split('/').next().unwrap_or("");
            from == krate || used.iter().any(|(c, u)| c == from && u == n)
        })
        .map(|(_, n)| n.clone())
        .collect()
}

/// Line ranges of `#[cfg(test)] mod name { .. }` bodies.
fn test_modules(t: &[Tok]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for k in 0..t.len() {
        let cfg_test = ["#", "[", "cfg", "(", "test", ")", "]"].iter().enumerate().all(|(d, w)| t.get(k + d).is_some_and(|x| x.s == *w));
        if cfg_test {
            let mut j = skip_attrs_vis(t, k + 7, t.len());
            if t.get(j).is_some_and(|x| x.s == "mod") && t.get(j + 2).is_some_and(|x| x.s == "{") {
                j += 2;
                out.push((t[j].line, t[close(t, j) - 1].line));
            }
        }
    }
    out
}

/// The exemption lists a scan honours (the constants, or variations of them in tests).
#[derive(Clone)]
struct Exempt<'a> {
    authoring: Vec<&'a str>,
    ffi_transmute: Vec<&'a str>,
    fixtures: Vec<&'a str>,
    values: Vec<(&'a str, &'a str)>,
}

impl Exempt<'static> {
    fn real() -> Self {
        Exempt {
            authoring: AUTHORING_ALLOWLIST.iter().map(|(p, _)| *p).collect(),
            ffi_transmute: FFI_TRANSMUTE_ALLOWLIST.iter().map(|(p, _)| *p).collect(),
            fixtures: ENGINE_TEST_FIXTURES.iter().map(|(p, _)| *p).collect(),
            values: VALUE_TYPES.iter().map(|(p, n, _)| (*p, *n)).collect(),
        }
    }
}

/// Scan `(path relative to crates/, source)` pairs. Violations in [`OPEN_MOVES`] files are
/// included; [`law1_violations`] is the gate's verdict.
pub fn scan(files: &[(String, String)]) -> Vec<Violation> {
    scan_with(files, &Exempt::real())
}

/// The violations that fail the gate: all of them, except authoring rules in open-move files.
pub fn law1_violations(v: Vec<Violation>) -> Vec<Violation> {
    v.into_iter().filter(|x| !(OPEN_MOVES.iter().any(|(p, _)| *p == x.path) && AUTHORING_RULES.contains(&x.rule))).collect()
}

fn scan_with(files: &[(String, String)], ex: &Exempt) -> Vec<Violation> {
    let ir = ir_types(files);
    let fields = field_types(files);
    let ctx = Ctx { fields: &fields };
    let shaped = shaped_types(files, &ctx, &ex.values);
    let mut out = Vec::new();
    for (path, text) in files {
        if path == SELF {
            continue;
        }
        let home = IR_HOME.contains(&path.as_str());
        let authoring_ok = home || ex.authoring.contains(&path.as_str());
        let transmute_ok = ex.ffi_transmute.contains(&path.as_str());
        let lines = lex(text);
        let mut flag = |line: usize, rule: &'static str| {
            let v = Violation { path: path.clone(), line: line + 1, rule };
            if !out.contains(&v) {
                out.push(v);
            }
        };
        let file_code: String = lines.iter().map(|l| l.code.as_str()).collect::<Vec<_>>().join("\n");
        let toks = tokens(&lines);
        // IR aliases (`use ..::ir::Expr as Shape;`, `type Shape = Expr;`) are IR types here too.
        let mut ir = ir.clone();
        for k in 0..toks.len() {
            let renamed = toks[k].s == "as" && k > 0 && ir.contains(&toks[k - 1].s);
            let aliased = toks[k].s == "type" && toks.get(k + 2).is_some_and(|x| x.s == "=") && toks.get(k + 3).is_some_and(|x| ir.contains(&x.s));
            if let Some(n) = toks.get(k + 1).filter(|_| renamed || aliased).filter(|x| is_ident(&x.s)) {
                ir.push(n.s.clone());
            }
        }
        if !authoring_ok {
            let fixtures = if ex.fixtures.contains(&path.as_str()) { test_modules(&toks) } else { Vec::new() };
            let mut shape_flag = |line: usize, rule: &'static str| {
                if !fixtures.iter().any(|&(a, b)| a <= line && line <= b) {
                    flag(line, rule);
                }
            };
            for (name, line, rule) in shaped_items(&items(&toks), &ctx) {
                if !ex.values.contains(&(path.as_str(), name.as_str())) {
                    shape_flag(line, rule);
                }
            }
            shaped_code(&toks, &ctx, &visible(&shaped, path, &uses(&toks, path.split('/').next().unwrap_or(""))), &mut shape_flag);
        }
        if !home && file_code.contains("from_canonical_dcbor") {
            // A `Cbor::Map(..)`/`Cbor::Array(..)` value expression (not a pattern) in a file that
            // loads descriptors: a descriptor assembled in Rust.
            let mut cbor = vec!["Cbor".to_string()];
            for k in 1..toks.len() {
                if let Some(n) = toks.get(k + 1).filter(|_| toks[k].s == "as" && toks[k - 1].s == "Cbor") {
                    cbor.push(n.s.clone());
                }
            }
            let builds = (0..toks.len()).any(|k| {
                let ctor = cbor.contains(&toks[k].s)
                    && toks.get(k + 1).is_some_and(|x| x.s == "::")
                    && toks.get(k + 2).is_some_and(|x| ["Map", "Array", "Text", "Uint", "Bytes"].contains(&x.s.as_str()))
                    && toks.get(k + 3).is_some_and(|x| x.s == "(");
                if !ctor {
                    return false;
                }
                let after = close(&toks, k + 3);
                let next = toks.get(after).map_or("", |x| x.s.as_str());
                let next2 = toks.get(after + 1).map_or("", |x| x.s.as_str());
                let pattern = next == "=>" || next == "|" || next == "else" || (next == "=" && next2 != "=")
                    || (k > 0 && ["let", "|"].contains(&toks[k - 1].s.as_str()));
                !pattern
            });
            if builds {
                flag(0, "descriptor-dcbor-built-in-rust");
            }
        }
        let mut in_pub_struct = false;
        for (n, line) in lines.iter().enumerate() {
            let code = line.code.as_str();
            let w = words_of(code);
            for k in 0..w.len() {
                let (pos, word) = w[k];
                let prev = if k > 0 { w[k - 1].1 } else { "" };
                let next = w.get(k + 1).map_or("", |x| x.1);
                let rest = code[pos + word.len()..].trim_start();
                if ["struct", "enum", "union", "trait", "type"].contains(&word)
                    && !authoring_ok
                    && camel_words(next).iter().any(|cw| AST_WORDS.contains(&cw.as_str()))
                {
                    flag(n, "ast-type-outside-ir");
                }
                if word == "fn" && !authoring_ok {
                    let parts: Vec<&str> = next.split('_').collect();
                    if parts.iter().any(|p| BUILD_VERBS.contains(p)) && parts.iter().any(|p| BUILD_NOUNS.contains(p)) {
                        flag(n, "constraint-builder-fn");
                    }
                    let ret = return_type(&lines, n).unwrap_or_default();
                    let doc = preceding_doc(&lines, n);
                    if (ret == "Ext5" || ret == "Fp")
                        && (parts.iter().any(|p| POLY_NAME_WORDS.contains(p)) || POLY_DOC_WORDS.iter().any(|d| doc.contains(d)))
                    {
                        flag(n, "hand-written-constraint-polynomial");
                    }
                }
                if !home && ir.iter().any(|t| t == word) {
                    // A return type (`-> &'a X {`) names the type, it does not build one.
                    let before = &code[..pos];
                    let in_return_type = before.rfind("->").is_some_and(|r| !before[r..].contains(['{', '=', ';']));
                    let decl = ["struct", "enum", "impl", "for", "union", "trait"].contains(&prev) || in_return_type;
                    let ctor = (rest.starts_with('{') || rest.starts_with('(')) && !decl;
                    let path_use = rest.starts_with("::")
                        && !(word == "PiopDescriptor" && rest.starts_with("::from_canonical_dcbor"));
                    if ctor || path_use {
                        flag(n, "ir-constructed-outside-loader");
                    }
                }
                if word == "impl" {
                    let tail = &code[pos..];
                    let builds = ["Default", "Clone", "From", "TryFrom", "FromStr", "Deserialize"]
                        .iter()
                        .any(|tr| words_of(tail).iter().any(|(_, x)| x == tr));
                    let target = tail.rsplit_once(" for ").map(|(_, t)| t.trim().trim_end_matches('{').trim());
                    if builds && target.is_some_and(|t| ir.iter().any(|x| x == words_of(t).first().map_or("", |w| w.1))) {
                        flag(n, "ir-builder-impl");
                    }
                }
                if word == "transmute" && !transmute_ok {
                    flag(n, "transmute");
                }
            }
            if home {
                if code.contains("#[derive(") && (code.contains("Default") || code.contains("Clone")) {
                    let decl = lines[n + 1..].iter().map(|l| l.code.trim()).find(|c| !c.is_empty() && !c.starts_with("#["));
                    if decl.is_some_and(|d| d.contains("struct ") || (d.starts_with("enum ") && !d.starts_with("pub"))) {
                        flag(n, "ir-derives-builder");
                    }
                }
                let t = code.trim();
                if t.starts_with("pub struct ") && t.ends_with('{') {
                    in_pub_struct = true;
                } else if in_pub_struct && t.starts_with('}') {
                    in_pub_struct = false;
                } else if in_pub_struct && t.starts_with("pub") {
                    flag(n, "ir-public-field");
                }
                if t.starts_with("pub struct ") && t.contains("(pub") {
                    flag(n, "ir-public-field");
                }
                if words_of(code).iter().any(|(_, x)| *x == "fn")
                    && t.starts_with("pub")
                    && !code.contains("fn from_canonical_dcbor")
                {
                    let ret = return_type(&lines, n).unwrap_or_default();
                    let by_value = words_of(&ret).iter().any(|(p, x)| {
                        (*x == "Self" || ir.iter().any(|t| t == x)) && !ret[..*p].trim_end().trim_end_matches(['[', '(']).ends_with('&')
                    });
                    if by_value {
                        flag(n, "ir-public-constructor");
                    }
                }
            }
            if !home {
                for s in &line.strs {
                    let s = &s.replace("\\\"", "\"");
                    let key = DESCRIPTOR_KEYS.iter().any(|k| s == k || s.contains(&format!("\"{k}\"")));
                    if key || DESCRIPTOR_OPS.iter().any(|op| s.contains(op)) {
                        flag(n, "descriptor-json-in-rust");
                    }
                }
            }
            let reads = ["include_bytes", "include_str", "read", "read_to_string"].iter().any(|r| {
                w.iter().any(|(p, x)| x == r && code[p + x.len()..].trim_start().starts_with(['!', '(']))
            });
            let descriptor_path = line
                .strs
                .iter()
                .any(|s| s.ends_with(".json") || s.ends_with(".cbor") || s.contains("descriptors/"));
            if reads && descriptor_path {
                let lo = n.saturating_sub(4);
                let pinned = lines[lo..lines.len().min(n + 5)]
                    .iter()
                    .any(|l| l.strs.iter().any(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())));
                if !pinned {
                    flag(n, "unpinned-descriptor-include");
                }
            }
            let writes = ["write", "create"].iter().any(|r| w.iter().any(|(_, x)| x == r));
            if writes && descriptor_path {
                flag(n, "descriptor-written-from-rust");
            }
            if !home
                && path != "dsig-field/src/keccak.rs"
                && w.iter().any(|(_, x)| {
                    matches!(
                        *x,
                        "PIN_DOMAIN"
                            | "DCBOR_PIN_DOMAIN"
                            | "DOMAIN_DESCRIPTOR_PIN"
                            | "DOMAIN_DESCRIPTOR_DCBOR_PIN"
                    )
                })
            {
                flag(n, "pin-recomputed");
            }
            if !home
                && file_code.contains("from_canonical_dcbor")
                && w.iter().any(|(p, x)| {
                    (*x == "concat" || *x == "format") && code[p + x.len()..].trim_start().starts_with('!')
                })
            {
                flag(n, "descriptor-json-in-rust");
            }
        }
        if !home
            && file_code.contains("from_canonical_dcbor")
            && words_of(&file_code).iter().any(|(_, x)| x.eq_ignore_ascii_case("0x21") || *x == "33u8")
        {
            flag(0, "pin-recomputed");
        }
    }
    out
}

fn crates_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

fn collect(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "target") {
                collect(&p, root, out);
            }
        } else if p.extension().is_some_and(|e| e == "rs") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            out.push((rel, std::fs::read_to_string(&p).unwrap()));
        }
    }
}

fn tree() -> Vec<(String, String)> {
    let root = crates_dir();
    let mut files = Vec::new();
    collect(&root, &root, &mut files);
    files
}

fn show(v: &[Violation]) -> String {
    v.iter().map(|v| format!("  {}:{} {}", v.path, v.line, v.rule)).collect::<Vec<_>>().join("\n")
}

#[test]
fn the_tree_passes_the_gate() {
    let files = tree();
    assert!(files.iter().any(|(p, _)| p == "dsig-piop/src/ir.rs"));
    let v = law1_violations(scan(&files));
    assert!(v.is_empty(), "Law #1 violations:\n{}", show(&v));
}

/// The open moves are reported, not hidden: each entry still authors a relation (so a finished
/// move must delete its entry), and only authoring rules are waived for it.
#[test]
fn open_moves_are_still_open() {
    let files = tree();
    let v = scan(&files);
    let paths: Vec<&str> = OPEN_MOVES.iter().map(|(p, _)| *p).collect();
    assert_sorted_exact(&paths, &files, "OPEN_MOVES");
    let mut report = Vec::new();
    for (p, row) in OPEN_MOVES {
        let n = v.iter().filter(|x| x.path == *p && AUTHORING_RULES.contains(&x.rule)).count();
        assert!(n > 0, "{p} ({row}) is in OPEN_MOVES but authors nothing the gate sees: delete the entry");
        report.push(format!("  {p}: {n} authoring sites ({row})"));
    }
    eprintln!("Law #1 open moves (notes/law1-inventory.md):\n{}", report.join("\n"));
}

#[test]
fn ir_types_are_found() {
    let ir = ir_types(&tree());
    for t in ["PiopDescriptor", "Table", "Column", "Expr", "PolyGate", "Bus", "BusTerm", "BeforeBound", "KeccakGkrCall"] {
        assert!(ir.iter().any(|x| x == t), "{t} missing from {ir:?}");
    }
}

#[test]
fn field_types_are_found() {
    let f = field_types(&tree());
    for t in ["Fp", "Ext5", "BinExt", "GF2_64"] {
        assert!(f.iter().any(|x| x == t), "{t} missing from {f:?}");
    }
}

fn assert_sorted_exact(paths: &[&str], files: &[(String, String)], what: &str) {
    let mut sorted = paths.to_vec();
    sorted.sort();
    sorted.dedup();
    assert_eq!(paths, sorted.as_slice(), "{what} must be sorted and duplicate-free");
    for p in paths {
        assert!(p.ends_with(".rs") && !p.contains('*') && !p.contains(".."), "{p} is not an exact file path");
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
}

/// What dropping one exemption adds to the real scan.
fn added(files: &[(String, String)], base: &[Violation], ex: &Exempt) -> Vec<Violation> {
    scan_with(files, ex).into_iter().filter(|v| !base.contains(v)).collect()
}

#[test]
fn allowlist_entries_exist_are_exact_and_each_is_needed() {
    let files = tree();
    let real = Exempt::real();
    let base = scan_with(&files, &real);
    assert_sorted_exact(&real.authoring, &files, "AUTHORING_ALLOWLIST");
    assert_sorted_exact(&real.ffi_transmute, &files, "FFI_TRANSMUTE_ALLOWLIST");
    assert_sorted_exact(&real.fixtures, &files, "ENGINE_TEST_FIXTURES");
    for p in IR_HOME {
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
    // Remove each entry in turn: the tree must then fail on exactly that file, so no entry is
    // dead weight and none covers more than itself.
    for k in 0..real.authoring.len() {
        let mut ex = real.clone();
        let removed = ex.authoring.remove(k);
        let v = added(&files, &base, &ex);
        assert!(!v.is_empty(), "{removed} is on the allowlist but needs no exemption");
        assert!(v.iter().all(|x| x.path == removed && AUTHORING_RULES.contains(&x.rule)), "{removed} exemption hides others: {v:?}");
    }
    for k in 0..real.ffi_transmute.len() {
        let mut ex = real.clone();
        let removed = ex.ffi_transmute.remove(k);
        let v = added(&files, &base, &ex);
        assert!(!v.is_empty(), "{removed} is on the FFI allowlist but needs no exemption");
        assert!(v.iter().all(|x| x.path == removed && x.rule == "transmute"), "{removed} exemption hides others: {v:?}");
    }
    // A fixture entry waives only lines inside that file's `#[cfg(test)]` modules.
    for k in 0..real.fixtures.len() {
        let mut ex = real.clone();
        let removed = ex.fixtures.remove(k);
        let v = added(&files, &base, &ex);
        assert!(!v.is_empty(), "{removed} is an engine fixture but needs no exemption");
        let (_, text) = files.iter().find(|(f, _)| f == removed).unwrap();
        let mods = test_modules(&tokens(&lex(text)));
        assert!(
            v.iter().all(|x| x.path == removed && mods.iter().any(|&(a, b)| a < x.line && x.line <= b + 1)),
            "{removed} fixture exemption reaches outside its test modules: {v:?}"
        );
    }
    // A value type is exempt as one (file, type) pair; dropping it flags the type itself (and,
    // through propagation, whatever holds or returns it).
    for k in 0..real.values.len() {
        let mut ex = real.clone();
        let (removed, ty) = ex.values.remove(k);
        let v = added(&files, &base, &ex);
        assert!(
            v.iter().any(|x| x.path == removed && x.rule == "recursive-expression-type"),
            "{removed}::{ty} is a value type but is not constraint-shaped: {v:?}"
        );
    }
    assert_eq!(
        one("dsig-vulkan/src/ffi.rs", "use dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;"),
        ["pin-recomputed"],
        "the FFI exemption must not weaken descriptor-pin discipline"
    );
}

fn one(path: &str, src: &str) -> Vec<&'static str> {
    let mut files = vec![(path.to_string(), src.to_string())];
    // The real IR home supplies the IR type names, the field crates the field types.
    files.extend(tree().into_iter().filter(|(p, _)| {
        p != path && (IR_HOME.contains(&p.as_str()) || p.starts_with("dsig-field/src/") || p.starts_with("dsig-binfield/src/"))
    }));
    let mut rules: Vec<&'static str> = scan(&files).into_iter().filter(|v| v.path == path).map(|v| v.rule).collect();
    rules.dedup();
    rules
}

const APP: &str = "dsig-agg/src/planted.rs";

#[test]
fn planted_violations_fire() {
    let cases: &[(&str, &str)] = &[
        ("pub enum MyExpr { Var(usize), Mul(Box<MyExpr>, Box<MyExpr>) }", "ast-type-outside-ir"),
        ("struct SigConstraint { a: usize }", "ast-type-outside-ir"),
        ("pub(crate) type LookupTable = Vec<u64>;", "ast-type-outside-ir"),
        ("fn add_gate(&mut self, a: usize) {}", "constraint-builder-fn"),
        ("pub fn build_lookup_tuple() {}", "constraint-builder-fn"),
        ("fn frame_constraint(row: &[Ext5]) -> Ext5 { row[0] * row[1] - row[2] }", "hand-written-constraint-polynomial"),
        ("/// The transition polynomial of the frame machine.\nfn step(w: &[Ext5]) -> Ext5 { w[1] - w[0] }", "hand-written-constraint-polynomial"),
        ("fn f(d: &PiopDescriptor) -> usize { let t = Table { name: String::new() }; 0 }", "ir-constructed-outside-loader"),
        ("fn f() { let e = Expr(Node::Col(0)); }", "ir-constructed-outside-loader"),
        ("fn f() { let g = PolyGate::new(); }", "ir-constructed-outside-loader"),
        ("impl From<u64> for Expr { fn from(_: u64) -> Self { todo() } }", "ir-builder-impl"),
        ("impl Default for BusTerm {}", "ir-builder-impl"),
        ("const D: &str = r#\"{\"poly_gates\":[],\"tables\":[]}\"#;", "descriptor-json-in-rust"),
        ("const E: &str = \"[\\\"mul\\\",[\\\"col\\\",\\\"a\\\"]]\";", "descriptor-json-in-rust"),
        ("let k = \"logup_pulls\";", "descriptor-json-in-rust"),
        ("const D: &[u8] = include_bytes!(\"../descriptors/x.dsig.cbor\");", "unpinned-descriptor-include"),
        ("let d = std::fs::read(\"policy.dsig.cbor\").unwrap();", "unpinned-descriptor-include"),
        ("std::fs::write(\"descriptors/x.dsig.cbor\", bytes).unwrap();", "descriptor-written-from-rust"),
        ("use dsig_piop::ir::DCBOR_PIN_DOMAIN;", "pin-recomputed"),
        ("use dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;", "pin-recomputed"),
        (
            "fn f() { let b = concat!(\"a\", \"b\").as_bytes(); PiopDescriptor::from_canonical_dcbor(b, &[0; 32]); }",
            "descriptor-json-in-rust",
        ),
        (
            "fn f(b: &[u8]) { let mut p = [0u8; 32]; turboshake256(b, 0x21, &mut p); PiopDescriptor::from_canonical_dcbor(b, &p); }",
            "pin-recomputed",
        ),
        ("let x: u64 = unsafe { core::mem::transmute(y) };", "transmute"),
    ];
    for (src, rule) in cases {
        assert!(one(APP, src).contains(rule), "{rule} did not fire on {src:?}: {:?}", one(APP, src));
    }
}

#[test]
fn planted_ir_home_violations_fire() {
    let home = "dsig-piop/src/ir.rs";
    let cases: &[(&str, &str)] = &[
        ("pub struct Expr {\n    pub node: u8,\n}", "ir-public-field"),
        ("pub struct Expr(pub u8);", "ir-public-field"),
        ("pub struct Expr(u8);\nimpl Expr {\n    pub fn constant(c: u64) -> Expr { todo() }\n}", "ir-public-constructor"),
        ("pub struct Table(u8);\nimpl Table {\n    pub fn empty() -> Option<Self> { None }\n}", "ir-public-constructor"),
        ("#[derive(Debug, Clone)]\npub struct Expr(u8);", "ir-derives-builder"),
        ("#[derive(Default)]\nenum Node { A }", "ir-derives-builder"),
        ("pub struct Expr(u8);\nimpl Clone for Expr { fn clone(&self) -> Self { todo() } }", "ir-builder-impl"),
    ];
    for (src, rule) in cases {
        let files = vec![(home.to_string(), src.to_string())];
        let rules: Vec<&str> = scan(&files).into_iter().map(|v| v.rule).collect();
        assert!(rules.contains(rule), "{rule} did not fire on {src:?}: {rules:?}");
    }
}

#[test]
fn clean_text_passes() {
    let clean = r#"
//! A module that talks about gates, constraints and Expr in prose only.
use dsig_piop::{PiopDescriptor, Witness, prove};

const FRAME_CBOR: &[u8] = include_bytes!("../descriptors/frame.dsig.cbor");
const FRAME_PIN: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// Not a constraint: an ordinary hash helper.
fn digest(x: &[u8]) -> [u8; 32] { [0; 32] }

fn load(pin: &[u8; 32]) -> PiopDescriptor {
    let d = PiopDescriptor::from_canonical_dcbor(FRAME_CBOR, pin).unwrap();
    for g in d.poly_gates() { let _ = g.expr().degree(); }
    let _: &[dsig_piop::ir::Table] = d.tables();
    d
}

fn mle(v: &[Ext5], point: &[Ext5]) -> Ext5 { v[0] }
struct Tables { gamma: u64 }
let s = "the poly_gates section is described in the docs";
let lifetime: &'static str = "x";
"#;
    assert_eq!(one(APP, clean), Vec::<&str>::new());
    // The same polynomial helper is fine under an allowlisted path, but IR construction and
    // embedded descriptors are not exempted there.
    let poly = "fn frame_constraint(row: &[Ext5]) -> Ext5 { row[0] }";
    assert!(one("dsig-keccak-gkr/src/layers.rs", poly).is_empty());
    assert_eq!(one("dsig-keccak-gkr/src/layers.rs", "fn f() { let e = Expr(0); }"), ["ir-constructed-outside-loader"]);
    assert_eq!(one("dsig-piop/src/protocol.rs", "let k = \"poly_gates\";"), ["descriptor-json-in-rust"]);
}

/// The rules of the name-based gate this file replaced (ast-type, builder-fn and polynomial
/// names, IR construction by IR type name, descriptor text, pins, transmute). A planted builder
/// that trips none of them passed the old gate.
const NAME_RULES: &[&str] = &[
    "ast-type-outside-ir",
    "constraint-builder-fn",
    "hand-written-constraint-polynomial",
    "ir-builder-impl",
    "descriptor-json-in-rust",
    "unpinned-descriptor-include",
    "descriptor-written-from-rust",
    "pin-recomputed",
    "transmute",
];

/// Constraint builders with innocuous names: the name rules accept every one, the shape rules
/// reject every one.
#[test]
fn shape_teeth_bite_where_names_do_not() {
    let teeth: &[(&str, &str)] = &[
        // A recursive arithmetic expression: binary join, scalar-times-subexpression, leaf.
        ("enum Shape { Leaf(u64), Join(Box<Shape>, Box<Shape>), Scale(u64, Box<Shape>) }", "recursive-expression-type"),
        // The same with n-ary nodes over a generic field parameter.
        ("enum Tree<F: Mul> { Val(F), All(Vec<Tree<F>>), Any(Vec<Tree<F>>) }", "recursive-expression-type"),
        // A node struct tagged by a separate enum, recursive through a vector.
        ("enum Tag { Sum, Prod }\nstruct Node { tag: Tag, kids: Vec<Node>, k: Fp }", "recursive-expression-type"),
        // An index arena of field-valued nodes.
        ("enum Step { K(Fp), Plus(usize, usize), Times(usize, usize) }", "index-arena-expression-type"),
        // An R1CS row builder as a bare type.
        (
            "fn rows(n: usize) -> Vec<(Vec<(usize, Fp)>, Vec<(usize, Fp)>, Vec<(usize, Fp)>)> { Vec::new() }",
            "returns-constraint-value",
        ),
        // The same rows behind named structs.
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }", "sparse-row-type"),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }\nstruct Book { r: Vec<Triple> }\nfn put(b: &mut Book, x: Form) {}", "mutates-constraint-value"),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple { x: Form, y: Form, z: Form }\nstruct Book { r: Vec<Triple> }\nimpl Book { fn put(&mut self, x: Form) {} }", "mutates-constraint-value"),
        ("struct Form { k: Fp, t: Vec<(u32, Fp)> }\nstruct Triple([Form; 3]);\nstruct Book { r: Vec<Triple> }\nfn fresh() -> Book { todo() }", "returns-constraint-value"),
        // A renamed gate-polynomial closure and fn: products of fixed row positions.
        ("fn f(t: &[Vec<Fp>]) { let check = |w: &[Fp]| w[0] * w[1] - w[2]; }", "gate-polynomial-closure"),
        ("fn f(t: &[Vec<Fp>]) -> Vec<Fp> { t.iter().map(|w| w[3] * w[4] + w[0]).collect() }", "gate-polynomial-closure"),
        ("fn step(w: &[Ext5]) -> Ext5 { w[0] * w[1] - w[2] }", "gate-polynomial-fn"),
        // IR construction through a renaming import.
        ("use dsig_piop::ir::PolyGate as G;\nfn f() { let g = G::new(); }", "ir-constructed-outside-loader"),
        // A descriptor assembled as a dCBOR value and handed to the loader.
        (
            "use dsig_piop::dcbor::Cbor as V;\nfn f() { let d = V::Map(Vec::new()); let b = enc(&d); PiopDescriptor::from_canonical_dcbor(&b, &PIN); }",
            "descriptor-dcbor-built-in-rust",
        ),
    ];
    for (src, rule) in teeth {
        let got = one(APP, src);
        let names: Vec<&&str> = got.iter().filter(|r| NAME_RULES.contains(r)).collect();
        assert!(names.is_empty(), "the name rules already reject {src:?}: {names:?}");
        assert!(got.contains(rule), "{rule} did not fire on {src:?}: {got:?}");
    }
}

/// Shapes that are not constraint authoring stay clean.
#[test]
fn shape_rules_spare_ordinary_code() {
    let clean: &[&str] = &[
        // A regex AST: recursive and n-ary, but no scalar leaf.
        "enum Re { Set(Box<[bool; 256]>), Cat(Vec<Re>), Alt(Vec<Re>), Star(Box<Re>) }",
        // A list.
        "enum List { Nil, Cons(u64, Box<List>) }",
        // A generic engine taking a caller's combiner, and loop-indexed products.
        "fn prove(t: Vec<Vec<Ext5>>, g: impl Fn(&[Ext5]) -> Ext5) -> Ext5 { g(&t[0]) }",
        "fn ip(a: &[Fp], b: &[Fp]) -> Fp { (0..a.len()).map(|i| a[i] * b[i]).sum() }",
        // Extension-field multiplication returns an element, not a residual.
        "fn mul(a: &[Fp; 2], b: &[Fp; 2]) -> [Fp; 2] { [a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0]] }",
        // A single sparse vector, a pair of them, and a row of non-field values.
        "fn claims() -> Vec<(u32, Fp)> { Vec::new() }",
        "struct Delta { old: Vec<(usize, Fp)>, new: Vec<(usize, Fp)> }",
        "struct Edge { a: Vec<(usize, u64)>, b: Vec<(usize, u64)>, c: Vec<(usize, u64)> }",
        // Reading a loaded descriptor's dCBOR with patterns.
        "fn f(x: &Cbor) { let Cbor::Map(kv) = x else { return }; match x { Cbor::Array(a) => {} _ => {} } PiopDescriptor::from_canonical_dcbor(D, &PIN); }",
    ];
    for src in clean {
        assert_eq!(one(APP, src), Vec::<&str>::new(), "{src:?}");
    }
}

/// An engine-fixture entry waives relations inside the file's `#[cfg(test)]` module only.
#[test]
fn engine_fixtures_are_scoped_to_test_modules() {
    let src = "#[cfg(test)]\nmod tests {\n    fn a() { let r = |v: &[Fp]| v[0] * v[1]; }\n}\nfn b() { let r = |v: &[Fp]| v[0] * v[1]; }";
    let mut files = vec![("dsig-field/src/sumcheck.rs".to_string(), src.to_string())];
    files.extend(tree().into_iter().filter(|(p, _)| IR_HOME.contains(&p.as_str()) || p == "dsig-field/src/fp.rs"));
    let v: Vec<(usize, &str)> =
        scan(&files).into_iter().filter(|v| v.path == "dsig-field/src/sumcheck.rs").map(|v| (v.line, v.rule)).collect();
    assert_eq!(v, [(5, "gate-polynomial-closure")]);
}
