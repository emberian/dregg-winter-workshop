//! The Law #1 tripwire: no crate under `crates/` hand-constructs constraints in Rust.
//!
//! Type privacy in `dsig_piop::ir` is the enforcement (no IR value exists that did not come
//! from a pinned descriptor); this scanner is the CI tripwire for the ways around it: a second
//! constraint AST, builder functions, hand-written gate polynomials, IR construction outside the
//! loader, descriptor JSON embedded in Rust, unpinned descriptor includes, and pin
//! recomputation. Rules see code with comments and string literals lexed out, so prose and test
//! data do not trip code rules and code does not hide in strings.
//!
//! Three explicit file allowlists (no globs; every entry must exist and must actually need its
//! exemption, so adding a file is a visible, tested diff):
//! * [`IR_HOME`]: the IR and its loader, the only place IR types are defined and constructed.
//!   It is held to stricter rules instead: private fields, no public constructors, no
//!   `Default`/`Clone`/`From` builders.
//! * [`AUTHORING_ALLOWLIST`]: files that evaluate fixed polynomials as part of a generic
//!   protocol: the descriptor interpreter's gate batching, and the fixed FIPS 202
//!   `Keccak-f[1600]` coprocessor circuit. They are exempt only from the authoring rules.
//! * [`FFI_TRANSMUTE_ALLOWLIST`]: the raw Vulkan dynamic loader, whose `dlsym` ABI requires
//!   converting a data pointer to the function-pointer type named by the Vulkan registry. It is
//!   exempt only from the `transmute` rule, not from descriptor-pin or IR-construction checks.

use std::path::{Path, PathBuf};

/// Where IR types live. Relative to `crates/`.
const IR_HOME: &[&str] = &["dsig-piop/src/ir.rs", "dsig-piop/src/ir/loader.rs", "dsig-piop/src/ir/loader/tests.rs"];

/// Files allowed to contain fixed constraint polynomials, with the reason. Relative to `crates/`.
const AUTHORING_ALLOWLIST: &[(&str, &str)] = &[
    ("dsig-keccak-gkr/src/layers.rs", "fixed FIPS 202 Keccak-f[1600] round layers of the GKR coprocessor"),
    ("dsig-piop/src/protocol.rs", "descriptor interpreter: batches descriptor gates, authors none"),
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

/// Scan `(path relative to crates/, source)` pairs.
pub fn scan(files: &[(String, String)]) -> Vec<Violation> {
    scan_with(
        files,
        AUTHORING_ALLOWLIST.iter().map(|(p, _)| *p).collect::<Vec<_>>().as_slice(),
        FFI_TRANSMUTE_ALLOWLIST.iter().map(|(p, _)| *p).collect::<Vec<_>>().as_slice(),
    )
}

fn scan_with(files: &[(String, String)], allow: &[&str], ffi_transmute_allow: &[&str]) -> Vec<Violation> {
    let ir = ir_types(files);
    let mut out = Vec::new();
    for (path, text) in files {
        if path == SELF {
            continue;
        }
        let home = IR_HOME.contains(&path.as_str());
        let authoring_ok = home || allow.contains(&path.as_str());
        let transmute_ok = ffi_transmute_allow.contains(&path.as_str());
        let lines = lex(text);
        let mut flag = |line: usize, rule: &'static str| {
            let v = Violation { path: path.clone(), line: line + 1, rule };
            if !out.contains(&v) {
                out.push(v);
            }
        };
        let file_code: String = lines.iter().map(|l| l.code.as_str()).collect::<Vec<_>>().join("\n");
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

#[test]
fn the_tree_passes_the_gate() {
    let files = tree();
    assert!(files.iter().any(|(p, _)| p == "dsig-piop/src/ir.rs"));
    let v = scan(&files);
    assert!(v.is_empty(), "Law #1 violations:\n{}", v.iter().map(|v| format!("  {}:{} {}", v.path, v.line, v.rule)).collect::<Vec<_>>().join("\n"));
}

#[test]
fn ir_types_are_found() {
    let ir = ir_types(&tree());
    for t in ["PiopDescriptor", "Table", "Column", "Expr", "PolyGate", "Bus", "BusTerm", "BeforeBound", "KeccakGkrCall"] {
        assert!(ir.iter().any(|x| x == t), "{t} missing from {ir:?}");
    }
}

#[test]
fn allowlist_entries_exist_are_exact_and_each_is_needed() {
    let files = tree();
    let mut paths: Vec<&str> = AUTHORING_ALLOWLIST.iter().map(|(p, _)| *p).collect();
    let sorted = {
        let mut s = paths.clone();
        s.sort();
        s.dedup();
        s
    };
    assert_eq!(paths, sorted, "allowlist must be sorted and duplicate-free");
    for p in paths.iter().chain(IR_HOME) {
        assert!(p.ends_with(".rs") && !p.contains('*') && !p.contains(".."), "{p} is not an exact file path");
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
    let mut ffi_paths: Vec<&str> = FFI_TRANSMUTE_ALLOWLIST.iter().map(|(p, _)| *p).collect();
    let sorted = {
        let mut s = ffi_paths.clone();
        s.sort();
        s.dedup();
        s
    };
    assert_eq!(ffi_paths, sorted, "FFI allowlist must be sorted and duplicate-free");
    for p in &ffi_paths {
        assert!(p.ends_with(".rs") && !p.contains('*') && !p.contains(".."), "{p} is not an exact file path");
        assert!(files.iter().any(|(f, _)| f == p), "{p} does not exist");
    }
    // Remove each entry in turn: the tree must then fail on exactly that file, so no entry is
    // dead weight and none covers more than itself.
    for k in 0..paths.len() {
        let removed = paths.remove(k);
        let v = scan_with(&files, &paths, &ffi_paths);
        assert!(!v.is_empty(), "{removed} is on the allowlist but needs no exemption");
        assert!(v.iter().all(|x| x.path == removed), "{removed} exemption hides others: {v:?}");
        paths.insert(k, removed);
    }
    for k in 0..ffi_paths.len() {
        let removed = ffi_paths.remove(k);
        let v = scan_with(&files, &paths, &ffi_paths);
        assert!(!v.is_empty(), "{removed} is on the FFI allowlist but needs no exemption");
        assert!(v.iter().all(|x| x.path == removed && x.rule == "transmute"), "{removed} exemption hides others: {v:?}");
        ffi_paths.insert(k, removed);
    }
    assert_eq!(
        one("dsig-vulkan/src/ffi.rs", "use dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;"),
        ["pin-recomputed"],
        "the FFI exemption must not weaken descriptor-pin discipline"
    );
}

fn one(path: &str, src: &str) -> Vec<&'static str> {
    let mut files = vec![(path.to_string(), src.to_string())];
    // The real IR home supplies the IR type names.
    files.extend(tree().into_iter().filter(|(p, _)| IR_HOME.contains(&p.as_str())));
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
