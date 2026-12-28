//! The Law #1 tripwire for `ZkSlab` word circuits: constraints are authored in Lean
//! (`Dsig.Compiler.SlabCircuit`), pinned as `SLBC` bytes and interpreted by
//! `dsig_slab::slab_circuit`; Rust does not hand-construct them.
//!
//! The scanner lexes comments, string and character literals out of every non-test `.rs` file of
//! the repository (files under a `tests` directory and items behind `#[cfg(test)]` are test
//! code) and counts constraint-authoring sites:
//! * `wordsystem-constructed`: `WordSystem::new`, `::with_capacity`, `::from_entries`;
//! * `row-pushed`: `.push_lin(` and `.push_and(`;
//! * `row-literal`: a struct literal of `WordSystem`, `BitAndEntry`, `WordEntry`, `IntMul64Row`
//!   or `WordCircuitBundle`.
//!
//! [`SLAB_HOME`] is exempt: the word-system type with its Lean `WPRG` codec, and the `SLBC`
//! interpreter. Every other file must have exactly the number of sites [`SLAB_LAW1_ALLOWLIST`]
//! pins for it, and zero when it has no entry. So a new authoring file fails, a new site in an
//! open file fails, and an entry whose file was migrated (fewer sites, or none) fails until the
//! entry shrinks or is deleted. Each entry says whether its sites author rows, copy rows of a Lean
//! system, or serve a benchmark; `Author` entries are the open moves, and a new one is a decision.
//!
//! Blind spots (this is a tripwire over syntax, not a type checker): a builder reached through a
//! re-exported alias of `WordSystem`, and relations written directly as `Wiring`, lookup or
//! multiplication coprocessor calls with no word rows.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Files allowed to construct word rows. Relative to the repository root.
const SLAB_HOME: &[&str] = &["dsig-v2/crates/dsig-slab/src/slab_circuit.rs", "dsig-v2/crates/dsig-slab/src/word_ops.rs"];

/// What the pinned sites of a file do.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Does {
    /// Decides in Rust what a row says: a circuit awaiting its move to a Lean-emitted artifact.
    Author,
    /// Lays rows of a loaded Lean system out again (repeats them, or renames their words) and adds none.
    Repeat,
    /// A circuit that a benchmark compares with a coprocessor; no key is made of it.
    Bench,
}
use Does::{Author, Bench, Repeat};

/// Files outside [`SLAB_HOME`] with word-row sites, their pinned counts and what the sites do.
/// Sorted by path.
const SLAB_LAW1_ALLOWLIST: &[(&str, usize, Does)] = &[
    ("dreggference/crates/dreggference-wire/src/cohort.rs", 7, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/circuit.rs", 28, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/gadgets.rs", 7, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber.rs", 1, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber/selector.rs", 4, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/keccak_gkr/packed.rs", 3, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/ring_frob_gkr.rs", 3, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/structured.rs", 1, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle_key.rs", 1, Repeat),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard_unified.rs", 4, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/wrap/authenticated.rs", 1, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/wrap/sumcheck.rs", 4, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/wrap/transcript.rs", 1, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/wrap/twiddle.rs", 3, Author),
    ("dsig-v2/crates/dsig-sheetpan/src/vm.rs", 7, Author),
    ("dsig-v2/crates/dsig-slab/examples/binary_router.rs", 6, Bench),
    ("panzk/crates/panzk-vm/src/solana_slot/partial_zk.rs", 1, Repeat),
    ("panzk/crates/panzk-vm/src/word_ivc/arena.rs", 24, Author),
    ("panzk/crates/panzk-vm/src/word_ivc/arena/projection.rs", 3, Author),
    ("panzk/crates/panzk-vm/src/word_ivc/calls.rs", 18, Author),
    ("panzk/crates/panzk-vm/src/word_ivc/calls/projected.rs", 1, Author),
    ("panzk/crates/panzk-vm/src/word_ivc/sem.rs", 4, Author),
    ("panzk/research/bank/src/chunk_relation.rs", 5, Author),
];

const ROW_TYPES: &[&str] = &["WordSystem", "BitAndEntry", "WordEntry", "IntMul64Row", "WordCircuitBundle"];
const CONSTRUCTORS: &[&str] = &["new", "with_capacity", "from_entries"];
const ROW_PUSHERS: &[&str] = &["push_lin", "push_and"];
/// A row type followed by `{` after one of these is a definition or an `impl`, not a literal.
const NOT_A_LITERAL_AFTER: &[&str] = &["struct", "enum", "impl", "for", "trait", "mod", "dyn"];

#[derive(Clone, Debug, PartialEq, Eq)]
struct Tok {
    s: String,
    line: usize,
}

/// Tokens of `src` with comments and character literals removed; string/raw-string literals are
/// removed unless `keep_strings` is true (used to inspect `include!(...)` path arguments).
fn lex_with_options(src: &str, keep_strings: bool) -> Vec<Tok> {
    let b = src.as_bytes();
    let (mut i, mut line, mut out) = (0usize, 1usize, Vec::new());
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    while i < b.len() {
        let c = b[i];
        if c == b'\n' {
            line += 1;
            i += 1;
        } else if c.is_ascii_whitespace() {
            i += 1;
        } else if b[i..].starts_with(b"//") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i..].starts_with(b"/*") {
            let mut depth = 1;
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i..].starts_with(b"/*") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    line += usize::from(b[i] == b'\n');
                    i += 1;
                }
            }
        } else if let Some(hashes) = raw_string_open(&b[i..]) {
            let start = i;
            let start_line = line;
            i += b[i..].iter().position(|&x| x == b'"').unwrap() + 1;
            let close: Vec<u8> = std::iter::once(b'"').chain(std::iter::repeat_n(b'#', hashes)).collect();
            while i < b.len() && !b[i..].starts_with(&close) {
                line += usize::from(b[i] == b'\n');
                i += 1;
            }
            i = (i + close.len()).min(b.len());
            if keep_strings {
                out.push(Tok { s: src[start..i].to_string(), line: start_line });
            }
        } else if c == b'"' {
            let start = i;
            let start_line = line;
            i += 1;
            while i < b.len() && b[i] != b'"' {
                line += usize::from(b[i] == b'\n');
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
            if keep_strings {
                out.push(Tok { s: src[start..i].to_string(), line: start_line });
            }
        } else if c == b'\'' {
            // `'x'` and `'\n'` are character literals; anything else is a lifetime, kept as one token.
            let one = src[i + 1..].chars().next().map_or(1, char::len_utf8);
            if b.get(i + 1) == Some(&b'\\') {
                i = (i + 3..b.len()).find(|&j| b[j] == b'\'').map_or(b.len(), |j| j + 1);
            } else if b.get(i + 1 + one) == Some(&b'\'') {
                i += one + 2;
            } else {
                let start = i;
                i += 1;
                while i < b.len() && ident(b[i]) {
                    i += 1;
                }
                out.push(Tok { s: src[start..i].to_string(), line });
            }
        } else if ident(c) {
            let start = i;
            while i < b.len() && ident(b[i]) {
                i += 1;
            }
            out.push(Tok { s: src[start..i].to_string(), line });
        } else {
            let two = b[i..].starts_with(b"::");
            let len = if two { 2 } else { src[i..].chars().next().map_or(1, char::len_utf8) };
            out.push(Tok { s: src[i..i + len].to_string(), line });
            i += len;
        }
    }
    out
}

/// Tokens of `src` with comments, string, byte-string, raw-string and character literals removed.
fn lex(src: &str) -> Vec<Tok> {
    lex_with_options(src, false)
}

/// `r"`, `r#"`, `br##"`, ...: the number of `#`s of a raw string opening at the start of `b`.
fn raw_string_open(b: &[u8]) -> Option<usize> {
    let rest = b.strip_prefix(b"br").or_else(|| b.strip_prefix(b"r"))?;
    let hashes = rest.iter().take_while(|&&x| x == b'#').count();
    (rest.get(hashes) == Some(&b'"')).then_some(hashes)
}

/// Remove every item behind `#[cfg(test)]`: from the attribute through the item's `;` or the
/// brace block it opens.
fn drop_test_items(t: Vec<Tok>) -> Vec<Tok> {
    const ATTR: [&str; 7] = ["#", "[", "cfg", "(", "test", ")", "]"];
    let mut out = Vec::with_capacity(t.len());
    let mut k = 0;
    while k < t.len() {
        if ATTR.iter().enumerate().all(|(d, w)| t.get(k + d).is_some_and(|x| x.s == *w)) {
            k += ATTR.len();
            while k < t.len() && t[k].s != "{" && t[k].s != ";" {
                k += 1;
            }
            if t.get(k).is_some_and(|x| x.s == "{") {
                let mut depth = 0usize;
                while k < t.len() {
                    depth += usize::from(t[k].s == "{");
                    depth -= usize::from(t[k].s == "}");
                    k += 1;
                    if depth == 0 {
                        break;
                    }
                }
            } else {
                k += 1;
            }
        } else {
            out.push(t[k].clone());
            k += 1;
        }
    }
    out
}

/// `(line, rule)` of every constraint-authoring site in the non-test code of `src`.
fn sites(src: &str) -> Vec<(usize, &'static str)> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    let mut out = Vec::new();
    for k in 0..t.len() {
        let s = at(k);
        if s == "WordSystem" && at(k + 1) == "::" && CONSTRUCTORS.contains(&at(k + 2)) {
            out.push((t[k].line, "wordsystem-constructed"));
        }
        if s == "." && ROW_PUSHERS.contains(&at(k + 1)) && at(k + 2) == "(" {
            out.push((t[k].line, "row-pushed"));
        }
        if ROW_TYPES.contains(&s) && at(k + 1) == "{" {
            // Step back over `&`, `mut` and a lifetime to see a return type `-> &'a T {`.
            let mut j = k;
            while j > 0 && (["&", "mut"].contains(&at(j - 1)) || at(j - 1).starts_with('\'')) {
                j -= 1;
            }
            let returned = j >= 2 && at(j - 1) == ">" && at(j - 2) == "-";
            if !returned && (j == 0 || !NOT_A_LITERAL_AFTER.contains(&at(j - 1))) {
                out.push((t[k].line, "row-literal"));
            }
        }
    }
    out
}

/// The repository root when this crate sits in it (`<root>/dsig-v2/crates/dsig-slab`), and the
/// standalone `dsig-v2` checkout's parent otherwise; scanned paths are relative to it either way.
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap().to_path_buf()
}

/// Fail closed on unreadable `.rs` source files so no file can silently vanish from the AST scan.
fn read_rust_source(path: &Path, rel: &str) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("slab_law1_ast_gate failed closed: unreadable Rust file {rel} ({}): {e}", path.display()))
}

fn collect(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("slab_law1_ast_gate failed closed: unreadable dir {}: {e}", dir.display()))
        .map(|e| e.expect("readable dir entry").path())
        .collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if p.is_dir() {
            if !name.starts_with('.')
                && name != "target"
                && name != "tests"
                && name != "notes"
                && name != "node_modules"
            {
                collect(&p, root, out);
            }
        } else if name.ends_with(".rs") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            out.push((rel.clone(), read_rust_source(&p, &rel)));
        }
    }
}

/// Resolve an out-of-line module declaration (`mod name;` or `#[path = "rel"] mod name;`) in
/// `parent_path` to candidate repo-relative paths.
fn resolve_mod_candidates(parent_path: &str, mod_name: &str, explicit_path: Option<&str>) -> Vec<String> {
    let parent = Path::new(parent_path);
    let dir = parent.parent().unwrap_or_else(|| Path::new(""));
    let stem = parent.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    let norm = |p: PathBuf| p.to_string_lossy().replace('\\', "/");
    if let Some(rel) = explicit_path {
        let mut out = vec![norm(dir.join(rel))];
        if stem != "lib" && stem != "main" && stem != "mod" {
            out.push(norm(dir.join(stem).join(rel)));
        }
        return out;
    }
    if stem == "lib" || stem == "main" || stem == "mod" {
        vec![norm(dir.join(format!("{mod_name}.rs"))), norm(dir.join(mod_name).join("mod.rs"))]
    } else {
        vec![
            norm(dir.join(stem).join(format!("{mod_name}.rs"))),
            norm(dir.join(stem).join(mod_name).join("mod.rs")),
        ]
    }
}

/// Extract quoted string value from `#[path = "..."]` in a raw source line prefix.
fn parse_path_attr(attr_line: &str) -> Option<&str> {
    let rest = attr_line.trim().strip_prefix("#[path")?.trim_start().strip_prefix('=')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    let tail = rest[end + 1..].trim();
    tail.starts_with(']').then_some(&rest[..end])
}

/// Out-of-line `.rs` files declared exclusively behind `#[cfg(test)] mod ...;` in their parent
/// module (never included as a non-test module anywhere).
fn cfg_test_submodule_paths(files: &[(String, String)]) -> HashSet<String> {
    let present: HashSet<&str> = files.iter().map(|(p, _)| p.as_str()).collect();
    let mut test_only = HashSet::new();
    let mut non_test = HashSet::new();
    for (path, src) in files {
        let mut pending_cfg_test = false;
        let mut pending_path: Option<String> = None;
        for raw in src.lines() {
            let line = raw.trim();
            if line.is_empty() || line.starts_with("//") {
                continue;
            }
            if line.starts_with("#[") {
                if line == "#[cfg(test)]" {
                    pending_cfg_test = true;
                } else if let Some(p) = parse_path_attr(line) {
                    pending_path = Some(p.to_string());
                }
                continue;
            }
            if let Some(after_mod) = line
                .strip_prefix("mod ")
                .or_else(|| line.strip_prefix("pub mod "))
                .or_else(|| line.strip_prefix("pub(crate) mod "))
            {
                let name = after_mod.trim().trim_end_matches(';').trim();
                let is_out_of_line = line.ends_with(';') && !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
                if is_out_of_line {
                    for cand in resolve_mod_candidates(path, name, pending_path.as_deref()) {
                        if present.contains(cand.as_str()) {
                            if pending_cfg_test {
                                test_only.insert(cand);
                            } else {
                                non_test.insert(cand);
                            }
                        }
                    }
                }
            }
            pending_cfg_test = false;
            pending_path = None;
        }
    }
    test_only.into_iter().filter(|p| !non_test.contains(p)).collect()
}

/// Every non-test `.rs` file of each top-level directory that holds Rust crates (cached once).
fn tree() -> &'static [(String, String)] {
    static TREE: OnceLock<Vec<(String, String)>> = OnceLock::new();
    TREE.get_or_init(|| {
        let root = repo_root();
        let mut files = Vec::new();
        let mut tops: Vec<PathBuf> = std::fs::read_dir(&root)
            .unwrap_or_else(|e| panic!("unreadable repo root {}: {e}", root.display()))
            .map(|e| e.expect("readable root entry").path())
            .collect();
        tops.sort();
        for top in tops {
            let hidden = top.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.'));
            if top.is_dir() && !hidden && (top.join("crates").is_dir() || top.join("Cargo.toml").is_file()) {
                collect(&top, &root, &mut files);
            }
        }
        let test_mods = cfg_test_submodule_paths(&files);
        files.retain(|(p, _)| !test_mods.contains(p));
        files
    })
}

fn top_dir_present(path: &str) -> bool {
    repo_root().join(path.split('/').next().unwrap()).is_dir()
}

#[test]
fn every_file_has_exactly_its_pinned_site_count() {
    let files = tree();
    for home in SLAB_HOME {
        assert!(files.iter().any(|(p, _)| p == home), "{home} is missing");
    }
    let mut wrong = Vec::new();
    for (path, text) in files {
        if SLAB_HOME.contains(&path.as_str()) {
            continue;
        }
        let found = sites(text);
        let pinned = SLAB_LAW1_ALLOWLIST.iter().find(|(p, ..)| p == path).map_or(0, |&(_, n, _)| n);
        if found.len() != pinned {
            let lines: Vec<String> = found.iter().map(|(l, r)| format!("{l}:{r}")).collect();
            wrong.push(format!("  {path}: {} sites, {pinned} pinned [{}]", found.len(), lines.join(" ")));
        }
    }
    assert!(
        wrong.is_empty(),
        "Rust-authored ZkSlab constraints differ from SLAB_LAW1_ALLOWLIST (author the circuit in Lean and run it \
         through dsig_slab::slab_circuit; shrink or delete the entry of a migrated file):\n{}",
        wrong.join("\n")
    );
}

#[test]
fn allowlist_is_sorted_and_has_no_stale_entry() {
    let files = tree();
    for pair in SLAB_LAW1_ALLOWLIST.windows(2) {
        assert!(pair[0].0 < pair[1].0, "{} and {} are out of order or duplicated", pair[0].0, pair[1].0);
    }
    for &(path, pinned, does) in SLAB_LAW1_ALLOWLIST {
        assert!((does == Bench) == path.contains("/examples/"), "{path}: only an example is a benchmark");
        assert!(pinned > 0, "{path} pins zero sites: delete the entry");
        assert!(!SLAB_HOME.contains(&path), "{path} is a home, not an open move");
        assert!(!path.contains("/tests/"), "{path} is test code");
        if top_dir_present(path) {
            assert!(files.iter().any(|(p, _)| p == path), "{path} no longer exists: delete the entry");
        }
    }
}

#[test]
fn rules_bite_on_code_and_not_on_prose_or_tests() {
    let planted = r##"
        fn build(n: usize) -> WordSystem {
            let mut sys = WordSystem::new(n);
            sys.push_lin(&a, &b, &c);
            sys.push(BitAndEntry { a, b, c });
            let row = IntMul64Row { lhs, rhs, lo, hi };
            sys
        }
    "##;
    let rules: Vec<&str> = sites(planted).into_iter().map(|(_, r)| r).collect();
    assert_eq!(rules, ["wordsystem-constructed", "row-pushed", "row-literal", "row-literal"]);
    assert_eq!(sites(planted)[0].0, 3);

    let quiet = r##"
        //! Prose: `WordSystem::new(4)` then `sys.push_lin(..)`.
        /* block: WordSystem::with_capacity(1, 2, 3) /* nested: x.push_lin(a, b, c) */ */
        const DOC: &str = "WordSystem::new(4).push_lin(a, b, c)";
        const RAW: &str = r#"BitAndEntry { a: "x" }"#;
        pub struct WordSystem { pub word_count: usize }
        impl WordSystem { pub fn word_vars(&self) -> usize { 0 } }
        impl<'a> Co<'a> for WordSystem { }
        fn load(bytes: &[u8]) -> WordSystem { WordSystem::from_bytes(bytes).unwrap() }
        fn tick<'a, 'b>(x: &'a WordSystem, c: char) -> bool { c == '{' || c == '\'' || c == 'é' }
        fn view<'a>(x: &'a Holder) -> &'a WordSystem { &x.sys }
        fn view_mut(x: &mut Holder) -> &mut WordSystem { &mut x.sys }
        #[cfg(test)]
        fn relaxed() -> WordSystem { WordSystem::new(1) }
        #[cfg(test)]
        mod tests {
            fn fixture() { let mut s = WordSystem::new(2); s.push_lin(&a, &b, &c); }
        }
    "##;
    assert_eq!(sites(quiet), []);

    let borrowed = "fn f() { let s = &WordSystem { word_count: 1, terms: t, row_offs: o, consts: c }; g(&mut BitAndEntry { a, b, c }); }";
    assert_eq!(sites(borrowed).len(), 2);

    let after_tests = "#[cfg(test)] mod tests { fn f() { { } } } fn g() { WordSystem::from_entries(1, e); }";
    assert_eq!(sites(after_tests), [(1, "wordsystem-constructed")]);
}

/// True iff `name` is an SLBC circuit decoder function name (`from_slbc*`, `decode_slbc*`,
/// `parse_slbc*`, `load_slbc*`, `read_slbc*`).
fn is_slbc_decoder_fn_name(name: &str) -> bool {
    ["from_slbc", "decode_slbc", "parse_slbc", "load_slbc", "read_slbc"]
        .iter()
        .any(|prefix| name == *prefix || name.starts_with(&format!("{prefix}_")))
}

#[test]
fn the_interpreter_is_the_only_slbc_loader() {
    // `work.rs` decodes nothing: its `from_slbc` calls the interpreter's and reads ports off the result.
    let by_the_interpreter = "dsig-v2/crates/dsig-sheetpan/src/transition/prefix/work.rs";
    let files = tree();
    let loaders: Vec<&str> = files
        .iter()
        .filter(|(_, text)| {
            drop_test_items(lex(text))
                .windows(2)
                .any(|w| w[0].s == "fn" && is_slbc_decoder_fn_name(&w[1].s))
        })
        .map(|(p, _)| p.as_str())
        .collect();
    assert_eq!(loaders, [by_the_interpreter, "dsig-v2/crates/dsig-slab/src/slab_circuit.rs"]);
    let text = &files.iter().find(|(p, _)| p == by_the_interpreter).unwrap().1;
    assert!(text.contains("LoadedSlabCircuit::from_slbc_bytes(bytes)"), "{by_the_interpreter} no longer goes through the interpreter");
}

// ------------------------------------------------------------------------------------------------
// Transparent provers (ATL-P11-3)
// ------------------------------------------------------------------------------------------------

/// Files whose non-test code opens a transparent (non-zero-knowledge) slab proof:
/// `SlabProver::commit`, `SlabProver::commit_with_params` or `SlabOuterLabProver::commit`, with
/// their pinned site counts. Every proof over private witness data (pool spends, veiled pages,
/// passkeys, zkTLS records, spine answers, agent continuations, membrane fills, Sheetpan object
/// proofs) goes through the hiding `ZkSlabProver` instead, and its envelope states
/// `dsig_slab::zk::assert_hiding` of its proof type. Sorted by path; the list only shrinks.
///
/// * Public witness: the Sheetpan receipt-chain step and its compressed tip (the receipts are
///   published in the block body), and the nullifier-tree insertions (public eternal
///   nullifiers and tree paths), and the recursion's nodes (`transition/prefix`, `transition/wrap`,
///   whose witness is the children's proofs, which their receiver may read).
/// * The caller's choice: `dsig-slab`'s own transparent ending of a circuit (`slab_circuit.rs`) and
///   of deferred steps (`deferred.rs`), and the explicit public-witness mode shared by RV, sBPF CFG and public
///   Hotwire books. The gate pins the shared commitment and its callers below.
///   It does not see who calls these APIs with what.
/// * The synthetic slot in canonical_markets/fixtures.rs. Both its
///   deterministic-testing guard and its exact commitment are pinned below.
/// * Research drivers over public chain data or fixed inputs: `evm-quad`, `research/bank`.
/// * The cross-vendor SHOUT benchmark commits only to synthetic indexed reads. Pin the
///   generator seed and the route from that fixture to its commitment below.
/// * Hazards with no private-witness production caller (examples, the dev harness, tests), to be
///   gated or deleted: `panzk-xorand` `prove_blake3_compress` and the
///   `BinPcs` / `OuterLab71` modes of `SemVmProgram::prove`.
const TRANSPARENT_PROVER_ALLOWLIST: &[(&str, usize)] = &[
    ("dreggference/research/evm-quad/src/main.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/nft_step.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/step.rs", 2),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/prefix/terminal.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/transition/wrap/opening.rs", 1),
    ("dsig-v2/crates/dsig-slab/examples/binary_router.rs", 1),
    ("dsig-v2/crates/dsig-slab/examples/cross_vendor_roofline.rs", 1),
    ("dsig-v2/crates/dsig-slab/examples/link_cost.rs", 2),
    ("dsig-v2/crates/dsig-slab/src/cfg_slab.rs", 1),
    ("dsig-v2/crates/dsig-slab/src/deferred.rs", 2),
    ("dsig-v2/crates/dsig-slab/src/slab_circuit.rs", 2),
    ("hfhss/spikes/fhe_native/xorand_ddlgn/src/main.rs", 1),
    ("panzk/crates/panzk-ledger/src/solana_squared/canonical_markets/fixtures.rs", 1),
    ("panzk/crates/panzk-vm/src/sem_vm.rs", 2),
    ("panzk/crates/panzk-voleith/examples/scale.rs", 1),
    ("panzk/crates/panzk-voleith/examples/sha256_spine.rs", 1),
    ("panzk/crates/panzk-xorand/examples/sha256.rs", 2),
    ("panzk/crates/panzk-xorand/src/blake3.rs", 1),
    ("panzk/research/bank/src/proof.rs", 1),
];

/// `(line)` of every transparent prover opened in the non-test code of `src`.
fn transparent_sites(src: &str) -> Vec<usize> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    (0..t.len())
        .filter(|&k| {
            let commit = matches!(at(k + 2), "commit" | "commit_with_params");
            matches!(at(k), "SlabProver" | "SlabOuterLabProver") && at(k + 1) == "::" && commit
        })
        .map(|k| t[k].line)
        .collect()
}

#[test]
fn transparent_provers_open_only_where_the_witness_is_public() {
    let files = tree();
    let mut wrong = Vec::new();
    for (path, text) in files {
        let found = transparent_sites(text);
        let pinned = TRANSPARENT_PROVER_ALLOWLIST.iter().find(|(p, _)| p == path).map_or(0, |&(_, n)| n);
        if found.len() != pinned {
            wrong.push(format!("  {path}: {} sites, {pinned} pinned {found:?}", found.len()));
        }
    }
    assert!(
        wrong.is_empty(),
        "transparent slab provers differ from TRANSPARENT_PROVER_ALLOWLIST (prove private witnesses with \
         ZkSlabProver / prove_slab_circuit; shrink or delete the entry of a migrated file):\n{}",
        wrong.join("\n")
    );
    for pair in TRANSPARENT_PROVER_ALLOWLIST.windows(2) {
        assert!(pair[0].0 < pair[1].0, "{} and {} are out of order or duplicated", pair[0].0, pair[1].0);
    }
    for &(path, pinned) in TRANSPARENT_PROVER_ALLOWLIST {
        assert!(pinned > 0, "{path} pins zero sites: delete the entry");
        if top_dir_present(path) {
            assert!(files.iter().any(|(p, _)| p == path), "{path} no longer exists: delete the entry");
        }
    }
}

/// A count alone would permit moving the commitment into the hiding arm or substituting a
/// different include for the build script's source digest. Pin the tokens as well.
#[test]
fn rv_transparent_commit_and_wire_source_digest_stay_in_place() {
    let pins = [
        ("dsig-v2/crates/dsig-slab/src/cfg_slab.rs", r"
            CfgMode::Hiding(_) => Err(CfgError::Proof),
            CfgMode::Transparent(target) => {
                let mut t = BinTranscript::new(tag);
                let p = SlabProver::commit(layout, words, target, DEST, statement, &mut t)
        "),
        ("dsig-v2/crates/dsig-slab/src/cfg_slab.rs", r"
            CfgMode::Transparent(_) => {
                let (mut p, mut t) = mode.commit_public_table(
                    self.tag, self.layout.clone(), fill(rng)?, &self.statement,
                )?;
        "),
        ("dsig-v2/crates/dsig-slab/src/skew_mosaic/hotwire/full.rs", r"
            let SkewMode::Transparent(target) = mode else {
                return Err(Error::Proof);
            };
        "),
        ("dsig-v2/crates/dsig-slab/src/skew_mosaic/hotwire/full.rs", r"
            pub fn prove_public_hotwire_book(
                book: &SkewMosaicBook,
                statement: &Statement,
                public_witness: &[u8],
                active: &[usize],
                mode: SkewMode,
                rng: &mut XofRng,
            ) -> Result<Vec<u8>> {
                let (target, steps) = inputs(book, statement, active, mode)?;
                let hot = book.prepare_hotwire(statement, public_witness, steps)?;
        "),
        ("dsig-v2/crates/dsig-slab/src/skew_mosaic/hotwire/full.rs", r"
            let (mut p, mut t) = SkewMode::Transparent(target).commit_public_table(
                TAG, plan.layout.clone(), words, &plan.statement(s, target)?,
            )?;
        "),
        ("dsig-v2/crates/dsig-slab/examples/cross_vendor_roofline.rs", r"
            let mut rng = dsig_field::rng::SplitMix64::new(0x5100_0017);
            let arena: Vec<_> = (0..1usize << log_k).map(|_| rng.next_u64()).collect();
        "),
        ("dsig-v2/crates/dsig-slab/examples/cross_vendor_roofline.rs", r#"
            let (layout, co, words) = indexed_reads(16, 14);
            let (target, dest) = (BinTarget::Classical128, Destination::Offchain);
            let tx = || BinTranscript::new(b"cross-vendor/shout/v1");
            let mut t = tx();
            let mut rng = XofRng::from_seed([0x51; 32]);
            let start = std::time::Instant::now();
            let mut p = SlabProver::commit(layout.clone(), words, target, dest, b"reads", &mut t).unwrap();
        "#),
        ("panzk/crates/panzk-ledger/src/solana_squared/canonical_markets.rs", r#"
            #[cfg(any(test, feature = "deterministic-testing"))]
            pub mod fixtures;
        "#),
        ("panzk/crates/panzk-ledger/src/solana_squared/canonical_markets/fixtures.rs", r#"
            let mut t = BinTranscript::new(b"a slot made up");
            let mut p = SlabProver::commit_with_params(layout, words, params, b"a slot made up", &mut t).expect("a table");
        "#),
        ("dsig-v2/crates/dsig-solana-wire/src/lib.rs", r#"
            include!(concat!(env!("OUT_DIR"), "/sources.rs"));
        "#),
    ];
    // The direct site count must not conceal a new route through the shared
    // helper. Its sole definition and both callers are pinned here.
    let uses = tree().iter()
        .filter(|(_, src)| src.contains("commit_public_table"))
        .map(|(_, src)| drop_test_items(lex(src)).iter().filter(|t| t.s == "commit_public_table").count())
        .sum::<usize>();
    assert_eq!(uses, 3, "unexpected route to a transparent table");
    for (path, expected) in pins {
        let (_, src) = tree().iter().find(|(p, _)| p == path).unwrap();
        let tokens = drop_test_items(lex_with_options(src, true));
        let pin = lex_with_options(expected, true);
        assert!(
            tokens.windows(pin.len()).any(|w| w.iter().zip(&pin).all(|(a, b)| a.s == b.s)),
            "{path} lost its pinned site: {expected}"
        );
    }
}

#[test]
fn the_transparent_rule_bites_on_code_and_not_on_the_hiding_prover() {
    let planted = r#"
        fn leak(w: Vec<u64>) { let p = SlabProver::commit(l, w, t, d, s, &mut tr); }
        fn leak2(w: Vec<u64>) { let p = dsig_slab::SlabProver::commit_with_params(l, w, pp, s, &mut tr); }
        fn tip(w: Vec<u64>) { let p = SlabOuterLabProver::commit(a, l, w, s, &mut r, &mut tr); }
        fn hide(w: &[u64]) { let p = ZkSlabProver::commit_uniform(l, w, &sh, s, dsig_binfield::BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut r, &mut tr); }
        // SlabProver::commit(l, w, t, d, s, &mut tr) in prose
        #[cfg(test)]
        mod tests { fn fixture() { SlabProver::commit(l, w, t, d, s, &mut tr); } }
    "#;
    assert_eq!(transparent_sites(planted), [2, 3, 4]);

    let fake_tree = vec![
        (
            "c/src/foo.rs".to_string(),
            "#[cfg(test)]\nmod tests;\n#[cfg(test)]\n#[path = \"q_tests.rs\"]\nmod q;\nmod prod_tests;\n".to_string(),
        ),
        ("c/src/foo/tests.rs".to_string(), "fn t() {}".to_string()),
        ("c/src/q_tests.rs".to_string(), "fn q() {}".to_string()),
        ("c/src/foo/prod_tests.rs".to_string(), "fn p() {}".to_string()),
    ];
    let skipped = cfg_test_submodule_paths(&fake_tree);
    assert!(skipped.contains("c/src/foo/tests.rs"));
    assert!(skipped.contains("c/src/q_tests.rs"));
    assert!(!skipped.contains("c/src/foo/prod_tests.rs"));
}

// ------------------------------------------------------------------------------------------------
// `include!(...)` escapes, gated-type aliases, Tripwire A (zero-entropy seed fallback) &
// Tripwire B (non-test `ZoleanDeclKind::Axiom` outside loader/exporter boundary)
// ------------------------------------------------------------------------------------------------

/// Non-test files permitted to invoke `include!(...)`: tables and constants that Lean or a build
/// script writes, in `faest/lease.rs` two pinned upstream modules, and in the crates split from
/// `panzk-zkvm` and the node source files of this tree, which are scanned where they stand,
/// ratcheted `<= max_allowed`; any `include!(...)` referencing `tests` or `notes` is banned
/// unconditionally everywhere.
const INCLUDE_MACRO_MAX_ALLOWLIST: &[(&str, usize)] = &[
    ("dreggference/crates/dreggference-lease/src/program.rs", 1),
    ("dreggference/crates/dreggference-sdk/src/dreggfi_router/ledger.rs", 1),
    ("dreggference/research/faest/lease.rs", 2),
    ("dsig-v2/crates/dsig-sheetpan/src/lean_piece.rs", 1),
    ("dsig-v2/crates/dsig-solana-wire/src/field.rs", 1),
    ("dsig-v2/crates/dsig-solana-wire/src/lib.rs", 1),
    ("dsig-v2/crates/dsig-solana-wire/src/samasika.rs", 1),
    ("dsig-v2/crates/dsig-solana-wire/src/slab.rs", 1),
    ("panzk/crates/panzk-ledger/src/lib.rs", 1),
    ("panzk/crates/panzk-ledger/src/solana_squared/bounty_hunter_tests.rs", 1),
    // `rollup_anchor.rs`, beside it and scanned where it stands: one verifier of rollup anchors as text, for the ledger and a guest.
    ("panzk/crates/panzk-ledger/src/solana_squared/l2_rollup_finality.rs", 1),
    ("panzk/crates/solana-squared-node/src/lib.rs", 4),
    ("panzk/crates/solana-squared-rehearsal/src/rehearse/mod.rs", 1),
    ("panzk/crates/solana-squared-runtime/src/l1_tests.rs", 1),
    ("panzk/crates/solana-squared-web/src/front.rs", 1),
];

const GATED_IDENTIFIERS: &[&str] = &[
    "WordSystem",
    "BitAndEntry",
    "WordEntry",
    "IntMul64Row",
    "WordCircuitBundle",
    "SlabProver",
    "SlabOuterLabProver",
    "ZoleanDeclKind",
];

/// `(line, kind)` for every `include!(...)` invocation in non-test code of `src`.
/// `kind` is `"include-unscanned-escape"` if any string literal inside `include!(...)` references
/// `tests` or `notes`, and `"include-macro"` otherwise.
fn include_macro_sites(src: &str) -> Vec<(usize, &'static str)> {
    let t = drop_test_items(lex_with_options(src, true));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    let mut out = Vec::new();
    let mut k = 0usize;
    while k + 2 < t.len() {
        if at(k) == "include" && at(k + 1) == "!" && matches!(at(k + 2), "(" | "[" | "{") {
            let line = t[k].line;
            let (open, close) = match at(k + 2) {
                "(" => ("(", ")"),
                "[" => ("[", "]"),
                _ => ("{", "}"),
            };
            let mut depth = 0usize;
            let mut escapes_unscanned = false;
            let mut j = k + 2;
            while j < t.len() {
                let s = at(j);
                depth += usize::from(s == open);
                depth -= usize::from(s == close);
                if (s.starts_with('"') || s.starts_with("r\"") || s.starts_with("r#"))
                    && (s.contains("tests/")
                        || s.contains("/tests")
                        || s.contains("tests\\")
                        || s.contains("\\tests")
                        || s.contains("notes/")
                        || s.contains("/notes"))
                {
                    escapes_unscanned = true;
                }
                j += 1;
                if depth == 0 {
                    break;
                }
            }
            out.push((line, if escapes_unscanned { "include-unscanned-escape" } else { "include-macro" }));
            k = j;
        } else {
            k += 1;
        }
    }
    out
}

/// `(line, ident)` for any `type Alias = ... GatedType` or `use ... GatedType as Alias` in non-test
/// code that could otherwise disguise constructor calls from lexical tripwires.
fn gated_alias_sites(src: &str) -> Vec<(usize, &'static str)> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    let mut out = Vec::new();
    let mut k = 0usize;
    while k < t.len() {
        if at(k) == "type" {
            let line = t[k].line;
            let mut saw_eq = false;
            let mut j = k + 1;
            while j < t.len() && at(j) != ";" && at(j) != "{" {
                if at(j) == "=" {
                    saw_eq = true;
                } else if saw_eq
                    && let Some(&g) = GATED_IDENTIFIERS.iter().find(|&&g| g == at(j))
                {
                    out.push((line, g));
                }
                j += 1;
            }
            k = j + 1;
        } else if let Some(&g) = GATED_IDENTIFIERS.iter().find(|&&g| g == at(k))
            && at(k + 1) == "as"
            && at(k + 2) != "_"
        {
            out.push((t[k].line, g));
            k += 3;
        } else {
            k += 1;
        }
    }
    out
}

fn is_fresh_seed_helper_name(name: &str) -> bool {
    let segs: Vec<&str> = name.split('_').collect();
    (segs.contains(&"fresh") && segs.iter().any(|s| *s == "seed" || *s == "seeds")) || name == "split_prover_seeds"
}

fn is_zero_32_byte_array_at(t: &[Tok], m: usize) -> bool {
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    at(m) == "["
        && matches!(at(m + 1), "0" | "0u8" | "0_u8")
        && at(m + 2) == ";"
        && matches!(at(m + 3), "32" | "32usize" | "32_usize")
        && at(m + 4) == "]"
}

fn is_mutable_buffer_init(t: &[Tok], body_open: usize, m: usize) -> bool {
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    // Peel at most one mutable-buffer wrapper (`Zeroizing::new(...)` or `SecretBuffer([...])`).
    let eq_pos = if m >= 4 && [at(m - 4), at(m - 3), at(m - 2), at(m - 1)] == ["Zeroizing", "::", "new", "("] {
        m.checked_sub(5)
    } else if m >= 6
        && [at(m - 6), at(m - 5), at(m - 4), at(m - 3), at(m - 2), at(m - 1)]
            == ["zeroize", "::", "Zeroizing", "::", "new", "("]
    {
        m.checked_sub(7)
    } else if m >= 3 && [at(m - 3), at(m - 2), at(m - 1)] == ["SecretBuffer", "(", "["] {
        m.checked_sub(4)
    } else {
        m.checked_sub(1)
    };
    let Some(eq_idx) = eq_pos else {
        return false;
    };
    if eq_idx <= body_open || at(eq_idx) != "=" {
        return false;
    }
    // Walk left to the start of the enclosing statement at bracket/paren depth 0.
    let mut depth = 0isize;
    let mut stmt_start = body_open + 1;
    let mut p = eq_idx;
    while p > body_open + 1 {
        p -= 1;
        match at(p) {
            ")" | "]" => depth += 1,
            "(" | "[" => depth -= 1,
            ";" | "{" | "}" if depth == 0 => {
                stmt_start = p + 1;
                break;
            }
            _ => {}
        }
    }
    // Skip leading `#[...]` attributes on the statement.
    let mut s = stmt_start;
    while s + 1 < eq_idx && at(s) == "#" && at(s + 1) == "[" {
        let mut adepth = 0usize;
        s += 1;
        while s < eq_idx {
            adepth += usize::from(at(s) == "[");
            adepth -= usize::from(at(s) == "]");
            s += 1;
            if adepth == 0 {
                break;
            }
        }
    }
    at(s) == "let" && at(s + 1) == "mut"
}

/// Tripwire A: lines inside non-test `fresh_*seed` / `split_prover_seeds` helpers that materialize
/// an immutable or fallback `[0u8; 32]` / `[0; 32]` zero-entropy seed.
fn zero_entropy_seed_sites(src: &str) -> Vec<usize> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    let mut out = Vec::new();
    let mut k = 0usize;
    while k + 1 < t.len() {
        if at(k) == "fn" && is_fresh_seed_helper_name(at(k + 1)) {
            let mut j = k + 2;
            let mut gdepth = 0isize;
            while j < t.len() {
                match at(j) {
                    "(" if gdepth == 0 => break,
                    ";" | "{" if gdepth == 0 => break,
                    "[" | "(" => gdepth += 1,
                    "]" | ")" => gdepth -= 1,
                    _ => {}
                }
                j += 1;
            }
            if at(j) != "(" {
                k = j + 1;
                continue;
            }
            let mut pdepth = 0usize;
            while j < t.len() {
                pdepth += usize::from(at(j) == "(");
                pdepth -= usize::from(at(j) == ")");
                j += 1;
                if pdepth == 0 {
                    break;
                }
            }
            let mut rdepth = 0isize;
            while j < t.len() {
                match at(j) {
                    "{" | ";" if rdepth == 0 => break,
                    "[" | "(" => rdepth += 1,
                    "]" | ")" => rdepth -= 1,
                    _ => {}
                }
                j += 1;
            }
            if at(j) != "{" {
                k = j + 1;
                continue;
            }
            let body_open = j;
            let mut bdepth = 0usize;
            while j < t.len() {
                bdepth += usize::from(at(j) == "{");
                bdepth -= usize::from(at(j) == "}");
                j += 1;
                if bdepth == 0 {
                    break;
                }
            }
            let body_close = j;
            for m in (body_open + 1)..body_close.saturating_sub(4) {
                if !is_zero_32_byte_array_at(&t, m) {
                    continue;
                }
                // `if entropy == [0; 32] { return Err(..) }` is the refusal this rule asks for.
                let compared = {
                    let e = if at(m - 1) == "&" { m - 2 } else { m - 1 };
                    at(e) == "==" || at(e) == "!=" || at(e) == "=" && matches!(at(e - 1), "=" | "!")
                };
                // Passkey seed splitting performs the same refusal in constant time.
                let rejects_zero = m >= body_open + 10
                    && [at(m - 9), at(m - 8), at(m - 7), at(m - 6), at(m - 5), at(m - 4)]
                        == ["if", "dregg_tab", "::", "ct_eq_32", "(", "&"]
                    && [at(m - 2), at(m - 1)] == [",", "&"]
                    && [at(m + 5), at(m + 6), at(m + 7), at(m + 8), at(m + 9)] == [")", "{", "return", "Err", "("];
                if !compared && !rejects_zero && !is_mutable_buffer_init(&t, body_open, m) {
                    out.push(t[m].line);
                }
            }
            k = body_close;
        } else {
            k += 1;
        }
    }
    out
}

/// Loader/exporter boundary modules allowed to decode or emit `ZoleanDeclKind::Axiom` from
/// verified `.olean` / `ZLFACE` artifacts.
const ZOLEAN_AXIOM_BOUNDARY_HOME: &[&str] = &[
    "panzk/crates/panzk-vm/src/zolean.rs",
    "panzk/crates/panzk-vm/src/zolean_export.rs",
];

/// Ratcheted legacy ceiling (`<= max_allowed`) for Tripwire B: non-test `ZoleanDeclKind::Axiom`
/// construction sites outside [`ZOLEAN_AXIOM_BOUNDARY_HOME`]. Sorted by path; only shrinks.
/// `protocol_lab/zolean.rs` smuggles one in to show the checker refusing it. `hol_to_lean.rs` reads
/// the base environment of Lean's bridge, and a receiver there adds a HOL theorem as an axiom after
/// `verify_closed` accepted its certificate.
const ZOLEAN_AXIOM_MAX_ALLOWLIST: &[(&str, usize)] = &[
    ("dreggference/crates/dreggference-node/src/protocol_lab/zolean.rs", 1),
    ("panzk/crates/panzk-vm/src/pancake_weld.rs", 2),
    ("panzk/crates/panzk-vm/src/proof_compiler.rs", 6),
    ("panzk/crates/panzk-vm/src/rv64im_gpt.rs", 2),
    ("panzk/crates/panzk-vm/src/zolean/hol_to_lean.rs", 2),
];

/// Tripwire B: lines in non-test code constructing or importing `ZoleanDeclKind::Axiom` (including
/// `ZoleanDeclKind::*` or `ZoleanDeclKind::{..., Axiom, ...}` imports).
fn zolean_axiom_sites(src: &str) -> Vec<usize> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    let mut out = Vec::new();
    let mut k = 0usize;
    while k + 2 < t.len() {
        if at(k) == "ZoleanDeclKind" && at(k + 1) == "::" {
            if matches!(at(k + 2), "Axiom" | "*") {
                out.push(t[k].line);
                k += 3;
                continue;
            } else if at(k + 2) == "{" {
                let mut depth = 0usize;
                let mut j = k + 2;
                while j < t.len() {
                    depth += usize::from(at(j) == "{");
                    depth -= usize::from(at(j) == "}");
                    if at(j) == "Axiom" {
                        out.push(t[j].line);
                    }
                    j += 1;
                    if depth == 0 {
                        break;
                    }
                }
                k = j;
                continue;
            }
        }
        k += 1;
    }
    out
}

#[test]
fn no_include_escapes_into_tests_or_gated_aliases() {
    let files = tree();
    let mut bad_includes = Vec::new();
    let mut bad_aliases = Vec::new();
    for (path, text) in files {
        let inc = include_macro_sites(text);
        for &(line, kind) in &inc {
            if kind == "include-unscanned-escape" {
                bad_includes.push(format!("  {path}:{line}: include!(...) escapes into unscanned tests/ or notes/"));
            }
        }
        let max_inc = INCLUDE_MACRO_MAX_ALLOWLIST.iter().find(|(p, _)| p == path).map_or(0, |&(_, n)| n);
        if inc.len() > max_inc {
            bad_includes.push(format!("  {path}: {} include!(...) sites > {max_inc} allowed {inc:?}", inc.len()));
        }
        if !SLAB_HOME.contains(&path.as_str()) {
            for (line, g) in gated_alias_sites(text) {
                bad_aliases.push(format!("  {path}:{line}: alias of gated type `{g}`"));
            }
        }
    }
    assert!(
        bad_includes.is_empty(),
        "unapproved or test-escaping include!(...) in non-test code:\n{}",
        bad_includes.join("\n")
    );
    assert!(
        bad_aliases.is_empty(),
        "type or `use ... as` alias of AST-gated construct in non-test code:\n{}",
        bad_aliases.join("\n")
    );
}

#[test]
fn tripwire_a_no_silent_wasm_zero_entropy_fallback_in_seed_helpers() {
    let files = tree();
    let mut violations = Vec::new();
    for (path, text) in files {
        let found = zero_entropy_seed_sites(text);
        if !found.is_empty() {
            violations.push(format!("  {path}: zero-entropy seed site(s) at lines {found:?}"));
        }
    }
    assert!(
        violations.is_empty(),
        "Tripwire A violated: silent `[0u8; 32]` zero-entropy fallback inside a `fresh_*seed` helper \
         (fail closed with `Err` when OS/WebCrypto CSPRNG and host entropy are unavailable):\n{}",
        violations.join("\n")
    );
}

#[test]
fn tripwire_b_no_prover_minted_zolean_axioms_outside_loader_exporter_boundary() {
    let files = tree();
    for pair in ZOLEAN_AXIOM_MAX_ALLOWLIST.windows(2) {
        assert!(pair[0].0 < pair[1].0, "{} and {} are out of order", pair[0].0, pair[1].0);
    }
    let mut violations = Vec::new();
    for (path, text) in files {
        if ZOLEAN_AXIOM_BOUNDARY_HOME.contains(&path.as_str()) {
            continue;
        }
        let found = zolean_axiom_sites(text);
        let max_allowed = ZOLEAN_AXIOM_MAX_ALLOWLIST.iter().find(|(p, _)| p == path).map_or(0, |&(_, n)| n);
        if found.len() > max_allowed {
            violations.push(format!(
                "  {path}: {} non-test `ZoleanDeclKind::Axiom` site(s) > {max_allowed} ratcheted ceiling at lines {found:?}",
                found.len()
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "Tripwire B violated: non-test `ZoleanDeclKind::Axiom` constructed outside the `.zolean` loader/exporter \
         boundary (`zolean.rs` / `zolean_export.rs`):\n{}",
        violations.join("\n")
    );
}

#[test]
fn new_hardened_tripwires_bite_on_planted_bypasses() {
    // 1. Unreadable `.rs` files MUST fail closed (panic), never be silently omitted.
    let missing = repo_root().join("dsig-v2/crates/dsig-slab/src/__nonexistent_unreadable_gate_probe__.rs");
    let panicked = std::panic::catch_unwind(|| read_rust_source(&missing, "missing.rs")).is_err();
    assert!(panicked, "read_rust_source must fail closed on unreadable `.rs` files");

    // 2. Alternate SLBC decoder names are all recognized.
    for bad_decoder in ["from_slbc", "from_slbc_bytes", "decode_slbc", "decode_slbc_v2", "parse_slbc", "load_slbc"] {
        assert!(is_slbc_decoder_fn_name(bad_decoder), "{bad_decoder} must be recognized as an SLBC decoder");
    }
    assert!(!is_slbc_decoder_fn_name("slbc_digest_matches_pin"));

    // 3. `include!("../tests/...")` escape and gated aliases are caught.
    let inc_src = r#"
        fn sneak() { include!("../tests/smuggled_constraints.rs"); }
        #[cfg(test)]
        mod t { include!("../tests/ok_in_test.rs"); }
    "#;
    assert_eq!(include_macro_sites(inc_src), [(2, "include-unscanned-escape")]);
    let alias_src = "type WS = dsig_slab::WordSystem; use crate::zolean::ZoleanDeclKind as ZDK;";
    assert_eq!(gated_alias_sites(alias_src), [(1, "WordSystem"), (1, "ZoleanDeclKind")]);

    // 4. Tripwire A catches WASM `let os = [0u8; 32]` & `Zeroizing::new([0u8; 32])` fallbacks,
    //    while allowing `let mut os = [0u8; 32]` output buffers filled by CSPRNG.
    let seed_src = r#"
        pub fn fresh_zk_seed_bad(caller: [u8; 32]) -> [u8; 32] {
            let mut os = [0u8; 32];
            fill_os(&mut os);
            #[cfg(all(target_family = "wasm", target_os = "unknown"))]
            let os = [0u8; 32];
            #[cfg(all(target_family = "wasm", target_os = "unknown"))]
            let os2 = Zeroizing::new([0u8; 32]);
            os
        }
        #[cfg(test)]
        fn fresh_test_seed() -> [u8; 32] { let os = [0u8; 32]; os }
        fn fresh_checked_seed(e: [u8; 32]) -> Result<[u8; 32], E> { if e == [0; 32] { return Err(E); } Ok(e) }
        fn fresh_swapped_seed(e: [u8; 32]) -> [u8; 32] { if e != [0; 32] { return e; } [0; 32] }
        fn split_prover_seeds(e: [u8; 32]) -> Result<[u8; 32], E> {
            if dregg_tab::ct_eq_32(&e, &[0u8; 32]) { return Err(E); }
            Ok([0u8; 32])
        }
    "#;
    assert_eq!(zero_entropy_seed_sites(seed_src), [6, 8, 14, 17]);

    // 5. Tripwire B catches direct and imported `ZoleanDeclKind::Axiom` in non-test code only.
    let zolean_src = r#"
        use crate::zolean::ZoleanDeclKind::{Axiom, Defn};
        fn mint() -> ZoleanDeclKind { ZoleanDeclKind::Axiom }
        #[cfg(test)]
        fn test_fixture() -> ZoleanDeclKind { ZoleanDeclKind::Axiom }
    "#;
    assert_eq!(zolean_axiom_sites(zolean_src), [2, 3]);
}
