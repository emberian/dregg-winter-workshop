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
//! entry shrinks or is deleted. The list only shrinks.
//!
//! Blind spots (this is a tripwire over syntax, not a type checker): a builder reached through a
//! re-exported alias of `WordSystem`, and relations written directly as `Wiring`, lookup or
//! multiplication coprocessor calls with no word rows.

use std::path::{Path, PathBuf};

/// Files allowed to construct word rows. Relative to the repository root.
const SLAB_HOME: &[&str] = &["dsig-v2/crates/dsig-slab/src/slab_circuit.rs", "dsig-v2/crates/dsig-slab/src/word_ops.rs"];

/// Files that still author `ZkSlab` word constraints in Rust, with their pinned site counts.
/// Sorted by path. Each is a circuit awaiting its move to a Lean-emitted `SLBC` artifact.
const SLAB_LAW1_ALLOWLIST: &[(&str, usize)] = &[
    ("dsig-v2/crates/dsig-sheetpan/src/circuit.rs", 28),
    ("dsig-v2/crates/dsig-sheetpan/src/gadgets.rs", 9),
    ("dsig-v2/crates/dsig-sheetpan/src/ring_frob_gkr.rs", 3),
    ("dsig-v2/crates/dsig-sheetpan/src/structured.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/vm.rs", 7),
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

/// Tokens of `src` with comments, string, byte-string, raw-string and character literals removed.
fn lex(src: &str) -> Vec<Tok> {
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
            i += b[i..].iter().position(|&x| x == b'"').unwrap() + 1;
            let close: Vec<u8> = std::iter::once(b'"').chain(std::iter::repeat_n(b'#', hashes)).collect();
            while i < b.len() && !b[i..].starts_with(&close) {
                line += usize::from(b[i] == b'\n');
                i += 1;
            }
            i += close.len();
        } else if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                line += usize::from(b[i] == b'\n');
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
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

fn collect(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if p.is_dir() {
            if !name.starts_with('.') && name != "target" && name != "tests" && name != "node_modules" {
                collect(&p, root, out);
            }
        } else if name.ends_with(".rs") {
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            if let Ok(text) = std::fs::read_to_string(&p) {
                out.push((rel, text));
            }
        }
    }
}

/// Every non-test `.rs` file of each top-level directory that holds Rust crates.
fn tree() -> Vec<(String, String)> {
    let root = repo_root();
    let mut files = Vec::new();
    let mut tops: Vec<PathBuf> = std::fs::read_dir(&root).unwrap().map(|e| e.unwrap().path()).collect();
    tops.sort();
    for top in tops {
        let hidden = top.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.'));
        if top.is_dir() && !hidden && (top.join("crates").is_dir() || top.join("Cargo.toml").is_file()) {
            collect(&top, &root, &mut files);
        }
    }
    files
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
    for (path, text) in &files {
        if SLAB_HOME.contains(&path.as_str()) {
            continue;
        }
        let found = sites(text);
        let pinned = SLAB_LAW1_ALLOWLIST.iter().find(|(p, _)| p == path).map_or(0, |&(_, n)| n);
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
    for &(path, pinned) in SLAB_LAW1_ALLOWLIST {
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

#[test]
fn the_interpreter_is_the_only_slbc_loader() {
    let files = tree();
    let loaders: Vec<&str> = files
        .iter()
        .filter(|(_, text)| drop_test_items(lex(text)).windows(2).any(|w| w[0].s == "fn" && w[1].s == "from_slbc_bytes"))
        .map(|(p, _)| p.as_str())
        .collect();
    assert_eq!(loaders, ["dsig-v2/crates/dsig-slab/src/slab_circuit.rs"]);
}

// ------------------------------------------------------------------------------------------------
// Transparent provers (ATL-P11-3)
// ------------------------------------------------------------------------------------------------

/// Files whose non-test code opens a transparent (non-zero-knowledge) slab proof:
/// `SlabProver::commit`, `SlabProver::commit_with_params` or `SlabAkitaProver::commit`, with
/// their pinned site counts. Every proof over private witness data (pool spends, veiled pages,
/// passkeys, zkTLS records, spine answers, agent continuations, membrane fills, Sheetpan object
/// proofs) goes through the hiding `ZkSlabProver` instead, and its envelope states
/// `dsig_slab::zk::assert_hiding` of its proof type. Sorted by path; the list only shrinks.
///
/// * Public witness: the Sheetpan receipt-chain step and its compressed tip (the receipts are
///   published in the block body), and the nullifier-tree insertions (public eternal
///   nullifiers and tree paths).
/// * Hazards with no private-witness production caller (examples, the dev harness, tests), to be
///   gated or deleted: `panzk-xorand` `prove_blake3_compress` / `prove_chacha20_poly1305`,
///   `panzk-zkvm` `System::prove*`, `CompiledZkvmProgram::prove`, `prove_word_bundle`, and the
///   `BinPcs` / `Akita` modes of `SemVmProgram::prove`.
const TRANSPARENT_PROVER_ALLOWLIST: &[(&str, usize)] = &[
    ("dsig-v2/crates/dsig-sheetpan/src/nft_step.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/sorted_gap_nft.rs", 1),
    ("dsig-v2/crates/dsig-sheetpan/src/step.rs", 2),
    ("hfhss/spikes/fhe_native/xorand_ddlgn/src/main.rs", 1),
    ("panzk/crates/panzk-voleith/examples/scale.rs", 1),
    ("panzk/crates/panzk-voleith/examples/sha256_spine.rs", 1),
    ("panzk/crates/panzk-xorand/examples/sha256.rs", 2),
    ("panzk/crates/panzk-xorand/src/blake3.rs", 1),
    ("panzk/crates/panzk-xorand/src/chacha20.rs", 1),
    ("panzk/crates/panzk-zkvm/src/bundle.rs", 2),
    ("panzk/crates/panzk-zkvm/src/lib.rs", 1),
    ("panzk/crates/panzk-zkvm/src/sem_vm.rs", 2),
];

/// `(line)` of every transparent prover opened in the non-test code of `src`.
fn transparent_sites(src: &str) -> Vec<usize> {
    let t = drop_test_items(lex(src));
    let at = |k: usize| t.get(k).map_or("", |x| x.s.as_str());
    (0..t.len())
        .filter(|&k| {
            let commit = matches!(at(k + 2), "commit" | "commit_with_params");
            matches!(at(k), "SlabProver" | "SlabAkitaProver") && at(k + 1) == "::" && commit
        })
        .map(|k| t[k].line)
        .collect()
}

#[test]
fn transparent_provers_open_only_where_the_witness_is_public() {
    let files = tree();
    let mut wrong = Vec::new();
    for (path, text) in &files {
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

#[test]
fn the_transparent_rule_bites_on_code_and_not_on_the_hiding_prover() {
    let planted = r#"
        fn leak(w: Vec<u64>) { let p = SlabProver::commit(l, w, t, s, &mut tr); }
        fn leak2(w: Vec<u64>) { let p = dsig_slab::SlabProver::commit_with_params(l, w, pp, s, &mut tr); }
        fn tip(w: Vec<u64>) { let p = SlabAkitaProver::commit(a, l, w, s, &mut r, &mut tr); }
        fn hide(w: &[u64]) { let p = ZkSlabProver::commit(l, w, &sh, s, &mut r, &mut tr); }
        // SlabProver::commit(l, w, t, s, &mut tr) in prose
        #[cfg(test)]
        mod tests { fn fixture() { SlabProver::commit(l, w, t, s, &mut tr); } }
    "#;
    assert_eq!(transparent_sites(planted), [2, 3, 4]);
}
