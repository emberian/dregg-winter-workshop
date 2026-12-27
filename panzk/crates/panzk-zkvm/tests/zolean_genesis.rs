// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lean and Rust compute the same environment roots and goal hashes.
//!
//! `zolean-genesis-emit` writes, from `PanZk.ZkLean.HolographicEnv`, the pinned roots (`zolean_genesis.txt`) and beside them every leaf, a set
//! of expressions of every form, and each environment as an export file (`zolean_statement_vectors.txt`, `zolean_genesis_*.export`). Here
//! each is computed again by what Rust has of it: the table builder and the interface reader of `zolean`, its witness tables, the arena and
//! the loader of `zolean_export`, and the receiver's own `zolean_statement`.

use std::collections::BTreeSet;
use std::path::PathBuf;

use panzk_zkvm::floor_checker::{CodeTerm, ZkLeanFace};
use panzk_zkvm::zklean::parse_zlpub;
use panzk_zkvm::zolean::{HolographicEnv, ZoleanDeclKind, ZoleanEnvEntry, ZoleanExprKind, ZoleanLevelKind, ZoleanWitness};
use panzk_zkvm::zolean_export::{DagArena, HolographicExportEnv, LeanExportFile};
use panzk_zkvm::zolean_statement::{GENESIS, env_root, goal_hash, term_hash};

fn artifact(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts").join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/zolean-genesis)", path.display()))
}

fn vectors() -> String {
    artifact("zolean/zolean_statement_vectors.txt")
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn hash(s: &str) -> [u64; 4] {
    assert_eq!(s.len(), 64);
    std::array::from_fn(|i| u64::from_le_bytes(std::array::from_fn(|j| u8::from_str_radix(&s[16 * i + 2 * j..][..2], 16).unwrap())))
}

fn marks(s: &str) -> BTreeSet<u64> {
    if s == "-" { BTreeSet::new() } else { s.split(',').map(|c| c.parse().unwrap()).collect() }
}

/// An expression in prefix notation, as witness tables and in an arena at once.
struct Tables<'a> {
    words: std::str::Split<'a, char>,
    ctors: BTreeSet<u64>,
    levels: Vec<ZoleanLevelKind>,
    exprs: Vec<ZoleanExprKind>,
    arena: DagArena,
}

impl<'a> Tables<'a> {
    fn new(text: &'a str, ctors: BTreeSet<u64>) -> Self {
        Tables { words: text.split(' '), ctors, levels: vec![], exprs: vec![], arena: DagArena::new() }
    }

    fn num(&mut self) -> u64 {
        self.words.next().unwrap().parse().unwrap()
    }

    fn lvl(&mut self, table: ZoleanLevelKind, arena: ZoleanLevelKind) -> (u32, u32) {
        self.levels.push(table);
        (self.levels.len() as u32 - 1, self.arena.intern_lvl(arena))
    }

    fn level(&mut self) -> (u32, u32) {
        use ZoleanLevelKind::*;
        match self.words.next().unwrap() {
            "0" => self.lvl(Zero, Zero),
            "S" => {
                let (t, a) = self.level();
                self.lvl(Succ(t), Succ(a))
            }
            op @ ("M" | "I") => {
                let ((t, a), (u, b)) = (self.level(), self.level());
                if op == "M" { self.lvl(Max(t, u), Max(a, b)) } else { self.lvl(Imax(t, u), Imax(a, b)) }
            }
            "P" => {
                let p = self.num() as u32;
                self.lvl(Param(p), Param(p))
            }
            w => panic!("level {w}"),
        }
    }

    fn put(&mut self, table: ZoleanExprKind, arena: ZoleanExprKind) -> (u32, u32) {
        self.exprs.push(table);
        (self.exprs.len() as u32 - 1, self.arena.intern_expr(arena))
    }

    fn expr(&mut self) -> (u32, u32) {
        use ZoleanExprKind::*;
        match self.words.next().unwrap() {
            "b" => {
                let i = self.num();
                self.put(Bvar(i), Bvar(i))
            }
            "x" => {
                let i = self.num();
                self.put(Fvar(i), Fvar(i))
            }
            "s" => {
                let (t, a) = self.level();
                self.put(Sort(t), Sort(a))
            }
            "c" => {
                let (const_id, n) = (self.num(), self.num());
                let us: Vec<_> = (0..n).map(|_| self.level()).collect();
                let mut list = self.lvl(ZoleanLevelKind::ListNil, ZoleanLevelKind::ListNil);
                for (t, a) in us.into_iter().rev() {
                    list = self.lvl(ZoleanLevelKind::ListCons(t, list.0), ZoleanLevelKind::ListCons(a, list.1));
                }
                let is_ctor_nf = n == 0 && self.ctors.contains(&const_id);
                let of = |ulst| Const { const_id, ulst, is_ctor_nf, ctor_env_idx: None };
                self.put(of(list.0), of(list.1))
            }
            op @ ("a" | "l" | "p") => {
                let ((t, a), (u, b)) = (self.expr(), self.expr());
                match op {
                    "a" => self.put(App(t, u), App(a, b)),
                    "l" => self.put(Lam(t, u), Lam(a, b)),
                    _ => self.put(ForallE(t, u), ForallE(a, b)),
                }
            }
            "t" => {
                let ((t, a), (u, b), (v, c)) = (self.expr(), self.expr(), self.expr());
                self.put(LetE(t, u, v), LetE(a, b, c))
            }
            "n" => {
                let n = self.num();
                self.put(LitNat(n), LitNat(n))
            }
            "j" => {
                let (struct_id, field_idx) = (self.num(), self.num());
                let (t, a) = self.expr();
                self.put(Proj { struct_id, field_idx, expr: t }, Proj { struct_id, field_idx, expr: a })
            }
            w => panic!("expression {w}"),
        }
    }

    /// The hash by the witness tables and by the arena.
    fn hashes(mut self) -> [[u64; 4]; 2] {
        let (t, a) = self.expr();
        assert_eq!(self.words.next(), None);
        let arena = self.arena.exprs[a as usize].hash256;
        let wit = ZoleanWitness {
            levels: self.levels,
            exprs: self.exprs,
            facts: vec![],
            goal_fact_idx: 0,
            goal_expr_idx: t,
            bus_ports: vec![],
            nat_env_idx: None,
            reflect: None,
        };
        [hash(&hex(&wit.compute_goal_hash().unwrap()[..32])), arena]
    }
}

fn code<'a>(words: &mut impl Iterator<Item = &'a str>) -> CodeTerm {
    match words.next().unwrap() {
        "a" => {
            let f = code(words);
            CodeTerm::App(Box::new(f), Box::new(code(words)))
        }
        "c" => {
            let id = words.next().unwrap().parse().unwrap();
            let n: usize = words.next().unwrap().parse().unwrap();
            let us = (0..n).map(|_| words.by_ref().take_while(|w| *w == "S").count() as u64).collect();
            CodeTerm::Const(id, us)
        }
        w => panic!("{w} in a closed constructor term"),
    }
}

fn leaf(line: &str) -> ZoleanEnvEntry {
    let w: Vec<&str> = line.split(' ').collect();
    let n = |i: usize| w[i].parse::<u64>().unwrap();
    match w[0] {
        "typing" => ZoleanEnvEntry::DeclTyping {
            const_id: n(1),
            num_us: n(2) as u8,
            decl_kind: if n(3) == 3 { ZoleanDeclKind::Ctor } else { assert_eq!(n(3), 0); ZoleanDeclKind::Axiom },
            raw_hash: hash(w[4]),
        },
        "delta" => ZoleanEnvEntry::DeclDelta { const_id: n(1), num_us: n(2) as u8, raw_hash: hash(w[3]) },
        "schema" => ZoleanEnvEntry::RecRuleSchema {
            rec_id: n(1),
            ctor_id: n(2),
            num_us: n(3) as u8,
            n_before_major: n(4) as u16,
            n_ctor_args: n(5) as u16,
            n_keep_pre: n(6) as u16,
            n_drop_params: n(7) as u16,
            raw_rhs_hash: hash(w[8]),
        },
        k => panic!("leaf {k}"),
    }
}

/// Every form of expression, with levels, binders, marks and the widest words.
#[test]
fn expressions_hash_as_in_lean() {
    let mut seen = 0;
    for l in vectors().lines().filter_map(|l| l.strip_prefix("expr ")) {
        let [h, m, tokens] = l.splitn(3, ' ').collect::<Vec<_>>()[..] else { panic!("{l}") };
        assert_eq!(Tables::new(tokens, marks(m)).hashes(), [hash(h); 2], "{l}");
        seen += 1;
    }
    assert!(seen >= 25, "{seen} expressions");
}

/// Each table of leaves has Lean's root, is what the interface file gives, and is the pinned one.
#[test]
fn environment_roots_are_leans() {
    let text = vectors();
    let mut lines = text.lines().peekable();
    let mut seen = 0;
    while let Some(l) = lines.next() {
        let Some(t) = l.strip_prefix("table ") else { continue };
        let [name, m, depth, count, root] = t.split(' ').collect::<Vec<_>>()[..] else { panic!("{l}") };
        let mut leaves = vec![];
        while let Some(e) = lines.peek().and_then(|l| l.strip_prefix("leaf ")) {
            leaves.push(leaf(e));
            lines.next();
        }
        let ctors = marks(m);
        let built = HolographicEnv::build(leaves.clone());
        assert_eq!((built.depth().to_string(), leaves.len().to_string(), hex(&built.env_root)), (depth.into(), count.into(), root.into()), "{name}");
        let face = ZkLeanFace::parse(&artifact(&format!("zklean_{name}.zlface"))).unwrap();
        let env = face.genesis_env(name, &ctors).unwrap();
        assert_eq!(env.entries, leaves, "{name}: the interface has the leaves Lean made of the environment");
        assert_eq!(env_root(name, &ctors), Some(built.env_root));
        // An interface that says anything else has another root.
        let mut other = face.clone();
        let n = other.f.len();
        other.f.truncate(n - 17);
        assert!(other.genesis_env(name, &ctors).is_err());
        assert!(face.genesis_env("another", &ctors).is_err());
        seen += 1;
    }
    assert_eq!(seen, GENESIS.lines().filter(|l| l.starts_with("env ")).count());
    assert!(seen >= 8);
}

/// The goals of the shipped statements: by the witness tables, the arena, the receiver's encoder, and from the public words of the statement.
#[test]
fn goal_hashes_are_leans() {
    let text = vectors();
    for l in text.lines().filter_map(|l| l.strip_prefix("goal ")) {
        let [name, label, h, m, tokens] = l.splitn(5, ' ').collect::<Vec<_>>()[..] else { panic!("{l}") };
        let ctors = marks(m);
        assert_eq!(Tables::new(tokens, ctors.clone()).hashes(), [hash(h); 2], "{name} {label}");
        let digest = term_hash(&code(&mut tokens.split(' ')), &ctors);
        let pinned = format!("goal {name} {m} {label} {}", hex(&digest));
        assert!(GENESIS.lines().any(|l| l == pinned), "{pinned}");
        let stem = match (name, label) {
            ("floor", "new") => "upgrade",
            ("floor", "floor") => "upgrade_floorref",
            ("vkrefine", "isqrt") => "vkrefine_isqrt",
            ("vkrefine", "debit64") => "vkrefine_debit64",
            ("vaultfloor", "fixed") => "vaultfloor_fixed",
            ("vaultfloor", "split") => "vaultfloor_split",
            ("vaultfloor", "over") => "vaultfloor_over",
            ("vaultfloor_weak", "dead") => "vaultfloor_dead_weak",
            ("ratchet", "steps") => "ratchet_steps",
            ("ratchet_weak", "regress") => "ratchet_regress_weak",
            _ => continue,
        };
        let face = ZkLeanFace::parse(&artifact(&format!("zklean_{name}.zlface"))).unwrap();
        let words = parse_zlpub(&artifact(&format!("zklean_{stem}.zlpub"))).unwrap();
        assert_eq!(goal_hash(face.head, &face.statement_code_pub(&words).unwrap(), &ctors), digest, "{stem}");
    }
}

/// The export loader of the witness compiler, on the environments themselves: names, universe parameters, inductive types with their
/// recursors, instances and arities.
#[test]
fn the_export_loader_builds_leans_roots() {
    // One export per interface, even when several sets of constructor marks give it different table roots.
    let mut missing = BTreeSet::from([
        "floor",
        "floor_weak",
        "vkrefine",
        "vkrefine_weak",
        "vaultfloor",
        "vaultfloor_weak",
        "ratchet",
        "ratchet_weak",
        "word_ratchet",
        "slbc_upgrade",
        "slbc_rows",
        "agile",
    ]);
    let text = vectors();
    for l in text.lines().filter_map(|l| l.strip_prefix("export ")) {
        let [name, count, root] = l.split(' ').collect::<Vec<_>>()[..] else { panic!("{l}") };
        assert!(missing.remove(name), "unexpected or duplicate export: {name}");
        let file = LeanExportFile::parse(&artifact(&format!("zolean/zolean_genesis_{name}.export"))).unwrap();
        let env = HolographicExportEnv::from_trusted_lean_export(&file).unwrap();
        assert_eq!((env.holo.entries.len().to_string(), hex(&env.env_root())), (count.into(), root.into()), "{name}");
    }
    assert!(missing.is_empty(), "missing exports: {missing:?}");
}
