//! Differential KAT between [`Relation::for_each_perm`] and the Lean derivation `deriveWiring`
//! (`lean/Dsig/Emit/WotsMerkleWiringDerive.lean`, proved to produce equations meeting the
//! hypotheses of `wiringStmt_sound`).
//!
//! `tests/kat/wiring_derive.txt` holds statements and, after each, the Lean derivation's verdict:
//! `refused`, or `ok` and one `p` line per permutation (format in `lean/WiringKat.lean`). The
//! statements are honest XMSS statements, random call graphs, single-field mutations of both,
//! and constructed edge cases (`write_wiring_derive_statements` writes them; `dsig-wiringkat`
//! adds the verdicts). [`wiring_derive_kat_matches_lean`] checks that the Rust pass refuses
//! exactly the statements Lean refuses and otherwise derives the same equations.

use super::relation::{KIN_COPY, KIN_IS_CONST, KIN_SPONGE, KOUT_DIGEST, KOUT_IS_ROOT, KOUT_NEXT, NO_BITS, PermInfo, Run, Runs, WiringPub};
use super::tests::many_xmss_calls;
use super::{Call, DIGEST_BYTES, Seg, public_columns, total_permutations, wots_merkle_relation};

/// One run with its own bit-column bytes.
#[derive(Clone, Debug)]
struct KRun {
    input: bool,
    perm: usize,
    start: u8,
    len: u8,
    flags: u8,
    link_byte: u8,
    link: u32,
    bits: Option<Vec<u8>>,
}

#[derive(Clone, Debug)]
struct KStmt {
    name: String,
    perms: usize,
    runs: Vec<KRun>,
}

impl KStmt {
    fn of(name: &str, w: &WiringPub) -> Self {
        let mut runs = Vec::new();
        for (input, side) in [(true, &w.kin), (false, &w.kout)] {
            for p in 0..w.perms {
                for r in &side.runs[side.first[p] as usize..side.first[p + 1] as usize] {
                    let bits = (r.bits != NO_BITS).then(|| w.bits[r.bits as usize..r.bits as usize + r.len as usize].to_vec());
                    runs.push(KRun { input, perm: p, start: r.start, len: r.len, flags: r.flags, link_byte: r.link_byte, link: r.link, bits });
                }
            }
        }
        KStmt { name: name.to_string(), perms: w.perms, runs }
    }

    /// The statement the Rust pass reads (runs in file order per permutation and side).
    fn wiring_pub(&self) -> WiringPub {
        let mut pool = Vec::new();
        let mut side = |input: bool| {
            let mut out = Runs::default();
            out.first.push(0);
            for p in 0..self.perms {
                for r in self.runs.iter().filter(|r| r.input == input && r.perm == p) {
                    let bits = match &r.bits {
                        Some(b) => {
                            let at = pool.len() as u32;
                            pool.extend_from_slice(b);
                            at
                        }
                        None => NO_BITS,
                    };
                    out.runs.push(Run { start: r.start, len: r.len, flags: r.flags, link_byte: r.link_byte, link: r.link, bits });
                }
                out.first.push(out.runs.len() as u32);
            }
            out
        };
        let kin = side(true);
        let kout = side(false);
        WiringPub { perms: self.perms, kin, kout, bits: pool }
    }

    fn text(&self) -> String {
        let mut s = format!("stmt {} {}\n", self.name, self.perms);
        for r in &self.runs {
            let bits = r.bits.as_ref().filter(|b| !b.is_empty()).map_or("-".to_string(), |b| hex(b));
            s += &format!("r {} {} {} {} {} {} {} {}\n", if r.input { "i" } else { "o" }, r.perm, r.start, r.len, r.flags, r.link_byte, r.link, bits);
        }
        s + "end\n"
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn perm_line(i: &PermInfo) -> String {
    let n = i.consts.iter().rposition(|&x| x != 0).map_or(0, |k| k + 1);
    let consts = if n == 0 { "-".to_string() } else { hex(&i.consts[..n]) };
    let copies = if i.copies.is_empty() {
        "-".to_string()
    } else {
        i.copies.iter().map(|(dl, q, l)| format!("{dl}:{q}:{l}")).collect::<Vec<_>>().join(",")
    };
    let expect = i.expect.as_ref().map_or("-".to_string(), |e| hex(e));
    format!("p {} {} {} {} {} {}", i.perm, u8::from(i.chain), hex(&i.masks), consts, copies, expect)
}

/// The Rust pass's verdict, in the KAT's format.
fn rust_verdict(w: &WiringPub) -> Vec<String> {
    let mut lines = vec!["ok".to_string()];
    match wots_merkle_relation().for_each_perm(w, |i| lines.push(perm_line(i))) {
        Ok(_) => lines,
        Err(_) => vec!["refused".to_string()],
    }
}

/// xorshift64*.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

/// A random call graph: constant, free and copied segments (copies lane aligned, each digest
/// copied at most once), some calls with an expected digest.
fn random_calls(rng: &mut Rng, n: usize) -> Vec<Call> {
    let mut calls: Vec<Call> = Vec::new();
    let mut copied = vec![false; n];
    for ci in 0..n {
        let mut data = Vec::new();
        let mut off = 0usize;
        for _ in 0..1 + rng.below(4) {
            match rng.below(3) {
                0 => {
                    let len = rng.below(220);
                    data.push(Seg::Const(rng.bytes(len)));
                    off += len;
                }
                1 => {
                    let len = rng.below(200);
                    data.push(Seg::Free(len));
                    off += len;
                }
                _ => {
                    let free: Vec<usize> = (0..ci).filter(|&c| !copied[c]).collect();
                    if free.is_empty() {
                        continue;
                    }
                    if off % 8 != 0 {
                        let pad = 8 - off % 8;
                        data.push(Seg::Const(rng.bytes(pad)));
                        off += pad;
                    }
                    let c = free[rng.below(free.len())];
                    copied[c] = true;
                    data.push(Seg::Digest(c));
                    off += DIGEST_BYTES;
                }
            }
        }
        let expect = (rng.below(3) == 0).then(|| rng.bytes(DIGEST_BYTES).try_into().expect("16 bytes"));
        calls.push(Call { data, expect });
    }
    calls
}

/// One random field of one random run changed, or a run dropped or duplicated.
fn mutate(rng: &mut Rng, s: &KStmt, k: usize) -> KStmt {
    let mut m = s.clone();
    m.name = format!("{}-m{k}", s.name);
    if m.runs.is_empty() {
        return m;
    }
    let i = rng.below(m.runs.len());
    let step = |rng: &mut Rng, x: u8| -> u8 { [x.wrapping_sub(8), x.wrapping_sub(1), x.wrapping_add(1), x.wrapping_add(8)][rng.below(4)] };
    match rng.below(11) {
        0 => m.runs[i].flags ^= 1 << rng.below(3),
        1 => m.runs[i].link = rng.below(m.perms + 1) as u32,
        2 => m.runs[i].link_byte = step(rng, m.runs[i].link_byte),
        3 => m.runs[i].start = step(rng, m.runs[i].start).min(220),
        4 => {
            let len = step(rng, m.runs[i].len).min(220);
            m.runs[i].len = len;
            if let Some(b) = &mut m.runs[i].bits {
                b.resize(len as usize, 0);
            }
        }
        5 => {
            let len = m.runs[i].len as usize;
            let b = m.runs[i].bits.get_or_insert_with(|| vec![0; len]);
            if !b.is_empty() {
                let j = rng.below(b.len());
                b[j] ^= 1 << rng.below(8);
            }
        }
        6 => {
            m.runs.remove(i);
        }
        7 => {
            let r = m.runs[i].clone();
            m.runs.insert(i, r);
        }
        8 => m.runs[i].bits = None,
        9 => m.runs[i].perm = rng.below(m.perms),
        _ => m.runs[i].input = !m.runs[i].input,
    }
    m
}

fn r(input: bool, perm: usize, start: u8, len: u8, flags: u8, link_byte: u8, link: u32) -> KRun {
    KRun { input, perm, start, len, flags, link_byte, link, bits: None }
}

/// Statements built by hand at the edges of the derivation's checks.
fn edge_cases() -> Vec<KStmt> {
    let (c, k, sp) = (1 << KIN_COPY, 1 << KIN_IS_CONST, 1 << KIN_SPONGE);
    let (dg, nx, rt) = (1 << KOUT_DIGEST, 1 << KOUT_NEXT, 1 << KOUT_IS_ROOT);
    let st = |name: &str, perms: usize, runs: Vec<KRun>| KStmt { name: name.to_string(), perms, runs };
    let mut root = r(false, 0, 0, 16, rt, 0, 0);
    root.bits = Some((0..16).collect());
    let mut half_root = r(false, 0, 0, 8, rt, 0, 0);
    half_root.bits = Some(vec![7; 8]);
    let mut konst = r(true, 0, 0, 200, k, 0, 0);
    konst.bits = Some((0..200).map(|i| i as u8).collect());
    vec![
        st("empty", 1, vec![]),
        st("one-copy", 1, vec![r(true, 0, 0, 8, c, 0, 0), r(false, 0, 0, 8, dg, 0, 0)]),
        st("dup-copy", 1, vec![r(true, 0, 0, 8, c, 0, 0), r(true, 0, 8, 8, c, 0, 0), r(false, 0, 0, 8, dg, 0, 0)]),
        st("copy-unnamed-digest", 1, vec![r(true, 0, 0, 8, c, 0, 0), r(false, 0, 0, 16, dg, 0, 0)]),
        st("copy-names-inactive", 1, vec![r(true, 0, 0, 8, c, 0, 0)]),
        st("copy-link-out-of-range", 1, vec![r(true, 0, 0, 8, c, 0, 1), r(false, 0, 0, 8, dg, 0, 0)]),
        st("copy-link-byte-out-of-range", 1, vec![r(true, 0, 0, 8, c, 196, 0), r(false, 0, 192, 8, dg, 0, 0)]),
        st("copy-misaligned", 1, vec![r(true, 0, 0, 8, c, 1, 0), r(false, 0, 1, 8, dg, 0, 0)]),
        st("copy-part-lane", 1, vec![r(true, 0, 0, 4, c, 0, 0), r(false, 0, 0, 4, dg, 0, 0)]),
        st("copy-beyond-digest", 1, vec![r(true, 0, 0, 8, c, 16, 0), r(false, 0, 16, 8, dg, 0, 0)]),
        st("copy-two-sources-one-lane", 2, vec![
            r(true, 1, 0, 4, c, 0, 0), r(true, 1, 4, 4, c, 12, 0), r(false, 0, 0, 4, dg, 0, 0), r(false, 0, 12, 4, dg, 0, 0)]),
        st("const-and-copy", 1, vec![r(true, 0, 0, 8, c | k, 0, 0), r(false, 0, 0, 8, dg, 0, 0)]),
        st("const-block", 1, vec![konst.clone()]),
        st("chain", 2, vec![konst.clone(), r(false, 0, 0, 200, nx, 0, 1), r(true, 1, 0, 200, k | sp, 0, 0), {
            let mut x = root.clone();
            x.perm = 1;
            x
        }]),
        st("chain-on-some-bytes", 2, vec![r(false, 0, 0, 8, nx, 0, 1), r(true, 1, 0, 8, k | sp, 0, 0), r(true, 1, 8, 8, k, 0, 0)]),
        st("sponge-unnamed", 2, vec![r(true, 1, 0, 8, sp, 0, 0)]),
        st("sponge-names-inactive", 2, vec![r(false, 0, 0, 8, nx, 0, 1)]),
        st("sponge-link-out-of-range", 2, vec![r(false, 0, 0, 8, nx, 0, 2), r(true, 1, 0, 8, sp, 0, 0)]),
        st("sponge-twice", 3, vec![r(false, 0, 0, 8, nx, 0, 2), r(false, 1, 0, 8, nx, 0, 2), r(true, 2, 0, 8, sp, 0, 0)]),
        st("sponge-from-older", 3, vec![r(false, 0, 8, 8, nx, 0, 2), r(true, 2, 8, 8, k | sp, 0, 1)]),
        st("sponge-from-older-high", 3, vec![r(false, 0, 16, 8, nx, 0, 2), r(true, 2, 16, 8, k | sp, 0, 0)]),
        st("sponge-from-self", 1, vec![r(false, 0, 0, 8, nx, 0, 0), r(true, 0, 0, 8, k | sp, 0, 0)]),
        st("copy-and-sponge-cancel", 2, vec![r(false, 0, 0, 8, dg | nx, 0, 1), r(true, 1, 0, 8, c | sp, 0, 0)]),
        st("copy-and-sponge-mixed", 3, vec![
            r(false, 0, 8, 8, nx, 0, 2), r(false, 1, 8, 8, dg, 0, 0), r(true, 2, 8, 8, c | sp, 8, 1)]),
        st("two-copies-one-byte", 3, vec![
            r(false, 0, 0, 8, dg | nx, 0, 2), r(true, 2, 0, 8, c | sp, 0, 0)]),
        st("root", 1, vec![root.clone()]),
        st("root-half", 1, vec![half_root]),
        st("root-beyond", 1, vec![r(false, 0, 8, 16, rt, 0, 0)]),
        st("root-no-bits", 1, vec![r(false, 0, 0, 16, rt, 0, 0)]),
        st("root-and-digest", 1, vec![{
            let mut x = root.clone();
            x.flags |= dg;
            x
        }, r(true, 0, 0, 8, c, 0, 0), r(true, 0, 8, 8, c, 8, 0)]),
        st("runs-overlap", 1, vec![r(true, 0, 0, 8, k, 0, 0), r(true, 0, 4, 8, k, 0, 0)]),
        st("runs-unsorted", 1, vec![r(true, 0, 8, 8, k, 0, 0), r(true, 0, 0, 8, k, 0, 0)]),
        st("run-empty", 1, vec![r(true, 0, 0, 0, k, 0, 0)]),
        st("run-past-state", 1, vec![r(true, 0, 196, 8, k, 0, 0)]),
        st("free-runs", 2, vec![r(true, 0, 0, 200, 0, 0, 0), r(false, 1, 0, 200, 0, 0, 0)]),
        st("no-permutations", 0, vec![]),
        st("digest-at-start", 2, vec![r(true, 1, 0, 16, c, 0, 0), {
            let mut x = konst.clone();
            x.perm = 1;
            x.start = 16;
            x.len = 184;
            x.bits = Some(vec![5; 184]);
            x
        }, r(false, 0, 0, 16, dg, 0, 0)]),
        st("next-and-root", 2, vec![{
            let mut x = root.clone();
            x.flags |= nx;
            x.link = 1;
            x
        }, r(false, 0, 16, 184, nx, 0, 1), r(true, 1, 0, 200, k | sp, 0, 0)]),
        st("digest-next-root", 3, vec![{
            let mut x = root.clone();
            x.flags |= nx | dg;
            x.link = 1;
            x
        }, r(false, 0, 16, 184, nx, 0, 1), r(true, 1, 0, 200, k | sp, 0, 0), r(true, 2, 0, 16, c, 0, 0)]),
    ]
}

/// Every statement of the KAT, in order.
fn kat_statements() -> Vec<KStmt> {
    let mut out = edge_cases();
    let mut rng = Rng(0x5eed_2026_1130_0017);
    let mut honest = Vec::new();
    for sigs in [1usize, 2] {
        let calls = many_xmss_calls(sigs);
        let w = public_columns(&calls, total_permutations(&calls).next_power_of_two()).expect("xmss statement");
        honest.push(KStmt::of(&format!("xmss-{sigs}"), &w));
    }
    for g in 0..48 {
        let calls = random_calls(&mut rng, 1 + g % 8);
        let total = total_permutations(&calls);
        if let Ok(w) = public_columns(&calls, total.next_power_of_two().max(1)) {
            honest.push(KStmt::of(&format!("random-{g}"), &w));
        }
    }
    let base: Vec<KStmt> = honest.iter().filter(|s| s.perms <= 12).cloned().collect();
    out.extend(honest);
    for (i, s) in base.iter().enumerate() {
        for k in 0..6 {
            out.push(mutate(&mut rng, s, 6 * i + k));
        }
    }
    let edges = edge_cases();
    for (i, s) in edges.iter().enumerate() {
        for k in 0..2 {
            out.push(mutate(&mut rng, s, 2 * i + k));
        }
    }
    out
}

/// Writes the KAT's statements to `$WIRING_DERIVE_STATEMENTS` for `dsig-wiringkat`.
#[test]
#[ignore]
fn write_wiring_derive_statements() {
    let path = std::env::var("WIRING_DERIVE_STATEMENTS").expect("WIRING_DERIVE_STATEMENTS");
    let text: String = kat_statements().iter().map(KStmt::text).collect();
    std::fs::write(path, text).expect("write statements");
}

fn parse(text: &str) -> Vec<(KStmt, Vec<String>)> {
    let mut out = Vec::new();
    let mut lines = text.lines().peekable();
    while let Some(l) = lines.next() {
        let w: Vec<&str> = l.split(' ').collect();
        assert_eq!(w[0], "stmt", "line {l}");
        let mut s = KStmt { name: w[1].to_string(), perms: w[2].parse().expect("perms"), runs: Vec::new() };
        for l in lines.by_ref() {
            if l == "end" {
                break;
            }
            let w: Vec<&str> = l.split(' ').collect();
            assert_eq!((w[0], w.len()), ("r", 9), "line {l}");
            let bits = (w[8] != "-").then(|| unhex(w[8]));
            let len: u8 = w[4].parse().expect("len");
            assert!(bits.as_ref().is_none_or(|b| b.len() == len as usize), "bit-column bytes of line {l}");
            s.runs.push(KRun {
                input: match w[1] {
                    "i" => true,
                    "o" => false,
                    side => panic!("side {side} in line {l}"),
                },
                perm: w[2].parse().expect("perm"),
                start: w[3].parse().expect("start"),
                len,
                flags: w[5].parse().expect("flags"),
                link_byte: w[6].parse().expect("link byte"),
                link: w[7].parse().expect("link"),
                bits,
            });
        }
        let mut verdict = Vec::new();
        while let Some(l) = lines.peek() {
            if l.starts_with("stmt ") {
                break;
            }
            verdict.push(lines.next().expect("peeked").to_string());
        }
        out.push((s, verdict));
    }
    out
}

/// The Rust pass agrees with the Lean derivation on every KAT statement.
#[test]
fn wiring_derive_kat_matches_lean() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/kat/wiring_derive.txt")).expect("KAT");
    let cases = parse(&text);
    let generated = kat_statements();
    assert_eq!(cases.len(), generated.len(), "the KAT holds exactly the generated statements");
    for ((s, _), g) in cases.iter().zip(&generated) {
        assert_eq!(s.text(), g.text(), "the KAT holds exactly the generated statements");
    }
    let (mut ok, mut refused, mut perms) = (0, 0, 0);
    for (s, lean) in &cases {
        let w = s.wiring_pub();
        assert_eq!(rust_verdict(&w), *lean, "statement {}", s.name);
        if lean[0] == "ok" {
            ok += 1;
            perms += s.perms;
        } else {
            refused += 1;
        }
    }
    assert!(ok >= 40 && refused >= 40 && perms >= 500, "{ok} accepted, {refused} refused, {perms} permutations");
}
