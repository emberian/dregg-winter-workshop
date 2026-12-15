//! Isolated constraint check for the Messages fixture. No network, TLS keys or proof generation.
use dsig_field::drglink::{
    DOM_DRGLINK_A as A, DOM_DRGLINK_B as B, digest48_to_words, drglink_bus_commit48,
};
use dsig_slab::{
    Bits, Layout,
    blinded_port::turboshake12_commit_trace,
    wiring::Wiring,
    word_ops::{WordAndCo, WordSystem, WordSystemComposer},
};

const SCHEMA: u64 = u64::from_le_bytes(*b"MSG4+8v1");
const TURN: [u64; 2] = [42, 7]; // Synthetic public game instance and turn.
const SALT: [u64; 4] = [1, 2, 3, 4]; // Fixture only.
const TEMPLATE: &[u8] = b"{\"model\":\"test-1\",\"system\":\"Game \0\0\0\0. Return one legal move.\",\"messages\":[{\"role\":\"user\",\"content\":\"\0\0\0\0: \0\0\0\0\0\0\0\0\"}],\"max_tokens\":16}";
const HASH: &[u8] =
    include_bytes!("../../panzk/crates/panzk-zkvm/artifacts/sem_vm/turboshake12_64b.wprog");
const XOR: &[u8] = include_bytes!("../../panzk/crates/panzk-zktls/artifacts/xor3.wprog");

fn payload(game: [u8; 4], text: [u8; 8], turn: [u64; 2]) -> [u64; 4] {
    [
        u32::from_le_bytes(game) as u64,
        u64::from_le_bytes(text),
        turn[0],
        turn[1],
    ]
}

fn main() {
    let hash = WordSystem::from_lean_wprg_bytes(HASH).unwrap();
    let xor = WordSystem::from_bytes(XOR).unwrap();
    assert_eq!((hash.word_count, hash.num_rows()), (325, 317));
    let mut c = WordSystemComposer::empty();
    // Simulate just the plaintext words already present in the TLS proof. Choose
    // a body offset putting the user text across a 64-byte block boundary.
    let mut start = vec![];
    for i in 0..TEMPLATE.len() {
        if TEMPLATE[i] == 0 && TEMPLATE[i - 1] != 0 {
            start.push(i);
        }
    }
    let [g, copy, t]: [usize; 3] = start.try_into().unwrap();
    let base = 3 * 64 - 3 - t;
    let pt = c.alloc_vec((base + TEMPLATE.len()).div_ceil(64) * 8);
    let h = c.alloc_vec(325);
    let lo = [&h[300..304], &c.alloc_vec(321)].concat();
    let hi = [&c.alloc_vec(6)[..], &lo[300..302], &c.alloc_vec(317)].concat();
    for map in [&h, &lo, &hi] {
        c.embed(&hash, map).unwrap();
    }
    for j in 0..4 {
        c.embed(&xor, &[lo[4 + j], h[3 + j], hi[2 + j]]).unwrap();
    }
    let sys = c.finish().unwrap();
    assert_eq!((sys.word_count - pt.len(), sys.num_rows()), (969, 955));
    let layout = Layout::new(&[("word_aead", sys.segment_vars())]).unwrap();
    let co = WordAndCo::new(&layout, "word_aead", &sys).unwrap();
    let pos = |word, bit| co.bit_position(&layout, word, bit);
    let src = |i: usize| pos(pt[(i / 64) * 8 + (i % 64) / 8], 8 * (i % 8));
    let game = *b"AB12";
    let text = *b"Go north";
    // Stand-in for the verified producer's output, independent of the request.
    let export = digest48_to_words(&drglink_bus_commit48(
        SCHEMA,
        payload(game, text, TURN),
        SALT,
    ));
    let mut w = Wiring::default();
    for j in 0..4 {
        w.equal_run(src(base + g + j), src(base + copy + j), 8);
    }
    for (idx, value) in [
        (h[0], A),
        (h[1], B),
        (h[2], SCHEMA),
        (h[7], 6),
        (hi[0], A ^ 1),
        (hi[1], SCHEMA),
        (lo[6], TURN[0]),
        (lo[7], TURN[1]),
    ] {
        w.fix_word(pos(idx, 0), value, 64);
    }
    for j in 0..4 {
        w.equal_run(src(base + g + j), pos(lo[4], 8 * j), 8);
    }
    w.fix_word(pos(lo[4], 32), 0, 32);
    for j in 0..8 {
        w.equal_run(src(base + t + j), pos(lo[5], 8 * j), 8);
    }
    for (&idx, d) in lo[300..304].iter().chain(&hi[300..302]).zip(export) {
        w.fix_word(pos(idx, 0), d, 64);
    }

    let check = |game1: [u8; 4],
                 game2: [u8; 4],
                 text: [u8; 8],
                 p: [u64; 4],
                 salt: [u64; 4],
                 schema: u64| {
        let mut data = vec![0u8; pt.len() * 8];
        data[base..base + TEMPLATE.len()].copy_from_slice(TEMPLATE);
        for (off, b) in [(g, &game1[..]), (copy, &game2[..]), (t, &text[..])] {
            data[base + off..base + off + b.len()].copy_from_slice(b);
        }
        let mut words = vec![0; sys.word_count];
        for (i, b) in data.chunks_exact(8).enumerate() {
            words[pt[i]] = u64::from_le_bytes(b.try_into().unwrap());
        }
        let mut put = |map: &[usize], msg: [u64; 8]| -> [u64; 4] {
            let b: Vec<_> = msg.into_iter().flat_map(u64::to_le_bytes).collect();
            let tr = turboshake12_commit_trace(&b, 0x1f).unwrap();
            for (&idx, &x) in map.iter().zip(&tr) {
                words[idx] = x;
            }
            tr[300..304].try_into().unwrap()
        };
        let [s, t, u, v] = salt;
        let [a, b, c, d] = p;
        let [i, j, k, l] = put(&h, [A, B, schema, s, t, u, v, 6]);
        let [m, n, _, _] = put(&lo, [i, j, k, l, a, b, c, d]);
        put(&hi, [A ^ 1, schema, a ^ s, b ^ t, c ^ u, d ^ v, m, n]);
        assert!(sys.eval_check(&words));
        let mut slab = vec![0; layout.words()];
        co.fill(&layout, &words, &mut slab);
        w.holds(&Bits {
            layout: &layout,
            words: &slab,
        })
    };
    let p = payload(game, text, TURN);
    let other = *b"XY12";
    let alt = *b"Go south";
    assert!(check(game, game, text, p, SALT, SCHEMA));
    assert!(!check(game, other, text, p, SALT, SCHEMA)); // repeated occurrence
    assert!(!check(other, other, text, p, SALT, SCHEMA)); // same opening, different ID
    assert!(!check(game, game, alt, p, SALT, SCHEMA)); // same opening, different text
    assert!(!check(
        other,
        other,
        text,
        payload(other, text, TURN),
        SALT,
        SCHEMA
    )); // regenerated trace
    assert!(!check(
        game,
        game,
        alt,
        payload(game, alt, TURN),
        SALT,
        SCHEMA
    ));
    assert!(!check(game, game, text, p, [4, 3, 2, 1], SCHEMA));
    assert!(!check(game, game, text, p, SALT, SCHEMA + 1));
    assert!(!check(
        game,
        game,
        text,
        payload(game, text, [42, 8]),
        SALT,
        SCHEMA
    ));
    println!(
        "1 match, 8 rejected, 969 additional words, 955 rows, text starts at byte {}",
        base + t
    );
}
