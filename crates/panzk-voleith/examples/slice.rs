//! The zkVM slice (`panzk-zkvm`, payload `8 k` bytes) as one XOR-AND instance, proved by
//! VOLE-in-the-head + Quicksilver.
//!
//! The spine proves the slice with the program's lowered rows, one SHA-256 circuit per block, a
//! Twist RAM, and the wiring. This backend has no RAM argument, so the memory is routed
//! statically instead. The slice's schedule (`Shape::schedule`) is public and fixes the cell
//! of every event. Each read is therefore a copy of the last write to its cell, and each request
//! variable is pinned to its event's address. Both are linear claims, checked with the rows. This
//! is a sound replacement for Twist only because the program is oblivious: its addresses do not
//! depend on the message. The pins are what enforce that. A program with data-dependent
//! addresses would need a memory argument (not built).
//!
//! The circuit's inputs are the program's input state, the message cells (the secret input
//! the first cycles write), and each block's 768 SHA-256 inputs. Its rows are the program's
//! lowered rows (`artifacts/sha_msg*.xorand` of `panzk-zkvm`), then each block's.
//!
//! `slice K [check]` (K = 4, 8 or 16; `check` stops after checking the honest assignment). Prints the instance, the proof size and the times. Run on a box
//! with `-C target-cpu=native`.

use std::time::Instant;

use dsig_realcrypto::sha256::{H0, compress, pad};
use panzk_voleith::{Instance, Params, Shape, prove, verify};
use panzk_xorand::{Circuit, Lin, sha256, sha256_inputs_words};
use panzk_zkvm::program::{Event, Input, VAR_RESULT};
use panzk_zkvm::{Backend, Message, Statement, System, le_words};

fn lowered(k: usize) -> &'static str {
    match k {
        4 => include_str!("../../panzk-zkvm/artifacts/sha_msg.xorand"),
        8 => include_str!("../../panzk-zkvm/artifacts/sha_msg_k8.xorand"),
        16 => include_str!("../../panzk-zkvm/artifacts/sha_msg_k16.xorand"),
        _ => panic!("K is 4, 8 or 16"),
    }
}

fn wire(i: usize) -> Lin {
    Lin { c: false, ws: vec![i as u32] }
}

fn eq(a: &Lin, b: &Lin) -> (Lin, bool) {
    (Lin { c: a.c ^ b.c, ws: a.ws.iter().chain(&b.ws).copied().collect() }, false)
}

fn render(l: &Lin) -> String {
    let mut s = String::from(if l.c { "1" } else { "0" });
    for w in &l.ws {
        s.push(' ');
        s.push_str(&w.to_string());
    }
    s
}

fn main() {
    let k: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(4);
    let sys = System::embedded_with(k, Backend::XorAnd).unwrap();
    let sh = sys.shape();
    let prog = Circuit::parse(lowered(k)).unwrap();
    let sha = sha256();
    let blocks = sh.blocks();
    let (p_in, p_rows, s_rows) = (prog.inputs(), prog.rows().len(), sha.rows().len());
    assert_eq!(p_in, 64 * sh.io_words());
    let m0 = p_in;
    let cells_in = sh.input_cells();
    let s0 = m0 + 64 * cells_in;
    let inputs = s0 + 768 * blocks;
    // Wire maps into the merged circuit.
    let pw = |w: usize| if w < p_in { w } else { inputs + (w - p_in) };
    let sw = |b: usize, w: usize| if w < 768 { s0 + 768 * b + w } else { inputs + p_rows + s_rows * b + (w - 768) };
    let remap = |l: &Lin, f: &dyn Fn(usize) -> usize| Lin { c: l.c, ws: l.ws.iter().map(|&w| f(w as usize) as u32).collect() };

    let mut text = format!("xorand inputs {inputs} rows {} outputs 0\n", p_rows + s_rows * blocks);
    for r in prog.rows() {
        let f = |w| pw(w);
        text.push_str(&format!("{} | {} | {} | {}\n", pw(r.out as usize), render(&remap(&r.a, &f)), render(&remap(&r.b, &f)), render(&remap(&r.c, &f))));
    }
    for b in 0..blocks {
        let f = |w| sw(b, w);
        for r in sha.rows() {
            text.push_str(&format!("{} | {} | {} | {}\n", sw(b, r.out as usize), render(&remap(&r.a, &f)), render(&remap(&r.b, &f)), render(&remap(&r.c, &f))));
        }
    }
    let c = Circuit::parse(text.trim_end()).unwrap();

    // The statement: a message of the right format whose payload hashes to `digest`.
    let payload: Vec<u8> = (0..sh.payload_bytes()).map(|i| (7 * i + 3) as u8).collect();
    let msg = Message::well_formed(&payload);
    let mut h = H0;
    let padded = pad(&payload);
    for blk in &padded {
        compress(&mut h, blk);
    }
    let digest: Vec<u8> = h.iter().flat_map(|x| x.to_be_bytes()).collect();
    let stmt = Statement { base: 0x4000_0000, digest: digest.clone().try_into().unwrap() };

    let mut fixed = Vec::new();
    let mut claims = Vec::new();
    let fix_word = |fixed: &mut Vec<(u32, bool)>, at: usize, v: u64| (0..64).for_each(|i| fixed.push(((at + i) as u32, (v >> i) & 1 == 1)));
    let dwords = le_words(&stmt.digest);
    for word in 0..sh.io_words() {
        match sh.input_role(word) {
            Input::Base => fix_word(&mut fixed, 64 * word, stmt.base),
            Input::Digest(i) => fix_word(&mut fixed, 64 * word, dwords[i]),
            Input::Zero => fix_word(&mut fixed, 64 * word, 0),
            Input::Ok => fix_word(&mut fixed, 64 * word, 1),
            Input::Response(_) => {}
        }
    }
    let first_out = prog.wires() - 64 * sh.io_words();
    let out_bit = |word: usize, bit: usize| wire(pw(first_out + 64 * word + bit));
    // The memory, bit by bit, as forms: zero until written.
    let log_cells = sh.log_cells();
    let mut mem: Vec<Vec<Lin>> = vec![vec![Lin { c: false, ws: vec![] }; 64]; sh.cells()];
    let mut read_at: Vec<Option<Vec<Lin>>> = vec![None; sh.schedule().len()];
    let last_hout = |i: usize, j: usize| remap(&sha.outputs()[32 * i + j], &|w| sw(blocks - 1, w));
    for (cycle, ev) in sh.schedule().into_iter().enumerate() {
        let (request, cell) = match ev {
            Event::Input(cell) => {
                // Message cell `cell` is input slot `cell` (magic, length, then the payload).
                assert!(cell < cells_in, "an input event writes a message cell");
                mem[cell] = (0..64).map(|b| wire(m0 + 64 * cell + b)).collect();
                continue;
            }
            Event::Idle => {
                read_at[cycle] = Some(mem[sh.cells() - 1].clone());
                continue;
            }
            Event::Load { request, cell } | Event::CallRead { request, cell, .. } => {
                read_at[cycle] = Some(mem[cell].clone());
                (request, cell)
            }
            Event::CallWrite { request, cell, word } => {
                // Digest byte `d` (big-endian words) is byte `d % 8` of word `d / 8`.
                mem[cell] = (0..64)
                    .map(|bit| {
                        let d = 8 * word + bit / 8;
                        let (i, j) = (d / 4, 8 * (3 - d % 4) + bit % 8);
                        last_hout(i, j)
                    })
                    .collect();
                (request, cell)
            }
        };
        let addr = (stmt.base & !((1u64 << (3 + log_cells)) - 1)) | ((cell as u64) << 3);
        for bit in 0..64 {
            claims.push((out_bit(request, bit), (addr >> bit) & 1 == 1));
        }
    }
    for word in 0..sh.io_words() {
        if let Input::Response(cycle) = sh.input_role(word) {
            let v = read_at[cycle].as_ref().expect("a response reads");
            for bit in 0..64 {
                claims.push(eq(&wire(64 * word + bit), &v[bit]));
            }
        }
    }
    for bit in 0..64 {
        claims.push((out_bit(VAR_RESULT, bit), false));
        claims.push((out_bit(sh.word_ok(), bit), bit == 0));
    }
    // The call: each block's message words are the payload the call reads, or the padding; the
    // first block starts from H0, the others from the previous block's output.
    let len = sh.payload_bytes();
    let flat: Vec<u8> = padded.concat();
    for b in 0..blocks {
        for t in 0..16 {
            for j in 0..32 {
                let p = wire(sw(b, panzk_xorand::sha256_block_wire(t, j)));
                let d = 64 * b + 4 * t + 3 - j / 8;
                if d < len {
                    let v = read_at[sh.call_reads() + d / 8].as_ref().expect("the call reads the payload");
                    claims.push(eq(&p, &v[8 * (d % 8) + j % 8]));
                } else {
                    fixed.push((sw(b, panzk_xorand::sha256_block_wire(t, j)) as u32, (flat[d] >> (j % 8)) & 1 == 1));
                }
            }
        }
        for i in 0..8 {
            for j in 0..32 {
                let hin = sw(b, panzk_xorand::sha256_hin_wire(i, j));
                if b == 0 {
                    fixed.push((hin as u32, (H0[i] >> j) & 1 == 1));
                } else {
                    claims.push(eq(&wire(hin), &remap(&sha.outputs()[32 * i + j], &|w| sw(b - 1, w))));
                }
            }
        }
    }

    // The honest assignment: the program's input state from the spine's trace, the message
    // cells, and each block's inputs.
    let trace = sys.trace(&msg).unwrap();
    let pin_words = sys.input_words(&stmt, &trace);
    let mut pin: Vec<bool> = (0..64 * pin_words.len()).map(|i| (pin_words[i / 64] >> (i % 64)) & 1 == 1).collect();
    let mut cell_words = vec![msg.magic, msg.length];
    cell_words.extend(le_words(&msg.payload));
    pin.extend((0..64 * cells_in).map(|i| (cell_words[i / 64] >> (i % 64)) & 1 == 1));
    let mut hc = H0;
    for blk in &padded {
        let m: [u32; 16] = core::array::from_fn(|t| u32::from_be_bytes(blk[4 * t..4 * t + 4].try_into().unwrap()));
        pin.extend(sha256_inputs_words(&hc, &m));
        compress(&mut hc, blk);
    }
    let w = c.eval(&pin);
    // The program's rows inside the merged circuit compute what panzk-zkvm's own forward run
    // computes, wire for wire.
    let sys_w = sys.wires(&pin_words);
    assert_eq!(sys_w.len(), prog.wires());
    assert!((0..prog.wires()).all(|i| w[pw(i)] == sys_w[i]), "the merged program wires agree");

    let inst = Instance { circuit: &c, fixed, claims };
    println!(
        "slice k={k}: {} wires ({} inputs, {} rows: program {p_rows}, {blocks} SHA-256 blocks), {} fixed, {} claims",
        c.wires(),
        inputs,
        c.rows().len(),
        inst.fixed.len(),
        inst.claims.len()
    );
    let bad: Vec<usize> = inst.claims.iter().enumerate().filter(|(_, (l, b))| l.eval(&w) != *b).map(|(i, _)| i).collect();
    let fixed_ok = inst.fixed.iter().all(|&(i, b)| w[i as usize] == b);
    println!("honest assignment: rows hold {}, fixed agree {fixed_ok}, failing claims {:?}", c.sat(&w), &bad[..bad.len().min(8)]);
    assert!(c.sat(&w) && fixed_ok && bad.is_empty(), "the honest assignment satisfies the instance");
    for &i in bad.iter().take(4) {
        println!("  claim {i}: {:?} expected {} (wire values {:?})", inst.claims[i].0, inst.claims[i].1, inst.claims[i].0.ws.iter().map(|&x| w[x as usize]).collect::<Vec<_>>());
    }
    if std::env::args().nth(2).as_deref() == Some("check") {
        // The same message against a digest with one bit flipped: the program's input state
        // changes in its public digest words, the program returns nonzero, and the result claim
        // fails.
        let mut wrong = stmt.clone();
        wrong.digest[5] ^= 0x10;
        let pw2 = sys.input_words(&wrong, &trace);
        let mut pin2 = pin.clone();
        for (i, b) in pin2.iter_mut().enumerate().take(64 * pw2.len()) {
            *b = (pw2[i / 64] >> (i % 64)) & 1 == 1;
        }
        let w2 = c.eval(&pin2);
        let fails = inst.claims.iter().filter(|(l, b)| l.eval(&w2) != *b).count();
        println!("against a flipped digest bit: {fails} claims fail");
        assert!(fails > 0);
        return;
    }
    for params in [Params::faest_128s(), Params::faest_128f(), Params::qrom_s(), Params::qrom_f()] {
        let shape = Shape::new(&inst, &params).unwrap();
        let t = Instant::now();
        let proof = prove(inst.clone(), &params, w.clone(), [5; 32]).unwrap();
        let pt = t.elapsed();
        let t = Instant::now();
        verify(&inst, &params, &proof).unwrap();
        println!(
            "slice k={k} {}: committed {} constraints {} prove {pt:?} verify {:?} proof {} bytes",
            params.name,
            shape.ell,
            shape.constraints(&inst),
            t.elapsed(),
            proof.byte_len(&shape, &params)
        );
    }
}
