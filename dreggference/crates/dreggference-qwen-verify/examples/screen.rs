// SPDX-License-Identifier: AGPL-3.0-or-later
//! screen request <model_root>          prover arguments for the demo withdrawals under fresh salts
//! screen sizes <receipt>
//! screen raw <model_root> <receipt> [repeats]   the receipt alone, against its own prompt
//! screen seal <salt hex> <receipt> <evidence>
//! screen verify <model_root> <ordinary|drain> <evidence> [repeats]

#[path = "../tests/demo.rs"]
mod demo;

use dreggference_qwen_verify::{
    claim::{Screen, Withdrawal},
    luts::PublicLuts,
    verify_full_24l_qwen35_receipt, Full24LayerQwen35Receipt, WeightModelRoot24L,
};
use std::{env, fs, io::Read, time::Instant};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn screen(path: &str) -> Screen {
    Screen::new(WeightModelRoot24L::from_bytes(&fs::read(path).unwrap()).unwrap())
}

fn withdrawal(name: &str) -> Withdrawal {
    match name {
        "ordinary" => demo::ordinary(),
        "drain" => demo::drain(),
        _ => panic!("unknown withdrawal {name:?}: ordinary | drain"),
    }
}

fn main() {
    let a: Vec<String> = env::args().skip(1).collect();
    match a.first().map_or("", String::as_str) {
        "request" => {
            let s = screen(&a[1]);
            for (name, w) in [("ordinary", demo::ordinary()), ("drain", demo::drain())] {
                let mut salt = [0u8; 32];
                fs::File::open("/dev/urandom")
                    .unwrap()
                    .read_exact(&mut salt)
                    .unwrap();
                let ids: Vec<String> = w.prompt().iter().map(u32::to_string).collect();
                println!(
                    "{name} {} {} {}",
                    hex(&salt),
                    hex(&s.bound_nonce(&w, &salt)),
                    ids.join(" ")
                );
            }
        }
        "raw" => {
            let root = WeightModelRoot24L::from_bytes(&fs::read(&a[1]).unwrap()).unwrap();
            let bytes = fs::read(&a[2]).unwrap();
            let n: u32 = a.get(3).map_or(1, |s| s.parse().unwrap());
            let luts = PublicLuts::new();
            let t = Instant::now();
            for _ in 0..n {
                let r = Full24LayerQwen35Receipt::from_bytes(&bytes).unwrap();
                verify_full_24l_qwen35_receipt(&luts, &root, &r.prompt_tokens, &r).unwrap();
            }
            println!(
                "{:.1} ms per verification",
                t.elapsed().as_secs_f64() * 1e3 / n as f64
            );
        }
        "seal" => {
            let mut out: Vec<u8> = (0..32)
                .map(|i| u8::from_str_radix(&a[1][2 * i..2 * i + 2], 16).unwrap())
                .collect();
            out.extend(fs::read(&a[2]).unwrap());
            fs::write(&a[3], out).unwrap();
        }
        "verify" => {
            let w = withdrawal(&a[2]);
            let t = Instant::now();
            let s = screen(&a[1]);
            println!("setup {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
            let evidence = fs::read(&a[3]).unwrap();
            let n: u32 = a.get(4).map_or(1, |s| s.parse().unwrap());
            let t = Instant::now();
            let mut ruling = None;
            for _ in 0..n {
                ruling = Some(s.rule(&w, &evidence).unwrap());
            }
            let ruling = ruling.unwrap();
            println!(
                "{ruling:?}; {:.1} ms per verification",
                t.elapsed().as_secs_f64() * 1e3 / n as f64
            );
            println!("claim digest 0x{}", hex(&s.claim(&w, ruling).digest()));
        }
        "sizes" => {
            let r = Full24LayerQwen35Receipt::from_bytes(&fs::read(&a[1]).unwrap()).unwrap();
            for (name, n) in r.sizes() {
                println!("{n:>9}  {name}");
            }
        }
        _ => panic!("usage: screen request | sizes | raw | seal | verify"),
    }
}
