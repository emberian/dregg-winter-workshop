//! Local fixed-coin privacy test. No proof bytes or witness data are exported.
#![allow(dead_code)]
mod p3_native_hiding;
use p3_native_hiding::p3_native_trace;
mod p3_native_gate;
mod p3_native_wire;
use std::{env, fs, path::Path};
fn main() {
    let mut args = env::args().skip(1);
    let plan = fs::read(args.next().unwrap()).unwrap();
    let rate = args.next().unwrap().parse().unwrap();
    let folded = args.next().unwrap() == "1";
    for packet in args {
        let dir = Path::new(&packet);
        let get = |file: &str| fs::read(dir.join(file)).unwrap();
        let mut seed = [0u8; 32];
        std::io::Read::read_exact(&mut fs::File::open("/dev/urandom").unwrap(), &mut seed).unwrap();
        let tape = p3_native_hiding::privacy::Tape::read(
            &plan,
            &get("program.bin"),
            &get("public.bin"),
            &get("proof.bin"),
            rate,
            folded,
        );
        let view = tape.sample(seed);
        // The simulator has no dependency on this optional synthetic control.
        let witness = fs::read(dir.join("words.bin")).ok();
        tape.check(view, witness.as_deref());
    }
}
