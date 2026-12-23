//! The clientDataJSON automaton as XOR-AND rows over `GF(2)`, for proof systems that check such
//! rows directly (`XorAndCo` via `run_hidden`): `PanZk.Passkey.DfaXorAnd.dfaCircuit cdjDfa sink LEN
//! (512 - LEN)`, the automaton on `LEN` bytes followed by the zero padding the descriptor reads.
//! Bit `j` of byte `i` is input wire `8 i + j`, and the one output form is `1` exactly when the
//! automaton accepts.
//!
//! These are the reference circuits `PanZk.Passkey.ClientDataXorAnd.cdjCircuit_sound` is about. The
//! prover builds `glue_gen::build_cdj_xorand_after_prefix`, which the tests compare with them.
//!
//! `artifacts/cdj_LEN.xorand.gz` is `panzk-passkey-dfa-emit cdj-xorand LEN`, gzip-compressed; its
//! `.pin` is the SHA-256 of the uncompressed text, checked at load.

use std::io::Read;
use std::sync::OnceLock;

use panzk_xorand::Circuit;

fn load(gz: &[u8], pin: &str) -> Circuit {
    let mut text = String::new();
    flate2::read::GzDecoder::new(gz).read_to_string(&mut text).expect("a gzip artifact");
    let want: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&pin.trim()[2 * i..2 * i + 2], 16).expect("a hex pin"));
    assert_eq!(dsig_realcrypto::sha256::sha256(text.as_bytes()), want, "the automaton circuit does not match its pin");
    Circuit::parse(&text).expect("an XOR-AND circuit")
}

/// The emitted circuit for a `clientDataJSON` of `len` bytes (132 or 241).
pub fn circuit(len: usize) -> Option<&'static Circuit> {
    static C132: OnceLock<Circuit> = OnceLock::new();
    static C241: OnceLock<Circuit> = OnceLock::new();
    match len {
        132 => Some(C132.get_or_init(|| load(include_bytes!("../artifacts/cdj_132.xorand.gz"), include_str!("../artifacts/cdj_132.xorand.pin")))),
        241 => Some(C241.get_or_init(|| load(include_bytes!("../artifacts/cdj_241.xorand.gz"), include_str!("../artifacts/cdj_241.xorand.pin")))),
        _ => None,
    }
}

/// The input bits of `bytes`: bit `j` of byte `i` at `8 i + j`.
pub fn inputs(bytes: &[u8]) -> Vec<bool> {
    bytes.iter().flat_map(|&b| (0..8).map(move |j| (b >> j) & 1 == 1)).collect()
}

/// Whether the circuit's output is `1` on `bytes`, by evaluating every row.
pub fn accepts(c: &Circuit, bytes: &[u8]) -> bool {
    let w = c.eval(&inputs(bytes));
    c.output_bits(&w)[0]
}
