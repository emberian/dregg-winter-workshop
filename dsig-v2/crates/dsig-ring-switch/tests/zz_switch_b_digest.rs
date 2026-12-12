// switch-b temporary byte control; never committed.
use dsig_binfield::pcs::{self, BinPcsParams};
use dsig_binfield::BinTranscript;
use dsig_field::keccak::keccak256;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, poly};
use dsig_keccak_gkr::{State, Variant};
use dsig_ring_switch::bitz_bridge::{self, BitzParams};
use dsig_ring_switch::seam::prove_keccak_bitz;
use dsig_ring_switch::{RingSwitchParams, commit_bits, prove_dual_committed_seam};

fn hex(d: [u8; 32]) -> String { d.iter().map(|b| format!("{b:02x}")).collect() }
fn h<T: core::fmt::Debug>(x: &T) -> String { hex(keccak256(format!("{x:?}").as_bytes())) }

#[test]
fn zz_switch_b_digest() {
    let mut rng = XofRng::from_seed([3; 32]);
    let inputs: Vec<State> = (0..4).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    let log_n = 14;
    let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let (v, p) = prove_keccak_bitz(Variant::Keccak24, &inputs, &r_p, &mut rng, &mut BinTranscript::new(b"swb")).unwrap();
    println!("SWB keccak-bitz {} {}", h(&v), h(&p));

    let params = BitzParams::new(14).unwrap();
    let words: Vec<u64> = (0..1 << 8).map(|_| rng.next_u64()).collect();
    let (v, op) = bitz_bridge::commit_and_open(&params, &words, &r_p, &mut rng).unwrap();
    println!("SWB opening {} {}", h(&v), h(&op));
    let (v, zp) = bitz_bridge::zk::commit_and_open_zk(&params, &words, &r_p, &mut rng).unwrap();
    println!("SWB zk {} {}", h(&v), h(&zp));

    let rs = RingSwitchParams::new(13).unwrap();
    let bp = BinPcsParams::qrom_128(13).unwrap();
    let mut s = SplitMix64::new(9);
    let bits: Vec<u8> = (0..1 << 13).map(|_| (s.next_u64() & 1) as u8).collect();
    let fp: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let rp: Vec<Ext5> = (0..13).map(|_| s.ext5()).collect();
    let vp = poly::mle_eval_base(&fp, &rp);
    let w: Vec<u64> = bits.chunks(64).map(|c| c.iter().enumerate().fold(0u64, |a, (b, &x)| a | (u64::from(x) << b))).collect();
    let (c_p, st) = commit_bits(&rs, &bits, &mut rng).unwrap();
    let (_, bst) = pcs::commit(&bp, &w);
    let (r, d) = prove_dual_committed_seam(&rs, &c_p, st, Some((&bp, &bst)), &rp, vp, &mut rng, &mut BinTranscript::new(b"swb")).unwrap();
    println!("SWB dual {} {}", h(&r), h(&d));
    let (c_p, st) = commit_bits(&rs, &bits, &mut rng).unwrap();
    let (r, d) = prove_dual_committed_seam(&rs, &c_p, st, None, &rp, vp, &mut rng, &mut BinTranscript::new(b"swb")).unwrap();
    println!("SWB dual-none {} {}", h(&r), h(&d));
}
