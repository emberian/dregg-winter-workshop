#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// A picture from a seed: a 64 x 64 framebuffer of 64-bit pixels, filled by a xorshift generator, smeared along each
// row, then folded into eight bytes. Every pixel goes through a moving pointer, so each pass's loads and stores are
// accesses of the lifter's memory port: 4,096 stores, 4,032 loads and stores, 4,096 loads.
const SIDE: usize = 64;
static mut PIXELS: [u64; SIDE * SIDE] = [0; SIDE * SIDE];

fn run() -> usize {
    let mut s: u64 = opaque(0x6172_7477_6f72_6b21);
    let px = opaque(unsafe { &mut *core::ptr::addr_of_mut!(PIXELS) });
    marker(1);
    for p in px.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *p = s;
    }
    for row in px.chunks_exact_mut(SIDE) {
        let mut left = row[0];
        for p in &mut row[1..] {
            left = p.wrapping_add(left.rotate_left(9));
            *p = left;
        }
    }
    let mut h: u64 = 0;
    for p in px.iter() { h = h.rotate_left(5).wrapping_add(*p); }
    marker(2);
    write_hex(&h.to_le_bytes());
    0
}
entry!(run);
