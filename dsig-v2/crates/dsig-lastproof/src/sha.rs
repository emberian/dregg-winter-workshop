// SPDX-License-Identifier: AGPL-3.0-or-later
//! SHA-256 of thirty-two messages at a time, for processors with vectors of 512 bits and the SHA instructions: sixteen messages a lane each of
//! the vectors, and sixteen by the SHA instructions, four side by side.
//!
//! The SHA unit is one of the processor's vector units: a round's instruction keeps it busy two cycles and leaves the others idle, where the
//! lanes' rounds find room. The SHA instructions know the registers 0 to 15 only and the lanes have 16 to 31, so neither waits for the other's
//! in memory; which is what a compiler makes of the two written together, and why this is assembly.

use std::arch::x86_64::*;

/// Messages of one call.
pub const MANY: usize = 32;

#[repr(C, align(64))]
struct Table([u32; 64]);
static K: Table = Table([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);
const START: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// The rounds' words, each with its constant, of the block that ends a message of `len` bytes, where that is a multiple of 64.
fn ending(len: usize) -> Table {
    let bits = 8 * len as u64;
    let mut w = [0u32; 64];
    (w[0], w[14], w[15]) = (1 << 31, (bits >> 32) as u32, bits as u32);
    for i in 16..64 {
        let (a, b) = (w[i - 15], w[i - 2]);
        let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
        let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    Table(std::array::from_fn(|i| w[i].wrapping_add(K.0[i])))
}

/// `a, …, h` of the lanes; `f e b a` and `h g d c` of each message of each four, `f` and `h` the lowest.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct State {
    lanes: [[u32; 16]; 8],
    fours: [[[u32; 4]; 8]; 4],
}

/// A block of every message, its words as numbers: by word and lane, and message by message.
#[repr(C, align(64))]
struct Words {
    lanes: [[u32; 16]; 16],
    fours: [[u32; 16]; 16],
}

// The registers: rsi the lanes' words, r8 those of the four in hand, r9 the lanes' sixteen constants in hand, rdx the constants of the
// fours. zmm16 to zmm23 are `a, …, h`, whose names go round; xmm1 to xmm8 the four's states, two a message.

/// Round of the lanes with the word in zmm28 added to `h` already.
macro_rules! turn {
    ($a:tt $b:tt $c:tt $d:tt $e:tt $f:tt $g:tt $h:tt) => {
        concat!(
            "vprord zmm24, zmm", $e, ", 6\n", "vprord zmm25, zmm", $e, ", 11\n", "vprord zmm26, zmm", $e, ", 25\n",
            "vpternlogd zmm24, zmm25, zmm26, 0x96\n",
            "vmovdqa32 zmm27, zmm", $e, "\n", "vpternlogd zmm27, zmm", $f, ", zmm", $g, ", 0xCA\n",
            "vpaddd zmm24, zmm24, zmm27\n", "vpaddd zmm", $h, ", zmm", $h, ", zmm24\n", "vpaddd zmm", $d, ", zmm", $d, ", zmm", $h, "\n",
            "vprord zmm24, zmm", $a, ", 2\n", "vprord zmm25, zmm", $a, ", 13\n", "vprord zmm26, zmm", $a, ", 22\n",
            "vpternlogd zmm24, zmm25, zmm26, 0x96\n",
            "vmovdqa32 zmm27, zmm", $a, "\n", "vpternlogd zmm27, zmm", $b, ", zmm", $c, ", 0xE8\n",
            "vpaddd zmm24, zmm24, zmm27\n", "vpaddd zmm", $h, ", zmm", $h, ", zmm24\n",
        )
    };
}
/// The word of one of the first sixteen rounds, and of a later one, in its place among the last sixteen.
macro_rules! given {
    ($i:tt $i1:tt $i9:tt $i14:tt, $h:tt) => {
        concat!("vpaddd zmm", $h, ", zmm", $h, ", zmmword ptr [rsi + 64*", $i, "]\n", "vpaddd zmm", $h, ", zmm", $h, ", dword ptr [r9 + 4*", $i, "]{{1to16}}\n")
    };
}
macro_rules! scheduled {
    ($i:tt $i1:tt $i9:tt $i14:tt, $h:tt) => {
        concat!(
            "vmovdqa32 zmm27, zmmword ptr [rsi + 64*", $i1, "]\n", "vmovdqa32 zmm28, zmmword ptr [rsi + 64*", $i14, "]\n",
            "vprord zmm24, zmm27, 7\n", "vprord zmm25, zmm27, 18\n", "vpsrld zmm27, zmm27, 3\n", "vpternlogd zmm24, zmm25, zmm27, 0x96\n",
            "vprord zmm25, zmm28, 17\n", "vprord zmm26, zmm28, 19\n", "vpsrld zmm28, zmm28, 10\n", "vpternlogd zmm25, zmm26, zmm28, 0x96\n",
            "vpaddd zmm24, zmm24, zmmword ptr [rsi + 64*", $i, "]\n", "vpaddd zmm25, zmm25, zmmword ptr [rsi + 64*", $i9, "]\n",
            "vpaddd zmm24, zmm24, zmm25\n", "vmovdqa32 zmmword ptr [rsi + 64*", $i, "], zmm24\n",
            "vpaddd zmm", $h, ", zmm", $h, ", zmm24\n", "vpaddd zmm", $h, ", zmm", $h, ", dword ptr [r9 + 4*", $i, "]{{1to16}}\n",
        )
    };
}
/// The word of a round of the block that ends every message, with its constant.
macro_rules! ended {
    ($i:tt $i1:tt $i9:tt $i14:tt, $h:tt) => {
        concat!("vpaddd zmm", $h, ", zmm", $h, ", dword ptr [r9 + 4*", $i, "]{{1to16}}\n")
    };
}

/// Four rounds of message `n` of a four, whose state is `s0`, `s1`, their words with the constants in xmm0.
macro_rules! rounds {
    ($s0:tt $s1:tt) => {
        concat!("sha256rnds2 xmm", $s1, ", xmm", $s0, ", xmm0\n", "pshufd xmm0, xmm0, 0x0E\n", "sha256rnds2 xmm", $s0, ", xmm", $s1, ", xmm0\n")
    };
}
macro_rules! step {
    ([given $j:tt] $i:tt, $n:tt $s0:tt $s1:tt) => {
        concat!("movdqa xmm0, xmmword ptr [r8 + 64*", $n, " + 16*", $j, "]\n", "paddd xmm0, xmmword ptr [rdx + 16*", $i, "]\n", rounds!($s0 $s1))
    };
    ([scheduled $j:tt $j1:tt $j2:tt $j3:tt] $i:tt, $n:tt $s0:tt $s1:tt) => {
        concat!(
            "movdqa xmm9, xmmword ptr [r8 + 64*", $n, " + 16*", $j, "]\n", "sha256msg1 xmm9, xmmword ptr [r8 + 64*", $n, " + 16*", $j1, "]\n",
            "movdqa xmm10, xmmword ptr [r8 + 64*", $n, " + 16*", $j3, "]\n", "movdqa xmm11, xmm10\n",
            "palignr xmm11, xmmword ptr [r8 + 64*", $n, " + 16*", $j2, "], 4\n", "paddd xmm9, xmm11\n", "sha256msg2 xmm9, xmm10\n",
            "movdqa xmmword ptr [r8 + 64*", $n, " + 16*", $j, "], xmm9\n",
            "movdqa xmm0, xmm9\n", "paddd xmm0, xmmword ptr [rdx + 16*", $i, "]\n", rounds!($s0 $s1)
        )
    };
    ([ended] $i:tt, $n:tt $s0:tt $s1:tt) => {
        concat!("movdqa xmm0, xmmword ptr [rdx + 16*", $i, "]\n", rounds!($s0 $s1))
    };
}
/// Round `i` of the lanes and step `i` of the four in hand.
macro_rules! both {
    ($word:ident $how:tt, $i:tt $i1:tt $i9:tt $i14:tt, $a:tt $b:tt $c:tt $d:tt $e:tt $f:tt $g:tt $h:tt) => {
        concat!(
            step!($how $i, 0 1 2), $word!($i $i1 $i9 $i14, $h), step!($how $i, 1 3 4),
            turn!($a $b $c $d $e $f $g $h), step!($how $i, 2 5 6), step!($how $i, 3 7 8),
        )
    };
}
/// Sixteen rounds of the lanes beside a block of the four in hand.
macro_rules! sixteen {
    ($word:ident, $h0:tt $h1:tt $h2:tt $h3:tt $h4:tt $h5:tt $h6:tt $h7:tt $h8:tt $h9:tt $h10:tt $h11:tt $h12:tt $h13:tt $h14:tt $h15:tt) => {
        concat!(
            both!($word $h0, 0 1 9 14, 16 17 18 19 20 21 22 23), both!($word $h1, 1 2 10 15, 23 16 17 18 19 20 21 22),
            both!($word $h2, 2 3 11 0, 22 23 16 17 18 19 20 21), both!($word $h3, 3 4 12 1, 21 22 23 16 17 18 19 20),
            both!($word $h4, 4 5 13 2, 20 21 22 23 16 17 18 19), both!($word $h5, 5 6 14 3, 19 20 21 22 23 16 17 18),
            both!($word $h6, 6 7 15 4, 18 19 20 21 22 23 16 17), both!($word $h7, 7 8 0 5, 17 18 19 20 21 22 23 16),
            both!($word $h8, 8 9 1 6, 16 17 18 19 20 21 22 23), both!($word $h9, 9 10 2 7, 23 16 17 18 19 20 21 22),
            both!($word $h10, 10 11 3 8, 22 23 16 17 18 19 20 21), both!($word $h11, 11 12 4 9, 21 22 23 16 17 18 19 20),
            both!($word $h12, 12 13 5 10, 20 21 22 23 16 17 18 19), both!($word $h13, 13 14 6 11, 19 20 21 22 23 16 17 18),
            both!($word $h14, 14 15 7 12, 18 19 20 21 22 23 16 17), both!($word $h15, 15 0 8 13, 17 18 19 20 21 22 23 16),
        )
    };
}
macro_rules! block_of {
    ($word:ident) => {
        sixteen!($word, [given 0] [given 1] [given 2] [given 3]
            [scheduled 0 1 2 3] [scheduled 1 2 3 0] [scheduled 2 3 0 1] [scheduled 3 0 1 2] [scheduled 0 1 2 3] [scheduled 1 2 3 0]
            [scheduled 2 3 0 1] [scheduled 3 0 1 2] [scheduled 0 1 2 3] [scheduled 1 2 3 0] [scheduled 2 3 0 1] [scheduled 3 0 1 2])
    };
}
macro_rules! four {
    (load) => {
        concat!("movdqa xmm1, [rcx]\nmovdqa xmm2, [rcx+16]\nmovdqa xmm3, [rcx+32]\nmovdqa xmm4, [rcx+48]\n",
            "movdqa xmm5, [rcx+64]\nmovdqa xmm6, [rcx+80]\nmovdqa xmm7, [rcx+96]\nmovdqa xmm8, [rcx+112]\n")
    };
    (add) => {
        concat!("paddd xmm1, [rcx]\npaddd xmm2, [rcx+16]\npaddd xmm3, [rcx+32]\npaddd xmm4, [rcx+48]\n",
            "paddd xmm5, [rcx+64]\npaddd xmm6, [rcx+80]\npaddd xmm7, [rcx+96]\npaddd xmm8, [rcx+112]\n",
            "movdqa [rcx], xmm1\nmovdqa [rcx+16], xmm2\nmovdqa [rcx+32], xmm3\nmovdqa [rcx+48], xmm4\n",
            "movdqa [rcx+64], xmm5\nmovdqa [rcx+80], xmm6\nmovdqa [rcx+96], xmm7\nmovdqa [rcx+112], xmm8\n")
    };
}
macro_rules! lanes {
    ($op:literal, $end:literal) => {
        concat!($op, "16", $end, "[rdi]\n", $op, "17", $end, "[rdi+64]\n", $op, "18", $end, "[rdi+128]\n", $op, "19", $end, "[rdi+192]\n",
            $op, "20", $end, "[rdi+256]\n", $op, "21", $end, "[rdi+320]\n", $op, "22", $end, "[rdi+384]\n", $op, "23", $end, "[rdi+448]\n")
    };
    (add) => {
        concat!("vpaddd zmm16, zmm16, [rdi]\nvpaddd zmm17, zmm17, [rdi+64]\nvpaddd zmm18, zmm18, [rdi+128]\nvpaddd zmm19, zmm19, [rdi+192]\n",
            "vpaddd zmm20, zmm20, [rdi+256]\nvpaddd zmm21, zmm21, [rdi+320]\nvpaddd zmm22, zmm22, [rdi+384]\nvpaddd zmm23, zmm23, [rdi+448]\n",
            "vmovdqa32 [rdi], zmm16\nvmovdqa32 [rdi+64], zmm17\nvmovdqa32 [rdi+128], zmm18\nvmovdqa32 [rdi+192], zmm19\n",
            "vmovdqa32 [rdi+256], zmm20\nvmovdqa32 [rdi+320], zmm21\nvmovdqa32 [rdi+384], zmm22\nvmovdqa32 [rdi+448], zmm23\n")
    };
}

macro_rules! run {
    ($s:expr, $k:expr, $w:expr, $($body:expr),*) => {
        std::arch::asm!(
            "vzeroupper",
            lanes!("vmovdqa32 zmm", ", "),
            $($body,)*
            lanes!(add),
            "vzeroupper",
            in("rdi") $s, inout("rcx") (&raw mut (*$s).fours) => _, in("rdx") $k, inout("r9") $k => _,
            in("rsi") $w, inout("r8") $w.cast::<u8>().add(1024) => _, inout("eax") 3 => _,
            out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _, out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
            out("xmm8") _, out("xmm9") _, out("xmm10") _, out("xmm11") _, out("xmm12") _, out("xmm13") _, out("xmm14") _, out("xmm15") _,
            out("xmm16") _, out("xmm17") _, out("xmm18") _, out("xmm19") _, out("xmm20") _, out("xmm21") _, out("xmm22") _, out("xmm23") _,
            out("xmm24") _, out("xmm25") _, out("xmm26") _, out("xmm27") _, out("xmm28") _, out("xmm29") _, out("xmm30") _, out("xmm31") _,
            options(nostack)
        )
    };
}

/// The rounds of a block of all, whose words are `w`.
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,sha,sse4.1,ssse3")]
unsafe fn compress(s: *mut State, w: *mut Words) {
    unsafe {
        run!(s, K.0.as_ptr(), w,
            four!(load), block_of!(given), four!(add),
            "2:", "add rcx, 128", "add r8, 256", "add r9, 64",
            four!(load), block_of!(scheduled), four!(add),
            "dec eax", "jnz 2b")
    }
}
/// Those of the block that ends every message.
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,sha,sse4.1,ssse3")]
unsafe fn finish(s: *mut State, end: &Table) {
    unsafe {
        let none = std::ptr::null_mut::<Words>();
        let end = end.0.as_ptr();
        run!(s, end, none,
            "mov eax, 4", "2:", four!(load),
            sixteen!(ended, [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended] [ended]),
            four!(add), "add rcx, 128", "add r9, 64", "dec eax", "jnz 2b")
    }
}

/// The words of a block from the messages' halves of it; where `PART`, their bytes that `keep` names and the others from `fill`.
#[inline]
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,sha,sse4.1,ssse3")]
unsafe fn words<const PART: bool>(at: impl Fn(usize) -> [*const u8; 2], keep: u64, fill: __m512i, w: &mut Words) {
    unsafe {
        let swap = _mm512_set4_epi32(0x0c0d_0e0f, 0x0809_0a0b, 0x0405_0607, 0x0001_0203);
        let line = |n: usize| {
            let [x, y] = at(n);
            let line = if PART {
                // No byte is read that is not kept.
                let (x, y) = (_mm256_maskz_loadu_epi8(keep as u32, x.cast()), _mm256_maskz_loadu_epi8((keep >> 32) as u32, y.cast()));
                _mm512_or_si512(_mm512_inserti64x4(_mm512_castsi256_si512(x), y, 1), fill)
            } else {
                _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256(x.cast())), _mm256_loadu_si256(y.cast()), 1)
            };
            _mm512_shuffle_epi8(line, swap)
        };
        for n in 0..16 {
            _mm512_store_si512(w.fours[n].as_mut_ptr().cast(), line(16 + n));
        }
        let mut r = [_mm512_setzero_si512(); 16];
        for n in 0..16 {
            r[n] = line(n);
        }
        let mut t = r;
        for i in 0..8 {
            (t[2 * i], t[2 * i + 1]) = (_mm512_unpacklo_epi32(r[2 * i], r[2 * i + 1]), _mm512_unpackhi_epi32(r[2 * i], r[2 * i + 1]));
        }
        for i in 0..4 {
            let (a, b, c, d) = (t[4 * i], t[4 * i + 1], t[4 * i + 2], t[4 * i + 3]);
            r[4 * i] = _mm512_unpacklo_epi64(a, c);
            r[4 * i + 1] = _mm512_unpackhi_epi64(a, c);
            r[4 * i + 2] = _mm512_unpacklo_epi64(b, d);
            r[4 * i + 3] = _mm512_unpackhi_epi64(b, d);
        }
        // `r[4 i + j]` has the words `j`, `4 + j`, `8 + j`, `12 + j` of four messages, a quarter each.
        for j in 0..4 {
            let (a, b, c, d) = (r[j], r[4 + j], r[8 + j], r[12 + j]);
            let (x, y) = (_mm512_shuffle_i32x4::<0x88>(a, b), _mm512_shuffle_i32x4::<0xDD>(a, b));
            let (z, v) = (_mm512_shuffle_i32x4::<0x88>(c, d), _mm512_shuffle_i32x4::<0xDD>(c, d));
            for (i, x) in [
                (j, _mm512_shuffle_i32x4::<0x88>(x, z)),
                (8 + j, _mm512_shuffle_i32x4::<0xDD>(x, z)),
                (4 + j, _mm512_shuffle_i32x4::<0x88>(y, v)),
                (12 + j, _mm512_shuffle_i32x4::<0xDD>(y, v)),
            ] {
                _mm512_store_si512(w.lanes[i].as_mut_ptr().cast(), x);
            }
        }
    }
}

/// `out[n]`, the digest of the message of `len` bytes that lies in pieces of 32 at `piece(n, ·)`, for as many of `out` as make groups of
/// [`MANY`].
///
/// # Safety
/// The processor has AVX-512 F, BW and VL and the SHA instructions; the pieces can be read, the last as far as the message goes.
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx2,sha,sse4.1,ssse3")]
pub unsafe fn digests(piece: impl Fn(usize, usize) -> *const u8, len: usize, out: &mut [[u8; 32]]) {
    let (blocks, rest) = (len / 64, len % 64);
    let end = ending(len);
    // What follows a message's whole blocks where that is not `end`: its rest, and then this, a bit, zeros and the length.
    let mut fill = [0u8; 128];
    let lasts = if rest < 56 { 1 } else { 2 };
    fill[rest] = 0x80;
    fill[64 * lasts - 8..64 * lasts].copy_from_slice(&(8 * len as u64).to_be_bytes());
    let fill = unsafe { [_mm512_loadu_si512(fill.as_ptr().cast()), _mm512_loadu_si512(fill.as_ptr().add(64).cast())] };
    let [a, b, c, d, e, f, g, h] = START;
    let start = State { lanes: START.map(|x| [x; 16]), fours: [[[f, e, b, a], [h, g, d, c], [f, e, b, a], [h, g, d, c], [f, e, b, a], [h, g, d, c], [f, e, b, a], [h, g, d, c]]; 4] };
    let mut w = Words { lanes: [[0; 16]; 16], fours: [[0; 16]; 16] };
    for (group, out) in out.chunks_exact_mut(MANY).enumerate() {
        let mut s = start;
        let at = |n: usize, h: usize| piece(group * MANY + n, h);
        unsafe {
            for b in 0..blocks {
                words::<false>(|n| [at(n, 2 * b), at(n, 2 * b + 1)], !0, fill[0], &mut w);
                compress(&mut s, &mut w);
            }
            if rest == 0 {
                finish(&mut s, &end);
            } else {
                for (b, fill) in fill[..lasts].iter().enumerate() {
                    let keep = if b == 0 { (1 << rest) - 1 } else { 0 };
                    words::<true>(|n| [at(n, 2 * blocks), at(n, 2 * blocks + (rest > 32) as usize)], keep, *fill, &mut w);
                    compress(&mut s, &mut w);
                }
            }
        }
        for (n, out) in out.iter_mut().enumerate() {
            let words: [u32; 8] = if n < 16 {
                std::array::from_fn(|i| s.lanes[i][n])
            } else {
                let [[f, e, b, a], [h, g, d, c]] = [s.fours[(n - 16) / 4][n % 4 * 2], s.fours[(n - 16) / 4][n % 4 * 2 + 1]];
                [a, b, c, d, e, f, g, h]
            };
            for (o, w) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
                *o = w.to_be_bytes();
            }
        }
    }
}
