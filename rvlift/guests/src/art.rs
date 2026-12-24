// SPDX-License-Identifier: AGPL-3.0-or-later
//! The pictures of the studio's guests: 128 x 128 pixels in 32 colours, from a secret seed and two settings, by one of
//! three processes ([`Kind`]), each of which is a program of its own.
//!
//! * **Agate** ([`agate`]): a smooth random height (cubic splines through noise of three scales), folded into contour lines.
//! * **Bloom** ([`bloom`]): four cells that grow, step by step, by two rules of the seed's that take turns. The colour of a
//!   cell is the step that took it.
//! * **Weave** ([`weave`]): eight states in a circle. A cell goes on to the next state when a neighbour is there already.
//!   Noise becomes patches, the patches wind up into spirals, and the spirals fill the picture.
//!
//! A row of a quarter is one 64-bit word, so one AND works on 64 pixels, and nothing here branches on, or addresses
//! memory by, a secret value: the run's control path, which a proof's key fixes, says nothing about the seed.
//!
//! The canvas is 336 words, one quarter of the picture: the palette (32 colours, `R G B 255`), then five planes of 64
//! rows, the bits of a pixel's colour from the lowest; bit `x` of row `y` is the pixel `(x, y)` right of and below the
//! middle. The other three quarters are that one mirrored, or for Weave turned ([`unfold`]).

/// Words of the private input: the seed, then the settings.
pub const SECRET_WORDS: usize = 5;
pub const PALETTE_WORDS: usize = 16;
pub const CANVAS_WORDS: usize = PALETTE_WORDS + 5 * 64;
pub const DIGEST_BYTES: usize = 50;
/// The domain byte of every hash here; each message starts with a tag word of its own.
pub const DOMAIN_ART: u8 = 0x4A;

/// Bits of the settings that nothing reads. They must be zero, so that one process has one word.
pub const SETTINGS_ZERO: u64 = !0xff;

pub type Digest = [u64; 7];
type Rows = [u64; 64];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Agate,
    Bloom,
    Weave,
}

pub struct Secret {
    pub seed: [u64; 4],
    /// The palette's number in the low four bits, the detail in the next four.
    pub settings: u64,
}

pub struct Piece {
    pub canvas: [u64; CANVAS_WORDS],
    /// Byte 0 the rarity, 1 the light pixels in 256ths, 2 the detail, 3 the palette's number.
    pub traits: u64,
    pub trait_salt: [u64; 4],
    /// The key the private canvas is encrypted under.
    pub content_key: [u64; 4],
    /// The process's identity: the same for the same program, seed and settings, and nothing else about them.
    pub unique: Digest,
}

// ------------------------------------------------------------------------------------------------
// TurboSHAKE256 on whole words
// ------------------------------------------------------------------------------------------------

const RATE: usize = 17;
const RC: [u64; 12] = [
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
const ROT: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

pub struct Sponge {
    s: [u64; 25],
    at: usize,
}

impl Sponge {
    pub fn new(tag: &[u8; 8]) -> Self {
        let mut sponge = Sponge { s: [0; 25], at: 0 };
        sponge.absorb(u64::from_le_bytes(*tag));
        sponge
    }

    #[inline(never)]
    fn permute(&mut self) {
        let s = &mut self.s;
        for rc in RC {
            let mut c = [0u64; 5];
            for x in 0..5 { c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]; }
            let mut b = [0u64; 25];
            for y in 0..5 {
                for x in 0..5 {
                    let v = s[x + 5 * y] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                    b[y + 5 * ((2 * x + 3 * y) % 5)] = v.rotate_left(ROT[x + 5 * y]);
                }
            }
            for y in 0..5 {
                for x in 0..5 { s[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); }
            }
            s[0] ^= rc;
        }
    }

    #[inline(always)]
    pub fn absorb(&mut self, w: u64) {
        self.s[self.at] ^= w;
        self.at += 1;
        if self.at == RATE {
            self.permute();
            self.at = 0;
        }
    }

    pub fn absorb_all(&mut self, ws: &[u64]) {
        for &w in ws { self.absorb(w); }
    }

    /// Close the message; what [`Self::squeeze`] gives next is the output.
    pub fn finish(mut self) -> Reader {
        self.s[self.at] ^= u64::from(DOMAIN_ART);
        self.s[RATE - 1] ^= 1 << 63;
        self.permute();
        Reader { sponge: Sponge { s: self.s, at: 0 } }
    }

    pub fn digest(self) -> Digest {
        let r = self.finish();
        let mut d = [0u64; 7];
        d.copy_from_slice(&r.sponge.s[..7]);
        d[6] &= 0xffff;
        d
    }
}

pub struct Reader {
    sponge: Sponge,
}

impl Reader {
    #[inline(always)]
    pub fn squeeze(&mut self) -> u64 {
        if self.sponge.at == RATE {
            self.sponge.permute();
            self.sponge.at = 0;
        }
        self.sponge.at += 1;
        self.sponge.s[self.sponge.at - 1]
    }
}

/// The hash of a canvas, in the clear or encrypted.
pub fn commit(tag: &[u8; 8], ws: &[u64]) -> Digest {
    let mut h = Sponge::new(tag);
    h.absorb_all(ws);
    h.digest()
}

// ------------------------------------------------------------------------------------------------
// Quarters
// ------------------------------------------------------------------------------------------------

/// Ones when bit `k` of `w` is set, else zero.
#[inline(always)]
fn ones_if(w: u64, k: u32) -> u64 { ((w >> k) & 1).wrapping_neg() }

/// A mask made of the secret that the compiler does not see through. Without it, it may make a branch of what is written as
/// arithmetic, and a run that goes another way than the one the key was made from has no proof.
#[inline(always)]
fn mask(m: u64) -> u64 { core::hint::black_box(m) }

/// Column `x` of a quarter as a word.
#[inline(always)]
fn column(q: &Rows, x: u32) -> u64 {
    let mut c = 0;
    for y in 0..64 { c |= ((q[y] >> x) & 1) << y; }
    c
}

/// Each cell's neighbours left, right, above and below. Beyond the quarter's sides are the quarters beside it: itself,
/// mirrored or (`turned`) turned by a right angle. The picture's own sides meet, as on a torus.
#[inline(always)]
fn beside(q: &Rows, turned: bool) -> [Rows; 4] {
    let mut o = [[0u64; 64]; 4];
    let (above, below) = if turned { (column(q, 0), column(q, 63)) } else { (q[0], q[63]) };
    for y in 0..64 {
        let (l, r) = if turned { ((q[0] >> y) & 1, (q[63] >> y) << 63) } else { (q[y] & 1, q[y] & (1 << 63)) };
        o[0][y] = (q[y] << 1) | l;
        o[1][y] = (q[y] >> 1) | r;
        o[2][y] = if y == 0 { above } else { q[y - 1] };
        o[3][y] = if y == 63 { below } else { q[y + 1] };
    }
    o
}

/// How many of four words have each bit, as three bit planes.
#[inline(always)]
fn sum4(a: u64, b: u64, c: u64, d: u64) -> [u64; 3] {
    let (x, p, y, q) = (a ^ b, a & b, c ^ d, c & d);
    let k = x & y;
    [x ^ y, p ^ q ^ k, p & q]
}

// ------------------------------------------------------------------------------------------------
// Agate
// ------------------------------------------------------------------------------------------------

/// Nodes a side of the splines' finest grid, eight pixels apart.
const NODES: usize = 11;
type Grid = [[u64; NODES]; NODES];

/// Add noise to the nodes `0..n` of `g`, times `amp`, and mirror it about the quarter's sides, so that the picture has no crease there.
#[inline(always)]
fn scatter(r: &mut Reader, g: &mut Grid, n: usize, amp: u64) {
    let mut own = [[0u64; NODES]; NODES];
    for row in own[1..n - 1].iter_mut() {
        for at in (1..n - 1).step_by(8) {
            let w = r.squeeze();
            for i in at..(at + 8).min(n - 1) { row[i] = ((w >> (8 * (i - at))) & 0xff) * amp; }
        }
    }
    for row in own[1..n - 1].iter_mut() {
        row[0] = row[2];
        row[n - 1] = row[n - 3];
    }
    own[0] = own[2];
    own[n - 1] = own[n - 3];
    for (a, b) in g[..n].iter_mut().zip(&own) {
        for i in 0..n { a[i] = a[i].wrapping_add(b[i]); }
    }
}

/// The same splines through nodes at half the distance, times 64.
#[inline(always)]
fn finer(g: &Grid, n: usize) -> Grid {
    // along a line: the finer grid's node `2 i - 1` is at the coarse node `i`, and `2 i` between it and the next
    #[inline(always)]
    fn line(a: impl Fn(usize) -> u64, k: usize) -> u64 {
        let i = (k + 1) / 2;
        if k % 2 == 0 { (a(i) + a(i + 1)) << 2 } else { a(i - 1) + 6 * a(i) + a(i + 1) }
    }
    let m = 2 * n - 3;
    let mut half = [[0u64; NODES]; NODES];
    for y in 0..n { for x in 0..m { half[y][x] = line(|i| g[y][i], x); } }
    let mut out = [[0u64; NODES]; NODES];
    for y in 0..m { for x in 0..m { out[y][x] = line(|i| half[i][x], y); } }
    out
}

/// A cubic B-spline span of eight steps through four nodes, times 6 * 512: its first value and its three differences.
#[inline(always)]
fn span(a: u64, b: u64, c: u64, d: u64) -> [u64; 4] {
    let times = |n: u64, x: u64| x.wrapping_mul(n);
    // f(t) = 512 (a + 4 b + c) + 192 (c - a) t + 24 (a - 2 b + c) t^2 + (d - a + 3 (b - c)) t^3
    let f1 = times(192, c.wrapping_sub(a));
    let f2 = times(24, a.wrapping_sub(b).wrapping_sub(b).wrapping_add(c));
    let f3 = d.wrapping_sub(a).wrapping_add(times(3, b.wrapping_sub(c)));
    let six = times(6, f3);
    [a.wrapping_add(times(4, b)).wrapping_add(c) << 9, f1.wrapping_add(f2).wrapping_add(f3), times(2, f2).wrapping_add(six), six]
}

#[inline(always)]
fn ahead(f: &mut [u64; 4]) {
    f[0] = f[0].wrapping_add(f[1]);
    f[1] = f[1].wrapping_add(f[2]);
    f[2] = f[2].wrapping_add(f[3]);
}

/// The detail's high two bits are the number of folds, its low two the scales that are mixed, from the smoothest.
fn agate(r: &mut Reader, detail: u64) -> [Rows; 5] {
    const DITHER: [[u64; 4]; 4] = [[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]];
    // the height's period is 2^44 (and twice that for the regions'), where a node of the finest grid counts 2^12
    let (folds, coarse, mixed) = (((detail >> 2) & 3) + 1, mask(!ones_if(detail, 1)), mask(ones_if(detail, 0)));
    let (big, small) = (8 * folds, 2 * folds);
    let mut h = [[0u64; NODES]; NODES];
    scatter(r, &mut h, 5, big & coarse);
    let mut h = finer(&h, 5);
    scatter(r, &mut h, 7, ((big & !coarse) | (small & coarse & mixed)) << 6);
    let mut h = finer(&h, 7);
    scatter(r, &mut h, NODES, (small & !coarse & mixed) << 12);
    let mut g = [[0u64; NODES]; NODES];
    scatter(r, &mut g, 5, 8);
    let g = finer(&finer(&g, 5), 7);
    let phase = r.squeeze();

    let mut out = [[0u64; 64]; 5];
    for band in 0..8 {
        // down each column of nodes
        let mut down = [[[0u64; 4]; NODES]; 2];
        for (f, of) in down.iter_mut().zip([&h, &g]) {
            for i in 0..NODES { f[i] = span(of[band][i], of[band + 1][i], of[band + 2][i], of[band + 3][i]); }
        }
        for y in 8 * band..8 * band + 8 {
            for part in 0..8 {
                let across = |d: &[[u64; 4]; NODES]| span(d[part][0], d[part + 1][0], d[part + 2][0], d[part + 3][0]);
                let (mut a, mut b) = (across(&down[0]), across(&down[1]));
                a[0] = a[0].wrapping_add(phase);
                b[0] = b[0].wrapping_add(phase >> 2);
                for x in 8 * part..8 * part + 8 {
                    let v = a[0];
                    let t = (v ^ ones_if(v, 43)) & ((1 << 43) - 1);
                    let shade = (t - (t >> 4) + (DITHER[y & 3][x & 3] << 35)) >> 39;
                    for k in 0..4 { out[k][y] |= ((shade >> k) & 1) << x; }
                    out[4][y] |= ((b[0] >> 44) & 1) << x;
                    ahead(&mut a);
                    ahead(&mut b);
                }
            }
            for f in &mut down { for c in f.iter_mut() { ahead(c); } }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------
// Bloom
// ------------------------------------------------------------------------------------------------

/// Bit `w mod 64` alone.
#[inline(always)]
fn alone(w: u64) -> u64 {
    const HALF: [u64; 6] = [0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc, 0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00, 0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000];
    let mut o = !0;
    for k in 0..6 { o &= HALF[k] ^ !ones_if(w, k as u32); }
    o
}

pub const BLOOM_STEPS: u64 = 56;

/// The detail's low bits are how many steps one rule lasts, less three, and its highest two how fast the colours go.
fn bloom(r: &mut Reader, detail: u64) -> [Rows; 5] {
    let rules = r.squeeze();
    let mut alive = [0u64; 64];
    for _ in 0..4 {
        let w = r.squeeze();
        let (row, cell) = (alone(w), alone(w >> 6));
        for y in 0..64 { alive[y] |= ones_if(row, y as u32) & cell; }
    }
    let mut out = [[0u64; 64]; 5];
    for t in 1..=BLOOM_STEPS {
        // which rule's turn it is, for each length of a turn
        let mut second = 0;
        for k in 0..4 { second |= (((t / (3 + k)) % 2) & ((k ^ !detail) & (k ^ !detail) >> 1 & 1)).wrapping_neg(); }
        let second = mask(second);
        let rule = (rules & !second) | ((rules >> 8) & second);
        // the first rule always takes a cell beside a straight edge and one at a tip, so nothing stands still
        let m = [ones_if(rule, 0), ones_if(rule, 1), ones_if(rule, 2) | !second, ones_if(rule, 3) | !second, ones_if(rule, 4) & ones_if(rule, 5)].map(mask);
        let [l, r, u, d] = beside(&alive, false);
        let v = t << ((detail >> 3) & 1);
        let v = v + ((t >> 1) & ones_if(detail, 2));
        let shade = v ^ ones_if(v, 4);
        let ink = [ones_if(shade, 0), ones_if(shade, 1), ones_if(shade, 2), ones_if(shade, 3), ones_if(v, 5)].map(mask);
        for y in 0..64 {
            let [s0, s1, s2] = sum4(l[y], r[y], u[y], d[y]);
            // the corners are the left and right neighbours of the rows above and below
            let (up, down) = (y.saturating_sub(1), (y + 1).min(63));
            let [c0, c1, c2] = sum4(l[up], r[up], l[down], r[down]);
            let corners = c0 | c1 | c2;
            let (one, two, three) = (s0 & !s1, s1 & !s0, s2 | (s1 & s0));
            let corner = c0 & !c1;
            let side = (corner & m[1]) | (c1 & !c0 & m[2]) | c2 | (c1 & c0) | (!corners & m[3]);
            let new = (three | (two & (corners | m[0])) | (one & side) | (!(s0 | s1 | s2) & corner & m[4])) & !alive[y];
            alive[y] |= new;
            for (p, i) in out.iter_mut().zip(ink) { p[y] |= new & i; }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------
// Weave
// ------------------------------------------------------------------------------------------------

pub const WEAVE_STEPS: u64 = 40;

/// The picture is of step `10 + 2 detail`.
fn weave(r: &mut Reader, detail: u64) -> [Rows; 5] {
    let mut s = [[0u64; 64]; 3];
    for p in &mut s { for w in p.iter_mut() { *w = r.squeeze(); } }
    for t in 0..WEAVE_STEPS {
        // whether this step is before the last one: the sign of a difference
        let on = t.wrapping_sub(10 + 2 * detail) >> 63;
        let on = mask(on.wrapping_neg());
        let n = [beside(&s[0], true), beside(&s[1], true), beside(&s[2], true)];
        for y in 0..64 {
            let (a, b, c) = (s[0][y], s[1][y], s[2][y]);
            // what each bit changes by when the state goes on
            let (na, nb, nc) = (!a, b ^ a, c ^ (a & b));
            let mut go = 0;
            for k in 0..4 { go |= !((n[0][k][y] ^ na) | (n[1][k][y] ^ nb) | (n[2][k][y] ^ nc)); }
            go &= on;
            s[0][y] = a ^ go;
            s[1][y] = b ^ (go & a);
            s[2][y] = c ^ (go & a & b);
        }
    }
    // the circle of states as a way up the palette and down again
    let mut out = [[0u64; 64]; 5];
    for y in 0..64 {
        let c = s[2][y];
        (out[1][y], out[2][y], out[3][y]) = (c, s[0][y] ^ c, s[1][y] ^ c);
    }
    out
}

// ------------------------------------------------------------------------------------------------
// The palettes
// ------------------------------------------------------------------------------------------------

/// What the palettes are called, for whoever shows a piece.
pub const PALETTE_NAMES: [&str; 16] = [
    "Tidepool", "Ember", "Meadow", "Lilac", "Brick", "Reef", "Furnace", "Dusk",
    "Olive", "Carnival", "Desert", "Signal", "Rose", "Cobalt", "Mulberry", "Fern",
];
/// Six colours each, `0xRRGGBB`.
const PALETTES: [[u32; 6]; 16] = [
    [0x0b1026, 0x1f3a6e, 0x2f7f9e, 0x7cc6b8, 0xf3e3b3, 0xf08a4b],
    [0x1a0a1f, 0x5b1a4a, 0xb02a5b, 0xef5b4c, 0xf9a75b, 0xfbe8c0],
    [0x10201c, 0x1f4d43, 0x3e8e6b, 0x9ac77b, 0xe9e2a1, 0xfaf6e6],
    [0x20102b, 0x4a2f79, 0x7f62c4, 0xbfa1ec, 0xf1cfe8, 0xfff4ea],
    [0x141414, 0x3a3532, 0x82756a, 0xc9b79c, 0xefe3cf, 0xc8452e],
    [0x07203a, 0x0e4f6e, 0x1f97a4, 0x8fd8c4, 0xfde9c9, 0xf2636b],
    [0x2a0d0d, 0x6d1b1b, 0xc23b22, 0xf28c38, 0xf9cf6a, 0xfdf3d0],
    [0x111a3a, 0x32408f, 0x6a6fd1, 0xe07fb3, 0xf9b8a0, 0xfdebcf],
    [0x0f1a14, 0x2c4a2d, 0x6b7f3a, 0xc2a83e, 0xe9d8a0, 0x9c3d2a],
    [0x0c0c1d, 0x2b2350, 0x6b2f77, 0xd1495b, 0xedae49, 0xf5efd6],
    [0x13262f, 0x2b5a64, 0x6fa3a0, 0xd6d5b5, 0xe6a57e, 0xa84a4a],
    [0x1b1b2f, 0x27496d, 0x00909e, 0xdae1e7, 0xf6f0e0, 0xe8505b],
    [0x22070f, 0x7a1f3d, 0xd64161, 0xff9a8b, 0xffe0c7, 0x3a7d7c],
    [0x0a1931, 0x185adb, 0x57a0f2, 0xc6e2f5, 0xffc947, 0xfff1c9],
    [0x1c1427, 0x3f2b56, 0x8a4f7d, 0xd58a94, 0xf2cda5, 0xf8f1e0],
    [0x0d1b1e, 0x344e41, 0x588157, 0xa3b18a, 0xdad7cd, 0xbc6c25],
];

/// Two ramps of 16 colours: the palette's six with two between each pair, and three quarters of the way back.
fn palette(which: u64, out: &mut [u64]) {
    // a colour as three lanes of 16 bits
    const LANES: u64 = 0x0000_00ff_00ff_00ff;
    let mut stop = [0u64; 6];
    for (n, colours) in PALETTES.iter().enumerate() {
        // ones at the palette that is asked for
        let mine = mask(((which ^ n as u64).wrapping_sub(1) >> 63).wrapping_neg());
        for (s, c) in stop.iter_mut().zip(colours) {
            let c = *c as u64;
            *s |= ((c >> 16) | ((c << 8) & 0xff_0000) | ((c & 0xff) << 32)) & mine;
        }
    }
    let at = |k: usize| {
        // `k` in 60ths of the way
        let (s, t) = (k / 12, (k % 12) as u64);
        let c = if t == 0 { stop[s] } else { ((stop[s] * (256 - 21 * t) + stop[s + 1] * (21 * t)) >> 8) & LANES };
        (c & 0xff) | ((c >> 8) & 0xff00) | ((c >> 16) & 0xff_0000) | 0xff00_0000
    };
    for k in 0..16 {
        out[k / 2] |= at(4 * k) << (32 * (k % 2));
        out[8 + k / 2] |= at(60 - 3 * k) << (32 * (k % 2));
    }
}

// ------------------------------------------------------------------------------------------------

/// The 32 colours of palette `which`, `R G B 255` from the lowest byte.
pub fn colours(which: u64) -> [u32; 32] {
    let mut out = [0u64; PALETTE_WORDS];
    palette(which, &mut out);
    core::array::from_fn(|i| (out[i / 2] >> (32 * (i % 2))) as u32)
}

/// The number of ones of a word.
#[inline(always)]
fn ones(x: u64) -> u64 {
    let x = (x & 0x5555_5555_5555_5555) + ((x >> 1) & 0x5555_5555_5555_5555);
    let x = (x & 0x3333_3333_3333_3333) + ((x >> 2) & 0x3333_3333_3333_3333);
    let x = (x & 0x0f0f_0f0f_0f0f_0f0f) + ((x >> 4) & 0x0f0f_0f0f_0f0f_0f0f);
    let x = (x & 0x00ff_00ff_00ff_00ff) + ((x >> 8) & 0x00ff_00ff_00ff_00ff);
    let x = (x & 0x0000_ffff_0000_ffff) + ((x >> 16) & 0x0000_ffff_0000_ffff);
    (x + (x >> 32)) & 0x7f
}

/// A piece from its secret. `kind` is the program's own and no secret.
#[inline(always)]
pub fn piece(kind: Kind, secret: &Secret) -> Piece {
    let [a, b, c, d] = secret.seed;
    let (colours, detail) = (secret.settings & 15, (secret.settings >> 4) & 15);
    let mut h = Sponge::new(b"ART/SEED");
    h.absorb_all(&[a, b, c, d, secret.settings, kind as u64]);
    let mut r = h.finish();
    let trait_salt = [r.squeeze(), r.squeeze(), r.squeeze(), r.squeeze()];
    let content_key = [r.squeeze(), r.squeeze(), r.squeeze(), r.squeeze()];

    let mut h = Sponge::new(b"ART/UNIQ");
    h.absorb_all(&[a, b, c, d, secret.settings, kind as u64]);
    let u = h.finish();
    let mut unique = [0u64; 7];
    unique.copy_from_slice(&u.sponge.s[..7]);
    unique[6] &= 0xffff;
    // the rarity: the ones at the low end of another word of the same output, fifteen at most
    let luck = u.sponge.s[8] | !0x7fff;
    let low = luck & !luck.wrapping_add(1) & 0x7fff;

    // the seed alone draws, so that another palette is the same picture in other colours
    let mut h = Sponge::new(b"ART/DRAW");
    h.absorb_all(&secret.seed);
    let mut r = h.finish();
    let planes = match kind {
        Kind::Agate => agate(&mut r, detail),
        Kind::Bloom => bloom(&mut r, detail),
        Kind::Weave => weave(&mut r, detail),
    };

    let mut canvas = [0u64; CANVAS_WORDS];
    palette(colours, &mut canvas[..PALETTE_WORDS]);
    for (i, p) in planes.iter().enumerate() { canvas[PALETTE_WORDS + 64 * i..][..64].copy_from_slice(p); }
    // of 4,096 pixels
    let light: u64 = planes[3].iter().map(|&w| ones(w)).sum();
    let light = (light >> 4) - (light >> 12);
    Piece { canvas, traits: ones(low) | (light << 8) | (detail << 16) | (colours << 24), trait_salt, content_key, unique }
}

/// Pixels a side of a whole picture.
pub const SIDE: usize = 128;

/// Where pixel `(x, y)` of the whole picture is in the quarter that a program of `kind` wrote.
pub fn unfold(kind: Kind, x: usize, y: usize) -> (usize, usize) {
    let (x, y) = (x as i64 - 64, y as i64 - 64);
    let back = |a: i64| if a < 0 { -1 - a } else { a };
    let (a, b) = match kind {
        Kind::Weave => match (x < 0, y < 0) {
            (false, false) => (x, y),
            // a quarter turn takes (x, y) to (-1 - y, x)
            (true, false) => (y, -1 - x),
            (true, true) => (-1 - x, -1 - y),
            (false, true) => (-1 - y, x),
        },
        _ => (back(x), back(y)),
    };
    (a as usize, b as usize)
}

/// What a studio's program of `kind` does with its private input: `None` for one it does not take.
/// Five digests are written: the picture, the process (the same secret twice gives the same one: a collection takes it
/// once), the traits, the picture encrypted under its content key, and that key. Whoever has the picture checks it
/// against the first; a holder given the key by its commitment decrypts the fourth and knows it is the picture this
/// program made.
#[inline(always)]
pub fn minted(kind: Kind, input: &[u64; SECRET_WORDS]) -> Option<[Digest; 5]> {
    let [a, b, c, d, settings] = *input;
    if settings & SETTINGS_ZERO != 0 { return None; }
    let mut p = piece(kind, &Secret { seed: [a, b, c, d], settings });
    let (art, traits) = (art_commit(&p.canvas), trait_commit(p.traits, &p.trait_salt));
    cipher(&p.content_key, &mut p.canvas);
    Some([art, p.unique, traits, cipher_commit(&p.canvas), key_commit(&p.content_key)])
}

/// The commitment of a piece's traits, which `gen_art_trait` opens one trait at a time.
pub fn trait_commit(traits: u64, salt: &[u64; 4]) -> Digest {
    let mut h = Sponge::new(b"ART/TRTS");
    h.absorb(traits);
    h.absorb_all(salt);
    h.digest()
}

/// Encrypt (or decrypt) a canvas in place under its content key.
pub fn cipher(key: &[u64; 4], canvas: &mut [u64; CANVAS_WORDS]) {
    let mut h = Sponge::new(b"ART/STRM");
    h.absorb_all(key);
    let mut r = h.finish();
    for w in canvas.iter_mut() { *w ^= r.squeeze(); }
}

pub fn key_commit(key: &[u64; 4]) -> Digest { commit(b"ART/CKEY", key) }
pub fn art_commit(canvas: &[u64; CANVAS_WORDS]) -> Digest { commit(b"ART/CNVS", canvas) }
pub fn cipher_commit(canvas: &[u64; CANVAS_WORDS]) -> Digest { commit(b"ART/CIPH", canvas) }

// ------------------------------------------------------------------------------------------------
// Who holds a piece
// ------------------------------------------------------------------------------------------------

/// One block of TurboSHAKE256 under the pool's domain byte `0x1F`, of a tag of `n` bytes and then `body`:
/// the first four words. `n` and `8 * body.len()` are below the rate together.
fn pool_hash(tag: &[u8], body: &[u64]) -> [u64; 4] {
    let mut s = Sponge { s: [0; 25], at: 0 };
    let (whole, part) = (tag.len() / 8, 8 * (tag.len() % 8) as u32);
    for (i, &b) in tag.iter().enumerate() { s.s[i / 8] |= u64::from(b) << (8 * (i % 8)); }
    for (k, &w) in body.iter().enumerate() {
        s.s[whole + k] |= w << part;
        if part > 0 { s.s[whole + k + 1] |= w >> (64 - part); }
    }
    s.s[whole + body.len()] |= 0x1f << part;
    s.s[RATE - 1] ^= 1 << 63;
    s.permute();
    [s.s[0], s.s[1], s.s[2], s.s[3]]
}

/// The owner root that the pool's notes of the spend key `sk` under the guardian root `guard` have
/// (`pool5_owner_root(pool5_pk_prf(sk), guard)`).
pub fn owner_root(sk: &[u64; 4], guard: &[u64; 4]) -> [u64; 4] {
    let pk = pool_hash(b"DRGPOOL5/PK/v1", sk);
    pool_hash(b"DRGOWN/v1", &[pk[0], pk[1], pk[2], pk[3], guard[0], guard[1], guard[2], guard[3]])
}

/// A piece's holder as its collection shows it: the owner root under a blind that is new at each move.
pub fn holder(owner: &[u64; 4], blind: &[u64; 4]) -> Digest {
    let mut h = Sponge::new(b"ART/HOLD");
    h.absorb_all(owner);
    h.absorb_all(blind);
    h.digest()
}
