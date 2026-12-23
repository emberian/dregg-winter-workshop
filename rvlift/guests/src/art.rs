//! The picture of the `gen_art_nft` guest: 64 x 64 pixels of a two-rule cellular automaton, from a secret
//! seed and a secret rule table.
//!
//! A row of the picture is one 64-bit word, so one AND works on 64 cells and nothing here branches on, or
//! addresses memory by, a secret value: the run's control path, which a proof's key fixes, says nothing
//! about the seed or the rules.
//!
//! * [`Secret`]: 256 bits of seed, and [`Rules`], four tables of ten bits. A cell's next state is an entry of
//!   a table at the number of live cells in its 3 x 3 block, itself included: `born` when it is dead,
//!   `survive` when it is alive, and one pair of tables inside the regions, another outside.
//! * The regions are the seed's noise after eight steps of the vote rule (a cell takes its block's
//!   majority). The first generation is the seed's noise, mirrored on both axes; the rules do not
//!   distinguish directions, so the picture keeps the symmetry.
//! * The last fifteen of [`GENERATIONS`] keep a heat per cell: fifteen where a cell lives, one less for each
//!   generation since. A pixel is the heat and the region's bit, an index into a palette of 32
//!   colours: two ramps, each through four colours of the seed's.
//!
//! The canvas is 336 words: the palette (32 colours, `R G B 255`), then five planes of 64 rows, the heat's
//! bits from the lowest and the region's; bit `x` of row `y` is the pixel `(x, y)`.

/// Words of the private input: the seed, then the rule word.
pub const SECRET_WORDS: usize = 5;
pub const GENERATIONS: usize = 32;
pub const PALETTE_WORDS: usize = 16;
pub const CANVAS_WORDS: usize = PALETTE_WORDS + 5 * 64;
pub const DIGEST_BYTES: usize = 50;
/// The domain byte of every hash here; each message starts with a tag word of its own.
pub const DOMAIN_ART: u8 = 0x4A;

/// Bits of a rule word that select no entry: a dead cell's block never holds nine live cells, a live
/// cell's never none, and the word has forty bits. They must be zero, so that one process has one word.
pub const RULE_ZERO: u64 = !((1 << 40) - 1) | (1 << 9) | (1 << 10) | (1 << 29) | (1 << 30);

pub type Digest = [u64; 7];
type Rows = [u64; 64];

pub struct Secret {
    pub seed: [u64; 4],
    /// `born | survive << 10` outside the regions, the same `<< 20` inside.
    pub rule: u64,
}

pub struct Piece {
    pub canvas: [u64; CANVAS_WORDS],
    /// Byte 0 the rarity, 1 the live cells of the last generation in 256ths, 2 the regions' share in
    /// 256ths, 3 the palette's family.
    pub traits: u64,
    pub trait_salt: [u64; 4],
    /// The key the private canvas is encrypted under.
    pub content_key: [u64; 4],
    /// The process's identity: the same for the same seed and rules, and nothing else about them.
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
// The automaton
// ------------------------------------------------------------------------------------------------

/// The live cells of each cell's block, as four bit planes.
#[inline(always)]
fn totals(rows: &Rows) -> [[u64; 4]; 64] {
    // a row's cell with its two neighbours: the sum's two bits
    let mut a = [(0u64, 0u64); 64];
    for (t, &r) in a.iter_mut().zip(rows) {
        let (l, m) = (r.rotate_left(1), r.rotate_right(1));
        *t = (r ^ l ^ m, ((r ^ l) & (r ^ m)) ^ r);
    }
    let mut out = [[0u64; 4]; 64];
    for y in 0..64 {
        let (p, q, s) = (a[(y + 63) & 63], a[y], a[(y + 1) & 63]);
        let k = ((p.0 ^ q.0) & (p.0 ^ s.0)) ^ p.0;
        let u = ((p.1 ^ q.1) & (p.1 ^ s.1)) ^ p.1;
        let t = p.1 ^ q.1 ^ s.1;
        let v = t & k;
        out[y] = [p.0 ^ q.0 ^ s.0, t ^ k, u ^ v, u & v];
    }
    out
}

/// One step of the vote rule: five live cells or more of nine.
#[inline(always)]
fn vote(rows: &mut Rows) {
    let n = totals(rows);
    for (r, [o, b1, b2, b3]) in rows.iter_mut().zip(n) { *r = b3 ^ (b2 & (o ^ b1 ^ (o & b1))); }
}

/// Entry `n` of each of the four tables, as a word of ones or zeros: outside `born`, `survive`, then inside,
/// each inside one as its difference from the outside one.
type Table = [[u64; 4]; 10];

fn table(rule: u64) -> Table {
    let mut t = [[0u64; 4]; 10];
    for (n, e) in t.iter_mut().enumerate() {
        let bit = |k: usize| ((rule >> (10 * k + n)) & 1).wrapping_neg();
        *e = [bit(0), bit(1), bit(0) ^ bit(2), bit(1) ^ bit(3)];
    }
    t
}

/// One generation under the two rules, `region`'s cells under the second.
#[inline(always)]
fn step(rows: &mut Rows, region: &Rows, t: &Table) {
    let total = totals(rows);
    for y in 0..64 {
        let [o, b1, b2, b3] = total[y];
        // the total, one word a value: exactly one of `m` holds each cell
        let p = b1 & b2;
        let q = [!(b1 ^ b2 ^ p) ^ b3, b1 ^ p, b2 ^ p, p, b3];
        let mut m = [0u64; 10];
        for k in 0..5 {
            m[2 * k + 1] = q[k] & o;
            m[2 * k] = q[k] ^ m[2 * k + 1];
        }
        let (mut born, mut survive) = (0u64, 0u64);
        for n in 0..9 { born ^= m[n] & (t[n][0] ^ (region[y] & t[n][2])); }
        for n in 1..10 { survive ^= m[n] & (t[n][1] ^ (region[y] & t[n][3])); }
        rows[y] = born ^ (rows[y] & (born ^ survive));
    }
}

#[inline(always)]
fn mirrored(half: impl Fn(usize) -> u64) -> Rows {
    let mut rows = [0u64; 64];
    for y in 0..32 {
        let w = half(y) & 0xffff_ffff;
        let mut r = w;
        // the low half's 32 bits in the other order
        r = ((r >> 1) & 0x5555_5555_5555_5555) | ((r & 0x5555_5555_5555_5555) << 1);
        r = ((r >> 2) & 0x3333_3333_3333_3333) | ((r & 0x3333_3333_3333_3333) << 2);
        r = ((r >> 4) & 0x0f0f_0f0f_0f0f_0f0f) | ((r & 0x0f0f_0f0f_0f0f_0f0f) << 4);
        r = ((r >> 8) & 0x00ff_00ff_00ff_00ff) | ((r & 0x00ff_00ff_00ff_00ff) << 8);
        r = ((r >> 16) & 0x0000_ffff_0000_ffff) | ((r & 0x0000_ffff_0000_ffff) << 16);
        // `w`'s bit `i` is now at `31 - i`; the high half has it at `63 - i`
        let v = w | (r << 32);
        rows[y] = v;
        rows[63 - y] = v;
    }
    rows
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

/// The ones of a mirrored picture in 256ths of its cells, 255 for a full one.
fn share(rows: &Rows) -> u64 {
    let mut n = 0;
    for &r in &rows[..32] { n += ones(r & 0xffff_ffff); }
    // `n` of 1,024 cells
    let s = n >> 2;
    s - (s >> 8)
}

// ------------------------------------------------------------------------------------------------
// The palette
// ------------------------------------------------------------------------------------------------

/// Two ramps of 16 colours through four colours each of `noise`'s, dark to light: 64-bit words of four
/// 16-bit lanes `R G B A`, two colours to a word of the canvas.
fn palette(noise: &[u64; 4], out: &mut [u64]) {
    // per stop: which bits of the noise, and what is added, in each lane
    const STOPS: [[(u64, u64); 4]; 2] = [
        [(0x1f, 0x00), (0x7f, 0x08), (0xdf, 0x20), (0x5f, 0xa0)],
        [(0x1f, 0x10), (0x5f, 0x00), (0x9f, 0x10), (0xbf, 0x30)],
    ];
    const LANES: u64 = 0x0000_0001_0001_0001;
    for ramp in 0..2 {
        let (a, b) = (noise[2 * ramp], noise[2 * ramp + 1]);
        // three bytes a stop, one in each lane
        let raw = [a, a >> 24, (a >> 48) | (b << 16), b >> 8];
        let mut stop = [0u64; 5];
        for j in 0..4 {
            let v = (raw[j] & 0xff) | ((raw[j] & 0xff00) << 8) | ((raw[j] & 0xff_0000) << 16);
            let (mask, add) = STOPS[ramp][j];
            stop[j] = (v & (mask * LANES)) + add * LANES;
        }
        stop[4] = stop[3];
        for k in 0..16 {
            // fifths of the way from one stop to the next: 51 / 256 a fifth, below 256 in every lane
            let (s, t) = (k / 5, (k % 5) as u64);
            let mix = (stop[s] * (51 * (5 - t)) + stop[s + 1] * (51 * t)) >> 8;
            let c = mix & (0xff * LANES);
            let rgba = (c | (c >> 8) | (c >> 16)) & 0xff;
            let rgba = rgba | ((c >> 8) & 0xff00) | ((c >> 16) & 0xff_0000) | 0xff00_0000;
            out[(16 * ramp + k) / 2] |= rgba << (32 * (k % 2));
        }
    }
}

// ------------------------------------------------------------------------------------------------

/// A piece from its secret.
pub fn piece(secret: &Secret) -> Piece {
    let mut h = Sponge::new(b"ART/SEED");
    h.absorb_all(&secret.seed);
    let mut r = h.finish();
    let mut noise = [0u64; 64];
    for w in &mut noise { *w = r.squeeze(); }
    let colours: [u64; 4] = [r.squeeze(), r.squeeze(), r.squeeze(), r.squeeze()];
    let trait_salt = [r.squeeze(), r.squeeze(), r.squeeze(), r.squeeze()];
    let content_key = [r.squeeze(), r.squeeze(), r.squeeze(), r.squeeze()];

    let mut h = Sponge::new(b"ART/UNIQ");
    h.absorb_all(&secret.seed);
    h.absorb(secret.rule);
    let r = h.finish();
    let mut unique = [0u64; 7];
    unique.copy_from_slice(&r.sponge.s[..7]);
    unique[6] &= 0xffff;
    // the rarity: the ones at the low end of another word of the same output, fifteen at most
    let luck = r.sponge.s[8] | !0x7fff;
    let low = luck & !luck.wrapping_add(1) & 0x7fff;

    let mut region = mirrored(|y| noise[y]);
    for _ in 0..8 { vote(&mut region); }
    let mut rows = mirrored(|y| (noise[y] >> 32) & noise[32 + y]);
    let rules = table(secret.rule);
    for _ in 0..GENERATIONS - 15 { step(&mut rows, &region, &rules); }
    let mut heat = [[0u64; 64]; 4];
    for _ in 0..15 {
        step(&mut rows, &region, &rules);
        for y in 0..64 {
            let h = [heat[0][y], heat[1][y], heat[2][y], heat[3][y]];
            // one less where the heat is not zero
            let b0 = h[0] | h[1] | h[2] | h[3];
            let b1 = b0 & !h[0];
            let b2 = b1 & !h[1];
            let b3 = b2 & !h[2];
            for (i, b) in [b0, b1, b2, b3].into_iter().enumerate() { heat[i][y] = (h[i] ^ b) | rows[y]; }
        }
    }

    let mut canvas = [0u64; CANVAS_WORDS];
    palette(&colours, &mut canvas[..PALETTE_WORDS]);
    for i in 0..4 { canvas[PALETTE_WORDS + 64 * i..][..64].copy_from_slice(&heat[i]); }
    canvas[PALETTE_WORDS + 256..].copy_from_slice(&region);
    let traits = ones(low) | (share(&rows) << 8) | (share(&region) << 16) | ((colours[3] >> 61) << 24);
    Piece { canvas, traits, trait_salt, content_key, unique }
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
