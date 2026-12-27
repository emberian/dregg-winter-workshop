// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use super::{
    adaptive,
    field::interpolate,
    ring::inner,
    wire::{compress, decompress},
};
use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit, Nonce,
    aead::{Aead, Payload},
};

const TAG: usize = 16;

// Rounded continuous normals as in the models. Pin libm so opening
// can deterministically reproduce all sender coins.
pub(super) fn normals(rng: &mut impl XofReader, std: f64, out: &mut [i32]) {
    assert_eq!(out.len() % 2, 0, "normal samples come in pairs");
    let mut uniform = || ((u64::from_le_bytes(read(rng)) >> 12) as f64 + 0.5) / (1u64 << 52) as f64;
    for pair in out.as_chunks_mut::<2>().0 {
        let radius = libm::sqrt(-2.0 * libm::log(uniform())) * std;
        let (sin, cos) = libm::sincos(std::f64::consts::TAU * uniform());
        pair[0] = (radius * cos).round_ties_even() as i32;
        pair[1] = (radius * sin).round_ties_even() as i32;
    }
}

fn words(bytes: &[u8]) -> Vec<u16> {
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&w| u16::from_le_bytes(w))
        .collect()
}

pub(crate) fn tape_len_for(t: usize, mode: Mode) -> usize {
    match mode {
        Mode::Rom48 | Mode::RomCompact => 32,
        Mode::Ramp | Mode::Exact128 => 2 * t * mode.width(),
    }
}

pub(crate) fn header_len_for(setup: &Setup, mode: Mode) -> usize {
    setup.k * D * adaptive::c1_bits(setup, mode) / 8 + setup.n * mode.wrap_bytes()
}

/// The AEAD key of a tape: its first 32 bytes, or in [`Mode::RomCompact`] a hash of it, since `t - 8` shares leave 128 bits of such a tape unknown and not 256.
fn aead_key_for(mode: Mode, domain: &Hash, id: &Hash, tape: &[u8]) -> [u8; 32] {
    match mode {
        Mode::RomCompact => adaptive::rom_compact_aead_key(domain, id, tape),
        Mode::Ramp | Mode::Exact128 | Mode::Rom48 => tape[..32].try_into().expect("a tape has 32 bytes or more"),
    }
}

pub(crate) fn inputs_for(n: usize, t: usize) -> Vec<u16> {
    (1..=t).map(|i| (n + i) as u16).collect()
}

/// Binds the setup, slot, threshold, mode, identity and all N
/// public keys `u_0(id)..u_{N-1}(id)`, so a node with the members' pairs and a verifier
/// with their roots alone ([`dirfree`](super::dirfree)) derive the same coins and AAD.
pub(crate) fn block_domain(
    setup: &Setup,
    slot: u64,
    t: usize,
    mode: Mode,
    id: &Hash,
    u_keys: &[Vector],
) -> Hash {
    let mut h = Shake256::default();
    h.update(b"srpw/1/roster");
    h.update(&setup.domain);
    h.update(&slot.to_be_bytes());
    h.update(&(t as u32).to_be_bytes());
    h.update(&[mode.tag()]);
    h.update(id);
    absorb_keys(&mut h, setup, u_keys);
    // As for a partial GGM slab, bind the original positions of omitted
    // seats. Full committees keep exactly the original transcript.
    if u_keys.iter().any(Vec::is_empty) {
        h.update(b"srpw/1/without");
        for (i, _) in u_keys.iter().enumerate().filter(|(_, u)| u.is_empty()) {
            h.update(&(i as u32).to_le_bytes());
        }
    }
    read(&mut h.finalize_xof())
}

/// Each key packs to a whole number of bytes. Both roster transcripts
/// concatenate the keys in seat order, with no per-key framing.
pub(super) fn absorb_keys(h: &mut Shake256, setup: &Setup, u_keys: &[Vector]) {
    let mut column = Vec::with_capacity(setup.k * D * setup.bits / 8);
    for key in u_keys {
        column.clear();
        wire::append_packed(key.as_flattened().iter().copied(), setup.bits, &mut column);
        h.update(&column);
    }
}

fn rom_wrap_mask(domain: &Hash, id: &Hash, member: usize, r_seed: &[u8; 16]) -> [u8; 16] {
    read(&mut xof(&[
        b"srpw/1/rom-wrap",
        domain,
        id,
        &(member as u32).to_le_bytes(),
        r_seed,
    ]))
}

pub(crate) struct BlockCtx<'a> {
    pub s: &'a Setup,
    pub domain: Hash,
    pub t: usize,
    pub mode: Mode,
    pub id: Hash,
    pub u_keys: &'a [Vector],
}

impl<'a> BlockCtx<'a> {
    pub fn new(
        s: &'a Setup,
        slot: u64,
        t: usize,
        mode: Mode,
        id: Hash,
        u_keys: &'a [Vector],
    ) -> Self {
        let domain = block_domain(s, slot, t, mode, &id, u_keys);
        Self {
            s,
            domain,
            t,
            mode,
            id,
            u_keys,
        }
    }

    pub fn build_header(&self, tape: &[u8]) -> Vec<u8> {
        let s = self.s;
        let width = self.mode.width();
        let c1_du = adaptive::c1_bits(s, self.mode);
        let input_words = match self.mode {
            Mode::Ramp | Mode::Exact128 => words(tape),
            Mode::RomCompact => adaptive::rom_compact_poly_words(&self.domain, &self.id, tape, self.t),
            Mode::Rom48 => {
                let mut full = words(tape);
                let extra = self.t * width - full.len();
                let mut mask_rng = xof(&[b"srpw/1/rom-poly", &self.domain, &self.id, tape]);
                for _ in 0..extra {
                    full.push(u16::from_le_bytes(read(&mut mask_rng)));
                }
                full
            }
        };
        let shares = interpolate(
            &inputs_for(s.n, self.t),
            &input_words,
            &(1..=s.n as u16).collect::<Vec<_>>(),
            width,
        );
        let mut rng = xof(&[b"srpw/1/coins", &self.domain, &self.id, tape]);
        let std = 15.9 / libm::sqrt(std::f64::consts::TAU);
        let flood = match self.mode {
            Mode::RomCompact => adaptive::compact_flood_std(s.n, s.k),
            Mode::Ramp | Mode::Exact128 | Mode::Rom48 => std * libm::sqrt((s.n * 2 * s.k) as f64) * (4 * D) as f64,
        };
        let mut sample = || {
            let mut v = vec![[0; D]; s.k];
            normals(&mut rng, std, v.as_flattened_mut());
            v
        };
        let r = sample();
        let e = sample();
        let q = s.ring.q;
        let c1 = s.product_plus(&r, &e, false);
        let mut raw = pack(
            c1.into_iter()
                .flatten()
                .map(|x| compress(x as i64, q, c1_du)),
            c1_du,
        );
        raw.reserve(s.n * self.mode.wrap_bytes());
        let bits = width * 16;
        let mut noise = [0; 128];
        for (i, share) in shares.chunks_exact(width).enumerate() {
            // No wrap and no share for a missing seat. Keep the length and
            // all other seats' interpolation points and offsets unchanged.
            if self.u_keys[i].is_empty() {
                raw.resize(raw.len() + self.mode.wrap_bytes(), 0);
                continue;
            }
            match self.mode {
                Mode::Ramp | Mode::Exact128 => {
                    let dot = inner(&self.u_keys[i], &r, bits);
                    normals(&mut rng, flood, &mut noise[..bits]);
                    for j in (0..bits).step_by(4) {
                        let mut byte = 0;
                        for h in j..j + 4 {
                            let bit = (share[h / 16] >> (h % 16)) & 1;
                            let v = dot[h] + noise[h] as i64 + (q / 2) as i64 * bit as i64;
                            byte |= (compress(v, q, 2) as u8) << (2 * (h - j));
                        }
                        raw.push(byte);
                    }
                }
                Mode::RomCompact => {
                    let dot = adaptive::inner_stride4(&self.u_keys[i], &r);
                    let mut noise64 = [0i32; adaptive::COMPACT_COORDS];
                    normals(&mut rng, flood, &mut noise64);
                    let dither: [u8; adaptive::COMPACT_DITHER_BYTES] = read(&mut rng);
                    let (hint_bytes, r_seed) = adaptive::reconcile_seal_64(&dot, &noise64, &dither, q);
                    let mask = adaptive::rom_compact_wrap_mask(&self.domain, &self.id, i, &r_seed);
                    raw.extend_from_slice(&hint_bytes);
                    raw.extend_from_slice(&(mask ^ share[0]).to_le_bytes());
                }
                Mode::Rom48 => {
                    let dot = inner(&self.u_keys[i], &r, bits);
                    normals(&mut rng, flood, &mut noise[..bits]);
                    let r_seed: [u8; 16] = read(&mut rng);
                    for j in (0..128).step_by(4) {
                        let mut byte = 0;
                        for h in j..j + 4 {
                            let bit = (r_seed[h / 8] >> (h % 8)) & 1;
                            let v = dot[h] + noise[h] as i64 + (q / 2) as i64 * bit as i64;
                            byte |= (compress(v, q, 2) as u8) << (2 * (h - j));
                        }
                        raw.push(byte);
                    }
                    let mask = rom_wrap_mask(&self.domain, &self.id, i, &r_seed);
                    let mut share_bytes = [0u8; 16];
                    for (w_idx, &sw) in share.iter().enumerate() {
                        let [lo, hi] = sw.to_le_bytes();
                        share_bytes[2 * w_idx] = lo;
                        share_bytes[2 * w_idx + 1] = hi;
                    }
                    for (m, sb) in mask.into_iter().zip(share_bytes) {
                        raw.push(m ^ sb);
                    }
                }
            }
        }
        raw
    }

    pub fn seal(&self, plaintext: &[u8], tape: &[u8]) -> Result<Vec<u8>, Error> {
        if tape.len() != tape_len_for(self.t, self.mode) {
            return Err(Error::Parameters);
        }
        let mut ct = self.build_header(tape);
        let aead = ChaCha20Poly1305::new((&aead_key_for(self.mode, &self.domain, &self.id, tape)).into());
        let body = aead
            .encrypt(
                &Nonce::default(),
                Payload {
                    msg: plaintext,
                    aad: &aad_for(&self.domain, &self.id, &ct),
                },
            )
            .map_err(|_| Error::Ciphertext)?;
        ct.extend(body);
        Ok(ct)
    }

    pub fn reconstruct(&self, keys: &[(usize, Vector)], header: &[u8]) -> Vec<u8> {
        let s = self.s;
        let q = s.ring.q;
        let width = self.mode.width();
        let c1_du = adaptive::c1_bits(s, self.mode);
        let (raw, wraps) = header.split_at(s.k * D * c1_du / 8);
        let c1 = vectors(unpack(raw, c1_du).map(|x| decompress(x, q, c1_du)), s.k);
        let mut xs = Vec::with_capacity(self.t);
        let mut shares = vec![0u16; width * self.t];
        let step = self.mode.wrap_bytes();
        for ((i, z), share) in keys.iter().zip(shares.chunks_exact_mut(width)) {
            xs.push((i + 1) as u16);
            let start = i * step;
            match self.mode {
                Mode::Ramp | Mode::Exact128 => {
                    let dot = inner(&c1, z, width * 16);
                    for (h, v) in unpack(&wraps[start..start + step], 2).enumerate() {
                        let w = decompress(v, q, 2) as i64 - dot[h];
                        share[h / 16] |= (compress(w, q, 1) as u16) << (h % 16);
                    }
                }
                Mode::RomCompact => {
                    let dot = adaptive::inner_stride4(&c1, z);
                    let (hint_bytes, masked) = wraps[start..start + step].split_first_chunk::<{ adaptive::COMPACT_HINT_BYTES }>().expect("a wrap");
                    let r_seed = adaptive::reconcile_open_64(&dot, hint_bytes, q);
                    let mask = adaptive::rom_compact_wrap_mask(&self.domain, &self.id, *i, &r_seed);
                    share[0] = u16::from_le_bytes([masked[0], masked[1]]) ^ mask;
                }
                Mode::Rom48 => {
                    let dot = inner(&c1, z, width * 16);
                    let mut r_seed = [0u8; 16];
                    for (h, v) in unpack(&wraps[start..start + 32], 2).enumerate() {
                        let w = decompress(v, q, 2) as i64 - dot[h];
                        r_seed[h / 8] |= (compress(w, q, 1) as u8) << (h % 8);
                    }
                    let mask = rom_wrap_mask(&self.domain, &self.id, *i, &r_seed);
                    let masked = &wraps[start + 32..start + 48];
                    for w_idx in 0..8 {
                        let lo = masked[2 * w_idx] ^ mask[2 * w_idx];
                        let hi = masked[2 * w_idx + 1] ^ mask[2 * w_idx + 1];
                        share[w_idx] = u16::from_le_bytes([lo, hi]);
                    }
                }
            }
        }
        // In the ROM modes the rest of the t inputs are generated from the tape.
        let rows = tape_len_for(self.t, self.mode) / (2 * width);
        interpolate(&xs, &shares, &inputs_for(s.n, rows), width)
            .into_iter()
            .flat_map(u16::to_le_bytes)
            .collect()
    }

    pub fn reopen(&self, ct: &[u8], tape: &[u8]) -> Result<Vec<u8>, Error> {
        let len = header_len_for(self.s, self.mode);
        if tape.len() != tape_len_for(self.t, self.mode) || ct.len() < len + TAG {
            return Err(Error::Ciphertext);
        }
        let (header, body) = ct.split_at(len);
        if self.build_header(tape) != header {
            return Err(Error::Ciphertext);
        }
        let aead = ChaCha20Poly1305::new((&aead_key_for(self.mode, &self.domain, &self.id, tape)).into());
        aead.decrypt(
            &Nonce::default(),
            Payload {
                msg: body,
                aad: &aad_for(&self.domain, &self.id, header),
            },
        )
        .map_err(|_| Error::Ciphertext)
    }

    pub fn open(&self, keys: &[(usize, Vector)], ct: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Error> {
        let len = header_len_for(self.s, self.mode);
        if ct.len() < len + TAG {
            return Err(Error::Ciphertext);
        }
        let tape = self.reconstruct(keys, &ct[..len]);
        let plaintext = self.reopen(ct, &tape)?;
        Ok((tape, plaintext))
    }
}

fn aad_for(domain: &Hash, id: &Hash, header: &[u8]) -> Hash {
    read(&mut xof(&[b"srpw/1/payload", domain, id, header]))
}

impl Committee<'_> {
    /// Bytes of the ciphertext header (`c1` plus all N member wraps).
    pub fn header_len(&self) -> usize {
        header_len_for(self.setup, self.mode)
    }

    /// The private random tape consists of kappa, then *independent*
    /// uniform masks (or the 32-byte master seed in `Mode::Rom48`). All t
    /// input rows are reconstructible, so the entire wrap stream can be
    /// checked, even for absent members.
    #[cfg(test)]
    pub(super) fn header(&self, id: &Hash, tape: &[u8]) -> Vec<u8> {
        let u_keys = self.all_public_keys(id);
        BlockCtx::new(self.setup, self.slot, self.t, self.mode, *id, &u_keys).build_header(tape)
    }

    #[cfg(test)]
    pub(super) fn aead_key(&self, id: &Hash, tape: &[u8]) -> [u8; 32] {
        let u_keys = self.all_public_keys(id);
        aead_key_for(self.mode, &block_domain(self.setup, self.slot, self.t, self.mode, id, &u_keys), id, tape)
    }

    #[cfg(test)]
    pub(super) fn aad(&self, id: &Hash, header: &[u8]) -> Hash {
        let u_keys = self.all_public_keys(id);
        let domain = block_domain(self.setup, self.slot, self.t, self.mode, id, &u_keys);
        aad_for(&domain, id, header)
    }

    /// Fresh single-use key per ciphertext, so no nonce on the wire.
    /// Format is c1 || wraps in member order || payload || Poly1305 tag.
    pub fn encrypt(&self, id: &Hash, plaintext: &[u8]) -> Result<Vec<u8>, Error> {
        let mut tape = vec![0; self.tape_len()];
        entropy(&mut tape)?;
        self.seal(id, plaintext, &tape)
    }

    /// [`Committee::encrypt`] with the tape given: [`Committee::tape_len`] bytes, uniform and used once.
    pub fn seal(&self, id: &Hash, plaintext: &[u8], tape: &[u8]) -> Result<Vec<u8>, Error> {
        let u_keys = self.all_public_keys(id);
        BlockCtx::new(self.setup, self.slot, self.t, self.mode, *id, &u_keys).seal(plaintext, tape)
    }
}

impl Combined<'_, '_> {
    #[cfg(test)]
    pub(super) fn reconstruct(&self, header: &[u8]) -> Vec<u8> {
        let c = self.committee;
        let u_keys = c.all_public_keys(&self.id);
        BlockCtx::new(c.setup, c.slot, c.t, c.mode, self.id, &u_keys).reconstruct(&self.keys, header)
    }

    pub fn decrypt(&self, ct: &[u8]) -> Result<Vec<u8>, Error> {
        self.open(ct).map(|(_, plaintext)| plaintext)
    }

    /// The tape and the plaintext of a ciphertext that some tape re-encrypts
    /// to exactly, or `Error::Ciphertext`. The verdict is a function of the
    /// ciphertext: a consistent ciphertext is the honest encryption of its
    /// tape, which every set of t valid keys recovers, and an inconsistent
    /// one fails the comparison under every set of keys.
    pub fn open(&self, ct: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Error> {
        let c = self.committee;
        let u_keys = c.all_public_keys(&self.id);
        BlockCtx::new(c.setup, c.slot, c.t, c.mode, self.id, &u_keys).open(&self.keys, ct)
    }
}

impl Committee<'_> {
    /// Bytes of a tape: 32 bytes in `Mode::Rom48` and `Mode::RomCompact`, or 2 bytes per input of
    /// the statistical sharing in `Mode::Ramp` / `Mode::Exact128`.
    pub fn tape_len(&self) -> usize {
        tape_len_for(self.t, self.mode)
    }

    /// What a verifier checks for an opened ciphertext, with no key: the
    /// tape re-encrypts to the whole header, every member's wrap included,
    /// and opens the body.
    pub fn reopen(&self, id: &Hash, ct: &[u8], tape: &[u8]) -> Result<Vec<u8>, Error> {
        let u_keys = self.all_public_keys(id);
        BlockCtx::new(self.setup, self.slot, self.t, self.mode, *id, &u_keys).reopen(ct, tape)
    }
}
