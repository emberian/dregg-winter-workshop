// SPDX-License-Identifier: AGPL-3.0-or-later
//! Openings of the bank step's words against a slot receipt's bank commitment, and the account
//! proof made of one ([`AccountInfoProof`]): an account the slot changed, as it stands after it; and that a slot
//! changed no such account ([`SilenceProof`]).
//!
//! In `PanZk.Solana.BankOpen.stepCircuit` every account the slot changed and left live has a
//! record whose head is the 64 words at `after_base + 64 j` (`BankOpen.RecAt`), in the order of the
//! step's forms:
//! * words `0 .. 31`: the address, a byte a word;
//! * word `32`: the byte length of its SIMD-0215 image (`73 + data.len()`);
//! * words `33 .. 45`: the 13 packed input words of the image's BLAKE3 root compression, whose
//!   2048-byte output the step adds to the accounts lattice hash.
//!
//! A changed account's image before the slot, where the step opens it, has its 13 packed root input
//! words in a record of its own past those ([`BankOpenStructure::old_pack_bases`]). An image is bound through those words: another image of
//! the same root input is a BLAKE3 collision. An account the slot did not change has no record, and
//! nothing here says so of it.
//!
//! [`BankWordOpeningProof`] proves that slices of the step's words hold given values under the
//! commitment: a [`Wiring`] of fixed words reduced to an evaluation claim, opened by the
//! transparent `BinPcs`. That opening alone speaks of some codeword near the commitment, not of the
//! one the bank proof is about, so it also opens the bank proof's own claim on the word segment
//! ([`BankTable::words_claim`],
//! `dsig_slab::slab_circuit::verify_slab_circuit_transparent_words_claim`), which two codewords
//! that differ there share only with the probability of a root at a random point.

use std::collections::BTreeSet;

use dsig_binfield::merkle::DigestWidth;
use dsig_binfield::pcs::{self, BinCommitment, BinPcsParams, BinPcsProof};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::layout::Layout;
use dsig_slab::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_slab::slab_circuit::{CommittedSlabTable, LoadedSlabCircuit};
use dsig_slab::wiring::{Wiring, WiringProof};

/// Words from one `BankOpen` record's head to the next (`PanZk.Solana.BankOpen.headWords`).
pub const BANK_RECORD_WORDS: usize = super::BankRecords::HEAD_WORDS;
/// Offset of `recLen` inside a `BankOpen` record (`32`).
pub const BANK_REC_LEN_OFFSET: usize = 32;
/// Offset of `recPack` (`13` packed BLAKE3 root input words) inside a `BankOpen` record (`33`).
pub const BANK_REC_PACK_OFFSET: usize = 33;
/// Number of words of a head covering `(address[32], len[1], recPack[13])` (`46`).
pub const BANK_AFTER_HEADER_WORDS: usize = 46;
/// Number of packed 64-bit BLAKE3 root input words (`13`).
pub const BLAKE3_PACK_WORDS: usize = 13;

const TRANSCRIPT_BANK_WORD_OPEN: &[u8] = b"panzk-zkvm/solana-bank-word-open/v2";
const CONTEXT_ACCOUNT_INFO_PROOF: &[u8] = b"panzk-zkvm/solana-account-info-proof/v2";
const WORD_OPEN_TAG: &[u8; 8] = b"BNKWOP01";
const ACCOUNT_PROOF_TAG: &[u8; 8] = b"SOLACCP1";
const SILENCE_PROOF_TAG: &[u8; 8] = b"SOLSILN1";
const CONTEXT_SILENCE_PROOF: &[u8] = b"panzk-zkvm/solana-silence/v1";
const ANCHOR_TAG: &[u8; 8] = b"SOLANCH2";

// --- Exact BLAKE3 tree root-input computation matching `PanZk/Solana/Blake3.lean` ---

const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A,
    0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19,
];
const MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const PARENT_FLAG: u32 = 4;
const ROOT_FLAG: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Blake3NodeOut {
    cv: [u32; 8],
    block: [u32; 16],
    counter: u64,
    len: u32,
    flags: u32,
}

#[inline]
fn g_quarter(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

fn blake3_round(s: &mut [u32; 16], m: &[u32; 16]) {
    g_quarter(s, 0, 4, 8, 12, m[0], m[1]);
    g_quarter(s, 1, 5, 9, 13, m[2], m[3]);
    g_quarter(s, 2, 6, 10, 14, m[4], m[5]);
    g_quarter(s, 3, 7, 11, 15, m[6], m[7]);
    g_quarter(s, 0, 5, 10, 15, m[8], m[9]);
    g_quarter(s, 1, 6, 11, 12, m[10], m[11]);
    g_quarter(s, 2, 7, 8, 13, m[12], m[13]);
    g_quarter(s, 3, 4, 9, 14, m[14], m[15]);
}

fn blake3_compress(cv: &[u32; 8], block: &[u32; 16], counter: u64, len: u32, flags: u32) -> [u32; 16] {
    let mut s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
        counter as u32, (counter >> 32) as u32, len, flags,
    ];
    let mut m = *block;
    for r in 0..7 {
        blake3_round(&mut s, &m);
        if r < 6 {
            let mut next = [0u32; 16];
            for i in 0..16 {
                next[i] = m[MSG_PERM[i]];
            }
            m = next;
        }
    }
    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

fn block_words(bytes: &[u8]) -> [u32; 16] {
    let mut out = [0u32; 16];
    let mut buf = [0u8; 64];
    buf[..bytes.len()].copy_from_slice(bytes);
    for i in 0..16 {
        out[i] = u32::from_le_bytes(buf[4 * i..4 * i + 4].try_into().unwrap());
    }
    out
}

fn chunk_output(chunk: &[u8], counter: u64) -> Blake3NodeOut {
    if chunk.is_empty() {
        return Blake3NodeOut {
            cv: BLAKE3_IV,
            block: [0u32; 16],
            counter,
            len: 0,
            flags: CHUNK_START | CHUNK_END,
        };
    }
    let mut cv = BLAKE3_IV;
    let total_blocks = chunk.len().div_ceil(64);
    for b in 0..total_blocks {
        let slice = &chunk[64 * b..(64 * (b + 1)).min(chunk.len())];
        let mut flags = if b == 0 { CHUNK_START } else { 0 };
        if b + 1 == total_blocks {
            flags |= CHUNK_END;
            return Blake3NodeOut {
                cv,
                block: block_words(slice),
                counter,
                len: slice.len() as u32,
                flags,
            };
        }
        let c = blake3_compress(&cv, &block_words(slice), counter, 64, flags);
        cv.copy_from_slice(&c[..8]);
    }
    unreachable!()
}

impl Blake3NodeOut {
    fn chain(&self) -> [u32; 8] {
        let c = blake3_compress(&self.cv, &self.block, self.counter, self.len, self.flags);
        c[..8].try_into().unwrap()
    }
}

/// Largest power of two strictly less than `n` (`n >= 2`), matching `PanZk.Solana.Blake3.splitAt`.
fn split_at(n: usize) -> usize {
    debug_assert!(n >= 2);
    1usize << (usize::BITS - 1 - (n - 1).leading_zeros())
}

fn subtree_output(chunks: &[&[u8]], first_counter: u64) -> Blake3NodeOut {
    if chunks.len() <= 1 {
        return chunk_output(chunks.first().copied().unwrap_or(&[]), first_counter);
    }
    let k = split_at(chunks.len());
    let left = subtree_output(&chunks[..k], first_counter).chain();
    let right = subtree_output(&chunks[k..], first_counter + k as u64).chain();
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(&left);
    block[8..].copy_from_slice(&right);
    Blake3NodeOut {
        cv: BLAKE3_IV,
        block,
        counter: 0,
        len: 64,
        flags: PARENT_FLAG,
    }
}

fn root_output(input: &[u8]) -> Blake3NodeOut {
    if input.is_empty() {
        return chunk_output(&[], 0);
    }
    let chunks: Vec<&[u8]> = input.chunks(1024).collect();
    subtree_output(&chunks, 0)
}

/// Compute the 13 packed 64-bit BLAKE3 root input words (`recPack` / `sidePack`) of `image`,
/// matching `SolanaLift.Consensus.recordTail` and `PanZk.Solana.LatticeSlab.packRows`.
pub fn blake3_root_pack13(image: &[u8]) -> [u64; BLAKE3_PACK_WORDS] {
    let o = root_output(image);
    let pair = |lo: u32, hi: u32| -> u64 { (lo as u64) | ((hi as u64) << 32) };
    let mut out = [0u64; BLAKE3_PACK_WORDS];
    for k in 0..4 {
        out[k] = pair(o.cv[2 * k], o.cv[2 * k + 1]);
    }
    for k in 0..8 {
        out[4 + k] = pair(o.block[2 * k], o.block[2 * k + 1]);
    }
    out[12] = pair(o.len, o.flags | ROOT_FLAG);
    out
}

/// Compute the 2048-byte SIMD-0215 Accounts Lattice Hash XOF of `image` (`PanZk.Solana.Blake3.xof 32`).
pub fn blake3_lthash_2048(image: &[u8]) -> [u8; 2048] {
    let o = root_output(image);
    let mut out = [0u8; 2048];
    for t in 0..32u64 {
        let words = blake3_compress(&o.cv, &o.block, t, o.len, o.flags | ROOT_FLAG);
        for (i, w) in words.iter().enumerate() {
            out[64 * (t as usize) + 4 * i..64 * (t as usize) + 4 * (i + 1)]
                .copy_from_slice(&w.to_le_bytes());
        }
    }
    out
}

// --- `BankOpen` `SLCL` root-family index extraction ---

/// Where `BankOpen`'s added records' heads and its opened old sides' packed root inputs lie, read
/// off the receiver's `LoadedSlabCircuit`: its packed root compressions are 32 families over the added
/// records, then 32 over the opened old sides' (`BankOpen.rootCalls`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankOpenStructure {
    /// First head word of added record `0`.
    pub after_base: usize,
    /// Number of added records.
    pub after_count: usize,
    /// First packed root input word of every opened old side's record.
    pub old_pack_bases: BTreeSet<usize>,
}

impl BankOpenStructure {
    pub fn from_circuit(circuit: &LoadedSlabCircuit) -> Result<Self, String> {
        let mut runs: Vec<(usize, usize, usize)> = Vec::new();
        for run in circuit.packed_arx_family_runs() {
            if !runs.contains(&run) {
                runs.push(run);
            }
        }
        let strided = |&(_, _, stride): &(usize, usize, usize)| stride == BANK_RECORD_WORDS;
        let (added, opened) = match &runs[..] {
            [a] if strided(a) => (*a, None),
            [a, o] if strided(a) && strided(o) && a.0 < o.0 => (*a, Some(*o)),
            _ => return Err(format!("the bank step's root compressions are not of one or two runs of records: {runs:?}")),
        };
        let after_base = added.0.checked_sub(BANK_REC_PACK_OFFSET).ok_or("the bank step's first record starts below word 0")?;
        let old_pack_bases = opened.iter().flat_map(|&(base, count, stride)| (0..count).map(move |k| base + k * stride)).collect();
        Ok(Self { after_base, after_count: added.1, old_pack_bases })
    }

    /// Witness-word offset `arec` of `AFTER` record `after_index`.
    pub fn after_record_word(&self, after_index: usize) -> Result<usize, String> {
        if after_index >= self.after_count {
            return Err(format!(
                "AFTER record index {after_index} >= after_count {}",
                self.after_count
            ));
        }
        Ok(self.after_base + BANK_RECORD_WORDS * after_index)
    }
}

// --- Succinct `BankWordOpeningProof` against `BankOpen`'s `BinCommitment` ---

/// What a verified bank step proof leaves for later openings of its words: the commitment
/// (`receipt.proofs.bank.opening.commitment`) and the word receiver's claim on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankTable {
    pub commitment: BinCommitment,
    pub words_claim: Claim,
}

impl BankTable {
    /// What the verifier of the proof that left `table` holds.
    pub fn of_committed(table: &CommittedSlabTable) -> Self {
        BankTable { commitment: table.table.commitment().clone(), words_claim: table.words_claim.clone() }
    }
}

/// Slices of a bank step's words opened against its [`BankTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankWordOpeningProof {
    pub digest_width: DigestWidth,
    pub wiring: WiringProof,
    pub pcs: BinPcsProof,
}

impl BankWordOpeningProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let wb = self.wiring.to_bytes();
        let pb = self.pcs.to_bytes();
        let mut w = Writer::new();
        w.tag(WORD_OPEN_TAG);
        w.count(self.digest_width.bytes());
        w.count(wb.len());
        w.part(&wb);
        w.count(pb.len());
        w.part(&pb);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader::new(bytes);
        r.tag(WORD_OPEN_TAG).ok_or("word opening: not BNKWOP01")?;
        let dw_bytes = r.count().ok_or("word opening: missing digest width")?;
        let digest_width = match dw_bytes {
            32 => DigestWidth::W32,
            40 => DigestWidth::W40,
            48 => DigestWidth::W48,
            other => return Err(format!("word opening: unsupported digest width {other}")),
        };
        let wlen = r.count_within(usize::MAX, 1).ok_or("word opening: wiring length overflow")?;
        let wb = r.part(wlen).ok_or("word opening: truncated wiring proof")?;
        let plen = r.count_within(usize::MAX, 1).ok_or("word opening: pcs length overflow")?;
        let pb = r.part(plen).ok_or("word opening: truncated pcs proof")?;
        r.finish().ok_or("word opening: trailing bytes")?;
        let wiring = WiringProof::from_bytes(wb).ok_or("word opening: invalid wiring proof")?;
        let pcs = BinPcsProof::from_bytes(pb, digest_width).ok_or("word opening: invalid pcs proof")?;
        Ok(Self { digest_width, wiring, pcs })
    }
}

fn build_word_opening_wiring_and_transcript(
    params: &BinPcsParams,
    words_word_offset: usize,
    commitment: &BinCommitment,
    witness_slices: &[(usize, &[u64])],
    context: &[u8],
) -> Result<(Layout, Wiring, BinTranscript), String> {
    if witness_slices.is_empty() || witness_slices.iter().any(|(_, s)| s.is_empty()) {
        return Err("word opening requires at least one non-empty slice".into());
    }
    let committed_words = 1usize << params.word_vars;
    let layout = Layout::new(&[("committed", params.bit_vars)])
        .map_err(|e| format!("word opening layout: {e:?}"))?;
    let mut wiring = Wiring::default();
    let mut t = BinTranscript::new(TRANSCRIPT_BANK_WORD_OPEN);
    t.absorb_header(b"context", context);
    t.absorb_words(b"pcs-params", &params.descriptor_words());
    t.absorb_digest_at(b"bank-root", &commitment.root, params.digest_width());
    t.absorb_word(b"words-offset", words_word_offset as u64);
    t.absorb_word(b"slice-count", witness_slices.len() as u64);
    for &(w_off, vals) in witness_slices {
        let c_off = words_word_offset
            .checked_add(w_off)
            .ok_or("word opening offset overflow")?;
        let c_end = c_off
            .checked_add(vals.len())
            .ok_or("word opening end overflow")?;
        if c_end > committed_words {
            return Err(format!(
                "word opening range [{c_off}..{c_end}) exceeds committed_words {committed_words}"
            ));
        }
        t.absorb_word(b"slice-off", w_off as u64);
        t.absorb_word(b"slice-len", vals.len() as u64);
        t.absorb_words(b"slice-vals", vals);
        wiring.fix_word_slice(c_off << 6, 1, vals.to_vec());
    }
    Ok((layout, wiring, t))
}

/// Prove that `witness_slices` (`(witness_word_offset, expected_words)`) hold inside `table`.
pub fn prove_bank_words(
    table: &CommittedSlabTable,
    witness_slices: &[(usize, &[u64])],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<BankWordOpeningProof, String> {
    let params = table.table.params();
    let commitment = table.table.commitment();
    let (layout, wiring, mut t) = build_word_opening_wiring_and_transcript(
        params,
        table.words_word_offset,
        commitment,
        witness_slices,
        context,
    )?;
    let bits = Bits {
        layout: &layout,
        words: table.table.words(),
    };
    let (wiring_proof, mut claims) =
        CoProver::prove(&wiring, &bits, rng, &mut t).map_err(|e| format!("wiring prove: {e:?}"))?;
    claims.push(table.words_claim.clone());
    let pcs = pcs::open(params, table.table.state(), &claims, &mut t)
        .map_err(|e| format!("pcs open: {e:?}"))?;
    Ok(BankWordOpeningProof {
        digest_width: pcs.digest_width,
        wiring: wiring_proof,
        pcs,
    })
}

/// Verify that `witness_slices` hold in the table `bank` that a verified bank step proof left.
pub fn verify_bank_words(
    params: &BinPcsParams,
    words_word_offset: usize,
    bank: &BankTable,
    witness_slices: &[(usize, &[u64])],
    context: &[u8],
    proof: &BankWordOpeningProof,
) -> Result<(), String> {
    if proof.digest_width != params.digest_width() {
        return Err("word opening: digest width mismatch".into());
    }
    let (layout, wiring, mut t) = build_word_opening_wiring_and_transcript(
        params,
        words_word_offset,
        &bank.commitment,
        witness_slices,
        context,
    )?;
    let mut claims = CoVerifier::verify(&wiring, &layout, &proof.wiring, &mut t)
        .map_err(|e| format!("wiring verify: {e:?}"))?;
    claims.push(bank.words_claim.clone());
    pcs::verify(params, &bank.commitment, &claims, &proof.pcs, &mut t)
        .map_err(|e| format!("pcs verify: {e:?}"))
}

// --- Account proofs ---

/// A live Solana account (the payload of `getAccountInfo`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccountInfoSnapshot {
    pub pubkey: [u8; 32],
    pub lamports: u64,
    pub owner: [u8; 32],
    pub executable: bool,
    pub data: Vec<u8>,
}

impl AccountInfoSnapshot {
    /// Canonical SIMD-0215 image hashed into Solana's Accounts Lattice Hash:
    /// `LE64(lamports) || data || [executable as u8] || owner || pubkey`.
    pub fn simd0215_image(&self) -> Vec<u8> {
        let mut img = Vec::with_capacity(73 + self.data.len());
        img.extend_from_slice(&self.lamports.to_le_bytes());
        img.extend_from_slice(&self.data);
        img.push(u8::from(self.executable));
        img.extend_from_slice(&self.owner);
        img.extend_from_slice(&self.pubkey);
        img
    }

    /// Expected 46-word `AFTER`-record prefix `(address[32], len[1], recPack[13])` in `BankOpen`.
    pub fn expected_after_header_words(&self) -> [u64; BANK_AFTER_HEADER_WORDS] {
        let img = self.simd0215_image();
        let pack13 = blake3_root_pack13(&img);
        let mut out = [0u64; BANK_AFTER_HEADER_WORDS];
        for i in 0..32 {
            out[i] = self.pubkey[i] as u64;
        }
        out[BANK_REC_LEN_OFFSET] = img.len() as u64;
        out[BANK_REC_PACK_OFFSET..BANK_AFTER_HEADER_WORDS].copy_from_slice(&pack13);
        out
    }

    pub fn write_to(&self, w: &mut Writer) {
        w.part(&self.pubkey);
        w.count(self.lamports as usize);
        w.part(&self.owner);
        w.count(usize::from(self.executable));
        w.count(self.data.len());
        w.part(&self.data);
    }

    pub fn read_from(r: &mut Reader<'_>) -> Result<Self, String> {
        let pubkey: [u8; 32] = r
            .part(32)
            .ok_or("account snapshot: truncated pubkey")?
            .try_into()
            .unwrap();
        let lamports = r.count().ok_or("account snapshot: missing lamports")? as u64;
        let owner: [u8; 32] = r
            .part(32)
            .ok_or("account snapshot: truncated owner")?
            .try_into()
            .unwrap();
        let exec_word = r.count().ok_or("account snapshot: missing executable")?;
        if exec_word > 1 {
            return Err("account snapshot: executable not 0 or 1".into());
        }
        let dlen = r
            .count_within(10 << 20, 1)
            .ok_or("account snapshot: data length out of range")?;
        let data = r
            .part(dlen)
            .ok_or("account snapshot: truncated data")?
            .to_vec();
        Ok(Self {
            pubkey,
            lamports,
            owner,
            executable: exec_word == 1,
            data,
        })
    }
}

/// What a client that verified a slot receipt keeps to check account proofs of that slot without
/// the bank step's circuit. Every field is trusted: they are the client's own only when it built
/// the anchor from a receipt it received ([`Self::from_verified_slot`]), and an anchor taken from
/// another party is that party's word for the whole slot. `bank_hash` is not checked against
/// `bank`; the received receipt is what joins them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LightClientSlotAnchor {
    pub slot: u64,
    pub bank_hash: [u8; 32],
    pub bank: BankTable,
    pub target: BinTarget,
    pub bit_vars: usize,
    pub words_word_offset: usize,
    pub after_base: usize,
    pub after_count: usize,
}

impl LightClientSlotAnchor {
    /// The anchor of a received receipt: its slot and bank hash, and the bank step's circuit and
    /// table ([`super::Received`]).
    pub fn from_verified_slot(
        slot: u64,
        bank_hash: [u8; 32],
        bank: BankTable,
        target: BinTarget,
        bank_circuit: &LoadedSlabCircuit,
    ) -> Result<Self, String> {
        let (params, words_word_offset) = bank_circuit
            .transparent_words_placement(target, Destination::Offchain)
            .map_err(|e| format!("{e:?}"))?;
        let st = BankOpenStructure::from_circuit(bank_circuit)?;
        Ok(Self {
            slot,
            bank_hash,
            bank,
            target,
            bit_vars: params.bit_vars,
            words_word_offset,
            after_base: st.after_base,
            after_count: st.after_count,
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let dw = self.target.digest_width();
        let mut w = Writer::new();
        w.tag(ANCHOR_TAG);
        w.count(self.slot as usize);
        w.part(&self.bank_hash);
        w.count(self.target.transcript_tag() as usize);
        w.digest_at(dw, &self.bank.commitment.root);
        w.count(self.bit_vars);
        w.exts(&self.bank.words_claim.0);
        w.ext(self.bank.words_claim.1);
        w.count(self.words_word_offset);
        w.count(self.after_base);
        w.count(self.after_count);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader::new(bytes);
        r.tag(ANCHOR_TAG).ok_or("anchor: not SOLANCH1")?;
        let slot = r.count().ok_or("anchor: missing slot")? as u64;
        let bank_hash: [u8; 32] = r.part(32).ok_or("anchor: missing bank hash")?.try_into().unwrap();
        let tag = r.count().ok_or("anchor: missing target")?;
        let target = u8::try_from(tag)
            .ok()
            .and_then(BinTarget::from_transcript_tag)
            .ok_or_else(|| format!("anchor: unknown BinTarget tag {tag}"))?;
        let root = r
            .digest_at(target.digest_width())
            .ok_or("anchor: missing commitment root")?;
        let bit_vars = r.count().filter(|&n| n <= 64).ok_or("anchor: missing bit_vars")?;
        let point = r.exts(bit_vars).ok_or("anchor: missing the bank claim's point")?;
        let value = r.ext().ok_or("anchor: missing the bank claim's value")?;
        let words_word_offset = r.count().ok_or("anchor: missing words_word_offset")?;
        let after_base = r.count().ok_or("anchor: missing after_base")?;
        let after_count = r.count().ok_or("anchor: missing after_count")?;
        r.finish().ok_or("anchor: trailing bytes")?;
        Ok(Self {
            slot,
            bank_hash,
            bank: BankTable { commitment: BinCommitment { root }, words_claim: (point, value) },
            target,
            bit_vars,
            words_word_offset,
            after_base,
            after_count,
        })
    }
}

/// `account` as it stands after slot `slot`, which changed it, opened as record `after_index` of
/// the slot's bank step (`SOLACCP1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccountInfoProof {
    pub slot: u64,
    pub after_index: usize,
    pub account: AccountInfoSnapshot,
    pub opening: BankWordOpeningProof,
}

impl AccountInfoProof {
    /// Open `account` at record `after_index` of `table`.
    pub fn prove(
        slot: u64,
        structure: &BankOpenStructure,
        table: &CommittedSlabTable,
        after_index: usize,
        account: AccountInfoSnapshot,
        rng: &mut XofRng,
    ) -> Result<Self, String> {
        if account.lamports == 0 {
            return Err("AFTER records only hold live post-slot accounts (lamports >= 1)".into());
        }
        let arec = structure.after_record_word(after_index)?;
        let expected = account.expected_after_header_words();
        // Sanity-check against the prover's own table before proving
        let base = table.words_word_offset + arec;
        if table.table.words().get(base..base + BANK_AFTER_HEADER_WORDS) != Some(&expected[..]) {
            return Err(format!(
                "account {} does not match BankOpen AFTER record #{after_index} at word {arec}",
                account.pubkey.iter().map(|b| format!("{b:02x}")).collect::<String>()
            ));
        }
        let mut ctx = CONTEXT_ACCOUNT_INFO_PROOF.to_vec();
        ctx.extend_from_slice(&slot.to_le_bytes());
        ctx.extend_from_slice(&(after_index as u64).to_le_bytes());
        let opening = prove_bank_words(table, &[(arec, &expected)], &ctx, rng)?;
        Ok(Self {
            slot,
            after_index,
            account,
            opening,
        })
    }

    /// Check the proof against the client's `anchor` and return the account it proves. The
    /// caller compares the address with the one it asked for.
    pub fn verify(&self, anchor: &LightClientSlotAnchor) -> Result<&AccountInfoSnapshot, String> {
        if self.slot != anchor.slot {
            return Err(format!(
                "account proof slot {} != anchor slot {}",
                self.slot, anchor.slot
            ));
        }
        if self.after_index >= anchor.after_count {
            return Err(format!(
                "account proof after_index {} >= anchor after_count {}",
                self.after_index, anchor.after_count
            ));
        }
        if self.account.lamports == 0 {
            return Err("account proof: live AFTER record cannot have 0 lamports".into());
        }
        let params =
            BinPcsParams::for_destination(anchor.bit_vars, anchor.target, Destination::Offchain)
                .map_err(|e| format!("account proof params: {e:?}"))?;
        let arec = anchor
            .after_base
            .checked_add(
                BANK_RECORD_WORDS
                    .checked_mul(self.after_index)
                    .ok_or("after_index overflow")?,
            )
            .ok_or("arec overflow")?;
        let expected = self.account.expected_after_header_words();
        let mut ctx = CONTEXT_ACCOUNT_INFO_PROOF.to_vec();
        ctx.extend_from_slice(&self.slot.to_le_bytes());
        ctx.extend_from_slice(&(self.after_index as u64).to_le_bytes());
        verify_bank_words(
            &params,
            anchor.words_word_offset,
            &anchor.bank,
            &[(arec, &expected)],
            &ctx,
            &self.opening,
        )?;
        Ok(&self.account)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let ob = self.opening.to_bytes();
        let mut w = Writer::new();
        w.tag(ACCOUNT_PROOF_TAG);
        w.count(self.slot as usize);
        w.count(self.after_index);
        self.account.write_to(&mut w);
        w.count(ob.len());
        w.part(&ob);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader::new(bytes);
        r.tag(ACCOUNT_PROOF_TAG).ok_or("account proof: not SOLACCP1")?;
        let slot = r.count().ok_or("account proof: missing slot")? as u64;
        let after_index = r.count().ok_or("account proof: missing after_index")?;
        let account = AccountInfoSnapshot::read_from(&mut r)?;
        let olen = r
            .count_within(usize::MAX, 1)
            .ok_or("account proof: opening length overflow")?;
        let ob = r.part(olen).ok_or("account proof: truncated opening")?;
        r.finish().ok_or("account proof: trailing bytes")?;
        let opening = BankWordOpeningProof::from_bytes(ob)?;
        Ok(Self {
            slot,
            after_index,
            account,
            opening,
        })
    }
}

/// That slot `slot` left no account at `address`: the addresses of all the accounts that it changed and left live, opened at the heads of the bank step's records, and that is none
/// of them (`SOLSILN1`). What the account held before the slot it holds after it, unless the slot closed it, which this does not tell apart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SilenceProof {
    pub slot: u64,
    pub address: [u8; 32],
    /// One a record, in the records' order.
    pub changed: Vec<[u8; 32]>,
    pub opening: BankWordOpeningProof,
}

impl SilenceProof {
    fn slices(after_base: usize, changed: &[[u8; 32]]) -> Option<Vec<(usize, [u64; 32])>> {
        changed.iter().enumerate().map(|(i, a)| Some((after_base.checked_add(BANK_RECORD_WORDS.checked_mul(i)?)?, a.map(u64::from)))).collect()
    }

    fn context(slot: u64) -> Vec<u8> {
        [CONTEXT_SILENCE_PROOF, &slot.to_le_bytes()].concat()
    }

    pub fn prove(slot: u64, structure: &BankOpenStructure, table: &CommittedSlabTable, address: [u8; 32], rng: &mut XofRng) -> Result<Self, String> {
        let words = &table.table.words()[table.words_word_offset..];
        let head = |k: usize| {
            let at = structure.after_record_word(k)?;
            let bytes: Vec<u8> = words.get(at..at + 32).ok_or("a record past the table")?.iter().map(|w| u8::try_from(*w)).collect::<Result<_, _>>().map_err(|_| "an address byte")?;
            Ok(bytes.try_into().expect("32 bytes"))
        };
        let changed = (0..structure.after_count).map(head).collect::<Result<Vec<[u8; 32]>, String>>()?;
        if changed.contains(&address) {
            return Err("the slot changed the account".into());
        }
        let all = Self::slices(structure.after_base, &changed).ok_or("a record past the table")?;
        let slices: Vec<(usize, &[u64])> = all.iter().map(|(at, w)| (*at, &w[..])).collect();
        let opening = prove_bank_words(table, &slices, &Self::context(slot), rng)?;
        Ok(Self { slot, address, changed, opening })
    }

    pub fn verify(&self, anchor: &LightClientSlotAnchor) -> Result<(), String> {
        if self.slot != anchor.slot || self.changed.len() != anchor.after_count {
            return Err("silence of another slot, or of a part of its records".into());
        }
        if self.changed.contains(&self.address) {
            return Err("the slot changed the account".into());
        }
        let params = BinPcsParams::for_destination(anchor.bit_vars, anchor.target, Destination::Offchain).map_err(|e| format!("silence params: {e:?}"))?;
        let all = Self::slices(anchor.after_base, &self.changed).ok_or("a record past the table")?;
        let slices: Vec<(usize, &[u64])> = all.iter().map(|(at, w)| (*at, &w[..])).collect();
        verify_bank_words(&params, anchor.words_word_offset, &anchor.bank, &slices, &Self::context(self.slot), &self.opening)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let ob = self.opening.to_bytes();
        let mut w = Writer::new();
        w.tag(SILENCE_PROOF_TAG);
        w.count(self.slot as usize);
        w.part(&self.address);
        w.count(self.changed.len());
        w.part(self.changed.as_flattened());
        w.count(ob.len());
        w.part(&ob);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = Reader::new(bytes);
        r.tag(SILENCE_PROOF_TAG).ok_or("silence: not SOLSILN1")?;
        let slot = r.count().ok_or("silence: missing slot")? as u64;
        let address = r.part(32).ok_or("silence: missing address")?.try_into().expect("32 bytes");
        let n = r.count_within(1 << 20, 32).ok_or("silence: record count")?;
        let changed = r.part(32 * n).ok_or("silence: truncated addresses")?.as_chunks().0.to_vec();
        let olen = r.count_within(usize::MAX, 1).ok_or("silence: opening length")?;
        let opening = BankWordOpeningProof::from_bytes(r.part(olen).ok_or("silence: truncated opening")?)?;
        r.finish().ok_or("silence: trailing bytes")?;
        Ok(Self { slot, address, changed, opening })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blake3_root_pack13_and_xof_match_lean_blake3_guards() {
        // Guard 1 from PanZk/Solana/Blake3.lean: empty input first 32 XOF bytes
        let empty_xof = blake3_lthash_2048(b"");
        let hex: String = empty_xof[..32].iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            hex,
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        );

        // Guard 2 from PanZk/Solana/Blake3.lean: BLAKE3(xof("world!", 2048)) exercises 2 chunks + parent + root
        let world_xof = blake3_lthash_2048(b"world!");
        let outer = blake3_lthash_2048(&world_xof);
        assert_eq!(
            &outer[..32],
            &[
                171, 53, 185, 10, 179, 49, 48, 151, 87, 43, 141, 13, 43, 152, 121, 1, 144, 7, 120,
                188, 115, 248, 214, 220, 229, 210, 175, 134, 215, 231, 18, 245
            ]
        );
    }
}
