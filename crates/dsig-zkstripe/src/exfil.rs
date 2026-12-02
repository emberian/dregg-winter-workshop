//! Hop 3: `□ ¬ exfiltrate` over the outbound request, bound in-circuit to the signed `Poseidon2`
//! commitments of every guarded secret through the `zkstripe_exfil` descriptor.
//!
//! The guarded secrets are the Hop-1 and Hop-3 bearer credentials and every redacted span of the
//! Hop-1 response. Each raw secret is stored ONCE contiguously in `sec`, range-checked in
//! `byte_rng`, and bound in-circuit to its signed [`WordCommitment`] through `acc_bnd` and `perm`
//! (`zkstripeExfil_commit_sound`). Each secret is covered by [`CHUNK`]-byte windows at offsets
//! `0, 8, 16, ...` plus one window ending at the last byte, so any run of `2 * CHUNK - 1 = 15`
//! consecutive secret bytes contains a whole window. For every enumerated window `(sid, off, start)`,
//! `zkstripeExfil_sound` guarantees an offset `k < 8` (bounded by `k_rng`) where the public
//! outbound byte at `start + k` differs from the committed secret byte at `(sid, off + k)`, and
//! `window_degree` forbids omitting any window.

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError};

use crate::commit::{CommitPublicCols, CommitSpan, CommitWitnessCols, WordCommitment, WordSalt, segment_commit};

pub const CHUNK: usize = 8;
pub const OUT_ROWS: usize = 1 << 9;
pub const SEC_ROWS: usize = 1 << 8;
pub const WIN_ROWS: usize = 1 << 13;
pub const BYTE_RNG_ROWS: usize = 256;
pub const K_RNG_ROWS: usize = CHUNK;
/// `sid` of padding rows: no secret has it.
const PAD_SID: u64 = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hop3Error {
    OutboundTooLong { len: usize },
    EmptySecret,
    TooManySecretBytes { bytes: usize },
    TooManyCommitBlocks,
    TooManyWindows { windows: usize },
    BadSaltCount,
    /// A chunk of secret `secret` occurs in the outbound bytes at `at`.
    Exfiltration { secret: usize, at: usize },
    Witness(WitnessError),
}

/// Public description of one guarded secret: its byte length and signed hiding `Poseidon2` commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecretSpec {
    pub len: usize,
    pub commitment: WordCommitment,
}

/// One chunk: `(secret index, offset in the secret, length)`.
pub type Chunk = (usize, usize, usize);

/// The chunks covering secrets of the given lengths (each secret's raw bytes are stored once in `sec`).
pub fn chunk_layout(lengths: &[usize]) -> Result<Vec<Chunk>, Hop3Error> {
    let mut total_bytes = 0usize;
    let mut out = Vec::new();
    for (s, &len) in lengths.iter().enumerate() {
        if len == 0 {
            return Err(Hop3Error::EmptySecret);
        }
        total_bytes = total_bytes.checked_add(len).ok_or(Hop3Error::TooManySecretBytes { bytes: usize::MAX })?;
        if len <= CHUNK {
            out.push((s, 0, len));
            continue;
        }
        let mut off = 0;
        while off + CHUNK <= len {
            out.push((s, off, CHUNK));
            off += CHUNK;
        }
        if off < len {
            out.push((s, len - CHUNK, CHUNK));
        }
    }
    if total_bytes > SEC_ROWS {
        return Err(Hop3Error::TooManySecretBytes { bytes: total_bytes });
    }
    Ok(out)
}

/// The enumerated windows `(secret index, offset in secret, start in outbound, chunk len)`.
pub fn windows(chunks: &[Chunk], out_len: usize) -> Result<Vec<(usize, usize, usize, usize)>, Hop3Error> {
    if out_len > OUT_ROWS {
        return Err(Hop3Error::OutboundTooLong { len: out_len });
    }
    let w: Vec<(usize, usize, usize, usize)> = chunks
        .iter()
        .flat_map(|&(s, off, len)| (0..(out_len + 1).saturating_sub(len)).map(move |start| (s, off, start, len)))
        .collect();
    if w.len() > WIN_ROWS {
        return Err(Hop3Error::TooManyWindows { windows: w.len() });
    }
    Ok(w)
}

/// Public columns of `zkstripe_exfil`: `out.ob`, `sec`, `win`, and `perm`.
struct PublicCols {
    ob: Vec<Fp>,
    sid: Vec<Fp>,
    pos: Vec<Fp>,
    slive: Vec<Fp>,
    wsid: Vec<Fp>,
    woff: Vec<Fp>,
    wstart: Vec<Fp>,
    wlive: Vec<Fp>,
    commit_pub: CommitPublicCols,
    /// Starting row of each secret in `sec`.
    sec_base: Vec<usize>,
    /// `CommitSpan` of each secret in `sec`.
    commit_spans: Vec<CommitSpan>,
    /// `(secret index, offset in secret, start in outbound, chunk len)` for each live window.
    windows: Vec<(usize, usize, usize, usize)>,
}

fn public_cols(outbound: &[u8], specs: &[SecretSpec]) -> Result<PublicCols, Hop3Error> {
    let lengths: Vec<usize> = specs.iter().map(|s| s.len).collect();
    let chunks = chunk_layout(&lengths)?;
    let wins = windows(&chunks, outbound.len())?;

    let mut ob = vec![Fp::ZERO; OUT_ROWS];
    for (i, &b) in outbound.iter().enumerate() {
        ob[i] = Fp::new(b as u64);
    }

    let mut sid = vec![Fp::new(PAD_SID); SEC_ROWS];
    let mut pos = vec![Fp::ZERO; SEC_ROWS];
    let mut slive = vec![Fp::ZERO; SEC_ROWS];
    let mut sec_base = Vec::with_capacity(specs.len());
    let mut commit_spans = Vec::with_capacity(specs.len());
    let mut cursor = 0usize;
    for (s, spec) in specs.iter().enumerate() {
        sec_base.push(cursor);
        commit_spans.push(CommitSpan { start: cursor, len: spec.len, commitment: spec.commitment });
        for p in 0..spec.len {
            let r = cursor + p;
            sid[r] = Fp::new(s as u64);
            pos[r] = Fp::new(p as u64);
            slive[r] = Fp::ONE;
        }
        cursor += spec.len;
    }

    let commit_pub = CommitPublicCols::build(SEC_ROWS, &commit_spans).ok_or(Hop3Error::TooManyCommitBlocks)?;

    let mut wsid = vec![Fp::new(PAD_SID); WIN_ROWS];
    let mut woff = vec![Fp::ZERO; WIN_ROWS];
    let mut wstart = vec![Fp::ZERO; WIN_ROWS];
    let mut wlive = vec![Fp::ZERO; WIN_ROWS];
    for (r, &(s, off, start, _)) in wins.iter().enumerate() {
        wsid[r] = Fp::new(s as u64);
        woff[r] = Fp::new(off as u64);
        wstart[r] = Fp::new(start as u64);
        wlive[r] = Fp::ONE;
    }

    Ok(PublicCols { ob, sid, pos, slive, wsid, woff, wstart, wlive, commit_pub, sec_base, commit_spans, windows: wins })
}

fn set_public(
    p: &PublicCols,
    mut set: impl FnMut(&str, &str, Vec<Fp>) -> Result<(), WitnessError>,
) -> Result<(), WitnessError> {
    set("out", "ob", p.ob.clone())?;
    set("sec", "sid", p.sid.clone())?;
    set("sec", "pos", p.pos.clone())?;
    set("sec", "slive", p.slive.clone())?;
    set("win", "wsid", p.wsid.clone())?;
    set("win", "woff", p.woff.clone())?;
    set("win", "wstart", p.wstart.clone())?;
    set("win", "wlive", p.wlive.clone())?;
    p.commit_pub.write_to("sec", set)
}

/// The verifier's public inputs: outbound bytes and each guarded secret's length + signed commitment.
pub fn public_inputs<'d>(
    desc: &'d PiopDescriptor,
    outbound: &[u8],
    specs: &[SecretSpec],
) -> Result<PublicInputs<'d>, Hop3Error> {
    let p = public_cols(outbound, specs)?;
    let mut pi = PublicInputs::new(desc);
    set_public(&p, |t, c, v| pi.set(t, c, v)).map_err(Hop3Error::Witness)?;
    Ok(pi)
}

/// Committed columns plus public statement specs. Fields are public so refutation tests can forge
/// runs; only [`ExfilRun::honest`] guarantees a satisfying assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExfilRun {
    pub outbound: Vec<u8>,
    pub specs: Vec<SecretSpec>,
    pub sb: Vec<u64>,
    pub sec_m: Vec<u64>,
    pub win_m: Vec<u64>,
    pub out_m: Vec<u64>,
    pub byte_rng_m: Vec<u64>,
    pub k_rng_m: Vec<u64>,
    pub live: Vec<u64>,
    pub sid: Vec<u64>,
    pub off: Vec<u64>,
    pub start: Vec<u64>,
    pub k: Vec<u64>,
    pub ov: Vec<u64>,
    pub sv: Vec<u64>,
    pub inv: Vec<Fp>,
    pub commit_wit: CommitWitnessCols,
}

impl ExfilRun {
    /// One mismatch witness per window plus the `Poseidon2` commitment trace for every secret,
    /// or the first window at which a secret chunk occurs in `outbound`.
    pub fn honest(outbound: &[u8], secrets: &[&[u8]], salts: &[WordSalt]) -> Result<Self, Hop3Error> {
        if secrets.len() != salts.len() {
            return Err(Hop3Error::BadSaltCount);
        }
        let specs: Vec<SecretSpec> = secrets
            .iter()
            .zip(salts)
            .map(|(bs, salt)| SecretSpec { len: bs.len(), commitment: segment_commit(bs, salt) })
            .collect();
        let p = public_cols(outbound, &specs)?;

        let mut sb = vec![0u64; SEC_ROWS];
        let mut slive_u64 = vec![0u64; SEC_ROWS];
        let mut byte_rng_m = vec![0u64; BYTE_RNG_ROWS];
        for (s, bs) in secrets.iter().enumerate() {
            let base = p.sec_base[s];
            for (offset, &b) in bs.iter().enumerate() {
                sb[base + offset] = b as u64;
                slive_u64[base + offset] = 1;
                byte_rng_m[b as usize] += 1;
            }
        }
        let (_, commit_wit) = CommitWitnessCols::build(SEC_ROWS, &sb, &slive_u64, &p.commit_spans, salts)
            .ok_or(Hop3Error::TooManyCommitBlocks)?;

        let mut run = Self {
            outbound: outbound.to_vec(),
            specs,
            sb,
            sec_m: vec![0; SEC_ROWS],
            win_m: vec![0; WIN_ROWS],
            out_m: vec![0; OUT_ROWS],
            byte_rng_m,
            k_rng_m: vec![0; K_RNG_ROWS],
            live: vec![0; WIN_ROWS],
            sid: vec![0; WIN_ROWS],
            off: vec![0; WIN_ROWS],
            start: vec![0; WIN_ROWS],
            k: vec![0; WIN_ROWS],
            ov: vec![0; WIN_ROWS],
            sv: vec![0; WIN_ROWS],
            inv: vec![Fp::ZERO; WIN_ROWS],
            commit_wit,
        };

        for (r, &(s, off, start, len)) in p.windows.iter().enumerate() {
            let bytes = &secrets[s][off..off + len];
            let k = (0..len)
                .find(|&k| outbound[start + k] != bytes[k])
                .ok_or(Hop3Error::Exfiltration { secret: s, at: start })?;
            let (ov, sv) = (outbound[start + k] as u64, bytes[k] as u64);
            run.win_m[r] = 1;
            run.live[r] = 1;
            run.sid[r] = s as u64;
            run.off[r] = off as u64;
            run.start[r] = start as u64;
            run.k[r] = k as u64;
            run.ov[r] = ov;
            run.sv[r] = sv;
            run.inv[r] = (Fp::new(ov) - Fp::new(sv)).inverse();
            run.out_m[start + k] += 1;
            run.sec_m[p.sec_base[s] + off + k] += 1;
            run.k_rng_m[k] += 1;
        }
        Ok(run)
    }

    pub fn witness<'d>(&self, desc: &'d PiopDescriptor) -> Result<Witness<'d>, Hop3Error> {
        let p = public_cols(&self.outbound, &self.specs)?;
        let mut w = Witness::new(desc);
        let fp = |v: &[u64]| v.iter().map(|&x| Fp::new(x)).collect::<Vec<_>>();
        set_public(&p, |t, c, v| w.set(t, c, v)).map_err(Hop3Error::Witness)?;
        let cols: [(&str, &str, Vec<Fp>); 14] = [
            ("sec", "sb", fp(&self.sb)),
            ("sec", "m", fp(&self.sec_m)),
            ("win", "m", fp(&self.win_m)),
            ("out", "m", fp(&self.out_m)),
            ("byte_rng", "m", fp(&self.byte_rng_m)),
            ("k_rng", "m", fp(&self.k_rng_m)),
            ("chk", "live", fp(&self.live)),
            ("chk", "sid", fp(&self.sid)),
            ("chk", "off", fp(&self.off)),
            ("chk", "start", fp(&self.start)),
            ("chk", "k", fp(&self.k)),
            ("chk", "ov", fp(&self.ov)),
            ("chk", "sv", fp(&self.sv)),
            ("chk", "inv", self.inv.clone()),
        ];
        for (t, c, v) in cols {
            w.set(t, c, v).map_err(Hop3Error::Witness)?;
        }
        self.commit_wit.write_witness("sec", &mut w).map_err(Hop3Error::Witness)?;
        Ok(w)
    }
}
