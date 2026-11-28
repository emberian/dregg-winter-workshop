//! Hop 3: `□ ¬ exfiltrate` over the outbound request, through the `zkstripe_exfil` descriptor.
//!
//! The guarded secrets are the bearer credential the notary injects and every redacted span of
//! the Hop-1 response. Each secret is cut into [`CHUNK`]-byte chunks at offsets `0, 8, 16, ...`
//! plus one chunk ending at the last byte, so any run of `2 * CHUNK - 1 = 15` consecutive secret
//! bytes contains a whole chunk (a secret shorter than [`CHUNK`] is one chunk: only its full
//! occurrence is caught). The verifier enumerates every window `(chunk, start)` over the public
//! outbound bytes; `zkstripeExfil_sound` says that a satisfying witness exhibits, for every
//! enumerated window, an offset where the outbound byte differs from the committed chunk byte,
//! and the `window_degree` pin forbids leaving any window out. The verifier learns the secret
//! lengths, never their bytes.

use dsig_field::Fp;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, WitnessError};

pub const CHUNK: usize = 8;
pub const OUT_ROWS: usize = 1 << 9;
pub const SEC_ROWS: usize = 1 << 8;
pub const WIN_ROWS: usize = 1 << 13;
/// `sid` of padding rows: no chunk has it.
const PAD_SID: u64 = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hop3Error {
    OutboundTooLong { len: usize },
    EmptySecret,
    TooManySecretBytes { bytes: usize },
    TooManyWindows { windows: usize },
    /// A chunk of secret `secret` occurs in the outbound bytes at `at`.
    Exfiltration { secret: usize, at: usize },
    Witness(WitnessError),
}

/// One chunk: `(secret index, offset in the secret, length)`.
pub type Chunk = (usize, usize, usize);

/// The chunks of secrets of the given lengths.
pub fn chunk_layout(lengths: &[usize]) -> Result<Vec<Chunk>, Hop3Error> {
    let mut out = Vec::new();
    for (s, &len) in lengths.iter().enumerate() {
        if len == 0 {
            return Err(Hop3Error::EmptySecret);
        }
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
    let bytes: usize = out.iter().map(|c| c.2).sum();
    if bytes > SEC_ROWS {
        return Err(Hop3Error::TooManySecretBytes { bytes });
    }
    Ok(out)
}

/// The enumerated windows `(chunk id, start)`.
pub fn windows(chunks: &[Chunk], out_len: usize) -> Result<Vec<(usize, usize)>, Hop3Error> {
    if out_len > OUT_ROWS {
        return Err(Hop3Error::OutboundTooLong { len: out_len });
    }
    let w: Vec<(usize, usize)> = chunks
        .iter()
        .enumerate()
        .flat_map(|(c, &(_, _, len))| (0..(out_len + 1).saturating_sub(len)).map(move |start| (c, start)))
        .collect();
    if w.len() > WIN_ROWS {
        return Err(Hop3Error::TooManyWindows { windows: w.len() });
    }
    Ok(w)
}

/// The public columns: `out` bytes, chunk addresses, window enumeration.
struct PublicCols {
    ob: Vec<Fp>,
    sid: Vec<Fp>,
    koff: Vec<Fp>,
    slive: Vec<Fp>,
    wsid: Vec<Fp>,
    wstart: Vec<Fp>,
    wlive: Vec<Fp>,
    /// `(chunk id, koff)` of each live `sec` row, in row order.
    sec_rows: Vec<(usize, usize)>,
    windows: Vec<(usize, usize)>,
}

fn public_cols(outbound: &[u8], lengths: &[usize]) -> Result<(PublicCols, Vec<Chunk>), Hop3Error> {
    let chunks = chunk_layout(lengths)?;
    let windows = windows(&chunks, outbound.len())?;
    let mut ob = vec![Fp::ZERO; OUT_ROWS];
    for (i, &b) in outbound.iter().enumerate() {
        ob[i] = Fp::new(b as u64);
    }
    let (mut sid, mut koff, mut slive) = (vec![Fp::new(PAD_SID); SEC_ROWS], vec![Fp::ZERO; SEC_ROWS], vec![Fp::ZERO; SEC_ROWS]);
    let mut sec_rows = Vec::new();
    for (c, &(_, _, len)) in chunks.iter().enumerate() {
        for k in 0..len {
            let r = sec_rows.len();
            sid[r] = Fp::new(c as u64);
            koff[r] = Fp::new(k as u64);
            slive[r] = Fp::ONE;
            sec_rows.push((c, k));
        }
    }
    let (mut wsid, mut wstart, mut wlive) = (vec![Fp::new(PAD_SID); WIN_ROWS], vec![Fp::ZERO; WIN_ROWS], vec![Fp::ZERO; WIN_ROWS]);
    for (r, &(c, start)) in windows.iter().enumerate() {
        wsid[r] = Fp::new(c as u64);
        wstart[r] = Fp::new(start as u64);
        wlive[r] = Fp::ONE;
    }
    Ok((PublicCols { ob, sid, koff, slive, wsid, wstart, wlive, sec_rows, windows }, chunks))
}

fn set_public(p: &PublicCols, mut set: impl FnMut(&str, &str, Vec<Fp>) -> Result<(), WitnessError>) -> Result<(), WitnessError> {
    set("out", "ob", p.ob.clone())?;
    set("sec", "sid", p.sid.clone())?;
    set("sec", "koff", p.koff.clone())?;
    set("sec", "slive", p.slive.clone())?;
    set("win", "wsid", p.wsid.clone())?;
    set("win", "wstart", p.wstart.clone())?;
    set("win", "wlive", p.wlive.clone())
}

/// The verifier's public inputs: outbound bytes and secret lengths.
pub fn public_inputs<'d>(desc: &'d PiopDescriptor, outbound: &[u8], lengths: &[usize]) -> Result<PublicInputs<'d>, Hop3Error> {
    let (p, _) = public_cols(outbound, lengths)?;
    let mut pi = PublicInputs::new(desc);
    set_public(&p, |t, c, v| pi.set(t, c, v)).map_err(Hop3Error::Witness)?;
    Ok(pi)
}

/// Committed columns. Public so that refutation tests can forge them; only [`ExfilRun::honest`]
/// guarantees a satisfying assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExfilRun {
    pub outbound: Vec<u8>,
    pub lengths: Vec<usize>,
    pub sb: Vec<u64>,
    pub sec_m: Vec<u64>,
    pub win_m: Vec<u64>,
    pub out_m: Vec<u64>,
    pub live: Vec<u64>,
    pub sid: Vec<u64>,
    pub start: Vec<u64>,
    pub k: Vec<u64>,
    pub ov: Vec<u64>,
    pub sv: Vec<u64>,
    pub inv: Vec<Fp>,
}

impl ExfilRun {
    /// One mismatch witness per window, or the first window at which a chunk occurs.
    pub fn honest(outbound: &[u8], secrets: &[&[u8]]) -> Result<Self, Hop3Error> {
        let lengths: Vec<usize> = secrets.iter().map(|s| s.len()).collect();
        let (p, chunks) = public_cols(outbound, &lengths)?;
        let chunk_bytes = |c: usize| {
            let (s, off, len) = chunks[c];
            &secrets[s][off..off + len]
        };
        let mut run = Self {
            outbound: outbound.to_vec(),
            lengths,
            sb: vec![0; SEC_ROWS],
            sec_m: vec![0; SEC_ROWS],
            win_m: vec![0; WIN_ROWS],
            out_m: vec![0; OUT_ROWS],
            live: vec![0; WIN_ROWS],
            sid: vec![0; WIN_ROWS],
            start: vec![0; WIN_ROWS],
            k: vec![0; WIN_ROWS],
            ov: vec![0; WIN_ROWS],
            sv: vec![0; WIN_ROWS],
            inv: vec![Fp::ZERO; WIN_ROWS],
        };
        for (r, &(c, k)) in p.sec_rows.iter().enumerate() {
            run.sb[r] = chunk_bytes(c)[k] as u64;
        }
        // `sec` rows are laid out chunk after chunk: chunk `c` starts at `base[c]`.
        let base: Vec<usize> = chunks.iter().scan(0, |acc, &(_, _, len)| {
            let b = *acc;
            *acc += len;
            Some(b)
        }).collect();
        for (r, &(c, start)) in p.windows.iter().enumerate() {
            let bytes = chunk_bytes(c);
            let k = (0..bytes.len())
                .find(|&k| outbound[start + k] != bytes[k])
                .ok_or(Hop3Error::Exfiltration { secret: chunks[c].0, at: start })?;
            let (ov, sv) = (outbound[start + k] as u64, bytes[k] as u64);
            run.win_m[r] = 1;
            run.live[r] = 1;
            run.sid[r] = c as u64;
            run.start[r] = start as u64;
            run.k[r] = k as u64;
            run.ov[r] = ov;
            run.sv[r] = sv;
            run.inv[r] = (Fp::new(ov) - Fp::new(sv)).inverse();
            run.out_m[start + k] += 1;
            run.sec_m[base[c] + k] += 1;
        }
        Ok(run)
    }

    pub fn witness<'d>(&self, desc: &'d PiopDescriptor) -> Result<Witness<'d>, Hop3Error> {
        let (p, _) = public_cols(&self.outbound, &self.lengths)?;
        let mut w = Witness::new(desc);
        let fp = |v: &[u64]| v.iter().map(|&x| Fp::new(x)).collect::<Vec<_>>();
        set_public(&p, |t, c, v| w.set(t, c, v)).map_err(Hop3Error::Witness)?;
        let cols: [(&str, &str, Vec<Fp>); 11] = [
            ("sec", "sb", fp(&self.sb)),
            ("sec", "m", fp(&self.sec_m)),
            ("win", "m", fp(&self.win_m)),
            ("out", "m", fp(&self.out_m)),
            ("chk", "live", fp(&self.live)),
            ("chk", "sid", fp(&self.sid)),
            ("chk", "start", fp(&self.start)),
            ("chk", "k", fp(&self.k)),
            ("chk", "ov", fp(&self.ov)),
            ("chk", "sv", fp(&self.sv)),
            ("chk", "inv", self.inv.clone()),
        ];
        for (t, c, v) in cols {
            w.set(t, c, v).map_err(Hop3Error::Witness)?;
        }
        Ok(w)
    }
}
