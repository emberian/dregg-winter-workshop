// SPDX-License-Identifier: AGPL-3.0-or-later
//! Durable row custody. The archive of complete batches is never consulted on a read.
use std::fs;
use std::path::Path;
use std::sync::Mutex;

use dsig_binfield::zoda::ZodaProverState;
use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use panzk_zkvm::solana_squared::batch::stripes;
use panzk_zkvm::solana_squared::operator::Step;
use panzk_zkvm::tab::{TabTickFrame, payword_step};

use crate::wire::{BinReader, BinWriter};

#[path = "da_recovery.rs"]
pub mod recovery;

fn put(path: &Path, data: &[u8]) -> Result<(), String> {
    crate::durable::replace(path, &path.with_added_extension("new"), data).map_err(|e| format!("{}: {e}", path.display()))
}

/// Before either signature. Use the exact tree from assembly, including its original row addresses.
pub(crate) fn keep(dir: &Path, h: &Header, walk: &[Step], state: &ZodaProverState, stakes: &[u64], seat: usize) -> Result<(), String> {
    if state.commitment().to_bytes() != h.zoda {
        return Err("row custody for another header".into());
    }
    let (primary, copies) = stripes::assigned(state.plan().encoded_rows(), stakes, seat).ok_or("no stake for this assignment")?;
    let mut w = BinWriter::new();
    w.fixed(&h.to_bytes());
    let walk = crate::core::packed_walk(walk)?;
    if walk.len() > 16 << 20 {
        return Err("handovers too large".into());
    }
    w.bytes(&walk);
    w.u32(primary.len() as u32);
    let packet = stripes::pack(state, primary.chain(copies)).ok_or("unsupported stripe plan")?;
    if !stripes::keeps(&h.zoda, &packet, stakes, seat) {
        return Err("a row does not open under the header".into());
    }
    w.0.extend(packet);
    let path = dir.join(format!("{}.zoda", h.seq));
    let digest = blake3::hash(&w.0);
    w.fixed(digest.as_bytes());
    put(&path, &w.finish())
}

struct File<'a> {
    header: &'a [u8; HEADER_BYTES],
    walk: &'a [u8],
    primary: usize,
    packet: &'a [u8],
}

fn parse(data: &[u8]) -> Option<File<'_>> {
    let (data, digest) = data.split_last_chunk::<32>()?;
    if blake3::hash(data).as_bytes() != digest {
        return None;
    }
    let (header, rest) = data.split_first_chunk()?;
    let mut r = BinReader::new(rest);
    Some(File {
        header,
        walk: r.slice(16 << 20)?,
        primary: r.u32()? as usize,
        packet: r.0,
    })
}

// Largest rate-four X packet (22 word variables), handovers and certificate.
const MAX_REPLY: usize = 160 << 20;

fn framed_certificate(seq: u64, f: &File<'_>, cert: &[u8]) -> bool {
    let Some(body) = cert.strip_prefix(f.header.as_slice()) else {
        return false;
    };
    let mut r = BinReader::new(body);
    Header::from_bytes(f.header).seq == seq
        && crate::core::unpacked(&mut r).is_some_and(|c| {
            r.is_empty()
                && !c.signatures.is_empty()
                && c.signatures.len() <= c.members.len()
                && c.signatures.iter().all(|(i, _)| (*i as usize) < c.members.len())
        })
}

pub(crate) fn intact(dir: &Path, seq: u64) -> bool {
    let Ok(data) = fs::read(dir.join(format!("{seq}.zoda"))) else {
        return false;
    };
    let Some(f) = parse(&data) else { return false };
    fs::read(dir.join(format!("{seq}.zcert"))).is_ok_and(|cert| framed_certificate(seq, &f, &cert))
}

pub(crate) fn kept(dir: &Path, h: &Header, stakes: &[u64], seat: usize) -> bool {
    fs::read(dir.join(format!("{}.zoda", h.seq)))
        .ok()
        .is_some_and(|b| parse(&b).is_some_and(|f| f.header == &h.to_bytes() && stripes::keeps(&h.zoda, f.packet, stakes, seat)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Request {
    All,
    Primary,
    Shadows,
    Sample(Option<u32>),
}

pub(crate) fn request(path: &str, query: Option<&str>) -> Option<(u64, Request)> {
    let (seq, op) = path.strip_prefix("/da/zoda/")?.split_once('/')?;
    let number = seq.parse::<u64>().ok()?;
    if number.to_string() != seq {
        return None;
    }
    Some((
        number,
        match (op, query) {
            ("stripes", None) => Request::All,
            ("stripes", Some("slots=primary")) => Request::Primary,
            ("stripes", Some("slots=shadow")) => Request::Shadows,
            ("sample", None) => Request::Sample(None),
            ("sample", Some(q)) => Request::Sample(Some(q.strip_prefix("row=")?.parse().ok()?)),
            _ => return None,
        },
    ))
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Refused {
    Missing,
    Payment,
    Storage,
}

/// A relay may provision a dedicated allowance in batches/zoda.tab.
/// tab_id | allowance_id | chain_id | max_ticks LE32 | tick LE32 | current preimage (root at tick zero).
/// One process owns the directory. A single atomic replace records the new high water mark and voucher.
fn charge(dir: &Path, ticks: &[u8], count: usize) -> Result<(), Refused> {
    static SERIAL: Mutex<()> = Mutex::new(());
    let _lock = SERIAL.lock().map_err(|_| Refused::Storage)?;
    let path = dir.join("zoda.tab");
    let mut tab = match fs::read(&path) {
        Ok(b) if b.len() == 136 => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && ticks.is_empty() => return Ok(()),
        _ => return Err(Refused::Storage),
    };
    if ticks.len() != count * 108 {
        return Err(Refused::Payment);
    }
    let max = u32::from_le_bytes(tab[96..100].try_into().unwrap());
    for b in ticks.chunks_exact(108) {
        let t = TabTickFrame::from_wire_bytes(b).map_err(|_| Refused::Payment)?;
        let was = u32::from_le_bytes(tab[100..104].try_into().unwrap());
        if t.tab_id != tab[..32]
            || t.allowance_id != tab[32..64]
            || t.tick > max
            || was.checked_add(1) != Some(t.tick)
            || payword_step(&t.tab_id, tab[64..96].try_into().unwrap(), &t.preimage) != tab[104..]
        {
            return Err(Refused::Payment);
        }
        tab[100..104].copy_from_slice(&t.tick.to_le_bytes());
        tab[104..].copy_from_slice(&t.preimage);
    }
    put(&path, &tab).map_err(|_| Refused::Storage)
}

/// A length-prefixed handover walk, header, certificate, then an SSQXROW1 packet.
/// A sample asks for one X opening. It is not the whole two-axis MLE proof.
pub(crate) fn serve(dir: &Path, seq: u64, req: Request, ticks: &[u8]) -> Result<Vec<u8>, Refused> {
    let read = |kind: &str| {
        fs::read(dir.join(format!("{seq}.{kind}"))).map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                Refused::Missing
            } else {
                Refused::Storage
            }
        })
    };
    let (bytes, cert) = (read("zoda")?, read("zcert")?);
    let f = parse(&bytes).ok_or(Refused::Storage)?;
    if !framed_certificate(seq, &f, &cert) {
        return Err(Refused::Storage);
    }
    let (prefix, rows) = stripes::records(f.packet).ok_or(Refused::Storage)?;
    let mut w = BinWriter::new();
    w.bytes(f.walk);
    w.raw(&cert);
    w.0.extend(prefix);
    let mut count = 0;
    for (j, row) in rows.enumerate() {
        if match req {
            Request::All => true,
            Request::Primary => j < f.primary,
            Request::Shadows => j >= f.primary,
            Request::Sample(None) => j == 0,
            Request::Sample(Some(i)) => row[..4] == i.to_le_bytes(),
        } {
            count += 1;
            w.0.extend(row);
        }
    }
    if count == 0 {
        return Err(Refused::Missing);
    }
    if w.0.len() > MAX_REPLY {
        return Err(Refused::Storage);
    }
    charge(dir, ticks, count)?;
    Ok(w.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::samasika::Tip;
    use panzk_zkvm::solana_squared::{
        batch::{Place, publish},
        step::settle::header_of,
    };

    #[test]
    fn durable_stripes_and_meter() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let (zoda, state) = publish(b"public bytes").unwrap();
        let place = Place {
            instance: [3; 32],
            epoch: 0,
            seq: 8,
            inbox_chain: [0; 32],
            tip: Tip::GENESIS,
            trail: [0; 32],
        };
        let h = header_of(&place, 0, &[0; 50], &[1; 50], &[], &[], zoda).unwrap();
        let stakes = [2, 3, 4];
        assert!(keep(&dir.join("missing"), &h, &[], &state, &stakes, 1).is_err());
        assert!(!kept(dir, &h, &stakes, 1));
        keep(dir, &h, &[], &state, &stakes, 1).unwrap();
        assert!(kept(dir, &h, &stakes, 1));
        assert!(!kept(dir, &h, &stakes, 2));
        assert_eq!(serve(dir, 8, Request::All, &[]), Err(Refused::Missing));
        fs::write(dir.join("8.zcert"), h.to_bytes()).unwrap();
        assert_eq!(serve(dir, 8, Request::All, &[]), Err(Refused::Storage));
        let cert = [&h.to_bytes()[..], &[1, 1], &[5; 32], &[0, 0], &[7; 64]].concat();
        fs::write(dir.join("8.zcert"), &cert).unwrap();
        assert!(intact(dir, 8));
        let get = |req| serve(dir, 8, req, &[]).unwrap();
        let count = |b: &[u8]| stripes::records(&b[5 + cert.len()..]).unwrap().1.len();
        assert_eq!(count(&get(Request::All)), count(&get(Request::Primary)) + 1);
        assert_eq!(count(&get(Request::Shadows)), 1);
        assert_eq!(request("/da/zoda/8/sample", Some("row=14")), Some((8, Request::Sample(Some(14)))));
        for path in ["/da/zoda/08/sample", "/da/zoda/8/stripes/x", "/da/zoda/../sample"] {
            assert!(request(path, None).is_none());
        }
        let (tab, allowance, chain) = ([1; 32], [2; 32], [3; 32]);
        let t = TabTickFrame {
            tab_id: tab,
            allowance_id: allowance,
            tick: 1,
            preimage: [4; 32],
        };
        let root = payword_step(&tab, &chain, &t.preimage);
        let config = [&tab[..], &allowance, &chain, &1u32.to_le_bytes(), &0u32.to_le_bytes(), &root].concat();
        fs::write(dir.join("zoda.tab"), &config).unwrap();
        let tick = t.to_wire_bytes();
        let sample = Request::Sample(None);
        assert_eq!(serve(dir, 8, sample, &[]), Err(Refused::Payment));
        assert_eq!(serve(dir, 8, Request::All, &tick), Err(Refused::Payment));
        let path = dir.join("8.zoda");
        let mut bad = fs::read(&path).unwrap();
        *bad.last_mut().unwrap() ^= 1;
        fs::write(&path, bad).unwrap();
        assert!(!kept(dir, &h, &stakes, 1));
        assert_eq!(serve(dir, 8, sample, &tick), Err(Refused::Storage));
        assert_eq!(fs::read(dir.join("zoda.tab")).unwrap(), config);
        keep(dir, &h, &[], &state, &stakes, 1).unwrap();
        assert_eq!(count(&serve(dir, 8, sample, &tick).unwrap()), 1);
        assert_eq!(serve(dir, 8, sample, &tick), Err(Refused::Payment));
    }
}
