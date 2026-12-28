// SPDX-License-Identifier: AGPL-3.0-or-later
//! `check-name-receipt HEADER RECEIPT`: what a receipt of a look-up shows under a batch's header. It opens the two files and no connection.
//!
//! HEADER is the header's bytes, as they are or in hex (`header_hex` of `GET /light/batch/<number>`). That Solana settled a batch with this header is yours to see: the vault has the
//! state printed here while the batch is its last, and the transaction that settled the batch has it always.

use std::process::ExitCode;

use dsig_solana_wire::bridge_vault::HEADER_BYTES;
use oblivious_naming::NamingError;
use oblivious_naming::receipt::{Answer, Named, Receipt};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn header(b: &[u8]) -> Option<[u8; HEADER_BYTES]> {
    if let Ok(h) = b.try_into() {
        return Some(h);
    }
    let s = std::str::from_utf8(b).ok()?.trim().as_bytes();
    let digit = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    let l: Vec<u8> = s.chunks(2).map(|p| Some(digit(p[0])? << 4 | digit(*p.get(1)?)?)).collect::<Option<_>>()?;
    l.try_into().ok()
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [h, r] = &args[..] else { return Err("usage: check-name-receipt HEADER RECEIPT".into()) };
    let read = |p: &std::ffi::OsString| std::fs::read(p).map_err(|e| format!("{}: {e}", p.to_string_lossy()));
    let header = header(&read(h)?).ok_or(format!("a header has {HEADER_BYTES} bytes"))?;
    let r = Receipt::from_bytes(&read(r)?).map_err(|_| "not a receipt of a look-up")?;
    let c = r.check(&header).map_err(|e| match e {
        NamingError::PirDecodeFailed(why) => format!("refused: {why}"),
        e => format!("refused: {e:?}"),
    })?;
    let mut name = match &r.named {
        Named::Key { key, .. } => format!("the key {}", hex(key)),
        Named::Own { owner, path } => format!("@{}/{path}", hex(owner)),
        Named::Handle { handle, .. } => format!("@{handle}"),
        Named::Web { origin, handle, .. } => format!("web:{origin}/{handle}"),
    };
    for s in r.path.iter().chain((!r.slot.is_empty()).then_some(&r.slot)) {
        name += &format!("/{s}");
    }
    println!("instance  {}\nbatch     {}\nheader    {}\nstate     {}\nname      {name}", hex(&r.instance), c.batch, hex(&c.header), hex(&c.state));
    match &c.answer {
        Answer::Record { place, slot } => {
            println!("owner     {}\nrecord    {}, until slot {}", hex(&place.owner), place.seq, place.expiry);
            match slot {
                Some((s, allowed)) => println!("slot      {s:?}\nallowed   {allowed:#018x}"),
                None if r.slot.is_empty() => println!("slots     {:?}\nallowed   {:#018x}", place.record.slots, place.authority),
                None => println!("slot      none that this path leads to"),
            }
        }
        Answer::Ended(s) => println!("nobody    the path ends at step {}: {:?}", s.at, s.why),
        Answer::Entry(Some(e)) => println!("owner     {}\nrecord    {}, until slot {}, sealed as {}", hex(&e.owner), e.seq, e.expiry, hex(&e.sealed)),
        Answer::Entry(None) => println!("nobody    no entry has this key"),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
