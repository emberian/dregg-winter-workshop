// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana as if it were far away: every request reaches it so many milliseconds later. The number is in a file and is read at each request, so whoever runs a rehearsal changes it while the network
//! goes on. `cut` in place of a number breaks every connection.

use std::io::{Read as _, Write as _};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

/// What the file says: `None` for a line that is cut. One that cannot be read says nothing, and costs nobody time.
fn wait(ms: &Path) -> Option<Duration> {
    let text = std::fs::read_to_string(ms).unwrap_or_default();
    if text.trim() == "cut" { None } else { Some(Duration::from_millis(text.trim().parse().unwrap_or(0))) }
}

pub fn run(bind_addr: &str, to: &str, ms: &Path) -> Result<(), String> {
    let l = TcpListener::bind(bind_addr).map_err(|e| format!("{bind_addr}: {e}"))?;
    eprintln!("Solana at {to}, on {bind_addr}");
    serve(&l, to, ms);
    Ok(())
}

pub(super) fn serve(l: &TcpListener, to: &str, ms: &Path) {
    for s in l.incoming().flatten() {
        let (to, ms) = (to.to_string(), ms.to_path_buf());
        std::thread::spawn(move || drop(pass(s, &to, &ms)));
    }
}

fn pass(mut here: TcpStream, to: &str, ms: &Path) -> std::io::Result<()> {
    let mut there = TcpStream::connect(to)?;
    here.set_nodelay(true)?;
    there.set_nodelay(true)?;
    // A request may come in many pieces, and waits once.
    let answered = Arc::new(AtomicBool::new(true));
    let (mut from, mut back, said) = (there.try_clone()?, here.try_clone()?, answered.clone());
    std::thread::spawn(move || {
        let mut some = vec![0; 1 << 16];
        while let Ok(n @ 1..) = from.read(&mut some) {
            said.store(true, Ordering::SeqCst);
            if back.write_all(&some[..n]).is_err() {
                break;
            }
        }
        let _ = back.shutdown(Shutdown::Both);
    });
    let mut some = vec![0; 1 << 16];
    while let Ok(n @ 1..) = here.read(&mut some) {
        if answered.swap(false, Ordering::SeqCst) {
            match wait(ms) {
                Some(d) => std::thread::sleep(d),
                None => break,
            }
        }
        there.write_all(&some[..n])?;
    }
    there.shutdown(Shutdown::Both)
}
