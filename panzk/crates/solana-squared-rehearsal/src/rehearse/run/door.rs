// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a proxy does that ends TLS before a front: it says in `X-Forwarded-For` who asks. Each person of a rehearsal has a door of their own, and with it an address of their own, so the front's limits
//! hold for each of them as they do for visitors.

use std::io::{Read as _, Write as _};
use std::net::{Ipv4Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

pub struct Door {
    pub at: SocketAddr,
    closed: Arc<AtomicBool>,
}

impl Door {
    pub fn open(l: TcpListener, front: &str, from: Ipv4Addr) -> Result<Door, String> {
        let (at, closed, front) = (l.local_addr().map_err(|e| e.to_string())?, Arc::new(AtomicBool::new(false)), front.to_string());
        let shut = closed.clone();
        std::thread::spawn(move || {
            for s in l.incoming().flatten() {
                if shut.load(Ordering::SeqCst) {
                    break;
                }
                let front = front.clone();
                std::thread::spawn(move || drop(pass(s, &front, from)));
            }
        });
        Ok(Door { at, closed })
    }
}

impl Drop for Door {
    fn drop(&mut self) {
        self.closed.store(true, Ordering::SeqCst);
        // It waits for somebody to come.
        let _ = TcpStream::connect(self.at);
    }
}

/// The longest head of a request.
const HEAD: usize = 1 << 16;

/// One request, and its answer: a connection for each, so that every head is seen here.
fn pass(mut here: TcpStream, front: &str, from: Ipv4Addr) -> std::io::Result<()> {
    let (mut got, mut some) = (Vec::new(), [0; 1 << 14]);
    let end = loop {
        if let Some(i) = got.windows(4).position(|w| w == b"\r\n\r\n") {
            break i;
        }
        match here.read(&mut some)? {
            0 => return Ok(()),
            n => got.extend_from_slice(&some[..n]),
        }
        if got.len() > HEAD {
            return Ok(());
        }
    };
    let mut there = TcpStream::connect(front)?;
    let head = String::from_utf8_lossy(&got[..end]).into_owned();
    let kept = head.split("\r\n").filter(|l| !["connection:", "x-forwarded-for:"].iter().any(|h| l.to_ascii_lowercase().starts_with(h))).collect::<Vec<_>>().join("\r\n");
    there.write_all(format!("{kept}\r\nX-Forwarded-For: {from}\r\nConnection: close\r\n\r\n").as_bytes())?;
    there.write_all(&got[end + 4..])?;
    let (mut from, mut to) = (here.try_clone()?, there.try_clone()?);
    std::thread::spawn(move || {
        let _ = std::io::copy(&mut from, &mut to);
        let _ = to.shutdown(Shutdown::Write);
    });
    std::io::copy(&mut there, &mut here)?;
    here.shutdown(Shutdown::Both)
}
