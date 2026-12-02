// SPDX-License-Identifier: Apache-2.0 OR MIT
use std::net::{IpAddr, Shutdown, TcpStream};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub(crate) static HTTP_REQUESTS: ConnectionSlots = ConnectionSlots(Mutex::new(Vec::new()));
pub(crate) static NOISE_HANDSHAKES: ConnectionSlots = ConnectionSlots(Mutex::new(Vec::new()));

struct Pending {
    peer: IpAddr,
    socket: TcpStream,
    started: Instant,
    ticket: std::sync::Arc<()>,
}

/// Shared across listeners so opening more jobs does not enlarge the worker limit.
pub(crate) struct ConnectionSlots(Mutex<Vec<Pending>>);

pub(crate) struct Permit {
    slots: &'static ConnectionSlots,
    ticket: std::sync::Arc<()>,
}

impl ConnectionSlots {
    pub fn acquire(&'static self, peer: IpAddr, stream: &TcpStream) -> Option<Permit> {
        let mut pending = self.0.lock().ok()?;
        pending.retain(|entry| {
            if entry.started.elapsed() < Duration::from_secs(10) {
                return true;
            }
            let _ = entry.socket.shutdown(Shutdown::Both);
            false
        });
        if pending.len() >= 16 || pending.iter().filter(|entry| entry.peer == peer).count() >= 4 {
            return None;
        }
        let ticket = std::sync::Arc::new(());
        pending.push(Pending {
            peer,
            socket: stream.try_clone().ok()?,
            started: Instant::now(),
            ticket: ticket.clone(),
        });
        Some(Permit {
            slots: self,
            ticket,
        })
    }
}

impl Drop for Permit {
    fn drop(&mut self) {
        self.slots
            .0
            .lock()
            .unwrap()
            .retain(|entry| !std::sync::Arc::ptr_eq(&entry.ticket, &self.ticket));
    }
}
