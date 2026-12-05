// SPDX-License-Identifier: Apache-2.0 OR MIT
use std::net::{IpAddr, Shutdown, TcpStream};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub(crate) static HTTP_REQUESTS: ConnectionSlots = ConnectionSlots(Mutex::new(Vec::new()));

const MAX_ACTIVE_CONNS: usize = 64;
const MAX_PER_PEER: usize = 16;
/// Idle/lifetime guard for persistent `Keep-Alive` and `DRGBIN01` pooled sessions.
const MAX_CONN_LIFETIME: Duration = Duration::from_secs(600);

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
            if entry.started.elapsed() < MAX_CONN_LIFETIME {
                return true;
            }
            let _ = entry.socket.shutdown(Shutdown::Both);
            false
        });
        if pending.len() >= MAX_ACTIVE_CONNS
            || pending.iter().filter(|entry| entry.peer == peer).count() >= MAX_PER_PEER
        {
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
