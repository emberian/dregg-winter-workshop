// SPDX-License-Identifier: Apache-2.0 OR MIT
use std::net::{IpAddr, Shutdown, TcpStream};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub(crate) static HTTP_REQUESTS: ConnectionSlots = ConnectionSlots {
    pending: Mutex::new(Vec::new()),
    relays: Mutex::new(Vec::new()),
};

const MAX_ACTIVE_CONNS: usize = 64;
/// Connections one directly connected address may hold. A relay (an onion exit, a local proxy)
/// carries many clients on one address and is not held to it: its clients are bounded per
/// escrow by the worker instead.
const MAX_PER_PEER: usize = 16;
/// Slots relays cannot take, so a direct peer can always reach the worker.
const DIRECT_RESERVE: usize = 8;
/// Idle/lifetime guard for persistent `Keep-Alive` and `DRGBIN01` pooled sessions.
const MAX_CONN_LIFETIME: Duration = Duration::from_secs(600);

struct Pending {
    peer: IpAddr,
    relay: bool,
    socket: TcpStream,
    started: Instant,
    ticket: std::sync::Arc<()>,
}

/// Shared across listeners so opening more jobs does not enlarge the worker limit.
pub(crate) struct ConnectionSlots {
    pending: Mutex<Vec<Pending>>,
    /// Addresses of trusted relays, besides loopback.
    relays: Mutex<Vec<IpAddr>>,
}

pub(crate) struct Permit {
    slots: &'static ConnectionSlots,
    ticket: std::sync::Arc<()>,
}

impl ConnectionSlots {
    /// Treat `relay` as an address many clients share.
    pub fn trust_relay(&self, relay: IpAddr) {
        let mut relays = self.relays.lock().unwrap_or_else(|e| e.into_inner());
        if !relays.contains(&relay) {
            relays.push(relay);
        }
    }

    fn is_relay(&self, peer: &IpAddr) -> bool {
        peer.is_loopback()
            || self
                .relays
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains(peer)
    }

    pub fn acquire(&'static self, peer: IpAddr, stream: &TcpStream) -> Option<Permit> {
        let relay = self.is_relay(&peer);
        let mut pending = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        pending.retain(|entry| {
            if entry.started.elapsed() < MAX_CONN_LIFETIME {
                return true;
            }
            let _ = entry.socket.shutdown(Shutdown::Both);
            false
        });
        let class_full = if relay {
            pending.iter().filter(|entry| entry.relay).count() >= MAX_ACTIVE_CONNS - DIRECT_RESERVE
        } else {
            pending.iter().filter(|entry| entry.peer == peer).count() >= MAX_PER_PEER
        };
        if pending.len() >= MAX_ACTIVE_CONNS || class_full {
            return None;
        }
        let ticket = std::sync::Arc::new(());
        pending.push(Pending {
            peer,
            relay,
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
            .pending
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .retain(|entry| !std::sync::Arc::ptr_eq(&entry.ticket, &self.ticket));
    }
}
