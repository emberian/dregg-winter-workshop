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
const MAX_PER_PEER: usize = 4;
/// Slots relays cannot take, so a direct peer can always reach the worker.
const DIRECT_RESERVE: usize = 8;
/// Idle guard for persistent `Keep-Alive` and `DRGBIN01` pooled sessions. Activity is stamped
/// after every complete frame, so a long-lived active session is never cut off mid-request.
const MAX_CONN_IDLE: Duration = Duration::from_secs(600);

/// Direct peers share one budget across an IPv4 /24 or IPv6 /64, rather than one budget per
/// address (an IPv6 /64 otherwise gives one attacker an unbounded supply of apparent peers).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PeerGroup {
    V4(u32),
    V6(u128),
}

impl PeerGroup {
    fn of(peer: IpAddr) -> Self {
        match peer {
            IpAddr::V4(ip) => Self::V4(u32::from(ip) & 0xffff_ff00),
            IpAddr::V6(ip) => Self::V6(u128::from(ip) & (u128::MAX << 64)),
        }
    }
}

struct Pending {
    peer: PeerGroup,
    relay: bool,
    socket: TcpStream,
    last_activity: Instant,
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

impl Permit {
    /// Mark a complete frame as activity for idle expiry.
    pub(crate) fn touch(&self) {
        let mut pending = self.slots.pending.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(entry) = pending
            .iter_mut()
            .find(|entry| std::sync::Arc::ptr_eq(&entry.ticket, &self.ticket))
        {
            entry.last_activity = Instant::now();
        }
    }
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
        let peer = PeerGroup::of(peer);
        let mut pending = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        pending.retain(|entry| {
            if entry.last_activity.elapsed() < MAX_CONN_IDLE {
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
            last_activity: Instant::now(),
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::{Ipv4Addr, Ipv6Addr, TcpListener};

    #[test]
    fn fifth_idle_connection_from_one_subnet_is_refused() {
        let slots = Box::leak(Box::new(ConnectionSlots {
            pending: Mutex::new(Vec::new()),
            relays: Mutex::new(Vec::new()),
        }));
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let addr = listener.local_addr().unwrap();
        let mut permits = Vec::new();
        for host in 1..=4 {
            let client = TcpStream::connect(addr).unwrap();
            let (server, _) = listener.accept().unwrap();
            permits.push((
                slots
                    .acquire(IpAddr::V4(Ipv4Addr::new(192, 0, 2, host)), &server)
                    .expect("first four connections from a /24 are admitted"),
                client,
                server,
            ));
        }
        let client = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        assert!(
            slots
                .acquire(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 99)), &server)
                .is_none(),
            "the same /24 must not occupy the whole worker pool"
        );
        assert!(
            slots
                .acquire(IpAddr::V4(Ipv4Addr::new(192, 0, 3, 1)), &server)
                .is_some(),
            "one exhausted /24 must not consume another subnet's budget"
        );
        drop((client, server, permits));
    }

    #[test]
    fn direct_peer_groups_cover_whole_subnets() {
        let a = PeerGroup::of(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)));
        let b = PeerGroup::of(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 254)));
        let other = PeerGroup::of(IpAddr::V4(Ipv4Addr::new(192, 0, 3, 1)));
        assert_eq!(a, b);
        assert_ne!(a, other);

        let a = PeerGroup::of(IpAddr::V6("2001:db8::1".parse::<Ipv6Addr>().unwrap()));
        let b = PeerGroup::of(IpAddr::V6(
            "2001:db8::ffff:ffff:ffff:ffff".parse::<Ipv6Addr>().unwrap(),
        ));
        let other = PeerGroup::of(IpAddr::V6("2001:db8:0:1::1".parse::<Ipv6Addr>().unwrap()));
        assert_eq!(a, b);
        assert_ne!(a, other);
    }
}
