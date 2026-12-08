// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One custodian of a 3-host deployment.
//!
//! Each custodian runs in its own process on its own host and holds only its own [`Party`]: its shares of every
//! activation and secret weight, its pair seeds, its MAC key parts and its spline keys. The only path to the other
//! two custodians and to the client is the authenticated, encrypted [`dark_3pc_core::net::tcp`] mesh, so nothing is
//! shared in memory and every byte that crosses between custodians is counted in the same [`StageStat`]s as the
//! in-process mesh.
//!
//! [`CustodianHost::run`] connects the mesh, agrees the pair seeds over it (commit, then open: neither member of a
//! pair chooses the seed), arms the correlation source and runs the caller's protocol. A failed handshake, a forged,
//! replayed or reordered frame, a silent peer, a malformed message or a failed MAC check comes back as `Err`; when
//! that happens this process drops its links, so the other two custodians abort too, before anything is opened to the
//! client.
//!
//! [`StageStat`]: dark_3pc_core::net::StageStat

use crate::provision::Correlations;
use dark_3pc_core::mpc::Party;
use dark_3pc_core::net::tcp::{TcpEndpoint, SEATS};
use dark_3pc_core::net::{run_wire_session, urandom32, Link};
use std::net::{SocketAddr, TcpListener};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub use dark_3pc_core::net::tcp::{Roster, RosterError, SeatPublic, SeatSecret, CLIENT_SEAT, CUSTODIANS, MINER_SEAT};

/// Where the custodian's pair seeds and private seed come from.
#[derive(Clone)]
pub enum PartySeeds {
    /// Agreed over the mesh ([`dark_3pc_core::net::Mesh::pair_seeds`]); private seed from `/dev/urandom`.
    Agreed,
    /// Given (reproducible runs: the same seeds give the same transcript on any transport).
    Fixed { pair: [[u8; 32]; 3], own: [u8; 32] },
}

/// One custodian's endpoint, its listener (custodians 0 and 1 accept the higher seats) and the dial addresses of
/// the other seats.
pub struct CustodianHost {
    pub endpoint: TcpEndpoint,
    pub listener: Option<TcpListener>,
    pub addrs: [Option<SocketAddr>; SEATS],
    /// Connect to the miner seat as well (Mode B).
    pub miner: bool,
}

fn panic_text(p: Box<dyn std::any::Any + Send>) -> String {
    p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_else(|| "custodian aborted".into())
}

impl CustodianHost {
    /// Connect, set up the [`Party`], arm `correlations` and run `f`. The party (and with it every link) is dropped
    /// before this returns, on success and on abort alike.
    pub fn run<T>(self, seeds: PartySeeds, correlations: Correlations, f: impl FnOnce(&mut Party) -> T) -> Result<T, String> {
        let id = self.endpoint.seat;
        let mut mesh = self.endpoint.start_mesh(self.listener.as_ref(), &self.addrs, self.miner).map_err(|e| format!("custodian {id}: mesh setup: {e}"))?;
        let (pair, own) = match seeds {
            PartySeeds::Fixed { pair, own } => (pair, own),
            PartySeeds::Agreed => {
                let pair = run_wire_session(|| mesh.pair_seeds())?;
                (pair, urandom32())
            }
        };
        let mut p = Party::new(mesh, pair, own);
        correlations.arm(&mut p)?;
        match catch_unwind(AssertUnwindSafe(|| run_wire_session(|| Ok(f(&mut p))))) {
            Ok(r) => r,
            Err(payload) => Err(format!("custodian {id}: {}", panic_text(payload))),
        }
    }
}

/// Client side: accept the three custodians' authenticated links on `listener`, indexed by custodian.
pub fn accept_custodians(endpoint: &TcpEndpoint, listener: &TcpListener) -> Result<Vec<Link>, String> {
    endpoint.accept_custodians(listener).map_err(|e| format!("client: custodian links: {e}"))
}
