// SPDX-License-Identifier: AGPL-3.0-or-later
//! The contiguous ports advertised to child processes by localnet and rehearsal.

use std::sync::Mutex;

/// The first of `each` ports with nobody on them, in one of `blocks` blocks from `from` on. They are this process's until it ends: it listens on the last one, which nobody else is to use, and by that every
/// other process that looks for ports, and every other network of this one, goes on to the next block. A network binds its ports a while after they were looked at, and lets go of some while a node is away.
pub(super) fn block(from: u16, blocks: u16, each: u16, on: &[&str]) -> u16 {
    static HELD: Mutex<Vec<std::net::TcpListener>> = Mutex::new(vec![]);
    let bind = |a: &str, p: u16| std::net::TcpListener::bind((a, p)).ok();
    // Sandboxed peers can have identical process IDs. Start from a kernel
    // allocation, but keep the advertised block below ephemeral client ports.
    let first = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port() % blocks;
    let (base, guard) = (0..blocks)
        .map(|i| from + (first + i) % blocks * each)
        // Whoever has the last port looks at the others: two that look at one block at once would each see the other's look.
        .find_map(|b| bind(on[0], b + each - 1).filter(|_| (0..each - 1).all(|i| on.iter().all(|a| bind(a, b + i).is_some()))).map(|g| (b, g)))
        .expect("free ports for a network");
    HELD.lock().unwrap_or_else(|e| e.into_inner()).push(guard);
    base
}

/// The ports of a network on this machine, of which the last are its relays'. They end below those that Linux gives to outgoing connections.
pub(super) fn free_ports() -> u16 {
    block(20_000, 125, 96, &["127.0.0.1"])
}
