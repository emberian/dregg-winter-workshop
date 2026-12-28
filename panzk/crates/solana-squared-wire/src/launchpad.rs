// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paths shared by the node and edge forwarder.
pub const VENUES: &str = "/v1/launchpad/venues";
pub const CREATE: &str = "/v1/launchpad/create";
pub const OPEN: &str = "/v1/launchpad/session-open";
pub const CLOSE: &str = "/v1/launchpad/session-close";
/// Moves nothing: the state after a trade, for the wallet that signs it.
pub const PREPARE: &str = "/v1/launchpad/prepare";
pub const TRADE: &str = "/v1/launchpad/trade";
pub const REDEEM: &str = "/v1/launchpad/redeem";
pub const RELEASE: &str = "/v1/launchpad/release";

pub fn valid_symbol(s: &str) -> bool {
    (2..=10).contains(&s.len())
        && s.as_bytes()[0].is_ascii_uppercase()
        && s.bytes().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
}
