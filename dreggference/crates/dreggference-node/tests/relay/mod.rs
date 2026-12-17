// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reach through number 0's public iroh relays, the path a buyer on the
//! public internet takes to an operator with no public address. Endpoints
//! configured with [`reach`] have no UDP socket at all: whatever they
//! exchange crosses a relay on the internet, so these tests need outbound
//! HTTPS.

/// `DREGG_REACH` for an endpoint that only a relay can reach.
pub fn reach() -> String {
    serde_json::json!({ "relays": "n0", "relay_only": true }).to_string()
}

/// A route names its endpoint and relays, and no network address.
pub fn relay_only(route: &str) {
    let (id, relays) = route
        .strip_prefix("iroh://")
        .and_then(|r| r.split_once("?relay=https://"))
        .unwrap_or_else(|| panic!("expected a relayed route, got {route}"));
    assert!(!id.contains('@') && !relays.is_empty(), "{route}");
}
