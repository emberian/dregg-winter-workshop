// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The paid journey of `fi_journey.rs`, with every endpoint reachable only
//! through a relay.
//!
//! Each role and each buyer command is its own process, as in `fi_journey`,
//! and each reads `DREGG_REACH` from the environment this test sets:
//! number 0's public relays with `relay_only`, so no endpoint has a UDP
//! socket. The funding peer, the operator and the payout host publish
//! routes that name only their endpoint ID and relay; the operator reaches
//! the funding peer, the buyer reaches the operator, and the operator
//! reaches the payout host through those relays alone. The buyer funds a
//! lease, buys and verifies a token, the worker withdraws and the buyer
//! recovers its change, with the same amounts as the direct run.
#![cfg(unix)]

#[path = "fi_journey.rs"]
mod fi_journey;
#[path = "relay/mod.rs"]
mod relay;

#[test]
fn funded_purchase_settles_with_every_endpoint_behind_a_relay() {
    // This test binary runs only this test when filtered to it; the
    // variable is inherited by every process the journey starts.
    std::env::set_var("DREGG_REACH", relay::reach());
    fi_journey::funded_signed_replay_purchase_settles_on_the_local_stack();
}
