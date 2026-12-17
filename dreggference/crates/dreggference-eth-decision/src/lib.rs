//! The Ethereum sync-committee admission decision, `Scalar.observed64` in
//! dreggference/lean/Dreggference/Finality/Scalar.lean, compiled from Lean's
//! C output by build.rs for the host, for wasm32 and for SBF. There is no
//! Rust copy of the decision. `observed64_eq_zero_iff` there states what a
//! zero result means.
#![no_std]

unsafe extern "C" {
    fn dww_eth_observed(
        window: u64,
        fork_slot: u64,
        anchor: u64,
        observed: u64,
        previous: u64,
        stage: u8,
        signature: u64,
        attested: u64,
        finalized: u64,
        count: u64,
        fork: u8,
        finality: u8,
        attestation: u8,
        bls: u8,
        shape: u8,
    ) -> u8;
}

/// The receiver's clock: the trust window past the installed head and the
/// first slot of the signing fork.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Clock {
    pub window: u64,
    pub fork_slot: u64,
}

/// One update's slots and participant count. `stage` is 0 for an update in
/// the anchor's period, 1 for the handoff that opens the next committee and
/// 2 for the update the next committee signed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Observation {
    pub previous: u64,
    pub stage: u8,
    pub signature: u64,
    pub attested: u64,
    pub finalized: u64,
    pub participants: u64,
}

/// What each nonzero status of the Lean decision names.
pub fn reason(code: u8) -> &'static str {
    match code {
        1 => "trust interval",
        2 => "slots",
        3 => "period",
        4 => "quorum",
        5 => "domain fork",
        6 => "authentication",
        _ => "unexpected finality status",
    }
}

/// The compiled Lean decision. `facts` are, in order: the fork label, the
/// finalized opening, the attested opening, the aggregate signature and the
/// next-committee shape, each as the receiver established it.
pub fn decide(clock: Clock, anchor: u64, observed: u64, o: Observation, facts: [bool; 5]) -> u8 {
    let [fork, leaf, attestation, bls, shape] = facts.map(u8::from);
    // SAFETY: build.rs has the C compiler check this declaration against
    // Lean's own; every argument is an unboxed integer and no pointer crosses.
    unsafe {
        dww_eth_observed(
            clock.window,
            clock.fork_slot,
            anchor,
            observed,
            o.previous,
            o.stage,
            o.signature,
            o.attested,
            o.finalized,
            o.participants,
            fork,
            leaf,
            attestation,
            bls,
            shape,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAINNET: Clock = Clock {
        window: 16_384,
        fork_slot: 411_392 * 32,
    };

    fn at(previous: u64, stage: u8, signature: u64, attested: u64, finalized: u64, n: u64) -> Observation {
        Observation {
            previous,
            stage,
            signature,
            attested,
            finalized,
            participants: n,
        }
    }

    /// The boundary values of the Lean `example` in Scalar.lean, through
    /// the compiled object this crate links.
    #[test]
    fn compiled_lean_boundaries() {
        let a = 13_164_544;
        assert_eq!(decide(MAINNET, a, 13_180_928, at(a, 0, a + 2, a + 1, a + 1, 342), [true; 5]), 0);
        assert_eq!(decide(MAINNET, a, 13_180_928, at(a + 1, 2, 13_172_737, 13_172_736, 13_172_736, 512), [true; 5]), 0);
        assert_eq!(decide(MAINNET, a, 13_180_929, at(a, 3, 0, 0, 0, 0), [false; 5]), 1);
        assert_eq!(decide(MAINNET, a, 13_180_928, at(a, 1, a + 2, a + 1, a + 1, 341), [true; 5]), 4);
        assert_eq!(decide(MAINNET, a, 13_180_928, at(a, 1, a + 2, a + 1, a + 1, 512), [true, true, true, false, true]), 6);
        let narrow = Clock { window: 8192, ..MAINNET };
        assert_eq!(decide(narrow, a, 13_180_928, at(a, 0, a + 2, a + 1, a + 1, 342), [true; 5]), 1);
        let later = Clock { fork_slot: a + 2, ..MAINNET };
        assert_eq!(decide(later, a, 13_180_928, at(a, 0, a + 2, a + 1, a + 1, 342), [true; 5]), 5);
    }
}
