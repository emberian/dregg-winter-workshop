//! The compiled Lean export uses only unboxed integers.
unsafe extern "C" {
    fn dww_eth_observed(
        anchor: u64,
        observed: u64,
        previous: u64,
        stage: u8,
        signature: u64,
        attested: u64,
        finalized: u64,
        count: u64,
        fulu: u8,
        finality: u8,
        attestation: u8,
        bls: u8,
        shape: u8,
    ) -> u8;
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn decide(
    anchor: u64,
    observed: u64,
    previous: u64,
    stage: u8,
    signature: u64,
    attested: u64,
    finalized: u64,
    count: u64,
    facts: [bool; 5],
) -> Result<(), &'static str> {
    // SAFETY: build.rs checks the exact scalar declaration from Lean's C
    // backend. All bit patterns are valid and no pointers cross the ABI.
    let [fork, leaf, attestation, bls, shape] = facts.map(u8::from);
    let code = unsafe {
        dww_eth_observed(
            anchor,
            observed,
            previous,
            stage,
            signature,
            attested,
            finalized,
            count,
            fork,
            leaf,
            attestation,
            bls,
            shape,
        )
    };
    match code {
        0 => Ok(()),
        1 => Err("trust interval"),
        2 => Err("slots"),
        3 => Err("period"),
        4 => Err("quorum"),
        5 => Err("domain fork"),
        6 => Err("authentication"),
        _ => Err("unexpected finality status"),
    }
}
