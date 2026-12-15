//! Ask historical questions under one independently accepted Osaka checkpoint.
//! This reads facts only. It cannot rotate a committee, authorize a refund,
//! establish finality or turn an archive into a trusted checkpoint source.
use crate::{check_outcome, Check, Checkpoint, Hash, Outcome, State};
use dreggference_wire::solana_fill::evidence::history::{Cursor, MAX_LINKS};
use std::collections::{BTreeMap, BTreeSet};

/// Reader policy plus an accepted execution tip. Keep it separate from
/// the archive and bind it to the intended network outside this module.
#[derive(Clone, Copy)]
pub struct TrustedTip {
    pub checkpoint: Checkpoint,
    pub height: u64,
    pub timestamp: u64,
    pub spine_scope: Hash,
}

impl From<&State> for TrustedTip {
    fn from(state: &State) -> Self {
        Self {
            checkpoint: Checkpoint {
                block_hash: state.block,
                chain_id: state.chain_id,
                vault: state.vault,
                code_hash: state.code_hash,
            },
            height: state.height,
            timestamp: state.timestamp,
            spine_scope: state.spine_scope,
        }
    }
}

/// Supplied by the receiver. Heights are search hints, never trust anchors.
/// For delivery use the publication height, which may follow the fill.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Request<'a> {
    height: u64,
    order: &'a [u8; 596],
    empty: bool,
}

impl<'a> Request<'a> {
    pub fn delivered(order: &'a [u8; 596], publication: u64) -> Self {
        Self {
            height: publication,
            order,
            empty: false,
        }
    }

    pub fn unfilled_after_expiry(order: &'a [u8; 596], height: u64) -> Self {
        Self {
            height,
            order,
            empty: true,
        }
    }
}

/// One policy and chain per plan. Equal requests share a single fact.
/// Never intern payment actions or consumption rights this way.
pub struct Plan<'a> {
    tip: TrustedTip,
    requests: BTreeSet<Request<'a>>,
    links: u64,
}

impl<'a> Plan<'a> {
    /// The caller owns the checkpoint, clock policy and reservations.
    /// Check the longest walk before asking an archive for even one byte.
    pub fn new(
        tip: impl Into<TrustedTip>,
        wants: impl IntoIterator<Item = Request<'a>>,
        max_links: u64,
    ) -> Check<Self> {
        let tip = tip.into();
        let mut requests = BTreeSet::new();
        let mut links = 0;
        for r in wants {
            if r.order[156..188] != tip.spine_scope {
                return Err("scope");
            }
            if r.order[96..104] != tip.checkpoint.chain_id.to_be_bytes()
                || r.order[104..124] != tip.checkpoint.vault
            {
                return Err("wrong chain or vault");
            }
            links = links.max(
                tip.height
                    .checked_sub(r.height)
                    .ok_or("checkpoint too early")?,
            );
            if links > max_links.min(u64::from(MAX_LINKS)) {
                return Err("ancestry budget");
            }
            requests.insert(r);
        }
        if requests.is_empty() {
            return Err("no requests");
        }
        Ok(Self {
            tip,
            requests,
            links,
        })
    }

    /// Additional raw execution headers, beyond each fact's own evidence.
    pub fn header_count(&self) -> u64 {
        self.links
    }

    pub fn fact_count(&self) -> usize {
        self.requests.len()
    }

    /// Both lookups may supply untrusted bytes. Keep the lookup keyed by
    /// reservation local. Use bounded reads for file or network sources.
    /// No result escapes unless every requested check succeeds.
    pub fn verify(
        &self,
        mut header: impl FnMut(u64) -> Check<Vec<u8>>,
        mut evidence: impl FnMut(Request<'a>) -> Check<Vec<u8>>,
    ) -> Check<BTreeMap<Request<'a>, Outcome>> {
        let mut facts = BTreeMap::new();
        let mut height = self.tip.height;
        let mut cursor = Cursor::new(self.tip.spine_scope, self.tip.checkpoint);
        // Request ordering uses height first. Every lookup is anchored at
        // the previous hash, including the edge to the evidence itself.
        for &r in self.requests.iter().rev() {
            while height > r.height {
                let stamp = (height == self.tip.height).then_some(self.tip.timestamp);
                cursor = cursor.advance_at(&header(height)?, height, stamp)?;
                height = cursor.height;
            }
            let bytes = evidence(r)?;
            if height != self.tip.height {
                cursor.check_target(&bytes)?;
            }
            let value = check_outcome(cursor.spine, &cursor.pin, r.order, r.empty, &bytes)?;
            facts.insert(r, value);
        }
        Ok(facts)
    }
}
