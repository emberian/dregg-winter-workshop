// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a wallet is made with ([`Charter`]), who operates it ([`Keys`]) and how much may leave ([`Limits`]).

use std::collections::{BTreeSet, HashMap, HashSet};

use panzk_zkvm::solana_squared::guarded_wallet::Policy as Recovery;
use pqtr_sched::Commitment;

use crate::anonymous_recovery::AnonymousGuardianCharter;
use crate::decode_evm::{EvmCall, PermitDomain};
use crate::decode_solana::{SolanaAmm, TokenAccount};
use crate::effect::{Asset, Party};
use crate::quorum::{Authority, Gate, MAX_SIGNERS};
use crate::wire::Wire;
use crate::{Digest, Refusal};

/// Fixed for the life of a wallet. Times are seconds of the wallet's clock.
#[derive(Clone, Debug)]
pub struct Charter {
    /// Tells wallets of one owner apart.
    pub name: [u8; 32],
    /// The wallet's addresses.
    pub solana: Option<[u8; 32]>,
    pub evm: Option<[u8; 20]>,
    /// Length of the sliding window that caps are over.
    pub window: u64,
    /// How long one freeze lasts.
    pub freeze_for: u64,
    /// Vetoes a device has in one key epoch.
    pub vetoes: u8,
    /// Sign cold turns and rotations. `need_witnesses` is more than half, so two rotations of one epoch have a
    /// witness in common.
    pub witnesses: Vec<Authority>,
    pub need_witnesses: u8,
    /// Release a seed of a public schedule as each `tick` seconds pass, for every wallet that listens.
    pub clocks: Vec<Commitment>,
    pub need_clocks: u8,
    pub tick: u64,
    /// The guardians' schedules, who posts requests, the formula, and the timelock (`delay`).
    pub recovery: Recovery,
    /// Anonymous recovery publishes only a policy root. Posters and delay remain
    /// public. Use the canonical empty formula so no policy shape is disclosed.
    pub anonymous_guardians: Option<AnonymousGuardianCharter>,
    /// Where an exit pays, one or more on each chain the wallet is on.
    pub haven: Vec<Party>,
}

impl Charter {
    pub fn timelock(&self) -> u64 {
        self.recovery.delay
    }

    pub fn validate(&self) -> Result<(), Refusal> {
        let distinct = |c: &[Commitment]| c.iter().map(|g| g.root).collect::<BTreeSet<_>>().len() == c.len();
        let r = &self.recovery;
        let checks = [
            (self.window > 0 && self.freeze_for > 0 && self.timelock() > 0 && self.tick > 0, "a time of zero"),
            (self.solana.is_some() || self.evm.is_some(), "no address"),
            (!self.haven.is_empty(), "no haven"),
            (self.witnesses.len() <= MAX_SIGNERS, "too many witnesses"),
            (self.witnesses.iter().collect::<BTreeSet<_>>().len() == self.witnesses.len(), "a witness twice"),
            (self.need_witnesses as usize <= self.witnesses.len(), "more witnesses needed than there are"),
            (2 * self.need_witnesses as usize > self.witnesses.len(), "two quorums of witnesses need not meet"),
            ((1..=self.clocks.len()).contains(&(self.need_clocks as usize)) && distinct(&self.clocks), "the clock authorities"),
            (!r.posters.is_empty() && r.posters.iter().collect::<BTreeSet<_>>().len() == r.posters.len(), "the posters"),
        ];
        if let Some((_, reason)) = checks.iter().find(|c| !c.0) {
            return Err(Refusal::Charter(reason));
        }
        if let Some(policy) = &self.anonymous_guardians {
            if !r.guardians.is_empty() {
                return Err(Refusal::Charter("anonymous recovery requires an empty public guardian list"));
            }
            use panzk_zkvm::solana_squared::guarded_wallet::Formula;
            if !matches!(&r.recovery, Formula::Threshold(1, terms) if terms.is_empty()) {
                return Err(Refusal::Charter("anonymous recovery requires the empty public formula"));
            }
            return policy.validate();
        }
        let checks = [
            (distinct(&r.guardians), "a guardian twice"),
            (!r.recovery.eval(&|_| false, u64::MAX), "time alone would replace the devices"),
            (r.recovery.eval(&|i| (i as usize) < r.guardians.len(), 0), "all the guardians cannot replace the devices"),
        ];
        checks.iter().find(|c| !c.0).map_or(Ok(()), |c| Err(Refusal::Charter(c.1)))
    }

    /// What the wallet goes by: all of the charter. Its signers sign this, so what they sign is for one account.
    pub fn digest(&self) -> Digest {
        if let Some(policy) = &self.anonymous_guardians {
            return policy.bind(&self.guardian_home(), &self.solana.unwrap_or_default());
        }
        let mut w = Wire::default();
        w.raw(&self.ledger_key());
        w.option(self.solana.as_ref(), |w, a| {
            w.raw(a);
        });
        w.digest(b"wallet-authority.charter/v1")
    }

    /// Freeze the named wallet before requesting schedules. Solana assigns
    /// the address from the ledger key and genesis commitment *after* enrollment.
    /// Bind its presence here and its bytes in the final charter digest.
    pub(crate) fn guardian_home(&self) -> Digest {
        let mut home = self.clone();
        home.anonymous_guardians = None;
        home.solana = home.solana.map(|_| [0; 32]);
        home.digest()
    }

    /// The key of the wallet's account on a ledger that checks its turns: all of the charter but the address there, which
    /// the ledger derives from this key ([`crate::settle::on_ledger`]).
    pub fn ledger_key(&self) -> Digest {
        let mut w = Wire::default();
        w.raw(&self.name);
        w.option(self.evm.as_ref(), |w, a| {
            w.raw(a);
        });
        w.u64(self.window).u64(self.freeze_for).u8(self.vetoes);
        w.list(&self.witnesses, |w, a| a.write(w)).u8(self.need_witnesses);
        w.list(&self.clocks, |w, c| {
            w.u64(c.member as u64).u64(c.chain_id).u64(c.epoch).u64(c.count as u64).raw(&c.root);
        });
        w.u8(self.need_clocks).u64(self.tick).raw(&self.recovery.digest());
        w.list(&self.haven, |w, p| p.write(w));
        if let Some(policy) = &self.anonymous_guardians {
            w.raw(&policy.guardian_policy_root);
            return w.digest(b"wallet-authority.ledger-key-anonymous/v2");
        }
        w.digest(b"wallet-authority.ledger-key/v1")
    }
}

/// The devices, and the gate each tier has over them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Keys {
    pub devices: Vec<Authority>,
    pub hot: Gate,
    pub standard: Gate,
    pub cold: Gate,
}

impl Keys {
    /// Whoever opens a gate opens those of the tiers below it.
    pub fn new(devices: Vec<Authority>, hot: Gate, standard: Gate, cold: Gate) -> Result<Self, Refusal> {
        let n = devices.len();
        if n == 0 || n > MAX_SIGNERS {
            return Err(Refusal::Keys("1 to 16 devices"));
        }
        if devices.iter().collect::<BTreeSet<_>>().len() != n {
            return Err(Refusal::Keys("a device twice"));
        }
        if ![&hot, &standard, &cold].iter().all(|g| g.within(n)) {
            return Err(Refusal::Keys("a gate names a device there is not"));
        }
        let ordered = (0..1u32 << n).all(|s| {
            let s = s as u16;
            (!cold.open(s) || standard.open(s)) && (!standard.open(s) || hot.open(s))
        });
        if !ordered {
            return Err(Refusal::Keys("a higher tier's signers do not open a lower one"));
        }
        Ok(Keys { devices, hot, standard, cold })
    }

    /// `need = [hot, standard, cold]` of the devices.
    pub fn thresholds(devices: Vec<Authority>, need: [u8; 3]) -> Result<Self, Refusal> {
        let n = devices.len().min(u8::MAX as usize) as u8;
        let [hot, standard, cold] = need.map(|k| Gate::threshold(k, n));
        Self::new(devices, hot?, standard?, cold?)
    }

    /// Checks a keyset whose fields were filled in directly.
    pub(crate) fn validate(&self) -> Result<(), Refusal> {
        Self::new(self.devices.clone(), self.hot.clone(), self.standard.clone(), self.cold.clone()).map(|_| ())
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.list(&self.devices, |w, a| a.write(w));
        [&self.hot, &self.standard, &self.cold].iter().for_each(|g| g.write(w));
    }

    pub fn digest(&self) -> Digest {
        let mut w = Wire::default();
        self.write(&mut w);
        w.digest(b"wallet-authority.keys/v1")
    }
}

/// How much of an asset may leave, in its smallest units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetLimit {
    pub asset: Asset,
    pub decimals: u8,
    /// In one transaction of the hot tier.
    pub tx_cap: u128,
    /// In a window, for the hot tier to add to.
    pub hot_cap: u128,
    /// In a window, live allowances included.
    pub cap: u128,
}

/// What the hot and standard tiers may do. A cold turn replaces it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub assets: Vec<AssetLimit>,
    /// Whom the hot tier may pay, allow and trade with.
    pub pinned: Vec<Party>,
    /// The wallet's token accounts on Solana. A token in any other cannot be spent before a cold turn lists it.
    pub token_accounts: Vec<TokenAccount>,
    pub amms: Vec<SolanaAmm>,
    pub calls: Vec<EvmCall>,
    /// The EIP-712 names of tokens whose permits may be signed.
    pub permits: Vec<PermitDomain>,
    /// Permit2's address on each chain it is used on.
    pub permit2: Vec<Party>,
    /// Longest life of a permit's signature, and of the allowance a Permit2 one gives.
    pub max_permit: u64,
    pub max_slippage_bps: u16,
    /// How far a standard turn may take the wallet's value below the highest it was quoted at.
    pub max_drawdown_bps: u16,
}

impl Limits {
    pub fn asset(&self, a: &Asset) -> Result<&AssetLimit, Refusal> {
        self.assets.iter().find(|l| l.asset == *a).ok_or(Refusal::UnlistedAsset)
    }

    pub fn validate(&self) -> Result<(), Refusal> {
        self.checked_caps().map(|_| ())
    }

    /// Reuse the asset index built for duplicate detection when checking a limit change.
    pub(crate) fn checked_caps(&self) -> Result<HashMap<Asset, u128>, Refusal> {
        let caps: HashMap<_, _> = self.assets.iter().map(|l| (l.asset, l.cap)).collect();
        if caps.len() != self.assets.len() {
            return Err(Refusal::Limits("an asset twice"));
        }
        if self.token_accounts.iter().map(|a| a.address).collect::<HashSet<_>>().len() != self.token_accounts.len() {
            return Err(Refusal::Limits("a token account twice"));
        }
        if self.assets.iter().any(|l| l.hot_cap > l.cap || l.tx_cap > l.hot_cap || l.decimals > 38) {
            return Err(Refusal::Limits("a lower tier's cap over a higher one's"));
        }
        if self.max_slippage_bps > 10_000 || self.max_drawdown_bps > 10_000 {
            return Err(Refusal::Limits("more than all of it"));
        }
        self.amms.iter().try_for_each(SolanaAmm::validate)?;
        self.calls.iter().try_for_each(EvmCall::validate)?;
        Ok(caps)
    }

    pub fn digest(&self) -> Digest {
        let mut w = Wire::default();
        w.list(&self.assets, |w, l| {
            l.asset.write(w);
            w.u8(l.decimals).u128(l.tx_cap).u128(l.hot_cap).u128(l.cap);
        });
        w.list(&self.pinned, |w, p| p.write(w));
        w.list(&self.token_accounts, |w, a| {
            w.raw(&a.address).raw(&a.mint);
        });
        w.list(&self.amms, |w, a| a.write(w));
        w.list(&self.calls, |w, c| c.write(w));
        w.list(&self.permits, |w, p| p.write(w));
        w.list(&self.permit2, |w, p| p.write(w));
        w.u64(self.max_permit).u64(self.max_slippage_bps as u64).u64(self.max_drawdown_bps as u64);
        w.digest(b"wallet-authority.limits/v1")
    }
}
