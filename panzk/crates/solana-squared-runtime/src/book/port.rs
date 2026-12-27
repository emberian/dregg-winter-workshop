// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet's native port on a network that settles by proofs.
//!
//! The account is under the bound key of the port's program (`panzk_zkvm::solana_squared::wallet_authority_account`, Lean
//! `PanZk.Zkvm.WalletAuthorityBook`), so each of its legs is shown by a proof of that program: one, two or three of the wallet's
//! three devices signed the turn, a payment is within the caps of its tier, and it goes to the one address that the wallet pinned.
//! The batch's proof takes that proof in ([`crate::core::inside`], closing lane 18), and L1 is shown nothing beside it.
//!
//! A node has no key of a wallet and does not run the port's program. It reads the leg and what leaves out of the action
//! ([`MempoolAction::PortTurn`]) and asks the proof whether it states them, with the account's count, the batch's slot and this
//! ledger. A turn is signed for one slot, so it is in the batch of that slot or in none: what missed it is signed again with the
//! account's next count.
//!
//! The proof has no secret in it. Whoever has the turn and its signatures can make it ([`SignedTurn::prove`]), and what it makes
//! cannot be for another turn than the devices signed.

use panzk_zkvm::solana_squared::step::closing;
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::wallet_authority_account::{Action, Policy, SHAPE, State, Turn};
use panzk_zkvm::verifier_machine::Descriptor;

use super::*;
use crate::programs::{root, show};

/// What leaves by a turn: the debit less the fee, to the pinned address. A turn that moves nothing pays no fee.
pub(super) fn exits(debit: u64, fee: u64, payee: Option<&Root>) -> Result<Vec<Crossing>, String> {
    match (debit, payee) {
        (0, None) if fee == 0 => Ok(vec![]),
        (n, Some(to)) if fee < n && n < LIMIT => Ok(vec![Crossing::value(*to, n - fee)]),
        _ => Err("a turn of a port pays its address something, or moves nothing and names none".into()),
    }
}

/// The descriptor of the port's proofs, which an account's key names.
pub fn shape() -> Result<Descriptor, String> {
    let rooms = crate::core::rooms_dir();
    closing::descriptor(&rooms.parent().ok_or("no directory of the programs")?.join("verifier"), SHAPE)
}

/// `POST /custody/port`: a turn with its proof. An address or a digest is 32 bytes in hex.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub account_hex: String,
    /// The account's state after the turn.
    pub commitment_hex: String,
    /// The count that the devices signed for: the account's, or a later one where an earlier signature missed its slot.
    pub nonce: u64,
    /// What leaves the account, the fee with it.
    pub debit: u64,
    pub fee: u64,
    /// The pinned address on L1; none of a freeze or a thaw.
    pub payee_hex: Option<String>,
    pub salt_hex: String,
    /// `ProvenLeg::node_bytes`.
    pub proof_hex: String,
}

impl Call {
    pub fn action(&self) -> Result<MempoolAction, String> {
        let payee = self.payee_hex.as_deref().map(|h| decode_hex_exact("payee_hex", h).map(|a| key_of(&a))).transpose()?;
        exits(self.debit, self.fee, payee.as_ref())?;
        Ok(MempoolAction::PortTurn {
            account: root("account", &self.account_hex)?, commitment: root("commitment", &self.commitment_hex)?, nonce: self.nonce,
            debit: self.debit, fee: self.fee, payee, salt: root("salt", &self.salt_hex)?, proof_hex: self.proof_hex.clone(),
        })
    }
}

/// A wallet's terms, which its account's key is made of: the devices' one-time keys, the pinned address and the caps. Slots are the
/// ledger's, one a batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Terms {
    /// The digest of the charter that the devices keep ([`wallet_authority::Charter::ledger_key`]), or any 32 bytes of the owner's.
    pub charter_hex: String,
    pub devices_hex: [String; 3],
    pub payee_hex: String,
    /// Slots that a payment counts against the caps for.
    pub window: u64,
    /// The most that one device pays at once, and in a window.
    pub per_tx: u64,
    pub hot: u64,
    /// The most that two devices pay in a window.
    pub standard: u64,
    /// Slots that a freeze lasts.
    pub freeze_for: u64,
    /// The most that one or two devices ever pay. All three pay past it.
    pub drawdown: u64,
}

impl Terms {
    pub fn policy(&self) -> Result<Policy, String> {
        let [a, b, c] = &self.devices_hex;
        let p = Policy {
            charter: root("charter", &self.charter_hex)?, devices: [root("device", a)?, root("device", b)?, root("device", c)?],
            payee: key_of(&decode_hex_exact("payee_hex", &self.payee_hex)?),
            window: self.window, per_tx: self.per_tx, hot: self.hot, standard: self.standard, freeze_for: self.freeze_for, drawdown: self.drawdown,
        };
        let [a, b, c] = p.devices;
        if a == b || a == c || b == c || p.window == 0 || p.freeze_for == 0
            || [p.window, p.per_tx, p.hot, p.standard, p.freeze_for, p.drawdown].iter().any(|n| *n >= LIMIT)
        {
            return Err("a wallet has three different devices, a window and a freeze of some slots, and caps that are amounts".into());
        }
        Ok(p)
    }

    pub fn of(p: &Policy) -> Self {
        Terms {
            charter_hex: show(&p.charter), devices_hex: p.devices.map(|d| show(&d)), payee_hex: show(&p.payee),
            window: p.window, per_tx: p.per_tx, hot: p.hot, standard: p.standard, freeze_for: p.freeze_for, drawdown: p.drawdown,
        }
    }
}

/// What a port's account commits to: the wallet's own state, when it last moved, until when it is frozen, what one or two devices
/// have paid in all, and its last four such payments with their slots.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub wallet_hex: String,
    pub slot: u64,
    pub frozen_until: u64,
    pub spent: u64,
    pub times: [u64; 4],
    pub amounts: [u64; 4],
}

impl Opening {
    pub fn state(&self) -> Result<State, String> {
        Ok(State { wallet: root("wallet", &self.wallet_hex)?, slot: self.slot, frozen_until: self.frozen_until, spent: self.spent, times: self.times, amounts: self.amounts })
    }

    pub fn of(s: &State) -> Self {
        Opening { wallet_hex: show(&s.wallet), slot: s.slot, frozen_until: s.frozen_until, spent: s.spent, times: s.times, amounts: s.amounts }
    }
}

/// The account of a wallet with these terms that begins in `first`, and the action that makes it.
pub fn open(terms: &Terms, first: &Opening, number: u64) -> Result<(Root, MempoolAction), String> {
    let vk = terms.policy()?.key(&shape()?).bound_vk();
    let commitment = first.state()?.commitment();
    Ok((home_of(&vk, None, &commitment, number), MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex: None }))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Tier {
    /// One device, within the cap of a payment and of the window.
    Hot,
    /// Two, within the window's cap.
    Standard,
    /// All three, past every cap and through a freeze.
    Cold,
    /// One device stops the first two tiers for `freeze_for` slots.
    Freeze,
    /// All three end a freeze.
    Thaw,
}

impl Tier {
    fn action(self) -> Action {
        match self {
            Tier::Hot => Action::Hot,
            Tier::Standard => Action::Standard,
            Tier::Cold => Action::Cold,
            Tier::Freeze => Action::Freeze,
            Tier::Thaw => Action::Thaw,
        }
    }
}

/// `POST /custody/port/prove`: a turn as its devices signed it. The answer is the [`Call`] of it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignedTurn {
    pub terms: Terms,
    pub before: Opening,
    /// The wallet's own state after the turn, which the devices commit to and the port does not read.
    pub next_wallet_hex: String,
    pub account_hex: String,
    pub nonce: u64,
    /// The slot of the batch that takes it.
    pub slot: u64,
    pub tier: Tier,
    pub debit: u64,
    pub fee: u64,
    pub salt_hex: String,
    /// `step::Signature::to_bytes` of each device that signed, by its place in the terms.
    pub signatures_hex: [Option<String>; 3],
}

impl SignedTurn {
    /// The turn in the ledger `inst`.
    pub fn turn(&self, inst: &Root) -> Result<Turn, String> {
        Ok(Turn {
            policy: self.terms.policy()?, before: self.before.state()?, next_wallet: root("next wallet", &self.next_wallet_hex)?,
            account: root("account", &self.account_hex)?, instance: *inst, nonce: self.nonce, slot: self.slot, action: self.tier.action(),
            amount: self.debit, fee: self.fee, salt: root("salt", &self.salt_hex)?,
        })
    }

    /// What each device signs with the one-time key of its count `nonce`, as hex of 32 bytes.
    pub fn message(&self, inst: &Root) -> Result<String, String> {
        self.turn(inst)?.message().map(|m| show(&m)).map_err(|_| REFUSED.to_string())
    }

    /// The turn with its proof. The port's program refuses a turn that its terms do not allow, and then there is none.
    pub fn prove(&self, inst: &Root, entropy: [u8; 32]) -> Result<Call, String> {
        let turn = self.turn(inst)?;
        let mut signatures = [None, None, None];
        for (at, hex) in signatures.iter_mut().zip(&self.signatures_hex) {
            *at = hex.as_deref().map(|h| Signature::from_bytes(&unhex("a device's signature", h)?).ok_or_else(|| "not a one-time signature".to_string())).transpose()?;
        }
        let after = turn.after().map_err(|_| REFUSED)?;
        let proved = turn.prove(&signatures, shape()?, entropy).map_err(|_| REFUSED)?;
        Ok(Call {
            account_hex: self.account_hex.clone(), commitment_hex: show(&after.commitment()), nonce: self.nonce, debit: self.debit, fee: self.fee,
            payee_hex: (self.debit != 0).then(|| self.terms.payee_hex.clone()), salt_hex: self.salt_hex.clone(),
            proof_hex: hex::encode(proved.leg.node_bytes().map_err(why)?),
        })
    }
}

/// What the port's program says of a turn that it does not take. It gives no reason: the caps, the freeze and the signatures are
/// one condition to it.
pub const REFUSED: &str = "the wallet's port refuses this turn: its devices did not sign it, or it is past a cap, or the wallet is frozen";
