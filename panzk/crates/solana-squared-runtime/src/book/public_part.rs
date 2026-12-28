// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

type DecodeResult<T> = Result<T, String>;

/// What a batch does in public. Its bytes are under the blind batch's `public` digest, which the committee locks.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PublicPart {
    /// The slot of the ledger that the batch is the block of.
    pub slot: u64,
    /// The number of the first entry it takes from L1's queue.
    #[serde(default)]
    pub inbox: u64,
    /// L1's next entries, each [`Entry::to_bytes`] in hex.
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub deposits: Vec<HexBytes>,
    pub items: Vec<PublicItem>,
    /// Prices of a byte, a bit and the margin, by which blind orders pay.
    pub prices: [u64; 3],
    /// The committee root and epoch key hash that the vault holds from the next batch on, in the batch that closes an epoch.
    /// They are part of the inputs, so the committee that hands over seals them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rotation: Option<crate::l1::clean::Rotation>,
    /// Members' keys of the epoch that comes, and of this one from who was late: [`encode_registration`](crate::wire::encode_registration) in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub keys: Vec<HexBytes>,
    /// Seats that go to somebody else: [`Gift`] in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub seats: Vec<HexBytes>,
    /// Members' words of their keys of the slabs of tickets that are to be next ([`SlabKeys`] in hex).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub slabs: Vec<HexBytes>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot_window: Option<crate::slots::windows::Plan>,
    /// Members' words of their one-time keys for the vault's next epoch ([`NextKey`] in hex).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub step_keys: Vec<HexBytes>,
    /// Members' words of their keys of the next epoch's forced windows ([`WindowRoot`](crate::forced_windows::WindowRoot) in hex).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub window_roots: Vec<HexBytes>,
    /// L1's slot that each sealed entry of its queue which the batch takes in was posted in, in their order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sealed_slots: Vec<u64>,
    /// The windows whose sealed entries the batch opens, of those that the state before it has, in the windows' order. What they hold runs first in the batch.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub windows: Vec<crate::forced_windows::WindowOpening>,
    /// The slab that the maker of this batch gives tickets of, and how far it has come in it: by this the members make the next one in time.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tickets_given: Option<(u32, u32)>,
    /// A seat that sends no key of a ticket: the slab, the ticket and the seat. The slab's further tickets are sealed without that seat, if `silent_words` are enough ([`Seats::drops`]; Lean `SilentSeat.Good`).
    /// Everybody who reads the batch finds the same of that, whatever the seat did since. Without enough words it says nothing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tickets_without: Option<(u32, u32, u32)>,
    /// The members that this seat did not answer, each with its signature of that ([`tickets::silent_word`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_indexed_words")]
    pub silent_words: Vec<(u32, HexBytes)>,
    /// The tables of stakes that its actions write in the instance's book, each with its epoch (`Weights` in hex). Who votes for the batch compares them with L1 first: once
    /// it is locked everybody takes them from here, or two nodes that see L1 at two moments would make two batches of it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_indexed_words")]
    pub tables: Vec<(u64, HexBytes)>,
    /// The items that are orders of the flow curve and are summed, ascending: two or more, or none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub flow_items: Vec<u32>,
    /// The tickets whose off-chain envelopes are opened, each as one number ([`tickets::number`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub open_tickets: Vec<u64>,
    /// The members' shares of the sum of those orders (`FlowBatchShare::to_bytes` in hex), given once the batch with all that is above was locked ([`Self::inputs`], [`Self::locked`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub flow_shares_hex: Vec<HexBytes>,
    /// Quorum-certified zero-depth-leak clamped price-only clearing (`ZeroLeakClearingCert::to_bytes` in hex), replacing `flow_shares_hex` in dark clearing mode.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[serde(deserialize_with = "crate::wire::legacy_payment")]
    pub flow_clearing_hex: Option<HexBytes>,
    /// How the orders of the flow curve that clear in this batch are paid ([`FlowPaid::to_bytes`] in hex): two notes each, and the proof. Who makes the batch makes it, from the orders'
    /// capabilities; everybody else checks it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[serde(deserialize_with = "crate::wire::legacy_payment")]
    pub flow_paid_hex: Option<HexBytes>,
    /// What the envelopes of those tickets hold (`SealedPayload::to_bytes` in hex), in their order; nothing for one that holds nothing.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub opened_ggm_hex: Vec<HexBytes>,
    /// Authenticated Flow public-board posts (`FLOWREG1`, `FLOWDL01`, `FLOWRS02`, `FLOWCMP1`, `FLOWANS1`, `FLOWESC1`, `FLOWWIT1`, `FLOWOK01`)
    /// carried in ZODA-published batch metadata for non-interactive subset-activating dealing.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    #[serde(deserialize_with = "crate::wire::legacy_words")]
    pub flow_board: Vec<HexBytes>,
    /// Optional finalized epoch/window encryption key descriptor committed inside this batch's ZODA payload
    /// and persisted into `DeskState` / `After` checkpoints (pinned against L1 `VaultV3.epoch_enc_key_hash`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub epoch_key_descriptor: Option<crate::l1::clean::EpochKeyDescriptor>,
    /// Optional consumed L1 inbox records committed inside this batch's ZODA payload for replay across `close_consumed`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub consumed_inbox: Vec<crate::l1::clean::ConsumedInboxRecord>,
}

#[cfg(test)]
thread_local! {
    pub(crate) static PUBLIC_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Same field order and omissions as PublicPart, borrowing the actions
/// kept by a lock, the replay script, or the commitment to that script.
#[derive(Serialize)]
pub(crate) struct PublicView<'a, Items> {
    slot: u64,
    inbox: u64,
    deposits: &'a [HexBytes],
    items: Items,
    prices: [u64; 3],
    #[serde(skip_serializing_if = "Option::is_none")]
    rotation: Option<crate::l1::clean::Rotation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    keys: &'a Vec<HexBytes>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    seats: &'a Vec<HexBytes>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    slabs: &'a Vec<HexBytes>,
    #[serde(skip_serializing_if = "Option::is_none")]
    slot_window: &'a Option<crate::slots::windows::Plan>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    step_keys: &'a Vec<HexBytes>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    window_roots: &'a Vec<HexBytes>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    sealed_slots: &'a Vec<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    windows: &'a Vec<crate::forced_windows::WindowOpening>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tickets_given: Option<(u32, u32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tickets_without: Option<(u32, u32, u32)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    silent_words: &'a Vec<(u32, HexBytes)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tables: &'a Vec<(u64, HexBytes)>,
    #[serde(skip_serializing_if = "<[u32]>::is_empty")]
    pub(super) flow_items: &'a [u32],
    #[serde(skip_serializing_if = "Vec::is_empty")]
    open_tickets: &'a Vec<u64>,
    #[serde(skip_serializing_if = "<[HexBytes]>::is_empty")]
    pub(crate) flow_shares_hex: &'a [HexBytes],
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) flow_clearing_hex: Option<&'a HexBytes>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) flow_paid_hex: Option<&'a HexBytes>,
    #[serde(skip_serializing_if = "<[HexBytes]>::is_empty")]
    opened_ggm_hex: &'a [HexBytes],
    #[serde(skip_serializing_if = "<[HexBytes]>::is_empty")]
    flow_board: &'a [HexBytes],
    #[serde(skip_serializing_if = "Option::is_none")]
    epoch_key_descriptor: Option<&'a crate::l1::clean::EpochKeyDescriptor>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    consumed_inbox: &'a Vec<crate::l1::clean::ConsumedInboxRecord>,
}

impl<Items: Serialize> PublicView<'_, Items> {
    fn capacity_hint(&self) -> usize {
        let hex_slice = |s: &[HexBytes]| s.iter().fold(0usize, |acc, b| acc.saturating_add(b.hex_len().saturating_add(3)));
        let mut cap = 256usize;
        cap = cap.saturating_add(hex_slice(self.deposits));
        cap = cap.saturating_add(hex_slice(self.keys));
        cap = cap.saturating_add(hex_slice(self.seats));
        cap = cap.saturating_add(hex_slice(self.slabs));
        cap = cap.saturating_add(hex_slice(self.step_keys));
        cap = cap.saturating_add(hex_slice(self.window_roots));
        cap = cap.saturating_add(self.tables.iter().fold(0usize, |acc, (_, b)| acc.saturating_add(b.hex_len().saturating_add(24))));
        cap = cap.saturating_add(hex_slice(self.flow_shares_hex));
        if let Some(c) = self.flow_clearing_hex {
            cap = cap.saturating_add(c.hex_len().saturating_add(32));
        }
        if let Some(p) = self.flow_paid_hex {
            cap = cap.saturating_add(p.hex_len().saturating_add(32));
        }
        cap = cap.saturating_add(hex_slice(self.opened_ggm_hex));
        cap = cap.saturating_add(self.sealed_slots.len().saturating_mul(24));
        cap = cap.saturating_add(self.windows.iter().map(|w| w.by_hex.hex_len() + 128 + w.entries.iter().map(|e| e.1.hex_len() + 32).sum::<usize>()).sum());
        cap = cap.saturating_add(hex_slice(self.flow_board));
        cap = cap.saturating_add(self.silent_words.iter().fold(0usize, |acc, (_, s)| acc.saturating_add(s.hex_len().saturating_add(16))));
        if self.epoch_key_descriptor.is_some() {
            cap = cap.saturating_add(512);
        }
        cap = cap.saturating_add(self.consumed_inbox.len().saturating_mul(256));
        cap
    }

    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.capacity_hint());
        serde_json::to_writer(&mut out, self).expect("a public part is JSON");
        out
    }
}

impl PublicPart {
    /// A successor is named only in the last batch of an epoch. Asked before a seat seals inputs, when a batch is made of them and when its script runs again.
    pub(crate) fn check_rotation(&self, env: &Env, seq: u64) -> Result<(), String> {
        let shares = env.seated.as_ref().map_or(&env.shares, |s| &s.shares);
        if let Some(next) = self.rotation {
            let following = seq.checked_add(1).ok_or("batch number exhausted")?;
            if next.committee == [0; 32] || shares.epoch_of(seq) == shares.epoch_of(following) {
                return Err("a committee rotation requires an epoch-closing batch and a nonzero successor".into());
            }
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.with_items(&self.items).to_bytes()
    }

    pub fn from_bytes(b: &[u8]) -> DecodeResult<Self> {
        #[cfg(test)]
        PUBLIC_READS.set(PUBLIC_READS.get() + 1);
        serde_json::from_slice(b).map_err(|e| format!("a public part: {e}"))
    }

    pub fn digest(bytes: &[u8]) -> Digest {
        digest50_framed(b"solana-squared.public-part/v1", &[bytes])
    }

    /// The digest that a batch names of the public part `bytes`: of its inputs, which the committee locks. What the lock opens of them comes after, and is beside them ([`crate::inputs`]).
    pub fn locked(bytes: &[u8]) -> DecodeResult<Digest> {
        let p = Self::from_bytes(bytes)?;
        Ok(p.locked_digest(bytes))
    }

    pub(crate) fn locked_digest(&self, bytes: &[u8]) -> Digest {
        if !self.opens() && self.flow_paid_hex.is_none() {
            return Self::digest(bytes);
        }
        let mut t = crate::again::Transcript::new(b"solana-squared.public-part/v1");
        t.json(&self.input_view());
        t.finish()
    }

    /// Preserve the original bytes until something opens. Afterwards the lock
    /// names the canonical projection without the openings.
    pub(crate) fn locked_bytes<'a>(&self, bytes: &'a [u8]) -> std::borrow::Cow<'a, [u8]> {
        if self.opens() || self.flow_paid_hex.is_some() { self.inputs().into() } else { bytes.into() }
    }

    /// The orders that it sums, by their escrow notes.
    pub fn summed(&self) -> Vec<Hash> {
        self.flow_items.iter().filter_map(|i| intent_of(&self.items.get(*i as usize)?.action)).collect()
    }

    /// Whether it has something sealed, which the batch's lock opens.
    pub fn sealed(&self) -> bool {
        !self.flow_items.is_empty() || !self.open_tickets.is_empty()
    }

    /// Whether it opens something of its inputs.
    pub fn opens(&self) -> bool {
        !self.flow_shares_hex.is_empty() || self.flow_clearing_hex.is_some() || !self.opened_ggm_hex.is_empty()
    }

    /// All that the batch takes in, without what was opened of it and what follows from that: the bytes that the committee locks ([`crate::inputs`]).
    pub fn inputs(&self) -> Vec<u8> {
        self.input_view().to_bytes()
    }

    fn input_view(&self) -> PublicView<'_, &[PublicItem]> {
        let mut view = self.with_items(self.items.as_slice());
        view.flow_shares_hex = &[];
        view.flow_clearing_hex = None;
        view.flow_paid_hex = None;
        view.opened_ggm_hex = &[];
        view
    }

    /// Check canonical spelling, omissions and field order as the serializer
    /// writes them. A prefix alone is never a match.
    pub(crate) fn matches_inputs(&self, bytes: &[u8]) -> bool {
        struct Compare<'a>(&'a [u8]);

        impl io::Write for Compare<'_> {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.0 = self.0.strip_prefix(bytes).ok_or(io::ErrorKind::InvalidData)?;
                Ok(bytes.len())
            }

            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        let mut left = Compare(bytes);
        serde_json::to_writer(&mut left, &self.input_view()).is_ok() && left.0.is_empty()
    }

    pub(crate) fn with_items<Items>(&self, items: Items) -> PublicView<'_, Items> {
        let Self {
            slot, inbox, deposits, items: _, prices, rotation, keys, seats, slabs, slot_window, step_keys, window_roots, sealed_slots, windows, tickets_given, tickets_without, silent_words, tables, flow_items, open_tickets,
            flow_shares_hex, flow_clearing_hex, flow_paid_hex, opened_ggm_hex, flow_board, epoch_key_descriptor, consumed_inbox,
        } = self;
        PublicView {
            slot: *slot, inbox: *inbox, deposits, items, prices: *prices, rotation: *rotation, keys, seats, slabs, slot_window, step_keys, window_roots, sealed_slots, windows,
            tickets_given: *tickets_given, tickets_without: *tickets_without, silent_words, tables, flow_items, open_tickets, flow_shares_hex, flow_clearing_hex: flow_clearing_hex.as_ref(), flow_paid_hex: flow_paid_hex.as_ref(), opened_ggm_hex, flow_board,
            epoch_key_descriptor: epoch_key_descriptor.as_ref(), consumed_inbox,
        }
    }

    /// Only off-chain items can spend the roster's single-use tickets.
    pub fn envelopes(&self) -> DecodeResult<Vec<SingleUseTicketEnvelope>> {
        Ok(self.items.iter().filter_map(|i| envelope_of(&i.action)).collect())
    }

    pub fn entries(&self) -> DecodeResult<Vec<Entry>> {
        self.deposits.iter().map(|d| Entry::from_bytes(d.trimmed()?).ok_or("an entry cut short".into())).collect()
    }

    pub fn tables(&self) -> DecodeResult<BTreeMap<u64, Weights>> {
        self.tables.iter().map(|(e, t)| Ok((*e, Weights::from_bytes(t.trimmed()?).ok_or("not a table of stakes")?))).collect()
    }

    pub(super) fn prices(&self) -> Prices {
        let [byte, bit, margin] = self.prices;
        Prices { byte, bit, margin }
    }
}
