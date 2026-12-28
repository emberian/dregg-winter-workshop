// SPDX-License-Identifier: AGPL-3.0-or-later
//! SSQ launch custody leg (`StateAbi ⟨4, 17⟩`, ClosingBook lane 18).
//! The issuer account holds the curve until graduation and then the live
//! AutopoieticVenue. Its reserves are the vault totals, including fees.
//! Rows bind a companion leg at the signer's address: the trader signs the
//! whole state after the trade, at a price that the program checks.
use super::super::{
    Moves, home_of,
    last_wire::{LastOpening, LastWireProof},
    tx_of, wide,
};
use super::{
    Claim, Descriptor, FUEL, Place, ProgramCall, ProvenKey, ProvenLeg, Root, SemExecution,
    SemOutcome, SemTileCounts, SemVmProgram, StateAbi, StepError, ZERO, chain, h,
};
use crate::solana_squared::{
    NATIVE,
    autopoietic_venue::{AutopoieticMove, Route},
    confidential_bonding_launch::{CurveReserveState, Floor},
    market_evidence::Seen,
    net,
    scoring_dealer::derive_drg_right_sub_asset,
    shielded_note::{bytes, hash32, note_asset, shield_salt, words},
};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_slab::turboshake_block;
use std::{collections::BTreeMap, sync::OnceLock};

pub const NAME: &str = "ssq_launchpad";
/// Descriptor pinned by the wallet when deriving a venue address.
pub const WALLET_SHAPE: Root = [
    4860027116518407222,
    13468514888725798519,
    4878496666048060478,
    10556143586529060324,
];
pub const CLIFF: u64 = 256;
pub const POCKETS: usize = 128;
pub const VENUES: u64 = 64;

pub fn program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let p = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../../panzk-zkvm/artifacts/sem_vm/ssq_launchpad.semstate"
        ))
        .expect("emit panzk/launchpad");
        assert_eq!(
            p.state_abi(),
            Some(StateAbi {
                nargs: 4,
                nouts: 17
            })
        );
        p
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Registry {
    pub shape: Root,
    pub notes: Root,
    pub epoch_slots: u64,
}

impl Registry {
    pub fn key(self) -> ProvenKey {
        ProvenKey {
            terms: h(self.notes, [self.epoch_slots, CLIFF, 0, 0]),
            shapes: vec![self.shape],
            asset: NATIVE,
        }
    }

    pub fn home(self, number: u64) -> Root {
        home_of(&self.key().bound_vk(), None, &ZERO, number)
    }
}

/// A trader's money and tokens in one launch. Its amounts are public, its owner
/// is an address made for this launch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Pocket {
    pub public_key: Root,
    pub owner: Root,
    pub signer: Root,
    pub exit_key: Root,
    /// The account's nonce when the pocket was opened, from which its owner's
    /// wallet makes the pocket's keys again.
    pub view: Root,
    /// Cash, goods, nonce and number of rows left.
    pub balance: Root,
    pub salt: Root,
    pub tape: Root,
    pub last_slot: u64,
    /// Ledger-slot deadline of an active multi-batch window (`0` when inactive).
    pub deadline: u64,
}

fn salt_words(s: [u8; 24]) -> Root {
    let mut b = [0; 32];
    b[..24].copy_from_slice(&s);
    words(&b)
}

impl Pocket {
    /// Salts of two independently encapsulated note records. A wallet
    /// commits to both at funding and reuses their encapsulation seeds
    /// at close, when the final amounts and asset pair are known.
    pub fn exit_key(ticket: [[u8; 24]; 2], public_key: Root) -> Root {
        let [a, b] = ticket.map(salt_words);
        h(h(a, b), public_key)
    }

    /// `DRGSESS1` commitment matching the wallet-side pocket commitment format.
    pub fn session_cm(&self) -> Root {
        let mut w = [0; 11];
        w[..4].copy_from_slice(&self.public_key);
        w[4..7].copy_from_slice(&self.balance[..3]);
        w[7..].copy_from_slice(&self.salt);
        turboshake_block::hash(b"DRGSESS1", &w)
    }

    pub fn live_window(&self, slot: u64, graduated: bool) -> bool {
        self.balance[3] != 0 && slot <= self.deadline && !graduated
    }

    fn leaf(&self) -> Root {
        chain(&[
            self.session_cm(),
            self.owner,
            self.signer,
            self.exit_key,
            self.view,
            self.tape,
            [self.balance[3], self.last_slot, self.deadline, 0],
        ])
    }

    fn refund(&self, p: &Position, ticket: [[u8; 24]; 2]) -> [DrgPool5Note; 2] {
        let [cash, goods, ..] = self.balance;
        let split = if goods == 0 {
            [(NATIVE, cash - cash / 2), (NATIVE, cash / 2)]
        } else {
            [
                (NATIVE, cash),
                (derive_drg_right_sub_asset(&wide(&p.home), 0), goods),
            ]
        };
        split
            .into_iter()
            .enumerate()
            .map(|(i, (asset, n))| {
                let salt = ticket[i];
                DrgPool5Note::standard(note_asset(asset), n, bytes(&self.owner), salt)
            })
            .collect::<Vec<_>>()
            .try_into()
            .unwrap()
    }
}

/// Launch rights remain backed at their issuer. A spent leaf is replaced,
/// never appended to another pool that cannot hold this asset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GoodsNote {
    pub signer: Root,
    pub owner: Root,
    pub amount: u64,
    pub salt: [u8; 24],
}

impl GoodsNote {
    pub fn note(&self, asset: u64) -> DrgPool5Note {
        DrgPool5Note::standard(
            note_asset(asset),
            self.amount,
            bytes(&self.owner),
            self.salt,
        )
    }
    fn leaf(&self, asset: u64) -> Root {
        h(
            h(
                [0x35544f4e475244, 0, 0, 0],
                words(&self.note(asset).commitment()),
            ),
            self.signer,
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Venue {
    pub config: Root,
    pub clock: Root,
    /// Creator's signing account address committed at `Create`; required by `Release`.
    pub creator: Root,
    pub symbol: Root,
    pub reserves: Root,
    /// `[asset, graduation_slot, floor_sol, floor_goods]`.
    pub phase: Root,
    /// None while the curve owns the reserves. Once graduated, the vault
    /// is authoritative and reserves[0..2] must equal its holdings.
    pub pool: Option<Box<Floor>>,
    pub goods_notes: BTreeMap<u8, GoodsNote>,
    pub session_pockets: BTreeMap<u8, Pocket>,
}

/// The one curve a launch may have: `[virtual SOL, virtual tokens, supply, goal]`.
/// With a third of the goal and a fifteenth of the supply added to the real
/// reserves, the curve has sold four fifths of the supply when it holds the goal,
/// at the price that the pool then opens at. Any other pair lets a creator pick
/// a pool that opens far under what the last buyers paid.
pub fn fair_curve(supply: u64, goal: u64) -> Option<Root> {
    const MOST: u64 = 1_000_000_000_000_000;
    // The pool counts whole lamports for a token, so a token has to be worth some.
    (supply >= 1000 && goal >= supply && goal <= MOST)
        .then(|| [goal.div_ceil(3), supply.div_ceil(15), supply, goal])
}

impl Venue {
    /// The reserves after `tokens` are bought (or, negative, sold) on the curve,
    /// rounded so that the product of the effective reserves does not fall.
    /// The leg's program checks that product in the proof.
    pub fn curve(&self, tokens: i64) -> Result<Root, StepError> {
        if self.pool.is_some() || self.phase[1] != 0 || tokens == 0 {
            return Err(StepError::Refused);
        }
        let left = i128::from(self.reserves[1]) - i128::from(tokens);
        // The last token opens the pool, so nobody buys it.
        if left <= 0 {
            return Err(StepError::Refused);
        }
        let x = u128::from(self.config[0]) + u128::from(self.reserves[0]);
        let y = u128::from(self.config[1]) + u128::from(self.reserves[1]);
        let after = u128::from(self.config[1]) + left as u128;
        let cash = x
            .checked_mul(y)
            .ok_or(StepError::Refused)?
            .div_ceil(after)
            .checked_sub(u128::from(self.config[0]))
            .ok_or(StepError::Refused)?;
        Ok([
            u64::try_from(cash).map_err(|_| StepError::Refused)?,
            u64::try_from(left).map_err(|_| StepError::Refused)?,
            self.reserves[2],
            self.reserves[3].checked_add(1).ok_or(StepError::Refused)?,
        ])
    }

    /// One signed trade of a pocket at the price of the curve, or of the pool
    /// once the launch has graduated: its reserves and the pocket's balance after.
    pub fn quote(
        &self,
        home: Root,
        slot: u64,
        index: u8,
        tokens: i64,
    ) -> Result<(Root, Root), StepError> {
        let p = self.session_pockets.get(&index).ok_or(StepError::Refused)?;
        let reserves = if self.pool.is_some() {
            self.trade(home, slot, tokens)?.1
        } else {
            self.curve(tokens)?
        };
        let paid = |now: u64, a: u64, b: u64| {
            u64::try_from(i128::from(now) + i128::from(a) - i128::from(b))
                .map_err(|_| StepError::Refused)
        };
        Ok((
            reserves,
            [
                paid(p.balance[0], self.reserves[0], reserves[0])?,
                paid(p.balance[1], self.reserves[1], reserves[1])?,
                p.balance[2].checked_add(1).ok_or(StepError::Refused)?,
                0,
            ],
        ))
    }

    /// Of the pocket or parked tokens at `index`: the siblings up to the root.
    pub fn siblings(&self, index: u8) -> Result<[Root; 7], StepError> {
        Ok(self.opening(index)?.1)
    }

    pub fn pool_root(&self) -> Result<Root, StepError> {
        let Some(f) = &self.pool else {
            return if self.phase[1..] == [0; 3] {
                Ok(ZERO)
            } else {
                Err(StepError::Refused)
            };
        };
        let v = &f.pool.vault;
        if self.phase[1] == 0
            || f.key.base != self.phase[0]
            || f.key.quote != NATIVE
            || v.quote.checked_add(v.fee_pot) != Some(self.reserves[0])
            || v.base_lots != self.reserves[1]
            || !v.is_backed(&f.key)
        {
            return Err(StepError::Shape(
                "launchpad vault differs from its custody totals",
            ));
        }
        Ok(words(&hash32(
            b"ssq/launchpad/pool/v1",
            &[&f.key.digest(), &f.pool.commitment()],
        )))
    }

    /// Execute the ladder at the same issuer home used for the LP debt.
    /// The pocket receives the exact opposite of both signed movements.
    pub fn trade(
        &self,
        home: Root,
        slot: u64,
        delta_lots: i64,
    ) -> Result<(Floor, Root), StepError> {
        self.pool_root()?;
        let f = self.pool.as_ref().ok_or(StepError::Refused)?;
        let action = AutopoieticMove::TradeWithFeeSplit {
            route: Route::Ladder { delta_lots },
        };
        let epoch = slot.checked_div(self.clock[3]).ok_or(StepError::Refused)?;
        let step = f
            .pool
            .step_at(wide(&home), &f.key, epoch, &action, &ZERO, &Seen::default())
            .map_err(|_| StepError::Refused)?;
        let vault = &step.after.vault;
        let cash = vault
            .quote
            .checked_add(vault.fee_pot)
            .ok_or(StepError::Refused)?;
        if net(&step.moved, NATIVE) != i128::from(cash) - i128::from(self.reserves[0])
            || net(&step.moved, f.key.base)
                != i128::from(vault.base_lots) - i128::from(self.reserves[1])
            || !vault.is_backed(&f.key)
        {
            return Err(StepError::Refused);
        }
        let new = [
            cash,
            vault.base_lots,
            self.reserves[2],
            self.reserves[3].checked_add(1).ok_or(StepError::Refused)?,
        ];
        Ok((
            Floor {
                key: f.key.clone(),
                pool: step.after,
            },
            new,
        ))
    }

    pub fn opening(&self, index: u8) -> Result<(Root, [Root; 7]), StepError> {
        let mut row = [ZERO; POCKETS];
        for (&i, p) in &self.session_pockets {
            *row.get_mut(i as usize).ok_or(StepError::Refused)? = p.leaf();
        }
        for (&i, n) in &self.goods_notes {
            if self.session_pockets.contains_key(&i) || n.amount == 0 {
                return Err(StepError::Refused);
            }
            *row.get_mut(i as usize).ok_or(StepError::Refused)? = n.leaf(self.phase[0]);
        }
        let mut path = [ZERO; 7];
        let mut offset = index as usize;
        for (level, s) in path.iter_mut().enumerate() {
            *s = *row.get(offset ^ 1).ok_or(StepError::Refused)?;
            for j in 0..(POCKETS >> (level + 1)) {
                row[j] = h(row[2 * j], row[2 * j + 1]);
            }
            offset >>= 1;
        }
        Ok((row[0], path))
    }

    pub fn commitment(&self) -> Result<Root, StepError> {
        Ok(chain(&[
            self.config,
            self.clock,
            self.creator,
            self.symbol,
            self.reserves,
            self.phase,
            self.opening(0)?.0,
            self.pool_root()?,
        ]))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    pub home: Root,
    pub inst: Root,
    pub slot: u64,
    pub nonce: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Create {
        symbol: Root,
        config: Root,
        grant: u64,
        /// Creator's signing account address required to authorize `Release`.
        creator: Root,
    },
    Open {
        public_key: Root,
        salt: Root,
        owner: Root,
        signer: Root,
        exit_key: Root,
        view: Root,
        amount: u64,
    },
    /// Custody projection of a single clearing row (pre- or post-graduation).
    Row {
        reserves: Root,
        balances: Root,
        next_salt: Root,
        row: Root,
        windows: u64,
    },
    Release {
        next_salt: Root,
    },
    Close {
        ticket: [[u8; 24]; 2],
    },
    Redeem {
        public_key: Root,
        salt: Root,
        exit_key: Root,
        view: Root,
    },
}

pub struct Transition {
    pub after: Venue,
    pub salt: Root,
    pub claim: Claim,
    pub outputs: Option<[DrgPool5Note; 2]>,
    key: ProvenKey,
    heap: Vec<u64>,
}

impl Transition {
    /// Construct, then execute the emitted SemVM program before exposing
    /// anything to a producer or follower.
    pub fn prepare(
        reg: Registry,
        pos: Position,
        venue: Option<&Venue>,
        index: u8,
        action: Action,
    ) -> Result<Self, StepError> {
        Self::prepare_charged(reg, pos, venue, index, action, 0)
    }

    /// A fee is paid out of the pocket's gross inventory. The caller has
    /// to install exactly this amount as the transaction fee.
    pub fn prepare_charged(
        reg: Registry,
        pos: Position,
        venue: Option<&Venue>,
        index: u8,
        action: Action,
        fee: u64,
    ) -> Result<Self, StepError> {
        if fee != 0 && !matches!(action, Action::Row { .. }) {
            return Err(StepError::Refused);
        }
        let Position {
            home,
            inst,
            nonce,
            slot,
        } = pos;
        if reg.epoch_slots == 0 || reg.notes == home || index as usize >= POCKETS {
            return Err(StepError::Refused);
        }
        let epoch = slot / reg.epoch_slots;
        let mut after = match (venue, action) {
            (
                None,
                Action::Create {
                    symbol,
                    config,
                    grant,
                    creator,
                },
            ) if index == 0 && nonce == 0 => {
                let asset = derive_drg_right_sub_asset(&wide(&home), 0);
                Venue {
                    symbol,
                    config,
                    creator,
                    clock: [epoch, CLIFF, grant, reg.epoch_slots],
                    reserves: [
                        0,
                        config[2].checked_sub(grant).ok_or(StepError::Refused)?,
                        grant,
                        0,
                    ],
                    phase: [asset, 0, 0, 0],
                    pool: None,
                    goods_notes: BTreeMap::new(),
                    session_pockets: BTreeMap::new(),
                }
            }
            (Some(_), Action::Create { .. }) | (None, _) => return Err(StepError::Refused),
            (Some(v), _) => v.clone(),
        };
        let (_, path) = after.opening(index)?;
        let old = after.reserves;
        let phase = after.phase;
        let graduated = phase[1] != 0;
        let mut prior = after
            .session_pockets
            .get(&index)
            .copied()
            .unwrap_or_default();
        let mut next = prior;
        let mut outputs = None;
        let mut exit_salts = [ZERO; 2];
        let mut row = ZERO;
        let mut windows = 1;
        let mut gain = -i64::try_from(fee).map_err(|_| StepError::Refused)?;
        let op = match action {
            Action::Create { .. } => 0,
            Action::Open {
                public_key,
                salt,
                owner,
                signer,
                exit_key,
                view,
                amount,
            } => {
                if after.session_pockets.contains_key(&index)
                    || signer == home
                    || signer == reg.notes
                {
                    return Err(StepError::Refused);
                }
                next = Pocket {
                    public_key,
                    owner,
                    salt,
                    signer,
                    exit_key,
                    view,
                    balance: [amount, 0, 0, 0],
                    tape: ZERO,
                    last_slot: 0,
                    deadline: 0,
                };
                prior = Pocket {
                    public_key,
                    owner,
                    signer,
                    exit_key,
                    view,
                    ..Default::default()
                };
                gain = i64::try_from(amount).map_err(|_| StepError::Refused)?;
                1
            }
            Action::Row {
                reserves,
                balances,
                next_salt,
                row: locked,
                windows: count,
            } => {
                let live = prior.live_window(slot, graduated);
                if graduated {
                    let delta = i64::try_from(i128::from(old[1]) - i128::from(reserves[1]))
                        .map_err(|_| StepError::Refused)?;
                    let (pool, expected) = after.trade(home, slot, delta)?;
                    if expected != reserves {
                        return Err(StepError::Refused);
                    }
                    after.pool = Some(Box::new(pool));
                }
                after.reserves = reserves;
                next.balance = balances;
                next.salt = next_salt;
                next.deadline = if balances[3] == 0 {
                    0
                } else if live {
                    prior.deadline
                } else {
                    let span = count.checked_sub(1).ok_or(StepError::Refused)?;
                    slot.checked_add(span).ok_or(StepError::Refused)?
                };
                row = locked;
                windows = count;
                2
            }
            Action::Release { next_salt } => {
                after.reserves[2] = 0;
                next.balance[1] = prior.balance[1]
                    .checked_add(old[2])
                    .ok_or(StepError::Refused)?;
                next.balance[2] = prior.balance[2].checked_add(1).ok_or(StepError::Refused)?;
                next.balance[3] = 0;
                next.deadline = 0;
                next.salt = next_salt;
                row = chain(&[home, after.creator, after.clock]);
                3
            }
            Action::Close { ticket } => {
                exit_salts = ticket.map(salt_words);
                row = h(exit_salts[0], exit_salts[1]);
                after
                    .session_pockets
                    .remove(&index)
                    .ok_or(StepError::Refused)?;
                gain = -i64::try_from(prior.balance[0]).map_err(|_| StepError::Refused)?;
                let pair = prior.refund(&pos, ticket);
                if prior.balance[1] != 0 {
                    after.goods_notes.insert(
                        index,
                        GoodsNote {
                            signer: prior.signer,
                            owner: prior.owner,
                            amount: pair[1].amount,
                            salt: pair[1].salt,
                        },
                    );
                }
                outputs = Some(pair);
                4
            }
            Action::Redeem {
                public_key,
                salt,
                exit_key,
                view,
            } => {
                let n = after.goods_notes.remove(&index).ok_or(StepError::Refused)?;
                let mut padded = [0; 32];
                padded[..24].copy_from_slice(&n.salt);
                row = words(&padded);
                prior = Pocket {
                    public_key,
                    owner: n.owner,
                    signer: n.signer,
                    exit_key,
                    view,
                    balance: [0, n.amount, 0, 0],
                    ..Pocket::default()
                };
                next = Pocket { salt, ..prior };
                5
            }
        };
        if op == 2 || op == 3 {
            if !after.session_pockets.contains_key(&index) {
                return Err(StepError::Refused);
            }
            next.last_slot = slot;
            next.tape = h(
                prior.tape,
                chain(&[
                    row,
                    [slot, after.reserves[3], prior.balance[2], next.balance[3]],
                    prior.session_cm(),
                    next.session_cm(),
                ]),
            );
        }
        if (1..=3).contains(&op) || op == 5 {
            after.session_pockets.insert(index, next);
        }
        if op == 2 && !graduated && after.reserves[0] >= after.config[3] {
            after.phase = [phase[0], slot, after.reserves[0], after.reserves[1]];
            let r = CurveReserveState {
                sol_reserve: after.reserves[0],
                token_reserve: after.reserves[1],
            };
            after.pool = Some(Box::new(
                Floor::open(wide(&home), r, epoch)
                    .map_err(|_| StepError::Shape("launchpad graduation"))?,
            ));
        }
        let before = venue.map(Venue::commitment).transpose()?.unwrap_or(ZERO);
        let commitment = after.commitment()?;
        let salt = outputs.as_ref().map_or_else(
            || {
                if op == 1 {
                    chain(&[
                        inst,
                        home,
                        before,
                        next.leaf(),
                        [nonce, op, index.into(), next.balance[0]],
                    ])
                } else {
                    chain(&[inst, home, before, commitment, [nonce, op, index.into(), 0]])
                }
            },
            |notes| shield_salt(&notes[..if prior.balance[1] == 0 { 2 } else { 1 }], nonce),
        );
        let other = match op {
            0 => None,
            2 | 3 | 5 => Some(prior.signer),
            _ => Some(reg.notes),
        };
        let tx = tx_of(&salt, &[], std::iter::once(home).chain(other));
        let key = reg.key();
        let claim = Claim::Leg {
            tx,
            key: home,
            nonce,
            slot,
            vk: key.bound_vk(),
            before,
            commitment,
            moves: Moves::lamports(gain),
        };
        let mut gross = next.balance;
        gross[0] = gross[0].checked_add(fee).ok_or(StepError::Refused)?;
        let mut heap = vec![
            tx,
            home,
            inst,
            [nonce, slot, op, index.into()],
            reg.notes,
            after.config,
            after.clock,
            after.creator,
            after.symbol,
            old,
            after.reserves,
            phase,
            prior.public_key,
            prior.owner,
            prior.signer,
            prior.balance,
            gross,
            prior.salt,
            next.salt,
            prior.tape,
            row,
            [prior.last_slot, windows, epoch, slot % reg.epoch_slots],
        ];
        heap.extend(path);
        heap.push(prior.exit_key);
        heap.push([prior.deadline, 0, 0, 0]);
        heap.push(venue.map(Venue::pool_root).transpose()?.unwrap_or(ZERO));
        heap.push(after.pool_root()?);
        let depth = phase[2].min(phase[3]).max(1);
        heap.push([phase[2] / depth, phase[2] % depth, 0, 0]);
        heap.push([fee, 0, 0, 0]);
        heap.extend(exit_salts);
        heap.push(prior.view);
        let t = Self {
            after,
            salt,
            claim,
            outputs,
            key,
            heap: heap.into_flattened(),
        };
        t.execute()?;
        Ok(t)
    }

    fn execute(&self) -> Result<SemExecution, StepError> {
        let Claim::Leg {
            before,
            commitment,
            moves,
            ..
        } = &self.claim
        else {
            return Err(StepError::Refused);
        };
        let place = Place::of(&self.heap[8..12].try_into().unwrap(), &self.claim)
            .ok_or(StepError::Refused)?;
        let run = program().execute_with_args(
            0,
            0,
            0,
            &self.key.terms,
            FUEL,
            *before,
            self.heap.clone(),
        )?;
        let s = &run.statement;
        let mut expected = [0; 17];
        expected[1] = moves.lamports as u64;
        expected[3..].copy_from_slice(&place.outs());
        if s.outcome != SemOutcome::Ok || s.settled_root != *commitment || s.outs != expected {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    pub fn prove(&self, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let room = SemTileCounts {
            activations: vec![1],
            arena_words: 4096,
            hash_ops: 128,
        };
        let exec = self.execute()?;
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("launchpad room"));
        }
        Ok(LastWireProof::of(
            program(),
            exec,
            LastOpening::ROOM,
            &room,
            seed,
        )?)
    }

    pub fn call(
        &self,
        inst: &Root,
        shape: &Descriptor,
        seed: [u8; 32],
    ) -> Result<ProgramCall, String> {
        if self.key.shapes != [shape.digest()] {
            return Err("unregistered launchpad descriptor".into());
        }
        let proof = self
            .prove(seed)
            .map_err(|e| format!("launchpad proof: {e:?}"))?;
        let bytes = ProvenLeg {
            key: self.key.clone(),
            shape: shape.clone(),
            proof,
        }
        .node_bytes()
        .map_err(|e| format!("{e:?}"))?;
        let call = ProgramCall::from_node_bytes(&bytes)?;
        call.check_node(inst, &self.claim)?;
        Ok(call)
    }
}

/// A shape recording has no dependency on the descriptor it generates.
pub fn recording() -> Result<Transition, StepError> {
    let r = Registry {
        shape: [9; 4],
        notes: [4; 4],
        epoch_slots: 10,
    };
    let pos = Position {
        home: r.home(0),
        inst: [3; 4],
        nonce: 0,
        slot: 30,
    };
    Transition::prepare(
        r,
        pos,
        None,
        0,
        Action::Create {
            symbol: [5; 4],
            config: [600000, 1000, 10000, 100000],
            grant: 1000,
            creator: [11; 4],
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    const R: Registry = Registry {
        shape: [9; 4],
        notes: [4; 4],
        epoch_slots: 10,
    };

    fn at(nonce: u64, slot: u64) -> Position {
        Position {
            home: R.home(0),
            inst: [3; 4],
            nonce,
            slot,
        }
    }

    fn funded() -> Transition {
        let genesis = recording().unwrap();
        Transition::prepare(
            R,
            at(1, 31),
            Some(&genesis.after),
            127,
            Action::Open {
                public_key: [31; 4],
                owner: [8; 4],
                signer: [11; 4],
                exit_key: Pocket::exit_key([[87; 24], [88; 24]], [31; 4]),
                view: [15; 4],
                salt: [7; 4],
                amount: 200001,
            },
        )
        .unwrap()
    }

    #[test]
    fn launchpad_funding_and_refund_bind_place_amount_and_path() {
        let mut t = funded();
        let p = &t.after.session_pockets[&127];
        assert_eq!(p.balance, [200001, 0, 0, 0]);
        assert!(
            Transition::prepare(
                R,
                at(2, 32),
                Some(&t.after),
                127,
                Action::Close {
                    ticket: [[88; 24], [89; 24]]
                }
            )
            .is_err()
        );
        let mut c = Transition::prepare(
            R,
            at(2, 32),
            Some(&t.after),
            127,
            Action::Close {
                ticket: [[87; 24], [88; 24]],
            },
        )
        .unwrap();
        let notes = c.outputs.unwrap();
        assert_eq!(notes[0].amount + notes[1].amount, 200001);
        assert!(
            notes
                .iter()
                .all(|n| n.owner_root == bytes(&p.owner) && n.is_standard())
        );
        assert_ne!(notes[0].commitment(), notes[1].commitment());
        assert_eq!(
            c.after.commitment().unwrap(),
            recording().unwrap().after.commitment().unwrap()
        );
        assert!(
            Transition::prepare(
                R,
                at(3, 33),
                Some(&c.after),
                127,
                Action::Close {
                    ticket: [[87; 24], [88; 24]]
                }
            )
            .is_err()
        );
        for i in [
            0, 4, 8, 12, 13, 15, 16, 20, 24, 36, 40, 48, 52, 56, 64, 72, 86, 88, 112, 116,
        ] {
            t.heap[i] ^= 1;
            assert!(t.execute().is_err(), "funding word {i}");
            t.heap[i] ^= 1;
        }
        for i in [0, 4, 12, 52, 60, 62, 68, 76, 88] {
            c.heap[i] ^= 1;
            assert!(c.execute().is_err(), "payout word {i}");
            c.heap[i] ^= 1;
        }
    }

    #[test]
    fn launchpad_cliff_requires_creator_signer_and_consumes_grant() {
        let t = funded();
        // Finding A control: an attacker opens a pocket with owner == creator ([11;4])
        // but an unrelated signer ([99;4]). At the cliff epoch, Release must refuse.
        let attacker = Transition::prepare(
            R,
            at(2, 32),
            Some(&t.after),
            5,
            Action::Open {
                public_key: [41; 4],
                owner: [11; 4],
                signer: [99; 4],
                exit_key: h([77; 4], [41; 4]),
                view: [15; 4],
                salt: [19; 4],
                amount: 2,
            },
        )
        .unwrap();
        let grant = Action::Release { next_salt: [32; 4] };
        assert!(Transition::prepare(R, at(3, 2590), Some(&attacker.after), 5, grant).is_err());
        // Creator's own pocket (signer == creator == [11;4]) fails before cliff, succeeds at cliff once.
        assert!(Transition::prepare(R, at(3, 2589), Some(&attacker.after), 127, grant).is_err());
        let released =
            Transition::prepare(R, at(3, 2590), Some(&attacker.after), 127, grant).unwrap();
        assert_eq!(
            released.after.session_pockets[&127].balance,
            [200001, 1000, 1, 0]
        );
        assert!(Transition::prepare(R, at(4, 2591), Some(&released.after), 127, grant).is_err());
        let close = Transition::prepare(
            R,
            at(4, 2591),
            Some(&released.after),
            127,
            Action::Close {
                ticket: [[87; 24], [88; 24]],
            },
        )
        .unwrap();
        check_pair(&close, 200001, 1000);
        let redeem = Action::Redeem {
            public_key: [43; 4],
            salt: [44; 4],
            exit_key: h([45; 4], [43; 4]),
            view: [15; 4],
        };
        let entered = Transition::prepare(R, at(5, 2592), Some(&close.after), 127, redeem).unwrap();
        assert_eq!(entered.after.session_pockets[&127].balance, [0, 1000, 0, 0]);
        assert!(entered.after.goods_notes.is_empty());
        assert!(Transition::prepare(R, at(6, 2593), Some(&entered.after), 127, redeem).is_err());
    }

    fn check_pair(close: &Transition, money: u64, goods: u64) {
        let [a, b] = close.outputs.unwrap();
        assert_eq!((a.asset_id, a.amount), (note_asset(NATIVE), money));
        assert_eq!(
            (b.asset_id, b.amount),
            (note_asset(close.after.phase[0]), goods)
        );
        assert_eq!(
            (a.owner_root, b.owner_root),
            (bytes(&[8; 4]), bytes(&[8; 4]))
        );
        assert_eq!(
            close.after.goods_notes[&127]
                .note(close.after.phase[0])
                .commitment(),
            b.commitment()
        );
        assert!(a.is_standard() && b.is_standard());
        assert!(!close.after.session_pockets.contains_key(&127));
    }

    #[test]
    fn fee_is_a_real_outflow_and_cannot_be_charged_twice() {
        let t = funded();
        let quote = |amount| Action::Row {
            reserves: [100000, 8000, 1000, 1],
            balances: [amount, 1000, 1, 0],
            next_salt: [99; 4],
            row: [58; 4],
            windows: 1,
        };
        let clear =
            Transition::prepare_charged(R, at(2, 33), Some(&t.after), 127, quote(95001), 5000)
                .unwrap();
        assert!(matches!(clear.claim, Claim::Leg {moves,..} if moves.lamports == -5000));
        for cash in [100001, 90001] {
            assert!(
                Transition::prepare_charged(R, at(2, 33), Some(&t.after), 127, quote(cash), 5000)
                    .is_err()
            );
        }
    }

    #[test]
    fn launchpad_post_graduation_exits_goods_and_silent_window_retires_by_clock() {
        // Open pocket 1 (small 2-lamport pocket that will lock 256 and go silent)
        // alongside pocket 127 (creator's funded pocket).
        let t1 = funded();
        let t2 = Transition::prepare(
            R,
            at(2, 32),
            Some(&t1.after),
            1,
            Action::Open {
                public_key: [51; 4],
                owner: [52; 4],
                signer: [53; 4],
                exit_key: Pocket::exit_key([[54; 24], [55; 24]], [51; 4]),
                view: [15; 4],
                salt: [55; 4],
                amount: 2,
            },
        )
        .unwrap();

        // Finding C + DF123 #28021: pocket 1 locks a 256-slot horizon at S=33
        // (live on 33..=288, retires at S+H = 289) and goes silent.
        let silent = Transition::prepare(
            R,
            at(3, 33),
            Some(&t2.after),
            1,
            Action::Row {
                reserves: [0, 9000, 1000, 1],
                balances: [2, 0, 1, 255],
                next_salt: [56; 4],
                row: [57; 4],
                windows: 256,
            },
        )
        .unwrap();
        assert_eq!(silent.after.session_pockets[&1].deadline, 33 + 256 - 1);
        // At last live slot S+H-1 = 288 (before graduation), pocket 1 cannot close early.
        assert!(
            Transition::prepare(
                R,
                at(4, 288),
                Some(&silent.after),
                1,
                Action::Close {
                    ticket: [[54; 24], [55; 24]]
                }
            )
            .is_err()
        );
        // At S+H = 289 (ledger clock!), pocket 1 retires and exits cleanly.
        let retired = Transition::prepare(
            R,
            at(4, 289),
            Some(&silent.after),
            1,
            Action::Close {
                ticket: [[54; 24], [55; 24]],
            },
        )
        .unwrap();
        assert_eq!(
            retired.outputs.unwrap()[0].amount + retired.outputs.unwrap()[1].amount,
            2
        );

        // Pocket 127 trades freely IMMEDIATELY at slot 34 while pocket 1's 256-row window is silent!
        let bad = |cost: u64, n, left| Action::Row {
            reserves: [cost, 8000, 1000, 2],
            balances: [200001 - cost, 1000, n, left],
            next_salt: [22; 4],
            row: [33; 4],
            windows: 1,
        };
        for action in [bad(1, 1, 0), bad(100000, 0, 0), bad(100000, 1, 1)] {
            assert!(Transition::prepare(R, at(4, 34), Some(&silent.after), 127, action).is_err());
        }
        // Pocket 127 buys 1000 goods for 100_000 lamports and graduates the venue atomically.
        let grad =
            Transition::prepare(R, at(4, 34), Some(&silent.after), 127, bad(100000, 1, 0)).unwrap();
        assert_eq!(grad.after.phase[1..], [34, 100000, 8000]);
        let Floor { key, pool } = grad.after.pool.as_deref().unwrap();
        let vault = grad.after.pool_root().unwrap();
        assert_ne!(vault, ZERO);
        let mixed = Transition::prepare(
            R,
            at(5, 35),
            Some(&grad.after),
            127,
            Action::Close {
                ticket: [[87; 24], [88; 24]],
            },
        )
        .unwrap();
        check_pair(&mixed, 100001, 1000);
        assert_eq!(mixed.after.pool_root().unwrap(), vault);
        let mut changed = grad.after.clone();
        changed.pool.as_mut().unwrap().pool.vault.quote += 1;
        assert!(changed.commitment().is_err());
        assert_eq!((pool.vault.quote, pool.vault.base_lots), (100000, 8000));
        assert!(pool.vault.is_backed(key));

        // Graduation also retires pocket 1's silent window immediately (even before slot 2593).
        let p1_after_grad = Transition::prepare(
            R,
            at(5, 35),
            Some(&grad.after),
            1,
            Action::Close {
                ticket: [[54; 24], [55; 24]],
            },
        )
        .unwrap();
        assert!(!p1_after_grad.after.session_pockets.contains_key(&1));

        let v = &p1_after_grad.after;
        let (_, reserves) = v.trade(R.home(0), 36, -1000).unwrap();
        let cash = 200001 - reserves[0];
        let sale = |paid, windows| Action::Row {
            reserves,
            balances: [paid, 0, 2, windows - 1],
            next_salt: [23; 4],
            row: [34; 4],
            windows,
        };
        assert!(Transition::prepare(R, at(6, 36), Some(v), 127, sale(cash + 1, 1)).is_err());
        assert!(Transition::prepare(R, at(6, 36), Some(v), 127, sale(cash, 8)).is_err());
        let sold = Transition::prepare(R, at(6, 36), Some(v), 127, sale(cash, 1)).unwrap();
        assert!(cash > 100001);
        assert_ne!(sold.after.pool_root().unwrap(), vault);
        let rel = Transition::prepare(
            R,
            at(7, 2590),
            Some(&sold.after),
            127,
            Action::Release { next_salt: [24; 4] },
        )
        .unwrap();
        let closed = Transition::prepare(
            R,
            at(8, 2591),
            Some(&rel.after),
            127,
            Action::Close {
                ticket: [[87; 24], [88; 24]],
            },
        )
        .unwrap();
        check_pair(&closed, cash, 1000);
    }

    #[test]
    fn a_curve_trade_pays_its_price_and_the_pool_opens_there() {
        for (supply, goal, grant) in [(1_000_000, 20_000_000, 0), (1_000_000_000, 1_000_000_000, 100_000_000), (1000, 1000, 1)] {
            let config = fair_curve(supply, goal).unwrap();
            let v = Transition::prepare(
                R,
                at(0, 30),
                None,
                0,
                Action::Create { symbol: [5; 4], config, grant, creator: [11; 4] },
            )
            .unwrap()
            .after;
            let open = Action::Open {
                public_key: [31; 4],
                owner: [8; 4],
                signer: [11; 4],
                exit_key: [1; 4],
                view: [1, 0, 0, 0],
                salt: [7; 4],
                amount: 3 * goal,
            };
            let mut v = Transition::prepare(R, at(1, 31), Some(&v), 3, open).unwrap().after;
            let trade = |v: &Venue, nonce: u64, tokens: i64, less: u64| {
                let (reserves, mut balances) = v.quote(R.home(0), 30 + nonce, 3, tokens)?;
                let reserves = [reserves[0] - less, reserves[1], reserves[2], reserves[3]];
                balances[0] += less;
                let row = Action::Row { reserves, balances, next_salt: [60 + nonce; 4], row: [9; 4], windows: 1 };
                Transition::prepare(R, at(nonce, 30 + nonce), Some(v), 3, row).map(|t| t.after)
            };
            let some = (supply / 10) as i64;
            // A lamport less than the curve asks is refused by the program.
            assert!(trade(&v, 2, some, 1).is_err());
            let bought = trade(&v, 2, some, 0).unwrap();
            // Straight back never pays more than it cost.
            let back = trade(&bought, 3, -some, 0).unwrap();
            assert!(back.session_pockets[&3].balance[0] <= 3 * goal);
            assert!(trade(&bought, 3, -some - 1, 0).is_err());
            assert!(trade(&v, 2, v.reserves[1] as i64, 0).is_err());
            // Buy up to the goal, and compare the curve's price with the pool's.
            v = bought;
            let mut nonce = 3;
            while v.pool.is_none() {
                v = trade(&v, nonce, (supply / 100).max(1) as i64, 0).unwrap();
                nonce += 1;
            }
            let curve = u128::from(config[0] + v.reserves[0]) * 1000 / u128::from(config[1] + v.reserves[1]);
            let pool = u128::from(v.reserves[0]) * 1000 / u128::from(v.reserves[1]);
            assert!(pool * 100 >= curve * 90 && pool * 100 <= curve * 120, "{curve} {pool}");
            trade(&v, nonce, -1, 0).unwrap();
        }
        for (supply, goal) in [(999, 5000), (5000, 4999), (0, 0), (1000, u64::MAX)] {
            assert!(fair_curve(supply, goal).is_none());
        }
    }

    #[test]
    fn a_curve_that_paid_for_released_tokens_has_no_price_for_all_the_others() {
        let config = fair_curve(1000, 1_000_000).unwrap();
        let mut v = recording().unwrap().after;
        (v.config, v.clock[2]) = (config, 100);
        // 200 tokens were bought, and then 100 released ones sold.
        v.reserves = [0, 900, 0, 0];
        let bought = v.curve(200).unwrap();
        v.reserves = bought;
        assert!(v.curve(-200).is_ok());
        v.reserves = v.curve(-100).unwrap();
        assert!(v.curve(-200).is_err(), "no SOL is left for the last of them");
        assert!(v.curve(-99).is_ok());
    }
}
