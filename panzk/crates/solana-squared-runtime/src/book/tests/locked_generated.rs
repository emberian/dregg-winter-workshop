// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated batches of two and three actions. An action is tried alone before a batch takes it, and once the batch is locked nobody can leave it out: so whatever goes through one by one has to
//! go through together. Every batch here is made by whoever proposes it, by a member, and again from its script; all three have to agree, and it has to be provable within its room.
//!
//! `SSQ_BOOK_CASES` is how many batches a run makes and `SSQ_BOOK_SEED` the first seed. A failure names its seed, and the fewest of its actions that still fail.
use super::*;
use crate::markets::tests::{Net, User, two as two_users};
use crate::markets::{MarketQuote, holding, leg_message, quote};
use crate::seeded::Rng;
use panzk_zkvm::solana_squared::fission_lob::{MakerOrder, Quote};
use panzk_zkvm::solana_squared::step::CHANGE_PLACES;

/// Somebody with an account: an Ed25519 key, or one-time keys by generation.
enum Who {
    Key(User),
    Once(Root, Vec<Keys>),
}

impl Who {
    fn at(&self) -> Root {
        match self {
            Who::Key(u) => u.at(0),
            Who::Once(at, _) => *at,
        }
    }

    fn signer(&self) -> Option<&User> {
        if let Who::Key(u) = self { Some(u) } else { None }
    }

    /// The keys that the account is under now.
    fn keys(&self, l: &Ledger) -> Option<&Keys> {
        let Who::Once(at, all) = self else { return None };
        let vk = narrow(&vk_account(l, at).ok()?.vk)?;
        all.iter().find(|k| k.vk() == vk)
    }

    /// Its word for the leg that moves `m` in `tx`, with the ledger as `l` has it, and `skip` one-time keys left out. The second is the public key that goes with it.
    fn word(&self, inst: &Root, l: &Ledger, tx: Root, m: Moves, skip: u64, until: Option<u64>) -> Option<(String, String)> {
        match self {
            Who::Key(u) => Some((u.sign(&leg_message(inst, l, tx, u.at(0), &u.pk(), m).ok()?), u.hex())),
            Who::Once(at, _) => {
                let (v, keys) = (vk_account(l, at).ok()?, self.keys(l)?);
                let (before, nonce) = (narrow(&v.commitment)?, v.nonce.checked_add(skip)?);
                let claim = Claim::Leg { tx, key: *at, commitment: before, moves: m, before, vk: keys.vk(), nonce, slot: until.unwrap_or(l.slot) };
                let s = keys.sign(nonce, &claim.digest(inst)?)?;
                Some((hex::encode(until.map_or_else(|| s.to_bytes(), |last| s.to_bytes_until(last))), String::new()))
            }
        }
    }
}

/// How an action comes into the batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Way {
    Open,
    Ticket,
    Blind,
}

struct Street {
    sequencer: Env,
    member: Env,
    state: DeskState,
    who: Vec<Who>,
    /// Whoever pays for the blind orders, and does nothing else in the open.
    payers: [User; 2],
    boxed: DrgPool5Note,
    /// Names that two want, and one that nobody else does; an agent, and a contract that pays for a cheaper kernel.
    names: Vec<MempoolAction>,
    agent: Root,
    contract: Root,
    /// What only this network has, for the batch after its state.
    more: Vec<MempoolAction>,
    _net: Option<tempfile::TempDir>,
}

fn has(l: &Ledger, k: &Root, asset: u64) -> u64 {
    l.get(k).map_or(0, |a| net(&a.holds(), asset).max(0) as u64)
}

const BOX_FEE: u64 = 700;

impl Street {
    fn slot(&self) -> u64 {
        self.state.ledger.slot + 1
    }

    /// Make a batch of `entries` and `actions` and go on from it.
    fn goes(&mut self, entries: Vec<Entry>, actions: Vec<MempoolAction>) {
        let p = self.public(entries, actions.into_iter().map(Into::into).collect());
        let a = assemble(&mut self.sequencer, &self.state, &p, &[], true).unwrap();
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        self.state = a.after;
    }

    fn public(&self, entries: Vec<Entry>, items: Vec<PublicItem>) -> PublicPart {
        PublicPart {
            slot: self.state.tip.slot + 1, inbox: self.state.ledger.inbox, deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
            items, prices: [1, 1, 1_000], ..PublicPart::default()
        }
    }

    /// The ledger as the first action of the next batch finds it.
    fn next(&self) -> Ledger {
        let mut b = Batch::new(self.member.inst, &self.state.ledger);
        b.tick();
        b.ledger().clone()
    }

    fn pay(l: u64, k: &Root) -> Entry {
        Entry { of: Deposit::value(l, wide(k)), brings: vec![] }
    }

    /// Those with one-time keys, whoever pays for blind orders, and a box that has its note's lamports.
    fn people(&mut self, funds: Vec<Entry>) {
        let inst = self.member.inst;
        let mut once = vec![];
        for n in 0..3u8 {
            let first = Keys::new([0x90 + n; 32]);
            let at = home_of(&first.vk(), None, &PLAIN, 0);
            let next = [0, 1].map(|c| first.next(0, c).unwrap());
            once.push(Who::Once(at, std::iter::once(first).chain(next).collect()));
        }
        let create = |w: &Who| match w {
            Who::Key(u) => u.create(),
            Who::Once(_, k) => MempoolAction::CreateAccount { vk: k[0].vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None },
        };
        let mut makes: Vec<_> = once.iter().map(create).collect();
        makes.extend(self.payers.iter().map(User::create));
        let b = NoteBox { notes: self.member.pool.as_ref().unwrap().notes, note: self.boxed.commitment(), lamports: self.boxed.amount, fee: BOX_FEE, memo: [0; 32] };
        // The network's first deposits come first.
        funds.chunks(2).for_each(|e| self.goes(e.to_vec(), vec![]));
        let mut entries = vec![];
        entries.extend(once.iter().map(|w| Self::pay(SOL, &w.at())));
        entries.extend(self.payers.iter().map(|u| Self::pay(SOL, &u.at(0))));
        entries.push(Self::pay(self.boxed.amount + BOX_FEE, &b.address()));
        // One proof has room for few of them.
        makes.into_iter().for_each(|a| self.goes(vec![], vec![a]));
        entries.chunks(2).for_each(|e| self.goes(e.to_vec(), vec![]));
        // The second is two one-time keys before the last that signs a leg, and the third has none left but for its change.
        for (w, skip) in [(&once[1], CHANGE_PLACES - 1), (&once[2], dsig_solana_wire::ledger_run::LEG_KEYS - 1)] {
            let one = Self::moves(&inst, &self.next(), w, None, [1, 0, 0], NATIVE, [skip, 77, 0, 0], [skip, 0], None).unwrap();
            self.goes(vec![], vec![one]);
        }
        self.who.extend(once);
        self.names = [("alice", 1u8), ("alice", 2), ("bob", 3)].map(|(name, n)| {
            use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx, job::Job};
            let job = Job {
                secret: [n; 32], random: [n ^ 0x40; 32], scope: self.state.names.dir.directory_scope(), guardians: [0; 32], replaces: None, account: [n; 32], solana: [n; 32], payment: payment(n), name: name.into(),
            };
            let tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(dsig_slab::micro_voleith::MicroVoleithProfile::Qrom128)).unwrap();
            MempoolAction::Name { tx_hex: hex::encode(tx.to_bytes()) }
        }).to_vec();
    }

    /// An agent and a contract, where the members vouch for what they do.
    fn desk(&mut self) {
        self.goes(vec![], vec![Self::makes_agent(0), Self::makes_contract(0)]);
        (self.agent, self.contract) = (*self.state.agents.keys().next().unwrap(), *self.state.kernel_contracts.keys().next().unwrap());
    }

    fn makes_agent(number: u64) -> MempoolAction {
        let terms = agent::Terms { least: 5_000, reserve: 1, epoch_cap: 1, epoch_slots: 100, bounty: 5_000, room: 2, words: 16, lapse: 3_600, delay: 1_800, asset_caps: vec![], soon_vks: vec![], asks: None, beacon: agent::Beacon { depth: 6, roots: vec![[1, 2, 3, 4]] } };
        MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(Mind::Vk(Brain::letters().digest()).to_bytes()), number, brain: None }
    }

    /// For the kernel `x = c * a + c * b` on words `c, a, b, lo, hi, lo, hi, x`.
    fn makes_contract(number: u64) -> MempoolAction {
        let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
        let form = |ts: &[(u32, bool)]| {
            let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
            [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
        };
        let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
        let muls: Vec<u8> = [0, 1, 3, 4, 0, 2, 5, 6].into_iter().flat_map(|w| form(&[(w, false)])).collect();
        let slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
        let slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();
        let terms = KernelTerms { owner: [1; 32], sponsor: [2; 32], given: 3, weights: Default::default(), reward: 10, max_steps: 256, max_nodes: 256, number };
        let mut w = BinWriter::new();
        write_kernel_bounty_terms(&mut w, &terms);
        MempoolAction::KernelBountyCreate { terms_hex: hex::encode(w.finish()), slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) }
    }

    /// `amounts` are lamports, tokens and the fee, from `from` to `to` or out to L1.
    #[allow(clippy::too_many_arguments)]
    fn moves(inst: &Root, l: &Ledger, from: &Who, to: Option<&Who>, amounts: [u64; 3], asset: u64, salt: Root, skips: [u64; 2], until: Option<u64>) -> Option<MempoolAction> {
        let [lamports, tokens, fee] = amounts;
        let out = [0xE7; 32];
        let exits: Vec<Crossing> = to.is_none().then(|| Crossing::value(key_of(&out), lamports)).into_iter().collect();
        let tx = tx_of(&salt, &exits, std::iter::once(from.at()).chain(to.map(Who::at)));
        let of = |lamports: i64, tokens: i64| Moves { lamports, asset: if tokens == 0 { NATIVE } else { asset }, amount: tokens };
        let gone = i64::try_from(lamports.checked_add(fee)?).ok()?;
        let tokens_moved = i64::try_from(tokens).ok()?;
        let (mut auth, mut signer) = from.word(inst, l, tx, of(-gone, -tokens_moved), skips[0], until)?;
        if let Some(to) = to {
            let (a, s) = to.word(inst, l, tx, of(lamports as i64, tokens_moved), skips[1], until)?;
            auth = format!("{auth},{a}");
            signer = format!("{signer},{s}");
        }
        Some(MempoolAction::TransferOrExit {
            salt, from: from.at(), from_new_commitment: PLAIN, to: to.map(Who::at), to_new_commitment: to.map(|_| PLAIN), to_new_vk: None,
            exit_recipient_hex: to.is_none().then(|| hex::encode(out)), lamports, asset, token_amount: tokens, fee, auth_hex: auth, signer_pubkey_hex: Some(signer).filter(|s| s != "" && s != ","),
        })
    }

    /// An amount about which something changes: nothing, one, all of `has` and one more or less, the ledger's limit, or some of it.
    fn amount(r: &mut Rng, has: u64) -> u64 {
        match r.below(14) {
            0 => 0,
            1 => 1,
            2 => has,
            3 => has.saturating_add(1),
            4 => has.saturating_sub(1),
            5 => has / 2 + 1,
            6 => LIMIT - 1,
            7 => LIMIT,
            8 => u64::MAX,
            9 => 1 + r.below(10),
            _ => 1 + r.below((has / 3).max(1)),
        }
    }

    /// The action that `r` draws, signed for the ledger `l`. `None`: a drawn action that nobody can sign.
    fn action(&self, r: &mut Rng, l: &Ledger, way: Way) -> Option<MempoolAction> {
        let inst = self.member.inst;
        let (n, m) = (self.who.len() as u64, r.below(self.who.len() as u64));
        let (from, to) = (&self.who[m as usize], &self.who[((m + 1 + r.below(n - 1)) % n) as usize]);
        let keyed: Vec<&User> = self.who.iter().filter_map(Who::signer).collect();
        let user = (!keyed.is_empty()).then(|| keyed[r.below(keyed.len() as u64) as usize]);
        let pool = self.member.pool.as_ref()?;
        let fee = [0, 1, 500, 5_000][r.below(4) as usize];
        let until = l.slot + r.below(3);
        let skip = [0, 0, 0, 1, 7, 1_023][r.below(6) as usize];
        let salt = [r.next(), r.next(), 3, way as u64];
        // A blind order says what it holds by its size, and only some kinds may be blind.
        let kind = if way == Way::Blind { [0, 1, 5, 5, 8][r.below(5) as usize] } else { r.below(21 + 3 * self.more.len() as u64) };
        let token = pool.amm.asset;
        let some = |r: &mut Rng, k: &Root| Self::amount(r, has(l, k, NATIVE).saturating_sub(fee));
        Some(match kind {
            // To somebody, or out, of all that may be had.
            0 | 1 => {
                let (tokens, lamports) = (if r.below(3) == 0 { Self::amount(r, has(l, &from.at(), token)) } else { 0 }, some(r, &from.at()));
                let to = (kind == 0).then_some(to);
                Self::moves(&inst, l, from, to, [lamports, if to.is_some() { tokens } else { 0 }, fee], token, salt, [skip, 0], (r.below(3) == 0).then_some(until))?
            }
            // A change of key by itself, or with what the next key signs.
            2 | 3 => {
                let who = self.who.iter().filter(|w| matches!(w, Who::Once(..))).nth(r.below(3) as usize)?;
                let (now, v, Who::Once(at, all)) = (who.keys(l)?, vk_account(l, &who.at()).ok()?, who) else { return None };
                let next = &all[1 + r.below(2) as usize];
                let first = now.generation() * dsig_solana_wire::ledger_run::GENERATION;
                let nonce = [v.nonce, v.nonce + 1, first + dsig_solana_wire::ledger_run::LEG_KEYS][r.below(3) as usize];
                let auth_hex = hex::encode(now.changes(at, &next.vk(), nonce, &inst)?.to_bytes());
                let then = (kind == 3).then(|| {
                    // As the ledger is once the change is made.
                    let mut b = Batch::new(inst, l);
                    b.change_key(*at, next.vk(), now.changes(at, &next.vk(), nonce, &inst)?).ok()?;
                    let l = b.ledger();
                    let lamports = some(r, at);
                    Self::moves(&inst, l, who, (r.below(2) == 0).then_some(&self.who[0]), [lamports, 0, fee], token, salt, [0, 0], None).map(Box::new)
                });
                if kind == 3 && matches!(then, Some(None)) {
                    return None;
                }
                MempoolAction::ChangeKey { account: *at, next: next.vk(), auth_hex, then: then.flatten() }
            }
            // An account that is there, or a new one, or one that two make.
            4 => MempoolAction::CreateAccount { vk: from.keys(l).map_or_else(|| from.signer().map(|u| vk_of(&VkDesc::Signer(u.pk()))), |k| Some(k.vk()))?, commitment: PLAIN, number: r.below(4), signer_pubkey_hex: None },
            // The pool, by an Ed25519 key or a one-time one.
            5 | 6 => {
                let sell = r.below(2) == 0;
                if let Some(p) = pool.proved {
                    let (at, v) = (from.at(), vk_account(l, &from.at()).ok()?);
                    let amount = Self::amount(r, has(l, &at, if sell { p.key.asset } else { NATIVE }).saturating_sub(if sell { 0 } else { fee }));
                    let least = [0, 1, amount, LIMIT - 1][r.below(4) as usize];
                    let o = orders::Order { market: p.at, asset: p.key.asset, sell, amount, least, fee, last: until };
                    let s = from.keys(l)?.sign(v.nonce, &o.said(&inst, &at, v.nonce))?;
                    MempoolAction::FissionOrder { owner_key: at, signer_pubkey_hex: String::new(), sell, amount, least, fee, until, signature_hex: hex::encode(s.to_bytes()) }
                } else {
                    let u = user?;
                    let at = u.at(0);
                    let amount = Self::amount(r, has(l, &at, if sell { token } else { NATIVE }).saturating_sub(if sell { 0 } else { fee }));
                    let least = [0, 1, amount, LIMIT - 1][r.below(4) as usize];
                    let o = Order { pool: wide(&pool.pool), asset: token, ask: Ask { sell, amount, least }, fee, until };
                    let signature_hex = u.sign(&o.signed_digest(&inst, &at, vk_account(l, &at).ok()?.nonce));
                    MempoolAction::FissionOrder { owner_key: at, signer_pubkey_hex: u.hex(), sell, amount, least, fee, until, signature_hex }
                }
            }
            // Lamports or tokens into notes.
            7 => {
                let tokens = r.below(3) == 0;
                let (asset, k) = (if tokens { token } else { NATIVE }, from.at());
                let amount = Self::amount(r, has(l, &k, asset).saturating_sub(if tokens { 0 } else { fee }));
                let note = DrgPool5Note::standard(amm::note_asset(asset), amount, [r.next() as u8; 32], [r.next() as u8; 24]);
                let salt = amm::shield_salt(&[note], vk_account(l, &k).ok()?.nonce);
                let gone = |n: u64| i64::try_from(n).ok();
                let m = if tokens { Moves { lamports: -gone(fee)?, asset, amount: -gone(amount)? } } else { Moves::lamports(-gone(amount.checked_add(fee)?)?) };
                let (auth_hex, signer) = from.word(&inst, l, tx_of(&salt, &[], [k, pool.notes].into_iter()), m, 0, None)?;
                MempoolAction::Shield {
                    from: k, from_new_commitment: PLAIN, fee, records: vec![], auth_hex, signer_pubkey_hex: Some(signer).filter(|s| !s.is_empty()),
                    notes: vec![PaidNote { asset, amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
                }
            }
            // An order of the hall, whose accounts pay one after another.
            8 => MempoolAction::Market { act: self.basket(user?, r, l)? },
            // The other pool and the book, with a limit or without.
            9 | 10 => {
                let (e, u) = (self.member.markets.as_ref()?, user?);
                let (at, sell) = (u.at(0), r.below(2) == 0);
                let venue = if kind == 9 { e.clmm } else { e.book };
                let amount = Self::amount(r, has(l, &at, if sell { token } else { NATIVE }).saturating_sub(if sell { 0 } else { fee }));
                let least = [0, 1, amount, LIMIT - 1][r.below(4) as usize];
                let limit = [None, Some(1), Some(400_000_000), Some(u128::from(LIMIT) - 1), Some(u128::MAX)][r.below(5) as usize];
                let o = Order { pool: wide(&venue), asset: e.asset, ask: Ask { sell, amount, least }, fee, until };
                let nonce = vk_account(l, &at).ok()?.nonce;
                let d = limit.map_or_else(|| o.signed_digest(&inst, &at, nonce), |p| o.signed_limited_digest(&inst, &at, nonce, p));
                MempoolAction::Market { act: MarketAct::Order { venue, owner_key: at, signer_pubkey_hex: u.hex(), sell, amount, least, limit: limit.map(|p| p.to_string()), fee, until, once: None, signature_hex: u.sign(&d) } }
            }
            // A quote in a book of one's own, which the first opens.
            11 => {
                let (e, u) = (self.member.markets.as_ref()?, user?);
                let at = u.at(0);
                let said = quote(&self.member, &self.state, &MarketQuote::OwnBook { maker: hex::encode(address_of(&at)) }).ok()?;
                let book = key_of(&decode_hex_exact("", said["address"].as_str()?).ok()?);
                let (ask, price) = (r.below(2) == 0, [1, 400_000_000, LIMIT - 1][r.below(3) as usize]);
                let qty = Self::amount(r, has(l, &at, if ask { token } else { NATIVE }));
                let q = MakerOrder { book: wide(&book), asset: e.asset, maker: 1, quote: Quote { slot: 0, ask, price, qty }, fee, until };
                let d = q.signed_digest(&inst, &at, vk_account(l, &at).ok()?.nonce);
                MempoolAction::Market { act: MarketAct::Quote { book, owner_key: at, signer_pubkey_hex: u.hex(), slot: 0, ask, price, qty, fee, until, once: None, signature_hex: u.sign(&d) } }
            }
            // The dark ladder: more of it, or a sweep through it.
            12 | 13 => {
                let (e, u) = (self.member.markets.as_ref()?, user?);
                let (at, m) = (u.at(0), self.state.markets.as_ref()?);
                let top = m.dark_ladder.book.last().map_or(1, |b| b.price);
                let lots = 1 + r.below(3);
                let word = |key: Root, m: Moves| Some(u.sign(&leg_message(&inst, l, tx_of(&salt, &[], [key, e.dark_ladder].into_iter()), key, &u.pk(), m).ok()?));
                let act = if kind == 12 {
                    let moved = lots.checked_mul(e.dark_ladder_key.lot_size)?;
                    let signature_hex = word(at, Moves { lamports: -(fee as i64), asset: e.asset, amount: -(moved as i64) })?;
                    MarketAct::DarkLadderPost { owner_key: at, signer_pubkey_hex: u.hex(), price: top + 1 + r.below(3), lots, salt, fee, signature_hex }
                } else {
                    let said = quote(&self.member, &self.state, &MarketQuote::DarkLadder { delta_lots: lots as i64 }).ok()?;
                    let cost: u64 = said["netQuoteIntoVault"].as_str()?.parse().ok()?;
                    let signature_hex = word(at, Moves { lamports: -((cost + fee) as i64), asset: e.asset, amount: (lots * e.dark_ladder_key.lot_size) as i64 })?;
                    MarketAct::DarkLadderSweep { owner_key: at, signer_pubkey_hex: u.hex(), delta_lots: lots as i64, max_quote: None, min_quote: None, salt, fee, signature_hex }
                };
                MempoolAction::Market { act }
            }
            // The note that a box has paid for.
            14 => MempoolAction::LandNote {
                salt: amm::shield_salt(&[self.boxed], 0), memo: [0; 32], fee: BOX_FEE, record: None,
                note: PaidNote { asset: NATIVE, amount: self.boxed.amount, owner_hex: hex::encode(self.boxed.owner_root), salt_hex: hex::encode(self.boxed.salt) },
            },
            15 => MempoolAction::Market { act: MarketAct::Call {} },
            16 => self.names[r.below(3) as usize].clone(),
            17 => if r.below(2) == 0 { Self::makes_agent(r.below(2)) } else { Self::makes_contract(r.below(2)) },
            // A letter to the agent, which has room for two.
            18 => {
                let (u, words, fee) = (user?, vec![r.below(3), r.next()], 5_000 + r.below(2));
                let (k, vk) = (u.at(0), vk_of(&VkDesc::Signer(u.pk())));
                let a = &self.state.agents.get(&self.agent)?.agent;
                let letter = Move::Mail(Letter { sender: wide(&k), words: words.clone(), fee });
                let number = r.below(3);
                let m = crate::agent::word_moving(&inst, &self.agent, a, &letter, number, &k, Moves::lamports(-(fee as i64)), (PLAIN, vk_account(l, &k).ok()?.nonce, l.slot), vk).ok()?;
                let with = Some(AgentParty { account: k, new_commitment: PLAIN, auth_hex: u.sign(&wide(&m)), signer_pubkey_hex: Some(u.hex()) });
                MempoolAction::AgentMove { address_hex: hex::encode(address_of(&self.agent)), what: AgentAct::Mail { words, fee }, number, with }
            }
            20.. if kind > 20 => self.more[(kind as usize - 21) % self.more.len()].clone(),
            // More for the contract.
            19 => {
                let u = user?;
                let k = u.at(0);
                self.state.kernel_contracts.get(&self.contract)?;
                let (principal, bounty) = (Self::amount(r, has(l, &k, NATIVE) / 2), Self::amount(r, has(l, &k, NATIVE) / 2));
                let gone = i64::try_from(principal.checked_add(bounty)?.checked_add(fee)?).ok()?;
                let d = leg_message(&inst, l, tx_of(&salt, &[], [k, self.contract].into_iter()), k, &u.pk(), Moves::lamports(-gone)).ok()?;
                MempoolAction::KernelBountyFund {
                    address_hex: hex::encode(address_of(&self.contract)), salt, principal, bounty, fee, from: k, from_new_commitment: PLAIN, auth_hex: u.sign(&d), signer_pubkey_hex: Some(u.hex()),
                }
            }
            // Test money, which the house signs where the item is made.
            _ => {
                let u = &self.payers[r.below(2) as usize];
                let e = self.member.markets.as_ref()?;
                let [lamports, tokens] = e.gives(l)?.map(|n| n as i64);
                let house = holding(&e.house, crate::markets::GIFTS);
                let salt = short(&digest50_framed(b"solana-squared.house-gift/v1", &[&wide(&u.at(0))]));
                let m = Moves { lamports, asset: e.asset, amount: tokens };
                let d = leg_message(&inst, l, tx_of(&salt, &[], [house, u.at(0)].into_iter()), u.at(0), &u.pk(), m).ok()?;
                MempoolAction::Market { act: MarketAct::Fund { signer_pubkey_hex: u.hex(), signature_hex: u.sign(&d) } }
            }
        })
    }

    fn basket(&self, u: &User, r: &mut Rng, l: &Ledger) -> Option<MarketAct> {
        use panzk_unimodular_clearing::ticket::Ticket;
        let e = self.member.markets.as_ref()?;
        let market = &e.hall_key.market;
        let batch = l.slot.saturating_sub(market.start) / market.open;
        let (low, high) = (r.below(e.goods.len() as u64) as u8, e.goods.len() as u8 - 1);
        let t = Ticket { batch, limit: 1 + r.below(75), lots: 1 + r.below(3), sell: false, basket: (low, high), owner: u.pk(), salt: [r.next() as u8; 24] };
        let (_, d) = t.open(market).ok()?;
        let sign = |(tx, from, m)| Some(u.sign(&leg_message(&self.member.inst, l, tx, from, &u.pk(), m).ok()?));
        let signatures = crate::markets::payments(e, &t, &d, &u.pk()).into_iter().map(sign).collect::<Option<_>>()?;
        Some(MarketAct::Basket {
            note: None, signer_pubkey_hex: u.hex(), batch, limit: t.limit, lots: t.lots, sell: false, basket: [low, high], salt_hex: hex::encode(t.salt), fee: 0, signatures,
        })
    }

    /// `holds` as the committee opened it, with the fee of `payer` as `l` has it.
    fn blind(&self, l: &Ledger, payer: &User, holds: &MempoolAction, n: u8) -> Option<Unsealed> {
        let (ciphertext, bits, key) = (vec![n; 320], 1 << 32, payer.at(0));
        let lamports = blind_fee(&Prices { byte: 1, bit: 0, margin: 1_000 }, ciphertext.len(), bits, 0)?;
        let fee = blind_fee_message(&self.member.inst, key, &payer.pk(), &PLAIN, vk_account(l, &key).ok()?.nonce, l.slot, &ciphertext, lamports);
        let order = SealedOrder { ticket: 0, payer: payer.pk(), ciphertext, bits, tip: 0, fee_signature: payer.0.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] };
        Some(Unsealed { order, holds: Payload::from_bytes(&blind_payload(holds)), void: false })
    }
}

/// A batch as it is locked.
#[derive(Clone)]
struct Locked {
    entries: Vec<Entry>,
    acts: Vec<(Way, PublicItem)>,
    blind: Vec<Unsealed>,
    room: Option<SemTileCounts>,
}

impl Locked {
    fn public(&self, s: &Street) -> PublicPart {
        let envelope = |j: u32| MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: j, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes()),
            payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
        };
        let open = self.acts.iter().filter(|a| a.0 == Way::Open).map(|a| a.1.clone());
        let shut: Vec<&PublicItem> = self.acts.iter().filter(|a| a.0 == Way::Ticket).map(|a| &a.1).collect();
        let mut p = s.public(self.entries.clone(), open.chain((0..shut.len() as u32).map(|j| envelope(j).into())).collect());
        p.prices = [1, 0, 1_000];
        p.open_tickets = (0..shut.len() as u32).map(|j| tickets::number((0, j))).collect();
        p.opened_ggm_hex = shut.iter().map(|i| serde_json::to_vec(&i.action).unwrap().into()).collect();
        p
    }

    /// What a locked batch must be. How many of its actions it took.
    fn holds(&self, s: &mut Street) -> Result<usize, String> {
        let (public, state) = (self.public(s), s.state.clone());
        let rooms = [s.sequencer.room.take(), s.member.room.take()];
        (s.sequencer.room, s.member.room) = (self.room.clone(), self.room.clone());
        let r = self.held(s, &public, &state);
        [s.sequencer.room, s.member.room] = rooms;
        r
    }

    fn held(&self, s: &mut Street, public: &PublicPart, state: &DeskState) -> Result<usize, String> {
        let same = |ok: bool, what: &str| if ok { Ok(()) } else { Err(what.to_string()) };
        let a = assemble(&mut s.sequencer, state, public, &self.blind, true).map_err(|e| format!("nobody can make it: {e}"))?;
        let read = PublicPart::from_bytes(&public.to_bytes())?;
        let b = assemble(&mut s.member, state, &read, &self.blind, false).map_err(|e| format!("a member cannot make it: {e}"))?;
        let took = |a: &Assembled| (a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), a.ran.clone());
        same(took(&a) == took(&b), "a member takes other actions of it")?;
        same(a.header == b.header, "a member makes another header")?;
        let after = a.after.to_bytes();
        same(b.after.to_bytes() == after, "a member makes another state")?;
        let c = again(&mut s.member, state, &a.script, &a.header).map_err(|e| format!("its script does not make it again: {e}"))?;
        same(c.to_bytes() == after, "its script makes another state")?;
        same(DeskState::from_bytes(&s.member, &after).map_err(|e| format!("the state after it does not read: {e}"))?.to_bytes() == after, "the state after it reads as another")?;
        a.provable(&mut s.member, public).map_err(|e| format!("nobody can prove it: {e}"))?;
        same(a.exits.len() <= dsig_solana_wire::bridge_vault::MAX_EXITS, "more exits than a settlement records")?;
        // The room is measured action by action. A whole run has to come to the same, and has to fit.
        let whole = SemTileCounts::of(&a.batch.proving_tape().run().map_err(why)?);
        same(a.batch.clone().tile_counts().map_err(why)? == whole, "its size is not what was measured")?;
        if let Some(room) = &self.room {
            same(SemTileCounts::of(&a.tape.run().map_err(why)?).fits(room), "its proof has no room for it")?;
        }
        if s.member.proved {
            let shown = crate::l1_shown::Shown::of(&s.member, a.batch.claims(), &a.proofs).map_err(|e| format!("L1 cannot be shown it: {e}"))?;
            if let Some(x) = shown {
                x.whole(&s.member.instance).map_err(|e| format!("L1 refuses what it is shown: {e}"))?;
            }
            let orders: Vec<orders::Filled> = a.proofs.iter().filter_map(|p| if let Proof::Ordered(o) = p { Some((**o).clone()) } else { None }).collect();
            if !orders.is_empty() {
                let at = a.proofs.iter().position(|p| matches!(p, Proof::Ordered(_))).unwrap();
                let Claim::Leg { tx, .. } = &a.batch.claims()[at] else { return Err("an order that is no leg".into()) };
                orders::run(&s.member.inst, tx, &[0; 4], &orders).map_err(|e| format!("its orders have no proof: {e:?}"))?;
            }
        }
        let idle = PublicPart { slot: a.after.tip.slot + 1, inbox: a.after.ledger.inbox, prices: [1, 1, 1_000], ..PublicPart::default() };
        assemble(&mut s.member, &a.after, &idle, &[], false).map_err(|e| format!("no batch follows it: {e}"))?.provable(&mut s.member, &idle).map_err(|e| format!("what follows it cannot be proved: {e}"))?;
        // A ticket's item is told what became of the action that it held.
        Ok(a.results.iter().filter(|r| r.is_ok()).count() + a.ran.iter().filter(|r| **r).count())
    }
}

/// Draw a batch. The draft has each action as its sender would sign it after those before, or as if none were.
fn draw(s: &mut Street, seed: u64) -> Locked {
    let mut r = Rng(seed);
    let mut ways: Vec<Way> = (0..2 + r.below(2)).map(|_| [Way::Open, Way::Open, Way::Ticket, Way::Blind][r.below(4) as usize]).collect();
    ways.sort();
    let mut entries = vec![];
    match r.below(8) {
        // Tokens go back to L1 at once, and an exit is one of so many.
        0 => entries.extend((0..253 + r.below(4)).map(|i| {
            let mut d = Deposit::value(1 + i, wide(&s.who[0].at()));
            (d.kind, d.what, d.back) = (dsig_solana_wire::ledger_run::token_kind(6), [i + 1, 1, 2, 3], [7; 32]);
            Entry { of: d, brings: vec![] }
        })),
        1 => entries.push(Street::pay(Street::amount(&mut r, SOL).min(SOL), &s.who[r.below(s.who.len() as u64) as usize].at())),
        2 => entries.push(Street::pay(1 + r.below(SOL), &home_of(&PLAIN, None, &PLAIN, r.next()))),
        _ => {}
    }
    let state = s.state.clone();
    // A batch takes as many as its proof has room for.
    while Draft::new(&mut s.sequencer, &state, &entries).is_err() {
        entries.truncate(entries.len() / 2);
    }
    let (mut d, fresh) = (Draft::new(&mut s.sequencer, &state, &entries).unwrap(), s.next());
    let (mut acts, mut blind) = (vec![], vec![]);
    for (n, way) in ways.into_iter().enumerate() {
        for _ in 0..8 {
            let l = if r.below(4) == 0 { fresh.clone() } else { d.ledger().clone() };
            let Some(action) = s.action(&mut r, &l, way) else { continue };
            let Ok(item) = d.item(&s.sequencer, action.clone(), None) else { continue };
            // Mostly pairs of which each goes through by itself.
            let mut alone = Draft::new(&mut s.sequencer, &state, &entries).unwrap();
            let raw = serde_json::to_vec(&action).unwrap();
            let good = match way {
                Way::Open => alone.offer(&mut s.sequencer, item.clone()).is_ok(),
                _ => alone.run_opened_ggm_bytes(&mut s.sequencer, &raw, None).is_ok(),
            };
            if !good && r.below(6) != 0 {
                continue;
            }
            match way {
                Way::Open => drop(d.offer(&mut s.sequencer, item.clone())),
                Way::Ticket => drop(d.run_opened_ggm_bytes(&mut s.sequencer, &raw, None)),
                Way::Blind => {
                    // Every fee is paid before any of them runs, so a payer pays for one.
                    let used = blind.len();
                    let Some(b) = s.payers.get(used).and_then(|p| s.blind(d.ledger(), p, &action, n as u8)) else { continue };
                    drop(d.pay_blind(&mut s.sequencer, &Prices { byte: 1, bit: 0, margin: 1_000 }, &b.order, false));
                    drop(d.run_opened_ggm_bytes(&mut s.sequencer, &raw, None));
                    blind.push(b);
                }
            }
            acts.push((way, item));
            break;
        }
    }
    let mut locked = Locked { entries, acts, blind, room: None };
    // A proof with room for some of it and not for all.
    if r.below(3) == 0 || s.member.proved {
        let mut some = locked.clone();
        some.acts.truncate(r.below(1 + some.acts.len() as u64) as usize);
        if r.below(2) == 0 {
            some.blind.clear();
        }
        let p = some.public(s);
        if let Ok(a) = assemble(&mut s.member, &state, &p, &some.blind, false) {
            let mut room = SemTileCounts::of(&a.tape.run().unwrap());
            room.arena_words += r.below(3) as usize * 40;
            locked.room = Some(room).filter(|_| r.below(3) != 0).or_else(|| s.member.room.clone());
        }
    }
    locked
}

fn told(l: &Locked) -> String {
    let acts: Vec<String> = l.acts.iter().map(|(w, i)| format!("  {w:?} {:.420}", serde_json::to_string(&i.action).unwrap())).collect();
    format!("{} entries, {} blind, room {}\n{}", l.entries.len(), l.blind.len(), l.room.is_some(), acts.join("\n"))
}

fn search(s: &mut Street, cases: u64) {
    let env = |name: &str| std::env::var(name).ok().map(|n| n.parse::<u64>().expect("a number"));
    let (first, cases) = (env("SSQ_BOOK_SEED").unwrap_or(1), env("SSQ_BOOK_CASES").unwrap_or(cases));
    let (mut both, mut bad) = (0, vec![]);
    for seed in first..first + cases {
        let l = draw(s, seed);
        match l.holds(s) {
            Ok(took) => both += u64::from(took >= 2),
            Err(e) => {
                // Without which of them does it still fail?
                let mut least = l.clone();
                let mut i = 0;
                while i < least.acts.len() && least.blind.is_empty() {
                    let mut fewer = least.clone();
                    fewer.acts.remove(i);
                    if fewer.holds(s).is_err() { least = fewer } else { i += 1 }
                }
                if !least.entries.is_empty() {
                    let fewer = Locked { entries: vec![], ..least.clone() };
                    if fewer.holds(s).is_err() { least = fewer }
                }
                println!("seed {seed}: {e}\n{}", told(&least));
                bad.push(seed);
            }
        }
    }
    println!("{cases} batches from seed {first}: {both} took two actions or more, {} do not hold", bad.len());
    assert!(bad.is_empty(), "batches that cannot be locked, by seed: {bad:?}");
    assert!(both * 5 >= cases, "{both} of {cases} batches took two actions: too few to say anything");
}

/// A network whose members vouch for its batches: the pool, the venues and the hall, by Ed25519 keys and one-time ones.
#[test]
fn what_goes_through_one_by_one_goes_through_together() {
    let (n, a, b) = two_users();
    let boxed = DrgPool5Note::standard([0; 32], 40_000, [0x21; 32], [0x43; 24]);
    let payers = [0x63, 0x64].map(|k| User(SigningKey::from_bytes(&[k; 32])));
    let Net { sequencer, member, state, .. } = n;
    let mut s = Street { sequencer, member, state, who: vec![Who::Key(a), Who::Key(b)], payers, boxed, names: vec![], agent: [0; 4], contract: [0; 4], more: vec![], _net: None };
    let pool = Street::pay(s.state.pool.unwrap().lamports, &s.member.pool.as_ref().unwrap().pool);
    s.people(vec![pool]);
    s.desk();
    search(&mut s, 40);
}

/// A network whose batches L1 checks by proofs. It leaves nothing that L1 cannot be shown, for the whole batch as for each action.
#[test]
fn what_l1_can_be_shown_one_by_one_it_can_be_shown_together() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let boxed = DrgPool5Note::standard([0; 32], 40_000, [0x21; 32], [0x43; 24]);
    let payers = [0x63, 0x64].map(|k| User(SigningKey::from_bytes(&[k; 32])));
    let begins = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| Entry { of: Deposit::value(*n, *k), brings: vec![] }).collect();
    let mut s = Street { sequencer, member, state, who: vec![], payers, boxed, names: vec![], agent: [0; 4], contract: [0; 4], more: vec![], _net: Some(dir) };
    assert!(s.member.proved && s.member.room.is_some());
    s.people(begins);
    search(&mut s, 40);
}

/// The network of [`super::doors_tests`], with everybody who is in the others.
pub(super) fn at_the_doors(sequencer: Env, member: Env, state: DeskState, more: impl FnOnce(&Root, &DeskState) -> Vec<MempoolAction>) {
    let boxed = DrgPool5Note::standard([0; 32], 40_000, [0x21; 32], [0x43; 24]);
    let payers = [0x63, 0x64].map(|k| User(SigningKey::from_bytes(&[k; 32])));
    let mut s = Street { sequencer, member, state, who: vec![], payers, boxed, names: vec![], agent: [0; 4], contract: [0; 4], more: vec![], _net: None };
    s.people(vec![]);
    s.more = more(&s.member.inst, &s.state);
    search(&mut s, 40);
}
