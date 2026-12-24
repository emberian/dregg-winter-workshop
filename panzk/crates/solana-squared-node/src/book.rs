// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a locked batch does to the ledger, as a function: the state before, the public part and the opened orders give one header
//! ([`assemble`]).
//!
//! The sequencer computes it to make a batch, computes it again after a restart and gets the same bytes, and a committee member
//! computes it before it signs a header. So a header is of the batch that the committee locked, and an operator that leaves out an order,
//! changes the order of two or adds one of its own gets no certificate.
//!
//! A batch is, in this order: a tick, what L1's queue brings ([`Entry`]), the public actions as they were accepted, one transaction for all
//! trades with the public pool ([`Draft::net`]), the fee of each blind order by ticket, and then what each of them holds. An action that the
//! ledger refuses leaves the state as it was, and so does an opened order that holds no transaction (Lean `garbage_changes_nothing`): its fee
//! is paid.
//!
//! A network whose manifest names Solana programs runs them. Their accounts come down from L1 with their bytes, which the state keeps beside
//! the ledger's digests of them ([`Held`]), and a message changes them as it would there. Nobody proves the run: whoever makes the batch again has
//! the message and the accounts, and runs it. An entry of the queue that cannot be taken in goes back to who sent it, and that it cannot is a claim
//! like the others ([`stuck`](panzk_zkvm::solana_squared::step::stuck)): who makes a batch does not choose which those are.

use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::samasika::Tip;
use dsig_solana_wire::crossing::marked;
use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, EMPTY_DATA, VALUE, carried};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address as Payee};
use dsig_solana_wire::bridge_vault::{Handoff, Header, message_salt, members_root};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::checked;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::SYSTEM_PROGRAM_ID;
use panzk_zkvm::solana_squared::batch::{Availability, Place, publish};
use panzk_zkvm::solana_squared::agent::{self, Agent, AgentLeg, Brain, Episode, Letter, Mind, Move, Receipt, Shown, Way};
use panzk_zkvm::solana_squared::atomic::BookMove;
use panzk_zkvm::solana_squared::atomic::wire::Wire as _;
use panzk_zkvm::solana_squared::blind_seq::{Committee, Payload, Registration, SealedOrder};
use panzk_zkvm::solana_squared::certified::Weights;
use panzk_zkvm::agile_verifier::{Impl, Translation};
use panzk_zkvm::solana_squared::agile::{self, AgileLeg, Held as Cell, Statements};
use panzk_zkvm::solana_squared::bounty::{self, BountyLeg, Contract, Obligation, Ratchets, obligations};
use panzk_zkvm::solana_squared::economics::{Prices, sealed_fee, trace_bits};
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, Exit, Proof, StepChain, StepProof, VkDesc, World, ledger_accounts, message_accounts};
use panzk_zkvm::solana_squared::fission::{self, Ask, Filled, Order, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::private_l3::{self, Pays, PrivateLeg};
use panzk_zkvm::solana_squared::routed_nullifiers::Bucket;
use panzk_zkvm::solana_squared::self_upgrade;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Buy, Clearing, Hash, Intent, Offer, Opening, Shielded, ShieldedKey, Spend};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, renew_binding, seal_paid, swap_binding, told_paid};
use panzk_zkvm::solana_squared::step::child::{Code, L1Key};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, solana_run, stripped, vk_of};
use panzk_zkvm::solana_squared::step::l1_claims;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::stuck::{StuckProof, taken};
use panzk_zkvm::solana_squared::step::{Auth, Batch, LIMIT, Ledger, Moves, ProvingTape, Root, Signature, StepError, StepLeg, Transaction, home_of, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::vault::{self, FloorRegistry};
use panzk_zkvm::solana_squared::{Account, Deposit, Digest, NATIVE, net, solana_key};
use panzk_zkvm::vk_refine::CircuitDesc;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::again::Script;
use crate::config::{L1ExecutionKind, NetworkManifest, decode_hex_exact};
use crate::doors::{self, Doors, DoorsEnv};
use crate::holder::TAKEN;
use crate::names::{self, Names, is_names};
use panzk_zkvm::solana_squared::collection::Book as Studio;
use crate::markets::{self, MarketAct, Markets, MarketsEnv};
use crate::seats::{Gift, Holder, MOST_ENDPOINT};
use crate::slots::slot_fees;
use crate::below;
use crate::child::{self, Brought, Kept};
use crate::terms::Shares;
use crate::wire::{
    AcrossLeg, AgentAct, AgentParty, BatchNotes, BinReader, BinWriter, MOST_AGENT, MOST_CIRCUIT, MOST_PAID, MOST_VERIFIER, MempoolAction, PaidNote, ShieldedRecordWire, decode_registration, SignedMessage, read_batch_zk, read_bounty_terms, read_claim_proof, read_contract, read_vk_desc,
    write_bounty_terms, write_contract,
};

/// Lamports a batch's proposer takes of a clearing of shielded swaps.
pub const CLEARING_FEE: u64 = 5_000;
/// Brains that a network keeps, but for those that every node has.
const MOST_BRAINS: usize = 64;
/// Most orders of one transaction with the pool.
const MOST_ORDERS: usize = 64;
/// Why a public account's own order, and one of the other venues, is refused where L1 checks proofs: L1 has no way yet to be shown the legs of either.
const ALONE: &str = "on a network that settles by proofs the pool takes the orders of private notes alone, and there are no other markets";
/// Why a vault that L1 runs the batches of refuses an action that leaves a claim.
pub const CLAIMLESS: &str = "L1 runs this vault's batches itself, and nobody would show it what this action leaves to be shown";
/// The salts of the transactions the proposer makes itself.
const NET_SALT: u64 = u64::from_le_bytes(*b"ssq-net\0");
const EXIT_SALT: u64 = u64::from_le_bytes(*b"ssq-exit");
const RENEW_SALT: u64 = u64::from_le_bytes(*b"ssq-renw");

pub(crate) fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

pub fn unhex(what: &str, s: &str) -> Result<Vec<u8>, String> {
    hex::decode(s.trim()).map_err(|e| format!("{what}: {e}"))
}

/// The first 32 bytes of a step ledger's key: the L1 address that it is.
pub fn address_of(k: &Root) -> [u8; 32] {
    wide(k)[..32].try_into().expect("32 bytes")
}

// --- What does not change ---

/// What the faucet pays at once, of what the genesis gives it: 5 SOL, and 1,000 of a token of six decimals.
const FAUCET_PAYS: [u64; 2] = [5_000_000_000, 1_000_000_000];

/// The accounts and keys of the public pool and the shielded account.
#[derive(Clone, Debug)]
pub struct PoolEnv {
    pub amm: PoolKey,
    pub shielded: ShieldedKey,
    /// Their addresses, and the ledger's keys of them.
    pub pool: Root,
    pub notes: Root,
    pub notes_address: [u8; 32],
    pub faucet: [u8; 32],
    /// What the faucet pays at once: lamports, and the token.
    pub pays: [u64; 2],
}

impl PoolEnv {
    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(g) = &m.genesis_pool else { return Ok(None) };
        let pool: [u8; 32] = decode_hex_exact("pool_address_hex", &g.pool_address_hex)?;
        let notes_address = decode_hex_exact("notes_address_hex", &g.notes_address_hex)?;
        let terms = Terms { fee: Rate { parts: g.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        Ok(Some(PoolEnv {
            amm: PoolKey { terms, asset: g.usd_asset },
            shielded: ShieldedKey {
                asset: g.usd_asset,
                pool: solana_key(&pool),
                slack: g.shielded_slack,
                floor: g.shielded_floor,
                epoch_slots: g.epoch_slots,
                out: Some(g.way_out()?),
            },
            pool: key_of(&pool),
            notes: key_of(&notes_address),
            notes_address,
            faucet: decode_hex_exact("faucet_pubkey_hex", &g.faucet_pubkey_hex)?,
            pays: [FAUCET_PAYS[0].min(g.faucet_lamports), FAUCET_PAYS[1].min(g.faucet_tokens)],
        }))
    }
}

/// What a node knows of the instance beside its state.
pub struct Env {
    pub of: StepChain,
    pub inst: Root,
    /// The vault's address, its first committee, whose numbers every later one has, its members, and which batches each has. Who has the seats later is in the state ([`Seats`]).
    pub instance: [u8; 32],
    pub roster: Handoff,
    pub members: Vec<[u8; 32]>,
    pub ticket_bits: u8,
    pub shares: Shares,
    /// Whether the members vote for stake.
    stakers: bool,
    pub world: World,
    /// The draw of the block before the batch that is being made, where the network has blocks and this node has that one.
    pub drawn: Option<Root>,
    /// The Solana programs that run here, if any do.
    pub solana: Option<Chain>,
    pub pool: Option<PoolEnv>,
    /// The doors that take a credential.
    pub doors: Option<DoorsEnv>,
    /// The other venues, and the key of their house where this node has it.
    pub markets: Option<MarketsEnv>,
    pub house: Option<SigningKey>,
    /// L1 runs this vault's batches or checks their proofs, and takes nobody's word for what they leave to be shown: an action leaves nothing, or what L1 can be shown
    /// ([`Self::shows`]).
    pub claimless: bool,
    /// L1 checks proofs of the batches, and then what they leave as well ([`crate::l1_shown`]).
    pub proved: bool,
    /// What the ledgers inside this one are of ([`crate::below`]): the vault's own key of proofs, and the name of its room. Only where L1 checks proofs.
    below: Option<(Code, String)>,
    /// Bytes of a batch's key set of slot encryption. Zero: the committee has no such keys.
    pub key_set: u64,
    /// What a proof for this vault has room for, where L1 checks proofs. A batch with more would never settle, nor any after it.
    room: Option<SemTileCounts>,
    /// Signs the faucet's payments ([`Draft::item`]).
    pub faucet: Option<SigningKey>,
    /// What is noted of the checks of the batch that is being made.
    checks: RefCell<Checks>,
    /// What the node's proofs draw their randomness from: the operating system's, drawn when this was made. Nobody else has it, whichever keys the node has or has not.
    entropy: [u8; 32],
    /// Where the interface of treasuries' floors is, and where this node keeps the certificates it has checked.
    floors: PathBuf,
    admissions: PathBuf,
}

/// How an error begins that says that a draft is full.
pub(crate) const NO_ROOM: &str = "the batch has no room left";

/// What the checks of a batch came to: of proofs, and of the room that they leave. The rest of a batch is a function of these, its script and the state before it.
#[derive(Default)]
enum Checks {
    #[default]
    Made,
    /// Each is written down, in order.
    Noted(Vec<bool>),
    /// They were made elsewhere, and what they came to is here.
    Told(VecDeque<bool>),
}

/// The files of the statements that a node checks certificates against: those of floors, of verifiers and of contracts.
pub(crate) const STATEMENTS: [&str; 8] = [
    "zklean_vaultfloor.zlface", "zklean_vaultfloor.zlnames", "zklean_agile.zlface", "zklean_agile_migrates.zlface", "zklean_agile_pareto.zlface", "zklean_agile.zlnames", "zklean_ratchet.zlface",
    "zklean_ratchet.zlnames",
];

/// Where they are in the checkout this program was built in.
pub(crate) fn statements_dir() -> PathBuf {
    concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts").into()
}

impl Env {
    pub fn new(m: &NetworkManifest, floors: Option<&Path>, dir: &Path) -> Result<Self, String> {
        let of = m.step_chain()?;
        let mut world = World::default();
        world.add_step(of);
        let solana = m.solana_chain()?;
        world.chains.extend(solana.iter().map(|c| (c.digest(), c.clone())));
        let has = |p: &Path| p.join(STATEMENTS[0]).is_file();
        let floors = floors.filter(|p| has(p)).map(Path::to_path_buf).or_else(|| std::env::var_os("SSQ_FLOOR_DIR").map(PathBuf::from));
        Ok(Env {
            inst: of.instance(),
            of,
            instance: m.vault_address()?,
            roster: m.handoff()?,
            members: m.member_pubkeys()?,
            ticket_bits: m.ticket_bits,
            shares: m.shares(),
            stakers: m.producers.is_some(),
            world,
            drawn: None,
            solana,
            pool: PoolEnv::of(m)?,
            doors: match &m.genesis_credentials {
                Some(c) => Some(DoorsEnv::of(c, &of.instance(), PoolEnv::of(m)?.map(|p| p.notes).as_ref())?),
                None => None,
            },
            markets: m.genesis_markets.as_ref().map(|c| MarketsEnv::of(c).map(|e| MarketsEnv { inst: of.instance(), ..e })).transpose()?,
            house: None,
            claimless: m.execution != L1ExecutionKind::CommitteeFastPath,
            proved: matches!(m.execution, L1ExecutionKind::L1ZkProof { .. }),
            below: match &m.execution {
                L1ExecutionKind::L1ZkProof { room, .. } => room.split_once(':').map(|(name, key)| Ok::<_, String>((Code { keys: vec![decode_hex_exact("the key of the vault's room", key)?] }, name.into()))).transpose()?,
                _ => None,
            },
            key_set: 0,
            room: match &m.execution {
                L1ExecutionKind::L1ZkProof { room, .. } => Some(crate::core::room(crate::l1::room_name(room))?),
                _ => None,
            },
            faucet: None,
            checks: RefCell::default(),
            entropy: panzk_zkvm::fresh_zk_seed(b"solana-squared/node-entropy/v1", [0; 32]).map_err(|e| format!("the system's randomness: {e}"))?,
            floors: floors.unwrap_or_else(statements_dir),
            admissions: dir.join("admissions"),
        })
    }

    pub fn profile(&self) -> BinZkProfile {
        self.of.profile
    }

    /// What a ledger inside this one, or inside one of those, is of: the key of its account is of this.
    pub fn code_below(&self) -> Result<&Code, String> {
        self.below.as_ref().map(|b| &b.0).ok_or_else(|| "ledgers under keys settle by their own proofs, where L1 checks proofs: this network's vault does not".into())
    }

    /// Have the key by which L1 checks the proofs of ledgers below.
    pub(crate) fn know_key(&self) -> Result<(), String> {
        let (code, room) = self.below.as_ref().ok_or("a network without ledgers below")?;
        if code.keys.iter().all(|k| self.world.l1_keys.has(k)) {
            return Ok(());
        }
        let [key, book] = crate::core::room_key(self.profile(), room)?;
        if code.keys.contains(&self.world.l1_keys.add(L1Key { key, book })) { Ok(()) } else { Err("this program makes another key of the vault's room than the vault has".into()) }
    }

    /// Whether L1 can be shown the claims `claims`, where it takes nobody's word for them.
    fn shows(&self, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
        if !self.claimless || claims.is_empty() {
            return Ok(());
        }
        if !self.proved {
            return Err(CLAIMLESS.into());
        }
        crate::l1_shown::Shown::of(self, claims, proofs).map(|_| ()).map_err(|e| format!("L1 cannot be shown it: {e}"))
    }

    /// Whether `r` is the own of who has that seat in the epoch it names, by `seats`.
    pub fn registers(&self, seats: &Seats, r: &Registration) -> bool {
        let epoch = r.schedule.epoch;
        Committee::without_keys(seats.roster(self, epoch), &seats.members(self, epoch), self.ticket_bits).is_ok_and(|mut c| c.register(r.schedule.member, r, true).is_ok())
    }

    /// Do `f` with the tables of stakes that `public` has, and no others. Where there is one sequencer nobody votes for stake, and nobody has compared them.
    pub fn with_tables<R>(&mut self, public: &PublicPart, f: impl FnOnce(&mut Env) -> R) -> R {
        let own = std::mem::replace(&mut self.world.tables, public.tables().ok().filter(|_| self.stakers).unwrap_or_default());
        let r = f(self);
        self.world.tables = own;
        r
    }

    /// Whether something in a batch passes the check `f`. Whoever makes the batch again from what was noted takes the answer from there: a quorum has signed what came of it.
    pub(crate) fn checked(&self, f: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
        if let Checks::Told(l) = &mut *self.checks.borrow_mut() {
            return if l.pop_front() == Some(true) { Ok(()) } else { Err("it was refused when the batch was made".into()) };
        }
        let r = f();
        if let Checks::Noted(l) = &mut *self.checks.borrow_mut() {
            l.push(r.is_ok());
        }
        r
    }

    /// Do `f` with nothing noted or told.
    fn unnoted<R>(&mut self, f: impl FnOnce(&mut Env) -> R) -> R {
        let was = std::mem::take(self.checks.get_mut());
        let r = f(self);
        *self.checks.get_mut() = was;
        r
    }

    /// Whether what was just tried may be taken. Into a draft nothing is taken while a proof waits for its check. A batch that is noted goes on, so that one pass comes to all of its proofs, and
    /// [`assemble`] says what is left to whoever asked for it.
    fn takes(&self) -> Result<(), String> {
        if matches!(*self.checks.borrow(), Checks::Noted(_)) { Ok(()) } else { checked::none_waits() }
    }

    fn is_told(&self) -> bool {
        matches!(*self.checks.borrow(), Checks::Told(_))
    }

    /// The tables of this node's that `items` write in the book, for the public part.
    pub fn tables_in(&self, items: &[PublicItem]) -> Vec<(u64, String)> {
        let legs = items.iter().flat_map(|i| if let MempoolAction::AcrossInstances { legs, .. } = &i.action { &legs[..] } else { &[] });
        let epochs: BTreeSet<u64> = legs
            .filter_map(|l| match l.proof().ok()? {
                Proof::Book(b) => if let BookMove::Table { epoch, .. } = b.action { Some(epoch) } else { None },
                _ => None,
            })
            .collect();
        epochs.into_iter().filter_map(|e| Some((e, hex::encode(self.world.tables.get(&e)?.to_bytes())))).collect()
    }

    /// Whether one proof takes all of `batch`, with `beside` it in its data.
    pub(crate) fn has_room(&self, batch: &Batch, beside: Vec<Root>) -> Result<(), String> {
        let Some(room) = &self.room else { return Ok(()) };
        let mut tape = batch.proving_tape();
        tape.far.extend(beside);
        let run = tape.run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        if SemTileCounts::of(&run).fits(room) { Ok(()) } else { Err(format!("{NO_ROOM} for it in its proof: send it for the next")) }
    }

    /// Randomness for one use, which `parts` name. It is the same when it is asked for again: a step that waits for the check of a proof is done once more, and has to make that proof.
    pub fn seed(&self, what: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        let d = digest50_framed(b"solana-squared.node-seed/v1", &[&[&self.entropy[..], what][..], parts].concat());
        d[..32].try_into().expect("32 bytes")
    }

    /// A child ledger of private programs, by its account here.
    pub fn child_of(&self, account: &Root) -> StepChain {
        StepChain { id: self.of.child_id(&wide(account)), profile: self.of.profile, solana: None, floors: None }
    }

    /// Know what the proofs `of` claims name: a private child, and the floors of treasuries.
    pub fn prepare<'a>(&mut self, claims: impl IntoIterator<Item = (&'a Claim, &'a Proof)>) -> Result<(), String> {
        for (c, p) in claims {
            match (c, p) {
                (Claim::Leg { key, .. }, Proof::PrivateStep(leg)) => {
                    let child = self.child_of(key);
                    if child.code(&self.world) == Some(leg.chain) {
                        self.world.add_step(child);
                    }
                }
                (Claim::Leg { key, .. }, Proof::Step(_)) => self.know_child(key),
                (Claim::Leg { .. }, Proof::Child(_)) => self.know_key()?,
                (_, Proof::Vault(_)) => self.know_floors()?,
                (_, Proof::Bounty(_)) => self.know_ratchets()?,
                (_, Proof::Agile(_) | Proof::AgileFirst(_)) => self.know_verifiers()?,
                // An agent's floor is its rule, which every node has. Anybody can make an agent, so a node must not need a file for it.
                (_, Proof::Floor { desc: VkDesc::Agent(_), .. }) => {}
                (_, Proof::Floor { desc, admission }) => {
                    self.know_floors()?;
                    if matches!(desc, VkDesc::Bounty(_)) {
                        self.know_ratchets()?;
                    }
                    self.shows_itself(desc, admission.as_ref().map(|a| &a.0[..]))?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A key under a floor comes with the certificate of its own circuit for that floor, also where this node has admitted the circuit
    /// before. What a node remembers is its own, and a batch has to come out the same at all of them: one that took a key from memory
    /// would lock a batch that the others make without it, and nobody could certify that number.
    fn shows_itself(&self, desc: &VkDesc, statement: Option<&[u64]>) -> Result<(), String> {
        let VkDesc::Vault { floor, circuit, .. } = desc else { return Ok(()) };
        let floors = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
        let face = floors.interface();
        let (of, shown) = face.claim_of_statement(statement.ok_or("a key under a floor without its certificate")?).map_err(why)?;
        if face.floor_digest(&of) != *floor || shown.digest() != *circuit {
            return Err("a certificate of another circuit or floor".into());
        }
        Ok(())
    }

    /// Read the statements about verifiers once.
    fn know_verifiers(&mut self) -> Result<(), String> {
        if self.world.verifiers.is_none() {
            self.world.verifiers = Some(Statements::read(&self.floors)?.into());
        }
        Ok(())
    }

    /// The name here of the statements about verifiers.
    pub fn verifier_statements(&mut self) -> Result<Digest, String> {
        self.know_verifiers()?;
        Ok(self.world.verifiers.as_ref().ok_or("no statements about verifiers")?.borrow().digest())
    }

    /// What the identity in `t` asks of the verifier `by`, and whether `cert` shows it: why not, if it does not. With `over`, also what an improvement on the
    /// verifier there asks of these programs, and whether the certificate beside them shows that.
    pub fn judge_verifier(
        &mut self, t: &agile::Terms, by: &Impl, cert: &[u8], over: Option<(&Impl, &Translation, &[u8])>,
    ) -> Result<(Vec<agile::Obligation>, Option<String>), String> {
        self.know_verifiers()?;
        let mut asked = agile::obligations(t, by);
        if let Some((now, programs, _)) = over {
            asked.extend(agile::improvement(t, now, by, programs));
        }
        let not = match asked.iter().find(|o| o.holds == Some(false)) {
            Some(o) => Some(format!("{}: {}", o.name, o.shown)),
            None => {
                let mut s = self.world.verifiers.as_ref().ok_or("no statements about verifiers")?.borrow_mut();
                s.admits(&t.identity, by, cert).and_then(|()| over.map_or(Ok(()), |(now, programs, same)| s.equivalent(&t.identity, now, by, programs, same))).err()
            }
        };
        if not.is_none() {
            for o in asked.iter_mut().filter(|o| o.holds.is_none()) {
                (o.holds, o.shown) = (Some(true), "shown by the certificate".into());
            }
        }
        Ok((asked, not))
    }

    /// Read the statement of improvements once.
    fn know_ratchets(&mut self) -> Result<(), String> {
        if self.world.ratchets.is_none() {
            self.world.ratchets = Some(Ratchets::read(&self.floors)?.into());
        }
        Ok(())
    }

    /// What the statement of an improvement asks of `new` in place of `old`, and whether `cert` shows it: why not, if it does not.
    pub fn judge(&mut self, old: &CircuitDesc, new: &CircuitDesc, cert: &[u8]) -> Result<(Vec<Obligation>, Option<String>), String> {
        self.know_ratchets()?;
        let mut r = self.world.ratchets.as_ref().ok_or("no interface of improvements")?.borrow_mut();
        let mut asked = obligations(old, new);
        let not = r.check(old, new, cert).err();
        if not.is_none() {
            for o in asked.iter_mut().filter(|o| o.holds.is_none()) {
                (o.holds, o.shown) = (Some(true), "shown by the certificate".into());
            }
        }
        Ok((asked, not))
    }

    /// Read the interface of floors once, and admit again what this node admitted before.
    fn know_floors(&mut self) -> Result<(), String> {
        if self.world.floors.is_some() {
            return Ok(());
        }
        let mut r = FloorRegistry::new(self_upgrade::interface(&self.floors)?);
        for f in std::fs::read_dir(&self.admissions).into_iter().flatten().flatten() {
            // A file that does not check is no admission.
            let read = std::fs::read(f.path()).ok();
            let parts = read.as_deref().and_then(|b| {
                let mut b = BinReader::new(b);
                Some((b.u64_vec(1 << 16)?, b.vec(16 << 20)?))
            });
            if let Some((statement, cert)) = parts {
                let _ = r.admit_statement(&statement, &cert);
            }
        }
        self.world.floors = Some(r.into());
        Ok(())
    }

    /// Where the certificate is kept by which `circuit` was admitted for `floor`.
    fn admission_file(&self, (floor, circuit): &Admission) -> PathBuf {
        self.admissions.join(hex::encode(&digest50_framed(b"solana-squared.admission/v1", &[floor, circuit])[..16]))
    }

    /// Keep the certificates of a batch that checked, for after a restart and for members that were away.
    pub fn keep_admissions(&self, proofs: &[Proof]) -> Result<(), String> {
        for p in proofs {
            let Proof::Floor { desc: VkDesc::Vault { floor, circuit, .. }, admission: Some((statement, cert)) } = p else { continue };
            let path = self.admission_file(&(*floor, *circuit));
            if !path.exists() {
                let mut w = BinWriter::new();
                w.u64_slice(statement);
                w.bytes(cert);
                let tmp = path.with_extension("tmp");
                std::fs::create_dir_all(&self.admissions)
                    .and_then(|()| crate::durable::replace(&path, &tmp, &w.finish()))
                    .map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
        Ok(())
    }

    /// The statement and the certificate by which a circuit was admitted, for a node that has not seen them.
    pub fn admission(&self, of: &Admission) -> Option<(Vec<u64>, Vec<u8>)> {
        let b = std::fs::read(self.admission_file(of)).ok()?;
        let mut r = BinReader::new(&b);
        Some((r.u64_vec(1 << 16)?, r.vec(16 << 20)?))
    }

    /// Which of the circuits that a state has as admitted this node cannot check payments under, for want of their certificates.
    pub fn lacks(&mut self, admitted: &BTreeSet<Admission>) -> Result<Vec<Admission>, String> {
        if admitted.is_empty() {
            return Ok(vec![]);
        }
        self.know_floors()?;
        let r = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
        Ok(admitted.iter().filter(|(f, c)| r.key(f, c).is_none()).copied().collect())
    }

    /// Take the certificate of one of the `wanted` circuits from a peer: it is checked here.
    pub fn admit(&mut self, wanted: &[Admission], statement: Vec<u64>, cert: Vec<u8>) -> Result<(), String> {
        self.know_floors()?;
        let of = {
            let r = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
            let (floor, circuit) = r.interface().claim_of_statement(&statement).map_err(why)?;
            (r.interface().floor_digest(&floor), circuit.digest())
        };
        if !wanted.contains(&of) {
            return Err("a certificate nobody asked for".into());
        }
        self.world.floors.as_ref().ok_or("no registry of floors")?.borrow_mut().admit_statement(&statement, &cert).map_err(why)?;
        let desc = VkDesc::Vault { floor: of.0, circuit: of.1, owner: [0; 32] };
        self.keep_admissions(&[Proof::Floor { desc, admission: Some((statement, cert)) }])
    }
}

// --- The state between two batches ---

/// A floor, and a circuit admitted for it.
pub type Admission = (Digest, Digest);

/// A Solana account that came down, but for its lamports, which the ledger has with a digest of the rest: the program whose it is, its data, and its number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub owner: [u8; 32],
    pub data: Vec<u8>,
    pub mark: u64,
}

impl Held {
    pub fn digest(&self) -> Root {
        marked(self.mark, &self.owner, &self.data)
    }

    pub(crate) fn write(&self, w: &mut BinWriter) {
        w.u64(self.mark);
        w.fixed(&self.owner);
        w.bytes(&self.data);
    }

    pub(crate) fn read(r: &mut BinReader<'_>) -> Option<Self> {
        Some(Held { mark: r.u64()?, owner: r.fixed()?, data: r.vec(16 << 20)? })
    }
}

/// An agent without a key, as the ledger has it, and the draw that its episode waited for once the block with it is there. The draw is kept with it, so a node that comes
/// late and does not have that block can check the episode. No commitment of the ledger has it, and [`DeskState::made`] does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentKept {
    pub terms: agent::Terms,
    pub agent: Agent,
    pub draw: Option<Root>,
    /// The last episode that was made.
    pub last: Option<Episode>,
}

#[derive(Clone)]
pub struct DeskState {
    /// The number of the next batch, and L1's chain of deposits up to the first one no batch took.
    pub seq: u64,
    pub inbox_chain: [u8; 32],
    /// The chain's tip.
    pub tip: Tip,
    /// The batches so far, as L1's vault has them once they are settled ([`Header::leaves`]).
    pub trail: [u8; 32],
    /// The digest of every batch so far: its header, and the script it is made by ([`crate::again::Script`]). With one of them two nodes have one state, also where no commitment of the ledger
    /// has it.
    pub made: Digest,
    pub ledger: Ledger,
    pub pool: Option<Pool>,
    pub notes: Option<Shielded>,
    pub leaves: Vec<Hash>,
    /// Nullifiers in order, each with its epoch.
    pub spent: Vec<(Hash, u64)>,
    /// The records of the notes that the last batch made. They are published with it, and whoever serves wallets keeps them: no batch asks for an old one.
    pub records: BatchNotes,
    /// The circuits of treasuries admitted so far. Whether a treasury may pay is judged by this and not by what a node happens to have
    /// checked: a batch has to come out the same at all of them.
    pub admitted: BTreeSet<Admission>,
    /// The agents without keys, whose commitments the ledger has.
    pub agents: BTreeMap<Root, AgentKept>,
    /// The brains that came with agents, by the keys that minds have them by.
    pub brains: BTreeMap<Digest, Arc<Brain>>,
    /// The accounts that came down and are here, by address.
    pub svm: BTreeMap<[u8; 32], Held>,
    /// The directory of handles, whose root the ledger has, and the letters beside it.
    pub names: Arc<Names>,
    /// The generative pieces of the ledger's studio, beside it in the same account's state.
    pub studio: Arc<Studio>,
    /// The doors that take a credential, beside both.
    pub doors: Option<Arc<Doors>>,
    /// The children that have settled here, by number.
    pub children: BTreeMap<u32, Kept>,
    /// The ledgers under keys that have settled here by their own proofs, by their accounts, with those inside them.
    pub below: below::Below,
    /// The contracts with a bounty, whose commitments the ledger has.
    pub contracts: BTreeMap<Root, (bounty::Terms, Contract)>,
    /// The accounts whose verifier can be replaced, and the state that the root of each opens to.
    pub cells: BTreeMap<Root, Evolving>,
    /// The intents that no batch has filled so far, by their notes' commitments. What they ask is with whoever makes and checks batches, and not here: a
    /// state goes to everybody.
    pub window: Vec<Resting>,
    /// What came of the last clearing.
    pub cleared: Option<Cleared>,
    /// The concentrated pool, the order books and the hall of baskets.
    pub markets: Option<Markets>,
    /// The members' keys of the epochs after the first.
    pub seats: Seats,
}

/// The committee's seats, as batches have changed them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seats {
    /// The registrations of members that batches have brought, by epoch and place in the roster, each with whether it came before its epoch began. Those of the first epoch are in the manifest. The
    /// members of whom an epoch's tickets are have to be the same for everybody who opens one, so they are the state's.
    keys: BTreeMap<(u64, u32), (Vec<u8>, bool)>,
    /// Who has the seats from an epoch on, for each epoch in which some went to others (Lean `CommitteeSeats.Rosters`). Before the first of them they are the manifest's members'.
    held: BTreeMap<u64, Vec<Holder>>,
}

impl Seats {
    pub fn has(&self, epoch: u64, member: u32) -> bool {
        self.keys.contains_key(&(epoch, member))
    }

    /// The members that have registered for `epoch`.
    pub fn of(&self, epoch: u64) -> impl Iterator<Item = (u32, Registration, bool)> + '_ {
        self.keys.range((epoch, 0)..=(epoch, u32::MAX)).filter_map(|(k, (b, in_time))| Some((k.1, decode_registration(b)?, *in_time)))
    }

    /// Who has the seats in `epoch`: for good for that of the state's next batch and the one after it, and as far as is said now for the next but one.
    pub fn holders(&self, env: &Env, epoch: u64) -> Vec<Holder> {
        let first = || env.members.iter().map(|k| Holder { key: *k, endpoint: String::new() }).collect();
        self.held.range(..=epoch).next_back().map_or_else(first, |h| h.1.clone())
    }

    pub fn members(&self, env: &Env, epoch: u64) -> Vec<[u8; 32]> {
        self.holders(env, epoch).iter().map(|h| h.key).collect()
    }

    /// The roster of `epoch`, without what comes of the epochs before: what its members register under.
    pub fn roster(&self, env: &Env, epoch: u64) -> Handoff {
        Handoff { epoch, members_root: members_root(&HostKeccak256, self.members(env, epoch).as_flattened()), ..env.roster }
    }

    /// Whether a batch of the epoch `now` takes the gift `g` (Lean `CommitteeSeats.gives`): for the epoch after next, from who has the seat in the one before that, once, and to a key that has no other.
    pub fn gives(&self, env: &Env, now: u64, g: &Gift) -> bool {
        let (i, before, then) = (g.member as usize, self.holders(env, now + 1), self.holders(env, now + 2));
        let (Some(a), Some(b)) = (before.get(i), then.get(i)) else { return false };
        let to = &g.offer.to.key;
        !env.stakers && g.term == now + 2 && a == b && (*to == a.key || then.iter().all(|h| h.key != *to)) && g.is_of(&env.instance, &a.key)
    }

    /// Take the gifts that batch `seq` brings. One that does not hold is passed over.
    pub(crate) fn give(&mut self, env: &Env, seq: u64, gifts: &[String]) {
        let now = env.shares.epoch_of(seq);
        for g in gifts.iter().take(env.members.len()).filter_map(|g| Gift::from_bytes(&hex::decode(g).ok()?)) {
            if self.gives(env, now, &g) {
                let mut then = self.holders(env, now + 2);
                then[g.member as usize] = g.offer.to;
                self.held.insert(now + 2, then);
            }
        }
    }

    /// Take what batch `seq` brings: a registration for its own epoch or the next, by a member that has none there. Anything else is passed over, or no batch would follow one that a proposer
    /// put it in.
    pub(crate) fn take(&mut self, env: &Env, seq: u64, keys: &[String]) {
        let now = env.shares.epoch_of(seq);
        for k in keys.iter().take(2 * env.members.len()) {
            let Some((b, r)) = hex::decode(k).ok().and_then(|b| decode_registration(&b).map(|r| (b, r))) else { continue };
            let (epoch, member) = (r.schedule.epoch, r.schedule.member);
            if epoch == 0 || !(now..=now + 1).contains(&epoch) || self.has(epoch, member) || !env.registers(self, &r) {
                continue;
            }
            self.keys.insert((epoch, member), (b, epoch > now));
        }
        // Those of the epoch before stay: a member that was away is shown its last batch.
        let kept = env.shares.epoch_of(seq + 1).saturating_sub(1);
        self.keys.retain(|k, _| k.0 >= kept);
        let from = self.held.range(..=kept).next_back().map(|h| *h.0);
        self.held.retain(|e, _| from.is_none_or(|f| *e >= f));
    }
}

/// An account whose verifier can be replaced, as the last batch has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evolving {
    pub terms: agile::Terms,
    pub held: Cell,
    /// What the root opens to, if that is public.
    pub state: Option<Vec<panzk_zkvm::agile_verifier::Cell>>,
}

/// An intent that waits, and the last slot of a swap that may fill it. Its owner's note is not spent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Resting {
    pub intent: Hash,
    pub until: u64,
}

/// A clearing as everybody sees it: the one order to the pool, the rate, how many were filled, and which intents were not. The leg's proof says of
/// each of `passed` that the rate was not past its limit. Nothing says so of `left_out`, which waited and which the batch did not name.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cleared {
    pub seq: u64,
    pub sell: bool,
    pub amount: u64,
    pub paid: u64,
    pub fee: u64,
    pub rate: [u64; 4],
    pub filled: usize,
    pub passed: Vec<Hash>,
    pub left_out: Vec<Hash>,
}

impl DeskState {
    pub fn genesis(env: &Env, m: &NetworkManifest) -> Result<Self, String> {
        let ledger = m.genesis_ledger()?;
        let (pool, notes) = match (&env.pool, &m.genesis_pool) {
            (Some(p), Some(g)) => (
                Some(Pool { lamports: g.pool_lamports, tokens: g.pool_tokens, fees: 0, withheld: 0 }),
                Some(Shielded::new(p.shielded, env.inst, p.notes, 0)),
            ),
            _ => (None, None),
        };
        let s = DeskState { seq: 0, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32], made: wide(&env.inst), ledger, pool, notes, leaves: vec![], spent: vec![], records: BatchNotes::default(), admitted: BTreeSet::new(), agents: BTreeMap::new(), brains: BTreeMap::new(), svm: BTreeMap::new(), children: BTreeMap::new(), below: BTreeMap::new(), contracts: BTreeMap::new(), cells: BTreeMap::new(), window: vec![], cleared: None, seats: Seats::default(), names: Arc::new(Names::new(&env.inst)?), studio: Arc::new(names::studio()), doors: env.doors.as_ref().map(Doors::new).transpose()?.map(Arc::new), markets: None };
        let s = DeskState { markets: env.markets.as_ref().zip(m.genesis_markets.as_ref()).map(|(e, c)| Markets::genesis(e, c)).transpose()?, ..s };
        s.holds(env)?;
        Ok(s)
    }

    /// The ledger's accounts of the pool and the notes, and those with data, are under what this state has of them.
    fn holds(&self, env: &Env) -> Result<(), String> {
        let with_data = self.ledger.accounts().filter_map(|(k, a)| match a {
            Account::Svm { token: None, data, .. } if *data != wide(&EMPTY_DATA) => Some((address_of(k), *data)),
            _ => None,
        });
        if !with_data.eq(sorted(&self.svm)) {
            return Err("the data of an account is not the ledger's".into());
        }
        let closed = match &env.doors {
            Some(e) => Doors::new(e)?.digest(e),
            None => doors::NONE,
        };
        if self.doors.is_some() != env.doors.is_some() || self.studio.key != names::studio().key || !names::held_by(&self.names, &self.studio, &self.doors_digest(env), &closed, &env.inst, &self.ledger) {
            return Err("the directory of names, the studio or the doors are not the ledger's".into());
        }
        if env.solana.is_some() {
            for n in 0..child::MOST {
                let c = env.child(n)?;
                match self.children.get(&n) {
                    Some(k) => k.holds(&c, &self.ledger)?,
                    None if self.ledger.get(&c.key).and_then(Account::as_vk).is_some_and(|a| a.commitment != wide(&Kept::new().ledger.root())) => {
                        return Err("a child that has settled, without its state".into());
                    }
                    None => {}
                }
            }
        } else if !self.children.is_empty() {
            return Err("children of a ledger that has none".into());
        }
        match &env.below {
            Some((code, _)) => below::Kept::hold(&self.below, &self.ledger, code)?,
            None if self.below.is_empty() => {}
            None => return Err("ledgers below in a network that has none".into()),
        }
        let is = |(k, (t, c)): (&Root, &(bounty::Terms, Contract))| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Bounty(*t))) && v.commitment == wide(&short(&c.commitment())))
        };
        if !self.contracts.iter().all(is) {
            return Err("a contract is not the ledger's".into());
        }
        let is = |(k, c): (&Root, &Evolving)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Agile(Box::new(c.terms.clone())))) && v.commitment == wide(&short(&c.held.commitment())))
        };
        if !self.cells.iter().all(is) {
            return Err("an account with a verifier is not the ledger's".into());
        }
        let is = |(k, a): (&Root, &AgentKept)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Agent(a.terms))) && v.commitment == wide(&short(&a.agent.commitment())))
        };
        if !self.agents.iter().all(is) {
            return Err("an agent is not the ledger's".into());
        }
        match (&env.markets, &self.markets) {
            (Some(e), Some(m)) => m.holds(e, &self.ledger)?,
            (None, None) => {}
            _ => return Err("venues that the network does not have, or a state without them".into()),
        }
        let Some(p) = &env.pool else { return Ok(()) };
        let at = |k: &Root| self.ledger.get(k).and_then(Account::as_vk).map(|v| v.commitment);
        if at(&p.pool) != self.pool.map(|x| wide(&x.commitment())) || at(&p.notes) != self.notes.as_ref().map(|x| wide(&x.commitment())) {
            return Err("the pool or the notes are not the ledger's".into());
        }
        Ok(())
    }

    /// What the directory's account has of the doors.
    pub(crate) fn doors_digest(&self, env: &Env) -> [u8; 32] {
        self.doors.as_ref().zip(env.doors.as_ref()).map_or(doors::NONE, |(d, e)| d.digest(e))
    }

    /// The Solana account at `k`, where `ledger` is the one this state goes with: `None` where nothing is.
    fn image(&self, ledger: &Ledger, k: &[u8; 32]) -> Result<Option<AccountInfoSnapshot>, String> {
        let of = |lamports, owner, data| Some(AccountInfoSnapshot { pubkey: *k, lamports, owner, executable: false, data });
        match ledger.get(&key_of(k)) {
            None => Ok(None),
            Some(Account::Svm { lamports, token: None, .. }) => {
                Ok(self.svm.get(k).map_or_else(|| of(*lamports, SYSTEM_PROGRAM_ID, vec![]), |h| of(*lamports, h.owner, h.data.clone())))
            }
            Some(_) => Err("an account of a key, or of tokens, which a message does not move here".into()),
        }
    }

    /// The shielded account's nullifiers, one bucket for each epoch from `from` to `to`, or to the account's own where that comes first.
    pub fn buckets(&self, from: u64, to: u64) -> Result<Vec<Bucket>, String> {
        let n = self.notes.as_ref().ok_or("no shielded account")?.nullifiers();
        let to = to.min(n.epoch());
        if from < n.start() || from > to {
            return Err(format!("the account's epochs are {} to {}", n.start(), n.epoch()));
        }
        // They are in the order of their epochs.
        let at = |e: u64| self.spent.partition_point(|x| x.1 < e);
        Ok((from..=to).map(|e| self.spent[at(e)..at(e + 1)].iter().map(|x| x.0).collect()).collect())
    }

    /// Where the next batch settles, whose block is in `slot`; none in a slot that is not a later one.
    pub fn place(&self, env: &Env, slot: u64) -> Option<Place> {
        Some(Place { instance: env.instance, epoch: env.shares.epoch_of(self.seq), seq: self.seq, inbox_chain: self.inbox_chain, tip: self.tip.block(slot)?, trail: self.trail })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.seq);
        w.fixed(&self.inbox_chain);
        w.fixed(&self.tip.to_bytes());
        w.fixed(&self.trail);
        w.fixed(&self.made);
        w.bytes(&self.ledger.to_snapshot_bytes());
        w.opt(self.pool.as_ref(), |w, p| [p.lamports, p.tokens, p.fees, p.withheld].into_iter().for_each(|v| w.u64(v)));
        w.opt(self.notes.as_ref(), |w, n| {
            w.u64(n.nullifiers().epoch());
            w.bytes(n.anchors().as_flattened());
            w.bytes(self.leaves.as_flattened());
            w.u32(self.spent.len() as u32);
            for (nf, epoch) in &self.spent {
                w.fixed(nf);
                w.u64(*epoch);
            }
        });
        w.bytes(&serde_json::to_vec(&self.records).expect("records are JSON"));
        w.u32(self.admitted.len() as u32);
        for (floor, circuit) in &self.admitted {
            w.fixed(floor);
            w.fixed(circuit);
        }
        w.u32(self.agents.len() as u32);
        for (k, a) in &self.agents {
            w.root(k);
            w.bytes(&a.terms.to_bytes());
            w.bytes(&a.agent.to_bytes());
            w.opt(a.draw.as_ref(), |w, d| w.root(d));
            w.opt(a.last.as_ref(), |w, e| w.bytes(&e.to_bytes()));
        }
        w.u32(self.brains.len() as u32);
        for b in self.brains.values() {
            let (slbc, slrn) = b.parts();
            w.bytes(slbc);
            w.bytes(slrn);
        }
        w.u32(self.svm.len() as u32);
        for (k, h) in &self.svm {
            w.fixed(k);
            h.write(&mut w);
        }
        w.u32(self.children.len() as u32);
        for (n, k) in &self.children {
            w.u32(*n);
            k.write(&mut w);
        }
        below::Kept::write_all(&mut w, &self.below);
        w.u32(self.contracts.len() as u32);
        for (k, (t, c)) in &self.contracts {
            w.root(k);
            write_bounty_terms(&mut w, t);
            write_contract(&mut w, c);
        }
        w.u32(self.cells.len() as u32);
        for (k, c) in &self.cells {
            w.root(k);
            let mut b = Vec::new();
            c.terms.write(&mut b);
            c.held.write(&mut b);
            agile::write_shown(&mut b, c.state.as_deref());
            w.bytes(&b);
        }
        w.bytes(&serde_json::to_vec(&(&self.window, &self.cleared)).expect("a window is JSON"));
        w.u32(self.seats.keys.len() as u32);
        for ((epoch, _), (b, in_time)) in &self.seats.keys {
            w.u64(*epoch);
            w.u8(u8::from(*in_time));
            w.bytes(b);
        }
        w.u32(self.seats.held.len() as u32);
        for (epoch, holders) in &self.seats.held {
            w.u64(*epoch);
            for h in holders {
                w.fixed(&h.key);
                w.bytes(h.endpoint.as_bytes());
            }
        }
        w.bytes(&self.names.to_bytes());
        w.bytes(&self.studio.to_bytes());
        w.opt(self.doors.as_ref(), |w, d| w.bytes(&d.to_bytes()));
        w.opt(self.markets.as_ref(), |w, m| m.write(w));
        w.finish()
    }

    /// Read [`Self::to_bytes`]. The ledger is the one its root names, and the pool and the notes are the ledger's.
    pub fn from_bytes(env: &Env, b: &[u8]) -> Result<Self, String> {
        // A state grows with its ledger. What is read here came whole and checked, by its owner's disk or in parts.
        const MOST: usize = u32::MAX as usize;
        let mut r = BinReader::new(b);
        let hashes = |b: &[u8]| b.as_chunks::<32>().0.to_vec();
        let mut read = || {
            let (seq, inbox_chain, tip, trail, made) = (r.u64()?, r.fixed()?, Tip::from_bytes(&r.fixed()?), r.fixed()?, r.fixed()?);
            let ledger = Ledger::from_snapshot_bytes(r.slice(MOST)?)?;
            let pool = r.opt(|r| Some(Pool { lamports: r.u64()?, tokens: r.u64()?, fees: r.u64()?, withheld: r.u64()? }))?;
            let notes = r.opt(|r| {
                let (epoch, anchors, leaves) = (r.u64()?, hashes(r.slice(MOST)?), hashes(r.slice(MOST)?));
                let spent = (0..r.u32()?).map(|_| Some((r.fixed::<32>()?, r.u64()?))).collect::<Option<Vec<_>>>()?;
                Some((epoch, anchors, leaves, spent))
            })?;
            let records = serde_json::from_slice(r.slice(MOST)?).ok()?;
            let admitted = (0..r.u32()?).map(|_| Some((r.fixed()?, r.fixed()?))).collect::<Option<_>>()?;
            let agent = |r: &mut BinReader<'_>| {
                let (terms, agent) = (agent::Terms::from_bytes(r.slice(1 << 8)?)?, Agent::from_bytes(r.slice(MOST_AGENT)?)?);
                Some(AgentKept { terms, agent, draw: r.opt(BinReader::root)?, last: r.opt(|r| Episode::from_bytes(r.slice(MOST_AGENT)?))? })
            };
            let agents = (0..r.u32()?).map(|_| Some((r.root()?, agent(&mut r)?))).collect::<Option<_>>()?;
            let brain = |r: &mut BinReader<'_>| Brain::load(r.vec(agent::brain::MOST_BRAIN)?, r.vec(agent::brain::MOST_BRAIN)?).ok().map(|b| (b.digest(), Arc::new(b)));
            let brains = (0..r.u32()?).map(|_| brain(&mut r)).collect::<Option<_>>()?;
            let svm = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<_>>()?;
            let children = (0..r.u32()?).map(|_| Some((r.u32()?, Kept::read(&mut r)?))).collect::<Option<_>>()?;
            let below = below::Kept::read_all(&mut r)?;
            let contracts = (0..r.u32()?).map(|_| Some((r.root()?, (read_bounty_terms(&mut r)?, read_contract(&mut r)?)))).collect::<Option<_>>()?;
            let cells = (0..r.u32()?)
                .map(|_| {
                    let (k, mut b) = (r.root()?, r.slice(MOST_VERIFIER)?);
                    let c = Evolving { terms: agile::Terms::read(&mut b)?, held: Cell::read(&mut b)?, state: agile::read_shown(&mut b)? };
                    b.is_empty().then_some((k, c))
                })
                .collect::<Option<_>>()?;
            let trades: (Vec<Resting>, Option<Cleared>) = serde_json::from_slice(r.slice(MOST)?).ok()?;
            let seat = |r: &mut BinReader<'_>| {
                let (epoch, in_time, b) = (r.u64()?, r.u8()? == 1, r.vec(1 << 16)?);
                Some(((epoch, decode_registration(&b)?.schedule.member), (b, in_time)))
            };
            let keys = (0..r.u32()?).map(|_| seat(&mut r)).collect::<Option<_>>()?;
            let holder = |r: &mut BinReader<'_>| Some(Holder { key: r.fixed()?, endpoint: String::from_utf8(r.vec(MOST_ENDPOINT)?).ok()? });
            let held = (0..r.u32()?).map(|_| Some((r.u64()?, env.members.iter().map(|_| holder(&mut r)).collect::<Option<_>>()?))).collect::<Option<_>>()?;
            let seats = Seats { keys, held };
            let names = Arc::new(Names::from_bytes(&env.inst, r.slice(MOST)?)?);
            let studio = Arc::new(Studio::from_bytes(r.slice(MOST)?)?);
            let leaves = notes.as_ref().map_or(&[][..], |n| &n.2);
            let doors = r.opt(|r| Doors::from_bytes(env.doors.as_ref()?, r.slice(MOST)?, leaves).map(Arc::new))?;
            let markets = r.opt(|r| Markets::read(env.markets.as_ref()?, r))?;
            r.is_empty().then_some((seq, inbox_chain, tip, trail, made, ledger, pool, notes, records, admitted, agents, brains, svm, children, below, contracts, cells, trades, seats, names, studio, doors, markets))
        };
        let (seq, inbox_chain, tip, trail, made, ledger, pool, parts, records, admitted, agents, brains, svm, children, below, contracts, cells, (window, cleared), seats, names, studio, doors, markets) = read().ok_or("not a state")?;
        let mut s = DeskState { seq, inbox_chain, tip, trail, made, ledger, pool, notes: None, leaves: vec![], spent: vec![], records, admitted, agents, brains, svm, children, below, contracts, cells, window, cleared, seats, names, studio, doors, markets };
        if let (Some((epoch, anchors, leaves, spent)), Some(p)) = (parts, &env.pool) {
            s.notes = Some(Shielded::restore(p.shielded, env.inst, p.notes, 0, &leaves, anchors, &spent, epoch)?);
            (s.leaves, s.spent) = (leaves, spent);
        }
        s.holds(env)?;
        Ok(s)
    }
}

/// The addresses and digests of `svm`, in the order of the ledger's keys, whose first word is little-endian.
fn sorted(svm: &BTreeMap<[u8; 32], Held>) -> impl Iterator<Item = ([u8; 32], Digest)> {
    let by_key: BTreeMap<Root, _> = svm.iter().map(|(k, h)| (key_of(k), (*k, wide(&h.digest())))).collect();
    by_key.into_values()
}

// --- What a proposer adds to the sealed orders ---

/// An entry of L1's queue with what it brings, of which L1's chain of entries has the digest: a call's message; an account's owner, and then its
/// data; nothing with lamports alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub of: Deposit,
    pub brings: Vec<u8>,
}

impl Entry {
    /// [`Deposit::to_bytes`], and then what it brings.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.of.to_bytes(), self.brings.clone()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (of, brings) = b.split_first_chunk()?;
        Some(Entry { of: Deposit::from_bytes(of), brings: brings.to_vec() })
    }

    /// The account that entry number `index` brings.
    fn held(&self, index: u64) -> Option<Held> {
        let (owner, data) = self.brings.split_first_chunk()?;
        Some(Held { owner: *owner, data: data.to_vec(), mark: index }).filter(|h| h.digest() == self.of.what)
    }
}

/// An action of a batch, with the randomness that a faucet's payment is made with.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PublicItem {
    pub action: MempoolAction,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed_hex: Option<String>,
    /// The signature of the operator's own key by which the faucet or the house pays ([`Draft::item`]). With it whoever makes the batch checks this payment as every other.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paid_hex: Option<String>,
}

impl From<MempoolAction> for PublicItem {
    fn from(action: MempoolAction) -> Self {
        PublicItem { action, seed_hex: None, paid_hex: None }
    }
}

/// What an item has beside its action.
#[derive(Clone, Copy, Default)]
struct Beside {
    seed: Option<[u8; 32]>,
    paid: Option<[u8; 64]>,
}

/// A payment of the faucet, before its signature.
struct FaucetPays {
    notes: Vec<DrgPool5Note>,
    records: Vec<ShieldedRecordWire>,
    nonce: u64,
    keys: Vec<Root>,
    salt: Root,
    leg: StepLeg,
    /// What the faucet's key signs.
    digest: Digest,
}

/// What a batch does in public. Its bytes are under the blind batch's `public` digest, which the committee locks.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PublicPart {
    /// The slot of the ledger that the batch is the block of.
    pub slot: u64,
    /// The number of the first entry it takes from L1's queue.
    #[serde(default)]
    pub inbox: u64,
    /// L1's next entries, each [`Entry::to_bytes`] in hex.
    pub deposits: Vec<String>,
    pub items: Vec<PublicItem>,
    /// Prices of a byte, a bit and the margin, by which blind orders pay.
    pub prices: [u64; 3],
    /// Members' keys of the epoch that comes, and of this one from who was late: [`encode_registration`](crate::wire::encode_registration) in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub keys: Vec<String>,
    /// Seats that go to somebody else: [`Gift`] in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub seats: Vec<String>,
    /// The tables of stakes that its actions write in the instance's book, each with its epoch (`Weights` in hex). Who votes for the batch compares them with L1 first: once
    /// it is locked everybody takes them from here, or two nodes that see L1 at two moments would make two batches of it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tables: Vec<(u64, String)>,
}

impl PublicPart {
    pub fn to_bytes(&self) -> Vec<u8> {
        serde_json::to_vec(self).expect("a public part is JSON")
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, String> {
        serde_json::from_slice(b).map_err(|e| format!("a public part: {e}"))
    }

    pub fn digest(bytes: &[u8]) -> Digest {
        digest50_framed(b"solana-squared.public-part/v1", &[bytes])
    }

    pub fn entries(&self) -> Result<Vec<Entry>, String> {
        self.deposits.iter().map(|d| Entry::from_bytes(&unhex("an entry", d)?).ok_or("an entry cut short".into())).collect()
    }

    pub fn tables(&self) -> Result<BTreeMap<u64, Weights>, String> {
        self.tables.iter().map(|(e, t)| Ok((*e, Weights::from_bytes(&unhex("a table of stakes", t)?).ok_or("not a table of stakes")?))).collect()
    }

    fn prices(&self) -> Prices {
        let [byte, bit, margin] = self.prices;
        Prices { byte, bit, margin }
    }
}

// --- Blind orders ---

/// Lamports a sealed order pays: its bytes and the trace bits it asks for, a margin and the tip.
pub fn blind_fee(prices: &Prices, ciphertext: usize, bits: u64, tip: u64) -> Option<u64> {
    sealed_fee(prices, ciphertext, bits, tip).filter(|n| *n < LIMIT)
}

/// An order of a locked batch, opened.
#[derive(Clone, Debug)]
pub struct Unsealed {
    pub order: SealedOrder,
    /// `None`: what was sealed is no payload.
    pub holds: Option<Payload>,
    /// Nothing makes its ciphertext, and the batch's key set was published to show it: it pays for that.
    pub void: bool,
}

/// The trace bits of a transfer with `legs` accounts and `exits` payments out.
pub fn transfer_bits(legs: usize, exits: usize) -> u64 {
    trace_bits((legs + exits + 2) as u64, 0)
}

/// The state an account is made with that a key alone signs for.
pub const PLAIN: Root = [1, 0, 0, 0];

/// The account an Ed25519 key pays for a sealed order from: the one that it makes, or the one a ledger began with at its address.
pub fn account_of(ledger: &Ledger, signer: &[u8; 32]) -> Root {
    let made = home_of(&vk_of(&VkDesc::Signer(*signer)), None, &PLAIN, 0);
    if ledger.get(&made).is_some_and(|a| a.as_vk().is_some()) { made } else { key_of(signer) }
}

/// The [`SealedOrder::fee`] of a payer whose account has the commitment `commitment` and the nonce `nonce` when the order's batch runs,
/// in slot `slot`: what the account's owner signs of the leg that pays `lamports`. So one signature pays for the order and is the leg's.
pub fn blind_fee_message(inst: &Root, key: Root, payer: &[u8; 32], commitment: &Root, nonce: u64, slot: u64, ciphertext: &[u8], lamports: u64) -> Vec<u8> {
    let claim = Claim::Leg {
        tx: tx_of(&SealedOrder::fee_salt(ciphertext), &[], std::iter::once(key)),
        key,
        commitment: *commitment,
        moves: Moves::lamports(-(lamports as i64)),
        before: *commitment,
        vk: vk_of(&VkDesc::Signer(*payer)),
        nonce,
        slot,
    };
    wide(&claim.digest(inst).expect("a leg has a digest")).to_vec()
}

/// What a client seals: one [`MempoolAction::TransferOrExit`] or order of the hall, as JSON in a [`Payload`] without signatures of its own.
pub fn blind_payload(action: &MempoolAction) -> Vec<u8> {
    Payload { message: serde_json::to_vec(action).expect("an action is JSON"), signatures: Vec::new() }.to_bytes()
}

// --- A batch being made ---

/// The part of a batch that an action changes.
#[derive(Clone)]
pub(crate) struct Work {
    pub(crate) batch: Batch,
    proofs: Vec<Proof>,
    pub(crate) state: DeskState,
    /// The accounts that went home, as they left.
    gone: Vec<([u8; 32], Held)>,
    /// Names registered, letters left, and pieces minted and moved.
    book: names::Book,
}

/// The note of a swap's intent, as its spend names it.
pub fn intent_of(a: &MempoolAction) -> Option<Hash> {
    let MempoolAction::ShieldedSwap { spend_wire_hex, .. } = a else { return None };
    // The root, two nullifiers, and the first note it makes (`Spend::to_bytes`).
    decode_hex_exact("an intent", spend_wire_hex.get(192..256)?).ok()
}

/// The nullifiers of a spend of shielded notes.
pub fn spends(a: &MempoolAction) -> Option<[Hash; 2]> {
    let (MempoolAction::ShieldedSwap { spend_wire_hex: x, .. } | MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. }) = a
    else {
        return None;
    };
    Some([decode_hex_exact("a nullifier", x.get(64..128)?).ok()?, decode_hex_exact("a nullifier", x.get(128..192)?).ok()?])
}

struct Swap {
    item: usize,
    intent: Intent,
    payout: ShieldedRecordWire,
    change: Option<ShieldedRecordWire>,
}

/// What an action does in a draft once that takes it.
enum Step {
    Swap(Swap),
    /// An intent of the window that is good no more, and why.
    Lost(String),
    Trade(Trade),
    /// An order of a hall, with the accounts that it moves.
    Venue(markets::Trade, Vec<Root>),
    /// The ledger after it, what its sender is told, and which intent it takes back.
    Moves { w: Box<Work>, told: Value, back: Option<usize> },
}

struct Trade {
    item: usize,
    owner: Root,
    signer: [u8; 32],
    order: Order,
    signature: [u8; 64],
}

/// Bytes of a batch's actions, as the public part has them. The public part goes in hex in one message to each member with what the batch's receiver needs beside it
/// ([`crate::net::MAX_PEER_BODY`]), and in one record of the sequencer's log. An improvement of a contract is the largest action, with 8 MiB.
pub const MOST_ITEMS: usize = 16 << 20;

pub struct Draft {
    w: Work,
    deposits: Vec<Deposit>,
    swaps: Vec<Swap>,
    /// The intents that were offered to this batch, those it refused as well.
    named: BTreeSet<Hash>,
    trades: Vec<Trade>,
    /// Those with the other venues.
    venues: Vec<markets::Trade>,
    /// Whether the batch goes on without anybody's action: it resolved a batch of the hall, or an order there waits.
    goes_on: bool,
    /// Accounts whose nonce something that runs later has signed: nothing else may move them.
    held: BTreeSet<Root>,
    items: Vec<PublicItem>,
    /// Bytes of the items as the public part has them.
    bytes: usize,
    /// What each item's owner is told beside a receipt, or why it did not run after all.
    pub results: Vec<Result<Value, String>>,
}

pub(crate) fn leg(key: Root, commitment: Root, lamports: i64, (asset, amount): (u64, i64), auth: Auth) -> StepLeg {
    let asset = if amount == 0 { NATIVE } else { asset };
    StepLeg { key, commitment, moves: Moves { lamports, asset, amount }, auth }
}

pub(crate) fn signed(n: u64) -> Result<i64, String> {
    i64::try_from(n).ok().filter(|_| n < LIMIT).ok_or("an amount".into())
}

pub(crate) fn vk_account<'a>(l: &'a Ledger, k: &Root) -> Result<&'a panzk_zkvm::solana_squared::VkAccount, String> {
    l.get(k).and_then(Account::as_vk).ok_or_else(|| "no account of a key there".into())
}

/// How a leg is shown: a one-time signature, or an Ed25519 signature with its key.
pub(crate) fn authority(auth: &str, signer: Option<&str>) -> Result<(Auth, Option<Proof>), String> {
    match signer.filter(|s| !s.is_empty()) {
        Some(pk) => {
            let desc = VkDesc::Signer(decode_hex_exact("a signer's key", pk)?);
            Ok((Auth::Claimed, Some(Proof::Signed { desc, signature: decode_hex_exact("a signature", auth)? })))
        }
        None => Ok((Auth::Signed(Signature::from_bytes(&unhex("a signature", auth)?).ok_or("not a one-time signature")?), None)),
    }
}

pub(crate) fn dec(n: u64) -> Value {
    Value::String(n.to_string())
}

impl Work {
    pub(crate) fn slot(&self) -> u64 {
        self.batch.ledger().slot
    }

    pub(crate) fn run(&mut self, t: &Transaction, proofs: Vec<Proof>) -> Result<(), String> {
        self.batch.transaction(t).map_err(why)?;
        self.proofs.extend(proofs);
        Ok(())
    }

    /// Run a Solana message, which `enter` writes into the batch. `paid` is who has just been given how much to pay for it. The message has its
    /// signatures, or is one that L1's queue ordered and has none.
    fn message(
        &mut self, env: &Env, message: &[u8], signatures: Vec<[u8; 64]>, paid: Option<([u8; 32], u64)>, enter: impl FnOnce(&mut Batch, &Transaction) -> Result<(), StepError>,
    ) -> Result<(), String> {
        self.message_with(env, message, signatures, paid, None, enter)
    }

    /// The same, where `below` settles a batch of a child by it: its leg, what shows that, and the accounts that come up out of it.
    fn message_with(
        &mut self, env: &Env, message: &[u8], signatures: Vec<[u8; 64]>, paid: Option<([u8; 32], u64)>, below: Option<(StepLeg, Proof, BTreeMap<[u8; 32], Brought>)>, enter: impl FnOnce(&mut Batch, &Transaction) -> Result<(), StepError>,
    ) -> Result<(), String> {
        let chain = env.solana.as_ref().ok_or("this network runs no Solana programs")?;
        let (mut before, mut aside, mut legs) = (Vec::new(), Aside::default(), vec![]);
        if let Some((leg, shown, brought)) = below {
            (legs, aside.brought) = (vec![leg], brought);
            self.proofs.push(shown);
        }
        for k in ledger_accounts(chain, message, &legs.iter().map(|g| wide(&g.key)).collect::<Vec<_>>())? {
            let mut a = self.state.image(self.batch.ledger(), &k)?;
            if let Some((_, n)) = paid.filter(|p| p.0 == k) {
                let a = a.get_or_insert(AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM_PROGRAM_ID, executable: false, data: vec![] });
                a.lamports = a.lamports.checked_add(n).ok_or("an amount")?;
            }
            before.extend(a);
            aside.marks.extend(self.state.svm.get(&k).map(|h| (k, h.mark)));
        }
        let (t, proof, did) = solana_run(chain, message.to_vec(), signatures, before, &aside, legs)?;
        enter(&mut self.batch, &t).map_err(why)?;
        self.proofs.push(proof);
        for a in did.after {
            match did.marks.get(&a.pubkey) {
                Some(mark) => drop(self.state.svm.insert(a.pubkey, Held { owner: a.owner, data: a.data, mark: *mark })),
                None if a.owner == SYSTEM_PROGRAM_ID && a.data.is_empty() => drop(self.state.svm.remove(&a.pubkey)),
                None => return Err("an account with data that did not come down".into()),
            }
        }
        self.gone.extend(did.gone.into_iter().map(|(mark, a)| (a.pubkey, Held { owner: a.owner, data: a.data, mark })));
        Ok(())
    }

    /// What shows that the call of `lamports` for `to` with this message does not run here; `None` where it does.
    fn stays_out(&self, env: &Env, to: &Root, lamports: u64, message: &[u8]) -> Option<StuckProof> {
        let ledger = self.batch.ledger();
        let named = env.solana.as_ref().and_then(|c| ledger_accounts(c, message, &[]).ok()).unwrap_or_default();
        // An account of a key among them has no image, and is why the message does not run.
        let before: Vec<_> = named.iter().filter_map(|k| self.state.image(ledger, k).ok().flatten()).collect();
        let marks = named.iter().filter_map(|k| Some((*k, self.state.svm.get(k)?.mark))).collect();
        l1_claims::stuck(&env.world, &env.of, ledger, to, lamports, Some(message), &before, &marks)
    }

    /// Take in L1's entry number `index`. One that is not what L1's chain has is no entry; one that cannot be here goes back, with what shows that.
    fn take_in(&mut self, env: &mut Env, index: u64, e: &Entry) -> Result<(), String> {
        let (d, brings) = (&e.of, &e.brings);
        let (to, back) = (narrow(&d.to).ok_or("a deposit to no key")?, key_of(&d.back));
        match d.kind {
            CALL => {
                if message_salt(brings) != d.what {
                    return Err("another message than the entry's".into());
                }
                let paid = Some((address_of(&to), d.amount));
                let run = |env: &Env, w: &mut Work| w.message(env, brings, vec![], paid, |b, t| b.call(to, d.amount, back, t));
                match tried(env, self, run) {
                    Ok((next, ())) => *self = next,
                    Err(e) => {
                        let p = self.stays_out(env, &to, d.amount, brings).ok_or_else(|| format!("entry {index} runs on L1 and not here: {e}"))?;
                        self.batch.bounce(to, d.amount, back, d.what).map_err(why)?;
                        self.proofs.push(Proof::Stuck(Box::new(p)));
                    }
                }
            }
            ACCOUNT => {
                let h = e.held(index).ok_or("another account than the entry's")?;
                // L1 lets the accounts of this ledger's programs come and no others, and here one of any program is let in where there is room.
                match self.batch.arrive(to, d.amount, back, d.what) {
                    Ok(()) => drop(self.state.svm.insert(address_of(&to), h)),
                    Err(StepError::Place) => {
                        let p = taken(self.batch.ledger(), &to, d.amount, &d.what).ok_or("a place that is taken by nothing")?;
                        self.batch.send_back(to, d.amount, back, d.what).map_err(why)?;
                        self.proofs.push(Proof::Stuck(Box::new(p)));
                    }
                    Err(e) => return Err(why(e)),
                }
            }
            _ if !brings.is_empty() => return Err("lamports that bring something".into()),
            _ => self.batch.deposit_back(to, d.amount, back).map_err(why)?,
        }
        Ok(())
    }

    /// Take the shielded account after a leg, and the notes and records that the leg made. `clean` is whether a gated pool may take them: what a spend that showed nothing makes is not
    /// ([`Self::passes`]).
    pub(crate) fn notes_made(&mut self, env: &Env, after: Shielded, made: impl IntoIterator<Item = Hash>, records: Vec<ShieldedRecordWire>, clean: bool) {
        let from = self.state.leaves.len();
        self.state.leaves.extend(made);
        if let Some((d, e)) = self.state.doors.as_mut().zip(env.doors.as_ref()) {
            self.book.notes(d, e, from as u64, &self.state.leaves[from..], clean);
        }
        for mut r in records {
            // A record counts where its commitment is a note that this leg made.
            let of = decode_hex_exact::<32>("commitment_hex", &r.commitment_hex).ok();
            if let Some(i) = of.and_then(|c| self.state.leaves[from..].iter().position(|l| *l == c)) {
                r.leaf_index = (from + i) as u64;
                self.state.records.pool.push(r);
            }
        }
        self.state.notes = Some(after);
    }

    /// Whether the notes that `spend` makes are clean, by its admission ([`Doors::passes`]).
    pub(crate) fn passes(&self, env: &Env, spend: &Spend, admission: Option<&str>, trades: bool) -> Result<bool, String> {
        self.state.doors.as_ref().zip(env.doors.as_ref()).map_or(Ok(true), |(d, e)| d.passes(e, spend, admission, trades))
    }

    pub(crate) fn spent(&mut self, key: &ShieldedKey, nfs: impl IntoIterator<Item = Hash>) {
        let epoch = key.epoch(self.slot());
        self.state.spent.extend(nfs.into_iter().map(|n| (n, epoch)));
    }

    /// Run one action. `prove` is whether the proposer's own proofs are wanted.
    fn act(&mut self, env: &Env, action: &MempoolAction, beside: Beside) -> Result<Value, String> {
        let none = Ok(Value::Null);
        // Everybody has that account's keys: its state is a batch's to make, and nobody's to sign for.
        if touches(env, action).iter().any(is_names) {
            return Err("the directory's account is nobody's to move".into());
        }
        match action {
            MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex } => {
                if let Some(pk) = signer_pubkey_hex {
                    if vk_of(&VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", pk)?)) != *vk {
                        return Err("the key is not the signer's".into());
                    }
                }
                self.register(*vk);
                let key = self.batch.create(*vk, None, *commitment, *number).map_err(why)?;
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::TransferOrExit { .. } => self.transfer(action).map(|()| Value::Null),
            MempoolAction::ChangeKey { account, next, auth_hex, then } => {
                let by = Signature::from_bytes(&unhex("a signature", auth_hex)?).ok_or("not a one-time signature")?;
                if vk_account(self.batch.ledger(), account)?.floor.is_some() {
                    return Err("an account with a floor changes its key by what its floor asks".into());
                }
                if !self.batch.may_change(account, next, by.nonce) {
                    return Err(TAKEN.into());
                }
                self.batch.change_key(*account, *next, by).map_err(why)?;
                match then.as_deref() {
                    None => none,
                    // The kinds that run as they come. What waits for the batch's end is signed for an account as it was.
                    Some(
                        a @ (MempoolAction::ChangeKey { .. } | MempoolAction::CreateAccount { .. } | MempoolAction::TransferOrExit { .. } | MempoolAction::AgentMove { .. } | MempoolAction::AgileMove { .. }
                        | MempoolAction::BountyFund { .. } | MempoolAction::BountyImprove { .. } | MempoolAction::Shield { .. }),
                    ) => self.act(env, a, beside),
                    Some(_) => Err("this does not go in one action with a change of key: send the change first".into()),
                }
            }
            MempoolAction::AcrossInstances { salt, legs, fee } => {
                let proofs = legs.iter().map(AcrossLeg::proof).collect::<Result<_, _>>()?;
                let legs = legs.iter().map(|l| StepLeg { key: l.account, commitment: l.commitment, moves: Moves { lamports: l.lamports, asset: l.asset, amount: l.amount }, auth: Auth::Claimed });
                self.run(&Transaction { salt: *salt, legs: legs.collect(), fee: *fee, ..Transaction::default() }, proofs).map(|()| Value::Null)
            }
            MempoolAction::ShieldedFaucet { payment_address_hex } => self.faucet(env, payment_address_hex, beside),
            MempoolAction::Shield { from, from_new_commitment, notes, records, fee, auth_hex, signer_pubkey_hex } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                if notes.is_empty() || notes.len() > MOST_PAID || records.len() > notes.len() {
                    return Err(format!("a payment into notes makes from one to {MOST_PAID}, with a record for each at most"));
                }
                let made = notes.iter().map(PaidNote::note).collect::<Result<Vec<_>, _>>()?;
                let sum = |asset| made.iter().filter(|n| n.asset_id == amm::note_asset(asset)).try_fold(0u64, |s, n| s.checked_add(n.amount)).filter(|n| *n < LIMIT).ok_or("an amount");
                let (lamports, tokens) = (sum(NATIVE)?, sum(p.shielded.asset)?);
                // Its salt has the payer's number in it: whoever signs signs these notes, once.
                let nonce = vk_account(self.batch.ledger(), from)?.nonce;
                let (salt, keys) = (amm::shield_salt(&made, nonce), vec![*from, p.notes]);
                let cms: Vec<Hash> = made.iter().map(DrgPool5Note::commitment).collect();
                let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(made, nonce, Opening { exits: vec![], keys }, self.slot())?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let gone = signed(lamports.checked_add(*fee).ok_or("an amount")?)?;
                let legs = vec![
                    // As its holder signs any update: one of lamports alone names no asset.
                    leg(*from, *from_new_commitment, -gone, if tokens == 0 { (NATIVE, 0) } else { (p.shielded.asset, -signed(tokens)?) }, auth),
                    leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed),
                ];
                self.notes_made(env, m.after, cms.clone(), records.clone(), true);
                self.run(&Transaction { salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([Proof::Shielded(Box::new(m.leg))]).collect())?;
                Ok(json!({ "commitments": cms.iter().map(hex::encode).collect::<Vec<_>>() }))
            }
            MempoolAction::ShieldedRenew { spend_wire_hex, kept, admission_hex } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let spend = Spend::from_bytes(&unhex("a spend", spend_wire_hex)?).ok_or("not a spend")?;
                let notes = self.state.notes.clone().ok_or("no shielded account")?;
                recorded(Some(kept), &spend.made[0])?;
                fresh(env, &self.state, &notes, &spend, 0, &renew_binding(&notes.scope()))?;
                let clean = self.passes(env, &spend, admission_hex.as_deref(), false)?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, RENEW_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.renewed(spend, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(env, m.after, made, vec![kept.clone()], clean);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(made[0]) }))
            }
            MempoolAction::ShieldedExit { to_hex, lamports, fee, spend_wire_hex, change, admission_hex } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let (to, spend) = (decode_hex_exact::<32>("to_hex", to_hex)?, Spend::from_bytes(&unhex("a spend", spend_wire_hex)?).ok_or("not a spend")?);
                let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *lamports != 0).ok_or("an amount")?;
                let notes = self.state.notes.clone().ok_or("no shielded account")?;
                recorded(change.as_ref(), &spend.made[0])?;
                fresh(env, &self.state, &notes, &spend, out, &exit_binding(&notes.scope(), &key_of(&to), *lamports, *fee))?;
                let clean = self.passes(env, &spend, admission_hex.as_deref(), false)?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, EXIT_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.exited(spend, key_of(&to), *lamports, *fee, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed)];
                self.notes_made(env, m.after, made, change.iter().cloned().collect(), clean);
                self.spent(&p.shielded, nfs);
                let t = Transaction { salt, legs, exits: vec![Crossing::value(key_of(&to), *lamports)], fee: *fee, writes: vec![] };
                self.run(&t, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "lamports": dec(*lamports) }))
            }
            MempoolAction::PrivateL3Settle { child_account, funder_account, funder_auth_hex, funder_signer_pubkey_hex, private_leg_wire_hex } => {
                let raw = unhex("a private leg", private_leg_wire_hex)?;
                let Some(Proof::PrivateStep(l)) = read_claim_proof(&mut BinReader::new(&raw)) else { return Err("not a private child's leg".into()) };
                let auth = funder_auth_hex.as_deref().map(|a| authority(a, funder_signer_pubkey_hex.as_deref())).transpose()?;
                self.private(env, *child_account, funder_account.zip(auth), *l).map(|()| Value::Null)
            }
            MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex } => self.settle_child(env, *child, above, arrivals, calls, batch_hex).map(|()| Value::Null),
            MempoolAction::SettleBelow(s) => self.settle_below(env, s),
            MempoolAction::TreasuryCreate { owner_pubkey_hex, floor_hex, circuit_code_hex, statement_words, zolean_cert_hex } => {
                let desc = VkDesc::Vault {
                    floor: decode_hex_exact("floor_hex", floor_hex)?,
                    circuit: circuit_of(circuit_code_hex)?,
                    owner: decode_hex_exact("owner_pubkey_hex", owner_pubkey_hex)?,
                };
                let VkDesc::Vault { floor, circuit, .. } = &desc else { unreachable!("a treasury's key") };
                self.state.admitted.insert((*floor, *circuit));
                let (vk, floor) = (vk_of(&desc), short(floor));
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&vault::commitment(0)), 0).map_err(why)?;
                self.proofs.push(Proof::Floor { desc, admission: Some((statement_words.clone(), unhex("zolean_cert_hex", zolean_cert_hex)?)) });
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::TreasuryPay { address_hex, payouts, vault_proof_wire_hex, .. } => {
                let raw = unhex("a treasury's proof", vault_proof_wire_hex)?;
                let Some(Proof::Vault(p)) = read_claim_proof(&mut BinReader::new(&raw)) else { return Err("not a treasury's proof".into()) };
                if !self.state.admitted.contains(&(p.floor, p.circuit)) {
                    return Err("a circuit not admitted for the floor".into());
                }
                let exits = payouts.iter().map(|(to, n)| Ok(Crossing::value(key_of(&decode_hex_exact("a recipient", to)?), *n))).collect::<Result<Vec<_>, String>>()?;
                let total = exits.iter().try_fold(0u64, |s, e| s.checked_add(e.n)).ok_or("an amount")?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let legs = vec![leg(key, short(&vault::commitment(p.after)), -signed(total)?, (NATIVE, 0), Auth::Claimed)];
                self.run(&Transaction { salt, legs, exits, ..Transaction::default() }, vec![Proof::Vault(p)])?;
                none
            }
            MempoolAction::TreasuryUpgrade {
                address_hex, current_desc_wire_hex, next_circuit_code_hex, next_floor_hex, owner_pubkey_hex, consent_signature_hex, statement_words, zolean_cert_hex,
            } => {
                let raw = unhex("a treasury's key", current_desc_wire_hex)?;
                let now = read_vk_desc(&mut BinReader::new(&raw)).ok_or("not a treasury's key")?;
                let next = VkDesc::Vault {
                    floor: decode_hex_exact("next_floor_hex", next_floor_hex)?,
                    circuit: circuit_of(next_circuit_code_hex)?,
                    owner: decode_hex_exact("owner_pubkey_hex", owner_pubkey_hex)?,
                };
                let (vk, key) = (vk_of(&next), key_of(&decode_hex_exact("address_hex", address_hex)?));
                let floor = vk_account(self.batch.ledger(), &key)?.floor.is_some();
                self.register(vk);
                self.batch.upgrade(key, vk, Auth::Claimed).map_err(why)?;
                self.proofs.push(Proof::Signed { desc: now, signature: decode_hex_exact("consent_signature_hex", consent_signature_hex)? });
                if floor {
                    if let VkDesc::Vault { floor, circuit, .. } = &next {
                        self.state.admitted.insert((*floor, *circuit));
                    }
                    let cert = zolean_cert_hex.as_deref().map(|c| unhex("zolean_cert_hex", c)).transpose()?;
                    self.proofs.push(Proof::Floor { desc: next, admission: statement_words.clone().zip(cert) });
                }
                none
            }
            MempoolAction::AgileCreate { first_hex } => {
                let first = agile::First::from_bytes(&unhex("how an account begins", first_hex)?).ok_or("not how an account begins")?;
                let held = first.held()?;
                let vk = vk_of(&VkDesc::Agile(Box::new(first.terms.clone())));
                self.register(vk);
                let key = self.batch.create(vk, Some(short(&first.terms.floor_digest())), short(&held.commitment()), 0).map_err(why)?;
                self.state.cells.insert(key, Evolving { terms: first.terms.clone(), held, state: (first.terms.store == agile::Store::Opened).then(|| first.state.clone()) });
                self.proofs.push(Proof::AgileFirst(Box::new(first)));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::AgileMove { address_hex, salt, move_hex, shown_hex, exits, fee, other, other_new_commitment, auth_hex, signer_pubkey_hex } => {
                let action = agile::Move::from_bytes(&unhex("a move", move_hex)?).ok_or("not a move of such an account")?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let c = self.state.cells.get(&key).cloned().ok_or("no such account there")?;
                let shown = c.state.or(crate::agile::state_of(shown_hex)?);
                let after = c.held.after(&c.terms, shown.as_deref(), &action)?;
                let amount = |n: i128| i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount");
                let lamports = amount(net(&after.gains, NATIVE))?;
                let mut tokens = after.gains.iter().filter(|g| g.0 != NATIVE && g.1 != 0);
                let token = tokens.next().map_or(Ok((NATIVE, 0)), |g| amount(g.1).map(|n| (g.0, n)))?;
                if tokens.next().is_some() {
                    return Err("two assets beside lamports in one step".into());
                }
                let mut legs = vec![leg(key, short(&after.held.commitment()), lamports, token, Auth::Claimed)];
                let mut proofs = vec![Proof::Agile(Box::new(AgileLeg { terms: c.terms.clone(), before: c.held, state: shown, action }))];
                let gone = exits.iter().map(|e| e.1 as i128).sum::<i128>() + *fee as i128;
                if let Some(k) = other {
                    let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                    let theirs = amount(-(lamports as i128) - gone)?;
                    legs.insert(usize::from(theirs >= 0), leg(*k, *other_new_commitment, theirs, (token.0, -token.1), auth));
                    proofs.extend(shown);
                }
                let exits = exits.iter().map(|(to, n)| Ok(Crossing::value(key_of(&decode_hex_exact("an exit's address", to)?), *n))).collect::<Result<Vec<_>, String>>()?;
                self.run(&Transaction { salt: *salt, legs, exits, fee: *fee, ..Transaction::default() }, proofs)?;
                self.state.cells.insert(key, Evolving { terms: c.terms, held: after.held, state: after.state });
                Ok(json!({ "gained": lamports.to_string() }))
            }
            MempoolAction::BountyCreate { terms_hex, circuit_code_hex, statement_words, zolean_cert_hex } => {
                let raw = unhex("a contract's terms", terms_hex)?;
                let mut r = BinReader::new(&raw);
                let terms = read_bounty_terms(&mut r).filter(|_| r.is_empty()).ok_or("not a contract's terms")?;
                let first = Contract::new(circuit("the first circuit", circuit_code_hex)?);
                if first.commitment() != terms.first() {
                    return Err("another circuit than the contract's terms name".into());
                }
                let (desc, floor) = (VkDesc::Bounty(terms), short(&terms.floor_digest()));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&first.commitment()), 0).map_err(why)?;
                self.proofs.push(Proof::Floor { desc, admission: Some((statement_words.clone(), unhex("zolean_cert_hex", zolean_cert_hex)?)) });
                self.state.contracts.insert(key, (terms, first));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::BountyFund { address_hex, salt, principal, bounty, fee, from, from_new_commitment, auth_hex, signer_pubkey_hex } => {
                let gone = principal.checked_add(*bounty).and_then(|n| n.checked_add(*fee)).ok_or("an amount")?;
                let (terms, now) = self.state.contracts.get(&key_of(&decode_hex_exact("address_hex", address_hex)?)).ok_or("no contract there")?;
                crate::bounty::may_fund(&terms.floor, terms.reward, now, *principal, *bounty)?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let (theirs, proof, _) = self.contract(address_hex, bounty::Move::Fund { principal: *principal, bounty: *bounty })?;
                let legs = vec![leg(*from, *from_new_commitment, -signed(gone)?, (NATIVE, 0), auth), theirs];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([proof]).collect())?;
                none
            }
            MempoolAction::BountyPay { address_hex, to_hex, lamports, wires_hex, signature_hex } => {
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let wires = match wires_hex {
                    Some(w) => unhex("wires", w)?,
                    None => self.state.contracts.get(&key).ok_or("no contract there")?.1.wires(*lamports)?,
                };
                let action = bounty::Move::Pay { lamports: *lamports, wires, signature: decode_hex_exact("signature_hex", signature_hex)? };
                let (theirs, proof, _) = self.contract(address_hex, action)?;
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let exits = vec![Crossing::value(key_of(&decode_hex_exact("to_hex", to_hex)?), *lamports)];
                self.run(&Transaction { salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof])?;
                none
            }
            MempoolAction::BountyImprove { address_hex, salt, next_circuit_code_hex, zolean_cert_hex, to, to_new_commitment, auth_hex, signer_pubkey_hex } => {
                let action = bounty::Move::Improve { next: circuit("the next circuit", next_circuit_code_hex)?, cert: unhex("zolean_cert_hex", zolean_cert_hex)? };
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let (theirs, proof, gain) = self.contract(address_hex, action)?;
                let legs = vec![theirs, leg(*to, *to_new_commitment, -gain, (NATIVE, 0), auth)];
                self.run(&Transaction { salt: *salt, legs, ..Transaction::default() }, [proof].into_iter().chain(shown).collect())?;
                Ok(json!({ "prize": dec(gain.unsigned_abs()) }))
            }
            MempoolAction::AgentCreate { terms_hex, mind_hex, number, brain } => {
                let terms = agent::Terms::from_bytes(&unhex("an agent's terms", terms_hex)?).filter(agent::Terms::fits).ok_or("not an agent's terms")?;
                let first = Agent::new(Mind::from_bytes(&unhex("a mind", mind_hex)?).ok_or("not a mind")?);
                if !terms.suits(&first.mind) {
                    return Err("terms under which a brain cannot read every letter, or nobody has the time to prove what it says".into());
                }
                if let Some(b) = brain {
                    let b = Brain::load(unhex("a circuit", &b.slbc_hex)?, unhex("a run order", &b.slrn_hex)?)?;
                    if self.state.brains.len() >= MOST_BRAINS {
                        return Err("the network keeps no more brains".into());
                    }
                    self.state.brains.insert(b.digest(), Arc::new(b));
                }
                self.has_brain(env, &first.mind)?;
                let (desc, floor) = (VkDesc::Agent(terms), short(&terms.floor_digest()));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&first.commitment()), *number).map_err(why)?;
                self.proofs.push(Proof::Floor { desc, admission: None });
                self.state.agents.insert(key, AgentKept { terms, agent: first, draw: None, last: None });
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::AgentMove { address_hex, what, number, with } => self.agent(env, key_of(&decode_hex_exact("address_hex", address_hex)?), what, *number, with.as_ref()),
            MempoolAction::Message { message_hex, signatures_hex } => {
                let signatures = signatures_hex.iter().map(|s| decode_hex_exact("a signature", s)).collect::<Result<_, _>>()?;
                self.message(env, &unhex("a message", message_hex)?, signatures, None, |b, t| b.transaction(t))?;
                none
            }
            MempoolAction::Market { act } => self.market(env, act, beside.paid),
            MempoolAction::FissionOrder { .. } | MempoolAction::ShieldedSwap { .. } => Err("trades run together".into()),
            MempoolAction::Name { tx_hex } => self.book.name(&mut self.state.names, &unhex("a name's transaction", tx_hex)?, env.of.profile).map(|()| Value::Null),
            MempoolAction::NameLetter { envelope_hex } => {
                let number = self.book.letter(&mut self.state.names, &unhex("a letter", envelope_hex)?)?;
                Ok(json!({ "letter": number.to_string() }))
            }
            MempoolAction::Piece { given_hex } => {
                let number = self.book.piece(&mut self.state.studio, &env.inst, &unhex("a piece", given_hex)?, env.of.profile)?;
                Ok(json!({ "piece": number.to_string() }))
            }
            MempoolAction::Door { act } => {
                let e = env.doors.as_ref().ok_or("this network has no credentials")?;
                self.book.door(self.state.doors.as_mut().ok_or("this network has no credentials")?, e, act)
            }
            MempoolAction::ReserveBlindTicket { .. } | MempoolAction::SubmitBlindOrder { .. } => Err("not an action of the ledger".into()),
        }
    }

    /// Whether one proof takes this batch, with what it leaves of its names at its end.
    fn fits(&self, env: &Env) -> Result<(), String> {
        env.checked(|| {
            if self.book.is_empty() {
                return env.has_room(&self.batch, vec![]);
            }
            let mut w = self.clone();
            let doors = w.state.doors_digest(env);
            w.book.seal(&mut w.state.names, &w.state.studio, &doors, &mut w.batch, w.state.seq)?;
            env.has_room(&w.batch, w.book.published())
        })
    }

    /// Whether anybody here could prove what `mind` thinks.
    fn has_brain(&self, env: &Env, mind: &Mind) -> Result<(), String> {
        match mind {
            Mind::Vk(key) if !self.state.brains.contains_key(key) && env.world.agents.brain(key).is_none() => Err("a brain that the network does not have".into()),
            _ => Ok(()),
        }
    }

    /// The leg by which the contract at `address` makes the move `action`, its proof, and the lamports the contract gains.
    fn contract(&mut self, address: &str, action: bounty::Move) -> Result<(StepLeg, Proof, i64), String> {
        let key = key_of(&decode_hex_exact("address_hex", address)?);
        let (terms, before) = self.state.contracts.get(&key).cloned().ok_or("no contract there")?;
        let (after, gain) = before.after(&terms, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = leg(key, short(&after.commitment()), gain, (NATIVE, 0), Auth::Claimed);
        self.state.contracts.insert(key, (terms, after));
        Ok((leg, Proof::Bounty(Box::new(BountyLeg { terms, before, action })), gain))
    }

    /// Make a move of the agent at `me`, in a transaction with the accounts that the move is with: `with`, or another agent that a letter is for.
    fn agent(&mut self, env: &Env, me: Root, what: &AgentAct, number: u64, with: Option<&AgentParty>) -> Result<Value, String> {
        let before = self.state.agents.get(&me).ok_or("no agent there")?.agent.clone();
        let party = || with.map(|w| wide(&w.account)).ok_or("the move is with another account, which this does not name");
        let action = match what {
            AgentAct::Mail { words, fee } => Move::Mail(Letter { sender: party()?, words: words.clone(), fee: *fee }),
            AgentAct::Fund { lamports } => Move::Fund { from: party()?, lamports: *lamports },
            // After a cut no batch is made without the draw of the block that follows it, and one operator draws none: such a network would stand still for good.
            AgentAct::Cut if !env.stakers => return Err("an agent's episode waits for the draw of a block, and this network's blocks have none: that takes producers".into()),
            AgentAct::Cut => Move::Cut,
            AgentAct::Crank { shown_hex } => {
                let shown = shown_hex.as_deref().map(|h| Shown::from_bytes(&unhex("a thought", h)?).ok_or_else(|| "not a brain's thought".to_string())).transpose()?;
                Move::Crank { keeper: party()?, shown }
            }
            AgentAct::Pass => Move::Pass,
            AgentAct::Fulfil { receipt_hex } => Move::Fulfil { keeper: party()?, receipt: Receipt(unhex("a receipt", receipt_hex)?) },
            AgentAct::Collect { place } => Move::Collect { place: *place },
            AgentAct::Lapse { place } => Move::Lapse { place: *place },
            AgentAct::Adopt { mind_hex } => Move::Adopt(Mind::from_bytes(&unhex("a mind", mind_hex)?).ok_or("not a mind")?),
        };
        if let Move::Adopt(mind) = &action {
            self.has_brain(env, mind)?;
        }
        let asks = action.asks(&wide(&me), &before, number)?;
        let (mine, proof, gain) = self.agent_leg(env, me, action.clone(), number)?;
        let (mut mine, mut with) = (Some((mine, proof)), with);
        let (mut legs, mut proofs) = (Vec::new(), Vec::new());
        for k in asks.touched.iter().map(short) {
            if k == me {
                let (l, p) = mine.take().ok_or("an agent has nothing to do with itself")?;
                legs.push(l);
                proofs.push(p);
            } else if let Some(w) = with.take_if(|w| w.account == k) {
                let (auth, shown) = authority(&w.auth_hex, w.signer_pubkey_hex.as_deref())?;
                legs.push(leg(k, w.new_commitment, -gain, (NATIVE, 0), auth));
                proofs.extend(shown);
            } else if let (Move::Collect { place }, true) = (&action, self.state.agents.contains_key(&k)) {
                let Way::Letter(words) = &before.dues[*place as usize].way else { return Err("a payment to an agent that is no letter".into()) };
                let (l, p, _) = self.agent_leg(env, k, Move::Mail(Letter { sender: wide(&me), words: words.clone(), fee: gain.unsigned_abs() }), number)?;
                legs.push(l);
                proofs.push(p);
            } else {
                return Err(format!("the word of the account {} is not here", hex::encode(address_of(&k))));
            }
        }
        if with.is_some() {
            return Err("the move is with no other account".into());
        }
        self.run(&Transaction { salt: asks.salt, legs, exits: asks.exits, ..Transaction::default() }, proofs)?;
        Ok(json!({ "lamports": dec(gain.unsigned_abs()) }))
    }

    /// The leg by which the agent at `key` makes the move `action`, its proof, and the lamports that the agent gains.
    fn agent_leg(&mut self, env: &Env, key: Root, action: Move, number: u64) -> Result<(StepLeg, Proof, i64), String> {
        let slot = self.slot();
        let kept = self.state.agents.get_mut(&key).ok_or("no agent there")?;
        let (after, gain, made) = kept.agent.step_told(&kept.terms, &wide(&key), slot, &env.world.agents, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = leg(key, short(&after.commitment()), gain, (NATIVE, 0), Auth::Claimed);
        kept.draw = kept.draw.filter(|_| after.cut.is_some());
        kept.last = made.or(kept.last.take());
        let before = std::mem::replace(&mut kept.agent, after);
        Ok((leg, Proof::Agent(Box::new(AgentLeg { terms: kept.terms, before, action, number })), gain))
    }

    /// Register a key that may be there already. An account under one that is not is refused when it is made.
    pub(crate) fn register(&mut self, vk: Root) {
        let mut b = self.batch.clone();
        if b.register(vk).is_ok() {
            self.batch = b;
        }
    }

    fn transfer(&mut self, action: &MempoolAction) -> Result<(), String> {
        let MempoolAction::TransferOrExit {
            salt, from, from_new_commitment, to, to_new_commitment, to_new_vk, exit_recipient_hex, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex,
        } = action
        else {
            return Err("not a transfer".into());
        };
        let exits = match exit_recipient_hex {
            Some(r) if *token_amount == 0 && *lamports != 0 => vec![Crossing::value(key_of(&decode_hex_exact("exit_recipient_hex", r)?), *lamports)],
            Some(_) => return Err("lamports alone leave".into()),
            None => vec![],
        };
        let (gone, tokens) = (signed(lamports.checked_add(*fee).ok_or("an amount")?)?, signed(*token_amount)?);
        if tokens != 0 && *asset == NATIVE {
            return Err("tokens of no asset".into());
        }
        // Two accounts, two authorities: the sender's and the receiver's, with a comma between them.
        let (mut auths, mut signers) = (auth_hex.split(','), signer_pubkey_hex.as_deref().unwrap_or("").split(','));
        let mut next = || authority(auths.next().ok_or("an account that does not sign")?, signers.next());
        let (auth, proof) = next()?;
        let mut legs = vec![leg(*from, *from_new_commitment, -gone, (*asset, -tokens), auth)];
        let mut proofs: Vec<Proof> = proof.into_iter().collect();
        match (to, exits.is_empty()) {
            (Some(to), true) => {
                let com = to_new_commitment.ok_or("the receiver's commitment")?;
                if let Some(vk) = to_new_vk {
                    self.register(*vk);
                    if self.batch.create(*vk, None, com, 0).map_err(why)? != *to {
                        return Err("the receiver's address is not of that key and state".into());
                    }
                }
                let (auth, proof) = next()?;
                legs.push(leg(*to, com, signed(*lamports)?, (*asset, tokens), auth));
                proofs.extend(proof);
            }
            (None, false) => {}
            _ => return Err("one receiver, here or above".into()),
        }
        self.run(&Transaction { salt: *salt, legs, exits, fee: *fee, writes: vec![] }, proofs)
    }

    fn faucet_pays(&self, env: &Env, address: &str, seed: [u8; 32]) -> Result<FaucetPays, String> {
        let p = env.pool.as_ref().ok_or("no shielded account")?;
        let to = Payee(<[u8; ADDRESS_BYTES]>::try_from(&unhex("an address", address)?[..]).map_err(|_| "not a payment address")?);
        let (mut notes, mut records) = (Vec::new(), Vec::new());
        for (i, (asset, n)) in [NATIVE, p.shielded.asset].into_iter().zip(p.pays).enumerate() {
            let m = digest50_framed(b"solana-squared.faucet-note/v1", &[&seed, &[i as u8]]);
            let (note, r) = amm::pay_to(&to, asset, n, m[..32].try_into().expect("32 bytes"))?;
            records.push(ShieldedRecordWire {
                commitment_hex: hex::encode(r.cm),
                leaf_index: 0,
                ciphertext_hex: hex::encode(&r.kem[..]),
                body_hex: hex::encode(r.body),
                sealed_hex: None,
            });
            notes.push(note);
        }
        let payer = key_of(&p.faucet);
        let (nonce, com) = {
            let v = vk_account(self.batch.ledger(), &payer)?;
            (v.nonce, narrow(&v.commitment).ok_or("the faucet's commitment")?)
        };
        let (salt, keys) = (amm::shield_salt(&notes, nonce), vec![payer, p.notes]);
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let leg = leg(payer, com, -signed(p.pays[0])?, (p.shielded.asset, -signed(p.pays[1])?), Auth::Claimed);
        let digest = wide(&self.batch.leg_digest(&tx, &payer, &com, &leg.moves).ok_or("the faucet's account")?);
        Ok(FaucetPays { notes, records, nonce, keys, salt, leg, digest })
    }

    fn faucet(&mut self, env: &Env, address: &str, beside: Beside) -> Result<Value, String> {
        let FaucetPays { notes, records, nonce, keys, salt, leg: pays, .. } = self.faucet_pays(env, address, beside.seed.ok_or("a faucet's randomness")?)?;
        let (p, signature) = (env.pool.as_ref().ok_or("no shielded account")?, beside.paid.ok_or("a payment that the faucet did not sign")?);
        let cms: Vec<Hash> = notes.iter().map(DrgPool5Note::commitment).collect();
        let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(notes, nonce, Opening { exits: vec![], keys }, self.slot())?;
        let legs = vec![pays, leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed)];
        self.notes_made(env, m.after, cms, records, true);
        let proofs = vec![Proof::Signed { desc: VkDesc::Signer(p.faucet), signature }, Proof::Shielded(Box::new(m.leg))];
        self.run(&Transaction { salt, legs, ..Transaction::default() }, proofs)?;
        Ok(json!({ "lamports": dec(p.pays[0]), "tokens": dec(p.pays[1]) }))
    }

    /// Settle a batch of the child `n`. Its messages are done here too, so this ledger's nodes have its state whoever made the batch.
    fn settle_child(&mut self, env: &Env, n: u32, above: &SignedMessage, arrivals: &[[String; 2]], calls: &[SignedMessage], batch_hex: &str) -> Result<(), String> {
        let (c, (message, signatures)) = (env.child(n)?, above.read()?);
        let raw = unhex("a child's batch", batch_hex)?;
        let mut r = BinReader::new(&raw);
        let batch = read_batch_zk(&mut r).filter(|_| r.is_empty()).ok_or("not a child's batch")?;
        let arrivals = arrivals.iter().map(|[o, d]| Ok((decode_hex_exact("a program", o)?, unhex("an account's data", d)?))).collect::<Result<Vec<Brought>, String>>()?;
        let kept = self.state.children.get(&n).cloned().unwrap_or_default();
        if narrow(&vk_account(self.batch.ledger(), &c.key)?.commitment) != Some(kept.ledger.root()) {
            return Err("the child is in another state here".into());
        }
        let next = kept.next(&c, &message, &arrivals, calls, |k| self.state.svm.get(k).map(|h| h.mark))?;
        if batch.post != next.after.ledger.root() {
            return Err("the child's messages do not come to the state that its proof is of".into());
        }
        let gained = i64::try_from(next.gained).map_err(|_| "an amount")?;
        let leg = leg(c.key, batch.post, gained, (NATIVE, 0), Auth::Claimed);
        let shown = StepProof { chain: c.code, message: message.clone(), called: vec![c.key], batch, claims: child::bundle(next.proofs) };
        self.message_with(env, &message, signatures, None, Some((leg, Proof::Step(Box::new(shown)), next.gone)), |b, t| b.transaction(t))?;
        self.state.children.insert(n, next.after);
        Ok(())
    }

    /// Settle a batch of a ledger under keys, by the proof it brings.
    fn settle_below(&mut self, env: &Env, s: &below::Settle) -> Result<Value, String> {
        let n = s.proofs();
        if n > below::MOST_PROOFS {
            return Err(format!("{n} ledgers in one act: {} at most", below::MOST_PROOFS));
        }
        // Whoever has something deeper could not take it out of a frozen vault.
        if s.depth() > dsig_solana_wire::wind_out::MAX_WAY {
            return Err(format!("a ledger {} deep: {} at most", s.depth(), dsig_solana_wire::wind_out::MAX_WAY));
        }
        let least = below::PROOF_FEE * n as u64;
        if s.fee < least {
            return Err(format!("L1 checks {n} proofs for it, and the fee for those is {least} lamports: it offers {}", s.fee));
        }
        s.run(&env.of, env.code_below()?, &mut self.batch, &mut self.proofs, &mut self.state.below)?;
        let kept = &self.state.below[&s.account];
        Ok(json!({ "batches": dec(kept.batches), "commitment": hex::encode(wide(&kept.ledger.root())) }))
    }

    /// Settle a batch of a private child: its account, who pays its deposits, and the pool and the notes where it buys.
    fn private(&mut self, env: &Env, child: Root, funder: Option<(Root, (Auth, Option<Proof>))>, l: PrivateLeg) -> Result<(), String> {
        let sum = |i: &mut dyn Iterator<Item = u64>| i.map(i128::from).sum::<i128>();
        let paid = l.pays.iter().map(Pays::exit).collect::<Option<Vec<_>>>().ok_or("an amount")?;
        let taken = sum(&mut l.deposits.iter().map(|d| d.n));
        let small = |n: i128| i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount".to_string());
        let gained = small(taken - sum(&mut paid.iter().map(|e| e.n)))?;
        let buys: Vec<Buy> = l.pays.iter().filter_map(|p| if let Pays::Order(b) = p { Some(*b) } else { None }).collect();
        let asks: Vec<Ask> = buys.iter().map(Buy::ask).collect();
        let fee = buys.iter().try_fold(0u64, |s, b| s.checked_add(b.fee)).ok_or("an amount")?;
        let bought = match (asks.is_empty(), &env.pool, self.state.pool) {
            (true, ..) => None,
            (false, Some(p), Some(pool)) => {
                let seed = env.seed(b"child-orders", &[&wide(&l.batch.post)]);
                let (o, proof) = fission::prove(&p.amm, &pool, &asks, env.profile(), seed).map_err(why)?;
                // It is this node's, and another one each time that the leg is tried.
                checked::here(|| proof.verify(&pool.commitment(), &o.after.commitment(), &o.gained, env.profile())).map_err(why)?;
                let made = buys.iter().zip(&o.paid).map(|(b, n)| (*b, *n)).collect::<Vec<_>>();
                let cms: Vec<Hash> =
                    made.iter().map(|(b, n)| DrgPool5Note::standard(amm::note_asset(b.asset), *n, b.owner, b.salt).commitment()).collect();
                let m = self.state.notes.as_ref().ok_or("no shielded account")?.bought(made, self.slot())?;
                Some((p, o, proof, m, cms))
            }
            _ => return Err("orders for a ledger without a pool".into()),
        };
        let (salt, exits, keys) = (private_l3::settle_salt(&l.deposits, l.nonce), l.opening.exits.clone(), l.opening.keys.clone());
        let (mut legs, mut proofs) = (Vec::new(), Vec::new());
        let (mut funder, mut private, mut bought) = (funder, Some(l), bought);
        let (mut pool_leg, mut notes_leg) = (None, None);
        if let Some((p, o, proof, m, cms)) = bought.take() {
            pool_leg = Some((p.pool, o, proof, p.shielded.asset));
            notes_leg = Some((p.notes, m, cms, p.shielded.asset));
        }
        for key in keys {
            if key == child {
                let l = private.take().ok_or("the child twice")?;
                legs.push(leg(key, l.batch.post, gained, (NATIVE, 0), Auth::Claimed));
                proofs.push(Proof::PrivateStep(Box::new(l)));
            } else if funder.as_ref().is_some_and(|f| f.0 == key) {
                let (_, (auth, proof)) = funder.take().expect("a funder");
                let com = narrow(&vk_account(self.batch.ledger(), &key)?.commitment).ok_or("a commitment")?;
                legs.push(leg(key, com, -small(taken)?, (NATIVE, 0), auth));
                proofs.extend(proof);
            } else if pool_leg.as_ref().is_some_and(|x| x.0 == key) {
                let (_, o, proof, asset) = pool_leg.take().expect("the pool");
                legs.push(leg(key, o.after.commitment(), o.gained[0], (asset, o.gained[1]), Auth::Claimed));
                self.state.pool = Some(o.after);
                proofs.push(Proof::FissionedPool(Box::new(proof)));
            } else if notes_leg.as_ref().is_some_and(|x| x.0 == key) {
                let (_, m, cms, asset) = notes_leg.take().expect("the notes");
                legs.push(leg(key, m.after.commitment(), m.moved[0], (asset, m.moved[1]), Auth::Claimed));
                self.notes_made(env, m.after, cms, vec![], true);
                proofs.push(Proof::Shielded(Box::new(m.leg)));
            } else {
                return Err("an account the settlement does not move".into());
            }
        }
        if private.is_some() || funder.is_some() || pool_leg.is_some() || notes_leg.is_some() {
            return Err("the settlement leaves out an account".into());
        }
        self.run(&Transaction { salt, legs, exits, fee, writes: vec![] }, proofs)
    }
}

/// The circuit with this code.
pub fn circuit(what: &str, code_hex: &str) -> Result<CircuitDesc, String> {
    CircuitDesc::from_code(&unhex(what, code_hex)?).filter(|c| c.code().len() <= MOST_CIRCUIT).ok_or_else(|| format!("{what}: not the code of one"))
}

/// The digest of a circuit by its code.
fn circuit_of(code_hex: &str) -> Result<Digest, String> {
    Ok(digest50_framed(b"panzk.vk-refine.circuit", &[&unhex("a circuit's code", code_hex)?]))
}

/// The records of notes that come with an action.
fn records_of(a: &MempoolAction) -> Vec<&ShieldedRecordWire> {
    match a {
        MempoolAction::ShieldedSwap { payout, change, .. } => std::iter::once(payout).chain(change).collect(),
        MempoolAction::ShieldedExit { change, .. } => change.iter().collect(),
        MempoolAction::Shield { records, .. } => records.iter().collect(),
        MempoolAction::ShieldedRenew { kept, .. } => vec![kept],
        MempoolAction::Market { act: MarketAct::Basket { note: Some(n), .. } } => n.change.iter().collect(),
        _ => vec![],
    }
}

/// The change of a spend, whose commitment is `cm`, comes with its record, also when nothing is left. Everybody reads the commitments and which of them have a record: a
/// spend without one would say that its note was of just what it paid.
pub(crate) fn recorded(change: Option<&ShieldedRecordWire>, cm: &Hash) -> Result<(), String> {
    let good = change.is_some_and(|r| r.commitment_hex.eq_ignore_ascii_case(&hex::encode(cm)));
    good.then_some(()).ok_or_else(|| "the note's change comes without its record, and everybody would see that nothing is left of the note: send one for a change of nothing too".into())
}

/// A record that says nothing, of the note `cm`.
#[cfg(test)]
pub(crate) fn a_record(cm: &Hash) -> ShieldedRecordWire {
    let bytes = dsig_realcrypto::mlkem_diversified::CT_BYTES;
    ShieldedRecordWire { commitment_hex: hex::encode(cm), leaf_index: 0, ciphertext_hex: "11".repeat(bytes), body_hex: "22".repeat(40), sealed_hex: None }
}

/// The spend is of notes that are there and not spent, and its proof is of it.
pub(crate) fn fresh(env: &Env, s: &DeskState, notes: &Shielded, spend: &Spend, out: u64, binding: &Hash) -> Result<(), String> {
    if spend.nullifiers.iter().any(|n| s.spent.iter().any(|x| x.0 == *n)) {
        return Err("a note spent before".into());
    }
    if !notes.anchors().contains(&spend.anchor) {
        return Err("a spend under a root the account does not keep".into());
    }
    env.checked(|| spend.check_for(&notes.scope(), out, binding, env.profile(), notes.key.on_l1()).map_err(|_| "the proof is not of this spend".into()))
}

/// Every account an action names whose nonce it moves.
pub(crate) fn touches(env: &Env, a: &MempoolAction) -> Vec<Root> {
    let address = |s: &str| decode_hex_exact::<32>("", s).ok().map(|k| key_of(&k));
    match a {
        MempoolAction::AgentMove { address_hex, with, .. } => address(address_hex).into_iter().chain(with.iter().map(|w| w.account)).collect(),
        MempoolAction::CreateAccount { vk, commitment, number, .. } => vec![home_of(vk, None, commitment, *number)],
        MempoolAction::TransferOrExit { from, to, .. } => std::iter::once(*from).chain(*to).collect(),
        MempoolAction::ChangeKey { account, then, .. } => std::iter::once(*account).chain(then.iter().flat_map(|a| touches(env, a))).collect(),
        MempoolAction::AcrossInstances { legs, .. } => legs.iter().map(|l| l.account).collect(),
        MempoolAction::SettleBelow(s) => s.touches(),
        MempoolAction::FissionOrder { owner_key, .. } => vec![*owner_key],
        MempoolAction::Market { act } => markets::touches(env, act),
        MempoolAction::ShieldedFaucet { .. } => env.pool.iter().map(|p| key_of(&p.faucet)).collect(),
        MempoolAction::Shield { from, .. } => vec![*from],
        MempoolAction::PrivateL3Settle { child_account, funder_account, .. } => std::iter::once(*child_account).chain(*funder_account).collect(),
        MempoolAction::TreasuryPay { address_hex, .. } | MempoolAction::TreasuryUpgrade { address_hex, .. } | MempoolAction::BountyPay { address_hex, .. } => {
            address(address_hex).into_iter().collect()
        }
        MempoolAction::AgileMove { address_hex, other, .. } => address(address_hex).into_iter().chain(*other).collect(),
        MempoolAction::BountyFund { address_hex, from: k, .. } | MempoolAction::BountyImprove { address_hex, to: k, .. } => {
            address(address_hex).into_iter().chain([*k]).collect()
        }
        _ => vec![],
    }
}

/// The agents whose episodes wait for the draw of the last block have it from now on. The block's batch was the ledger's slot `state.ledger.slot`.
fn draws(env: &mut Env, state: &mut DeskState) -> Result<(), String> {
    /// Draws that a node remembers, for batches whose legs are still to be checked.
    const DRAWS: usize = 1 << 12;
    let last = state.ledger.slot;
    for a in state.agents.values_mut() {
        let Some(c) = &a.agent.cut else { continue };
        if c.slot + 1 == last {
            a.draw = Some(env.drawn.ok_or("an agent waits for a block's draw, which this node does not have")?);
        }
        if let Some(d) = &a.draw {
            env.world.agents.draws.insert(c.slot + 1, wide(d));
        }
    }
    while env.world.agents.draws.len() > DRAWS {
        env.world.agents.draws.pop_first();
    }
    for (key, b) in &state.brains {
        env.world.agents.brains.entry(*key).or_insert_with(|| b.clone());
    }
    Ok(())
}

impl Draft {
    /// Begin the batch after `state`, with L1's next `entries`.
    pub fn new(env: &mut Env, state: &DeskState, entries: &[Entry]) -> Result<Self, String> {
        let mut batch = Batch::new(env.inst, &state.ledger);
        batch.tick();
        let mut state = state.clone();
        state.records = BatchNotes::default();
        draws(env, &mut state)?;
        if let Some(m) = &mut state.markets {
            crate::claims::follow(env, m, &state.ledger)?;
        }
        let inbox = state.ledger.inbox;
        let mut w = Work { batch, proofs: vec![], state, gone: vec![], book: names::Book::default() };
        w.book.forced(&mut w.state.names, env.of.profile);
        for (index, e) in (inbox..).zip(entries) {
            w.take_in(env, index, e)?;
        }
        // What the venues do by themselves is tried as an action is. One that cannot be shown stops no batch of the ledger: the deposits of the hall go back when its batch is dead.
        let mut goes_on = false;
        if env.markets.is_some() && !env.claimless {
            let mut then = w.clone();
            if then.resolve(env).is_ok_and(|n| n != 0)
                && let Ok((next, _)) = tried(env, &w, |env, w| w.resolve(env))
            {
                (w, goes_on) = (next, true);
            }
            goes_on |= env.markets.as_ref().zip(w.state.markets.as_ref()).is_some_and(|(e, m)| m.waits(e, w.slot()));
        }
        w.fits(env)?;
        let deposits = entries.iter().map(|e| e.of.clone()).collect();
        Ok(Draft { w, deposits, swaps: vec![], named: BTreeSet::new(), trades: vec![], venues: vec![], goes_on, held: BTreeSet::new(), items: vec![], bytes: 0, results: vec![] })
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty() && self.deposits.is_empty() && !self.goes_on
    }

    pub fn deposits(&self) -> usize {
        self.deposits.len()
    }

    /// The ledger as the actions so far leave it, but for the trades.
    pub fn ledger(&self) -> &Ledger {
        self.w.batch.ledger()
    }

    pub fn items(&self) -> &[PublicItem] {
        &self.items
    }

    /// Keep `key` for something that runs later in this batch.
    pub fn hold(&mut self, key: Root) -> Result<(), String> {
        if self.held.insert(key) { Ok(()) } else { Err("the account already moves in this batch: send it for the next".into()) }
    }

    /// Lamports that `n` of the pool's token are worth at the pool's price.
    fn worth(&self, n: u64) -> u64 {
        let at = |p: &Pool| (u128::from(n) * u128::from(p.lamports)).checked_div(u128::from(p.tokens)).unwrap_or(0);
        self.w.state.pool.as_ref().map_or(0, at).min(u128::from(LIMIT)) as u64
    }

    /// What is at risk if the promise of `a` is broken, in lamports.
    pub fn at_risk(&self, a: &MempoolAction) -> u64 {
        match a {
            MempoolAction::TransferOrExit { lamports, token_amount, fee, .. } => lamports.saturating_add(self.worth(*token_amount)).saturating_add(*fee),
            MempoolAction::ChangeKey { then, .. } => then.as_ref().map_or(0, |a| self.at_risk(a)),
            MempoolAction::FissionOrder { sell, amount, fee, .. } => (if *sell { self.worth(*amount) } else { *amount }).saturating_add(*fee),
            MempoolAction::ShieldedSwap { sell, amount, .. } => if *sell { self.worth(*amount) } else { *amount },
            MempoolAction::ShieldedExit { lamports, fee, .. } => lamports.saturating_add(*fee),
            MempoolAction::Shield { notes, fee, .. } => notes.iter().fold(*fee, |s, n| s.saturating_add(if n.asset == NATIVE { n.amount } else { self.worth(n.amount) })),
            MempoolAction::AgileMove { exits, fee, .. } => exits.iter().fold(*fee, |s, e| s.saturating_add(e.1)),
            MempoolAction::BountyPay { lamports, .. } => *lamports,
            MempoolAction::SettleBelow(s) => s.entries.iter().fold(s.fee, |n, e| n.saturating_add(e.lamports)),
            MempoolAction::TreasuryPay { payouts, .. } => payouts.iter().fold(0, |s, p| s.saturating_add(p.1)),
            MempoolAction::Market { act: MarketAct::Order { sell, amount, fee, .. } } => (if *sell { self.worth(*amount) } else { *amount }).saturating_add(*fee),
            // Nothing is promised of the hall: what an order there comes to is known when its batch is over.
            MempoolAction::Market { .. } => u64::MAX,
            // All that the accounts it names have.
            MempoolAction::Message { message_hex, .. } | MempoolAction::SettleChild { above: SignedMessage { message_hex, .. }, .. } => {
                let named = unhex("a message", message_hex).and_then(|m| message_accounts(&m)).unwrap_or_default();
                let has = |k: &[u8; 32]| self.ledger().get(&key_of(k)).map_or(0, |a| net(&a.holds(), NATIVE) as u64);
                named.iter().fold(0, |s, k| s.saturating_add(has(k)))
            }
            _ => 0,
        }
    }

    /// The item for `action` where it comes next in this batch. What the faucet or the house pays is signed here, by the node that has the key.
    pub fn item(&self, env: &Env, action: MempoolAction, seed_hex: Option<String>) -> Result<PublicItem, String> {
        let signs = |k: &SigningKey, d: &[u8]| hex::encode(k.sign(d).to_bytes());
        let paid_hex = match &action {
            MempoolAction::ShieldedFaucet { payment_address_hex } => {
                let key = env.faucet.as_ref().ok_or("this node has no faucet")?;
                let seed = decode_hex_exact("a seed", seed_hex.as_deref().ok_or("a faucet's randomness")?)?;
                Some(signs(key, &self.w.faucet_pays(env, payment_address_hex, seed)?.digest))
            }
            MempoolAction::Market { act: MarketAct::Fund { signer_pubkey_hex, .. } } => {
                let key = env.house.as_ref().ok_or("this node gives no test money")?;
                Some(signs(key, &self.w.gift(env, &decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?)?.digest))
            }
            _ => None,
        };
        Ok(PublicItem { action, seed_hex, paid_hex })
    }

    /// Take an action into the batch, or say why it cannot be and change nothing.
    pub fn offer(&mut self, env: &mut Env, item: PublicItem) -> Result<(), String> {
        let size = serde_json::to_vec(&item).map_err(why)?.len();
        if self.bytes + size > MOST_ITEMS {
            return Err(format!("{NO_ROOM} for its bytes: send it for the next"));
        }
        let step = self.read(env, &item)?;
        // All that a draft takes passes here, so nothing is in one whose proof waits for its check, whatever kind of action it is.
        env.takes()?;
        self.take_in(step, item);
        self.bytes += size;
        Ok(())
    }

    /// What an action would do here.
    fn read(&mut self, env: &mut Env, item: &PublicItem) -> Result<Step, String> {
        if !records_of(&item.action).iter().all(|r| r.sized()) {
            return Err("a note's record of another size than one has".into());
        }
        for k in touches(env, &item.action) {
            if self.held.contains(&k) {
                return Err("the account already moves in this batch: send it for the next".into());
            }
        }
        if env.claimless && matches!(item.action, MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. }) {
            return Err(if env.proved { ALONE } else { CLAIMLESS }.into());
        }
        match &item.action {
            MempoolAction::ShieldedSwap { .. } => match self.swap(env, &item.action) {
                // One that waited and is good no more leaves the window by this batch.
                Err(e) if self.waited(&item.action) => Ok(Step::Lost(e)),
                r => r.map(Step::Swap),
            },
            MempoolAction::FissionOrder { .. } => self.trade(env, &item.action).map(Step::Trade),
            // They move nothing in the ledger until the batch ends.
            a @ (MempoolAction::Name { .. } | MempoolAction::NameLetter { .. } | MempoolAction::Piece { .. } | MempoolAction::Door { .. }) => {
                let mut w = self.w.clone();
                let told = w.act(env, a, Beside::default())?;
                w.fits(env)?;
                Ok(Step::Moves { w: Box::new(w), told, back: None })
            }
            MempoolAction::Market { act: act @ (MarketAct::Order { .. } | MarketAct::Quote { .. }) } => {
                let at = match act {
                    MarketAct::Order { venue, .. } => venue,
                    MarketAct::Quote { book, .. } => book,
                    _ => unreachable!("an order or a quote"),
                };
                let there = self.venues.iter().filter(|t| t.venue() == *at).count();
                let t = markets::Trade::read(env, &self.w, self.items.len(), there, act)?;
                Ok(Step::Venue(t, touches(env, &item.action)))
            }
            a => {
                let trades = matches!(a, MempoolAction::PrivateL3Settle { .. }) && !(self.swaps.is_empty() && self.trades.is_empty());
                if trades {
                    // The pool has one leg a transaction and the trades' prices are made: a child may buy in the next batch.
                    return Err("the pool already trades in this batch: send it for the next".into());
                }
                let beside = Beside {
                    seed: item.seed_hex.as_deref().map(|s| decode_hex_exact("a seed", s)).transpose()?,
                    paid: item.paid_hex.as_deref().map(|s| decode_hex_exact("a signature", s)).transpose()?,
                };
                // An owner that spends its note otherwise takes back the intent of it.
                let back = match a {
                    MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. } => {
                        let nfs = Spend::from_bytes(&unhex("a spend", x)?).ok_or("not a spend")?.nullifiers;
                        self.swaps.iter().position(|s| s.intent.spend.nullifiers.iter().any(|n| nfs.contains(n)))
                    }
                    _ => None,
                };
                let (w, told) = tried(env, &self.w, |env, w| w.act(env, a, beside))?;
                Ok(Step::Moves { w: Box::new(w), told, back })
            }
        }
    }

    fn take_in(&mut self, step: Step, item: PublicItem) {
        let told = match step {
            Step::Swap(s) => {
                self.swaps.push(s);
                Ok(Value::Null)
            }
            Step::Lost(e) => Err(e),
            Step::Trade(t) => {
                self.held.insert(t.owner);
                self.trades.push(t);
                Ok(Value::Null)
            }
            Step::Venue(t, moves) => {
                self.held.extend(moves);
                self.venues.push(t);
                Ok(Value::Null)
            }
            Step::Moves { w, told, back } => {
                if let Some(at) = back {
                    self.drop_swap(at, "its owner took the note back");
                }
                self.w = *w;
                Ok(told)
            }
        };
        self.results.push(told);
        self.items.push(item);
    }

    /// The price at which the intents so far come out even with the pool. `None` when nobody's limit is met.
    fn clear(&self, p: &PoolEnv) -> Option<Clearing> {
        let offers: Vec<Offer> = self.swaps.iter().map(|s| s.intent.offer).collect();
        amm::clear(&p.shielded, &p.amm, self.w.state.pool.as_ref()?, &offers, CLEARING_FEE)
    }

    /// Whether `a` is an intent of the window.
    fn waited(&self, a: &MempoolAction) -> bool {
        intent_of(a).is_some_and(|x| self.w.state.window.iter().any(|r| r.intent == x))
    }

    /// Whether the intents so far would be filled now, any of them.
    pub fn clears(&self, env: &Env) -> bool {
        env.pool.as_ref().is_some_and(|p| self.clear(p).is_some())
    }

    /// Take the swap at `at` out of the batch and tell who waits for it `why`. Its note is not spent.
    fn drop_swap(&mut self, at: usize, why: &str) {
        let s = self.swaps.remove(at);
        self.results[s.item] = Err(why.into());
    }

    /// Room for one more intent. Where there is none, the one whose limit is furthest from the pool's price goes: so nobody keeps others out by
    /// offers that nobody will take.
    fn make_room(&mut self, offer: &Offer) -> Result<(), String> {
        if self.swaps.len() < self.w.state.notes.as_ref().map_or(0, |n| n.key.slots()) {
            return Ok(());
        }
        let pool = self.w.state.pool.as_ref().ok_or("no pool")?;
        let far = |o: &Offer| {
            let (gives, wants) = if o.sell { (pool.tokens, pool.lamports) } else { (pool.lamports, pool.tokens) };
            // What it asks for all it gives, in parts of `2 ^ 32` of what the pool's price is.
            (u128::from(o.least) * u128::from(gives) / u128::from(wants.max(1))).saturating_mul(1 << 32) / u128::from(o.amount.max(1))
        };
        let (at, most) = self.swaps.iter().enumerate().map(|(i, s)| (i, far(&s.intent.offer))).max_by_key(|x| x.1).ok_or("no intents")?;
        if far(offer) >= most {
            return Err("the window is full of intents nearer the price: your note is not spent".into());
        }
        self.drop_swap(at, "the window is full of intents nearer the price: your note is not spent");
        Ok(())
    }

    fn swap(&mut self, env: &Env, a: &MempoolAction) -> Result<Swap, String> {
        let MempoolAction::ShieldedSwap { sell, amount, least, owner_hex, salt_in_hex, salt_out_hex, until, spend_wire_hex, payout, change, admission_hex } = a else {
            return Err("not a swap".into());
        };
        let (p, notes) = env.pool.as_ref().zip(self.w.state.notes.clone()).ok_or("no shielded account")?;
        let offer = Offer {
            sell: *sell,
            amount: *amount,
            least: *least,
            owner: decode_hex_exact("owner_hex", owner_hex)?,
            salt_in: decode_hex_exact("salt_in_hex", salt_in_hex)?,
            salt_out: decode_hex_exact("salt_out_hex", salt_out_hex)?,
        };
        let spend = Spend::from_bytes(&unhex("a spend", spend_wire_hex)?).ok_or("not a spend")?;
        // Whatever comes of it, the batch has named it.
        self.named.insert(spend.made[0]);
        if offer.amount >= LIMIT || offer.least >= LIMIT || offer.note(p.shielded.asset).commitment() != spend.made[0] {
            return Err("the spend makes another offer's note".into());
        }
        if self.w.slot() > *until {
            return Err("an offer past its last slot".into());
        }
        recorded(change.as_ref(), &spend.made[1])?;
        fresh(env, &self.w.state, &notes, &spend, 0, &swap_binding(&notes.scope(), &p.shielded.digest(), *until))?;
        self.w.passes(env, &spend, admission_hex.as_deref(), true)?;
        env.takes()?;
        // The same note again is its owner's change of mind, when it is good for longer. An older one that somebody sends again is not.
        if let Some(at) = self.swaps.iter().position(|s| s.intent.spend.nullifiers.iter().any(|n| spend.nullifiers.contains(n))) {
            if self.swaps[at].intent.until >= *until {
                return Err("another intent of this note is in the batch: one that replaces it is good for longer".into());
            }
            self.drop_swap(at, "a later intent of the same note took its place");
        }
        self.make_room(&offer)?;
        Ok(Swap { item: self.items.len(), intent: Intent { offer, until: *until, spend }, payout: payout.clone(), change: change.clone() })
    }

    fn trade(&self, env: &Env, a: &MempoolAction) -> Result<Trade, String> {
        let MempoolAction::FissionOrder { owner_key, signer_pubkey_hex, sell, amount, least, fee, until, signature_hex } = a else {
            return Err("not an order".into());
        };
        let (p, pool) = env.pool.as_ref().zip(self.w.state.pool.as_ref()).ok_or("no pool")?;
        let signer = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
        let signature = decode_hex_exact("signature_hex", signature_hex)?;
        let order = Order { pool: wide(&p.pool), asset: p.amm.asset, ask: Ask { sell: *sell, amount: *amount, least: *least }, fee: *fee, until: *until };
        let l = self.ledger();
        let v = vk_account(l, owner_key)?;
        if v.vk != wide(&vk_of(&VkDesc::Signer(signer))) || !signed_by(&signer, &order.signed_digest(&env.inst, owner_key, v.nonce), &signature) {
            return Err("the owner's signature of an order".into());
        }
        if l.slot > *until {
            return Err("an order past its last slot".into());
        }
        if self.trades.len() >= MOST_ORDERS {
            return Err("this batch has all the orders it can: send it for the next".into());
        }
        fission::replay(&p.amm, pool, &[order.ask]).ok_or("an order the pool has no lane for")?;
        let needs = if *sell { [*fee, *amount] } else { [amount.checked_add(*fee).ok_or("an amount")?, 0] };
        if net(&v.port, NATIVE) < i128::from(needs[0]) || net(&v.port, p.amm.asset) < i128::from(needs[1]) {
            return Err("more than the account has".into());
        }
        Ok(Trade { item: self.items.len(), owner: *owner_key, signer, order, signature })
    }

    /// Everybody's trades with the public pool, as one transaction in which the pool's account moves once: the shielded account with
    /// one order for the net of its owners' swaps, and each public order with its owner's leg.
    fn net(&mut self, env: &Env, prove: bool) -> Result<(), String> {
        // Those that waited and are not in this batch stay in the window, if the batch does not trade.
        let slot = self.w.slot();
        self.w.state.window.retain(|r| r.until >= slot && !self.named.contains(&r.intent));
        if self.swaps.is_empty() && self.trades.is_empty() {
            return Ok(());
        }
        let (p, pool) = env.pool.as_ref().zip(self.w.state.pool).ok_or("no pool")?;
        let asset = p.shielded.asset;
        // What came after an intent may have spent its note, or enough roots may have gone by.
        let notes = self.w.state.notes.as_ref().ok_or("no shielded account")?;
        let good = |s: &Swap| notes.anchors().contains(&s.intent.spend.anchor) && s.intent.spend.nullifiers.iter().all(|n| self.w.state.spent.iter().all(|x| x.0 != *n));
        let bad: Vec<usize> = (0..self.swaps.len()).rev().filter(|i| !good(&self.swaps[*i])).collect();
        bad.into_iter().for_each(|i| self.drop_swap(i, "the account no longer keeps the root of this intent: your note is not spent"));
        let cleared = self.clear(p);
        // The intents that wait and this batch does not name: a clearing without them says so.
        let left_out = if cleared.is_some() { std::mem::take(&mut self.w.state.window).into_iter().map(|r| r.intent).collect() } else { vec![] };
        for (i, s) in self.swaps.iter().enumerate() {
            if cleared.as_ref().is_none_or(|c| c.paid_to(i).is_none()) {
                self.w.state.window.push(Resting { intent: s.intent.spend.made[0], until: s.intent.until });
                // A search finds a batch's price, and may miss it (`clear_on`). Where it did, and the pool alone would have served this offer, that is why it waits.
                let served = |c: Clearing| c.left == 0;
                let met = cleared.is_none() && amm::clear(&p.shielded, &p.amm, &pool, std::slice::from_ref(&s.intent.offer), CLEARING_FEE).is_some_and(served);
                self.results[s.item] = Ok(json!({ "waits": true, "until": dec(s.intent.until), "met": met }));
            }
        }
        if cleared.is_none() && self.trades.is_empty() {
            return Ok(());
        }
        if let Some(c) = &cleared {
            let passed = c.passed.iter().map(|i| self.swaps[*i].intent.spend.made[0]).collect();
            self.w.state.cleared = Some(Cleared {
                seq: self.w.state.seq, sell: c.ask.sell, amount: c.ask.amount, paid: c.paid, fee: c.fee, rate: c.rate, filled: c.fills.len(), passed, left_out,
            });
        }
        let asks: Vec<Ask> = cleared.iter().map(|c| c.ask).chain(self.trades.iter().map(|t| t.order.ask)).collect();
        let w = &mut self.w;
        let seed = |what: &[u8]| env.seed(what, &[&w.state.ledger.commitment(), &w.state.seq.to_le_bytes()]);
        let (o, pool_proof) = if prove {
            let (o, l) = fission::prove(&p.amm, &pool, &asks, env.profile(), seed(b"pool")).map_err(why)?;
            (o, Some(l))
        } else {
            (fission::run(&p.amm, &pool, &asks).map_err(why)?.0, None)
        };
        let swap_seed = seed(b"clearing");
        let salt = [w.state.seq, NET_SALT, 0, 0];
        let keys: Vec<Root> = cleared.iter().map(|_| p.notes).chain([p.pool]).chain(self.trades.iter().map(|t| t.owner)).collect();
        let tx = tx_of(&salt, &[], keys.into_iter());
        let (mut legs, mut proofs, mut fee) = (Vec::new(), Vec::new(), 0u64);
        if let Some(c) = &cleared {
            let intents: Vec<Intent> = self.swaps.iter().map(|s| s.intent.clone()).collect();
            let notes = w.state.notes.clone().ok_or("no shielded account")?;
            let (after, moved) = notes.swapped(&intents, c, w.slot())?;
            let com = after.commitment();
            fee = c.fee;
            legs.push(leg(p.notes, com, moved[0], (asset, moved[1]), Auth::Claimed));
            let (made, nfs) = (notes.made_by(&intents, c), Shielded::spent_by(&intents, c));
            let mut records = Vec::new();
            for (k, (f, cm)) in c.fills.iter().zip(&made).enumerate() {
                let (s, left) = (&self.swaps[f.at], if k == 0 { c.left } else { 0 });
                // Everybody reads the record. What was paid, and what came back, is for its owner, and for the nodes that had the offer.
                let sealed = seal_paid(&s.intent.offer.salt_out, told_paid(f.paid, left));
                records.push(ShieldedRecordWire { commitment_hex: hex::encode(cm), sealed_hex: Some(hex::encode(sealed)), ..s.payout.clone() });
                records.extend(s.change.clone());
                self.results[s.item] = Ok(json!({ "paid": dec(f.paid), "left": dec(left), "commitment": hex::encode(cm) }));
            }
            if prove {
                let st = notes.statement(w.batch.ledger(), &tx, &com, moved).ok_or("the shielded account")?;
                let m = notes.swap(&st, intents, c, env.profile(), swap_seed)?;
                proofs.push(Proof::Shielded(Box::new(m.leg)));
            }
            w.notes_made(env, after, made, records, true);
            w.spent(&p.shielded, nfs);
        }
        legs.push(leg(p.pool, o.after.commitment(), o.gained[0], (asset, o.gained[1]), Auth::Claimed));
        proofs.extend(pool_proof.map(|l| Proof::FissionedPool(Box::new(l))));
        for (t, paid) in self.trades.iter().zip(&o.paid[cleared.iter().len()..]) {
            let m = t.order.moves(*paid).ok_or("an amount")?;
            let com = narrow(&vk_account(w.batch.ledger(), &t.owner)?.commitment).ok_or("a commitment")?;
            legs.push(leg(t.owner, com, m[0], (asset, m[1]), Auth::Claimed));
            proofs.push(Proof::Filled(Box::new(Filled { signer: t.signer, order: t.order, signature: t.signature, paid: *paid })));
            fee = fee.checked_add(t.order.fee).ok_or("an amount")?;
        }
        w.state.pool = Some(o.after);
        w.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)
    }

    /// What the house does next in this batch, if anything.
    pub fn house_next(&self, env: &Env, sealed: bool) -> Option<MempoolAction> {
        markets::house_next(env, &self.w, sealed).map(|act| MempoolAction::Market { act })
    }

    /// The trades with each of the other venues, a transaction each. One venue's failure is its own.
    fn trade_venues(&mut self, env: &Env, prove: bool) {
        let mut by: BTreeMap<Root, Vec<markets::Trade>> = BTreeMap::new();
        std::mem::take(&mut self.venues).into_iter().for_each(|t| by.entry(t.venue()).or_default().push(t));
        for (venue, trades) in by {
            let mut w = self.w.clone();
            match markets::trade(env, &mut w, venue, &trades, prove) {
                Ok(told) => {
                    self.w = w;
                    told.into_iter().for_each(|(i, v)| self.results[i] = Ok(v));
                }
                Err(e) => trades.iter().for_each(|t| self.results[t.item] = Err(format!("the venue did not trade: {e}"))),
            }
        }
    }

    /// The fee of a sealed order, paid by its payer's leg. `Err` when the payer cannot, or signed another.
    pub fn pay_blind(&mut self, env: &mut Env, prices: &Prices, o: &SealedOrder, void: bool) -> Result<u64, String> {
        let (lamports, message, signature) = match &o.void {
            None => (blind_fee(prices, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?, &o.fee, o.fee_signature),
            Some((m, s)) => {
                let [fee, all] = slot_fees(prices, env.key_set, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?;
                if void { (all, m, *s) } else { (fee, &o.fee, o.fee_signature) }
            }
        };
        let pay = |env: &Env, w: &mut Work| {
            let key = account_of(w.batch.ledger(), &o.payer);
            let v = vk_account(w.batch.ledger(), &key)?;
            let com = narrow(&v.commitment).ok_or("a commitment")?;
            if blind_fee_message(&env.inst, key, &o.payer, &com, v.nonce, w.slot(), &o.ciphertext, lamports) != *message {
                return Err("the fee is not of this ciphertext, price, slot and nonce".to_string());
            }
            let legs = vec![leg(key, com, -signed(lamports)?, (NATIVE, 0), Auth::Claimed)];
            let proof = Proof::Signed { desc: VkDesc::Signer(o.payer), signature };
            w.run(&Transaction { salt: SealedOrder::fee_salt(&o.ciphertext), legs, fee: lamports, ..Transaction::default() }, vec![proof])
        };
        self.w = tried(env, &self.w, pay)?.0;
        Ok(lamports)
    }

    /// What an opened order holds. One that is neither a transfer nor an order of the hall, asks for more bits than it paid for, or is refused by the ledger does nothing.
    fn run_blind(&mut self, env: &mut Env, bits: u64, p: &Payload) -> Result<(), String> {
        let a: MempoolAction = serde_json::from_slice(&p.message).map_err(why)?;
        let takes = match &a {
            MempoolAction::TransferOrExit { to, exit_recipient_hex, .. } => transfer_bits(1 + to.iter().len(), exit_recipient_hex.iter().len()),
            MempoolAction::Market { act } => markets::sealed_bits(env, act, self.w.slot())?,
            _ => return Err("not a transfer or an order of the hall".into()),
        };
        if takes > bits {
            return Err("more trace bits than it paid for".into());
        }
        self.w = tried(env, &self.w, |env, w| w.act(env, &a, Beside::default()))?.0;
        Ok(())
    }
}

/// Run `f` on a batch of its own from where `w` is, check it by the ledger's program and its claims by their proofs, and then run it on a
/// copy of `w`. So a batch has no action that its proof or a member of the committee would refuse.
fn tried<R>(env: &mut Env, w: &Work, f: impl Fn(&Env, &mut Work) -> Result<R, String>) -> Result<(Work, R), String> {
    let alone = |env: &mut Env| {
        let mut alone = Work { batch: Batch::new(env.inst, w.batch.ledger()), proofs: vec![], ..w.clone() };
        f(env, &mut alone)?;
        // The vault program pays no exit to the vault itself (`bridge::claim`), so whoever sent lamports there would have lost them, and the batch's settler the rent of its record. That is so whatever
        // kind of action it is that they leave by.
        if alone.batch.exits().iter().any(|x| x.to == key_of(&env.instance)) {
            return Err("that is the vault's own address, and nobody could ever have Solana pay it: name an address of yours".into());
        }
        env.shows(alone.batch.claims(), &alone.proofs)?;
        alone.batch.proving_tape().run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        all_shown(env, alone.batch.claims(), &alone.proofs)
    };
    let good = if env.is_told() { Ok(()) } else { env.unnoted(alone) };
    env.checked(|| good)?;
    env.takes()?;
    let mut next = w.clone();
    let r = f(env, &mut next)?;
    next.fits(env)?;
    Ok((next, r))
}

/// Whether `proofs` show the claims, as whoever receives the proved batch asks it: from the bytes that go to the others.
fn all_shown(env: &mut Env, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
    let read = |p: &Proof| {
        let mut w = BinWriter::new();
        crate::wire::write_claim_proof(&mut w, p)?;
        let b = w.finish();
        let mut r = BinReader::new(&b);
        read_claim_proof(&mut r).filter(|_| r.is_empty()).ok_or_else(|| "a proof that nobody else can read".to_string())
    };
    let proofs = proofs.iter().map(read).collect::<Result<Vec<Proof>, String>>()?;
    env.prepare(claims.iter().zip(&proofs))?;
    if stripped(&env.world, &env.of, claims, &proofs)?.is_empty() { Ok(()) } else { Err("a signature that nothing shows".into()) }
}

// --- A whole batch ---

/// A batch with its header, before it is proved.
pub struct Assembled {
    pub place: Place,
    /// The number of the first deposit it takes.
    pub inbox: u64,
    pub header: Header,
    pub batch: Batch,
    pub tape: ProvingTape,
    pub data: Vec<u8>,
    pub availability: Availability,
    pub proofs: Vec<Proof>,
    pub deposits: Vec<Deposit>,
    pub exits: Vec<Exit>,
    pub after: DeskState,
    /// What makes `after` again from the state before.
    pub script: Script,
    /// For each public item, as [`Draft::results`].
    pub results: Vec<Result<Value, String>>,
    /// Whether each blind order's transaction ran.
    pub ran: Vec<bool>,
}

impl Assembled {
    /// Whether this batch, made with its proposer's proofs of `public`, can be proved: the ledger's program takes all of it, and each claim that it leaves is shown, by a proof that
    /// the others can read. Nobody signs the header of one that cannot, so it is asked before a batch is proposed, and before it is promised.
    pub fn provable(&self, env: &mut Env, public: &PublicPart) -> Result<(), String> {
        self.tape.run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        env.with_tables(public, |env| all_shown(env, self.batch.claims(), &self.proofs))
    }
}

/// Make the batch after `pre`. With `prove`, the proposer's proofs of its own legs are made too; the header is the same without. While proofs wait for their checks it is the batch that comes of it if they are
/// good, and nobody may sign or keep anything of it ([`checked::pending`]).
pub fn assemble(env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], prove: bool) -> Result<Assembled, String> {
    *env.checks.get_mut() = Checks::Noted(vec![]);
    let made = env.with_tables(public, |env| run(env, pre, public, blind, prove));
    let Checks::Noted(checks) = std::mem::take(env.checks.get_mut()) else { unreachable!("they are noted") };
    let made = made?;
    let (zoda, coded) = publish(&made.data).map_err(why)?;
    let header = made.header(pre, zoda)?;
    let availability = Availability::open(&header, &made.data, &coded).map_err(why)?;
    let script = Script { public: public.to_bytes(), opened: blind.to_vec(), drawn: env.drawn, checks };
    let Run { place, batch, tape, data, proofs, deposits, exits, state, results, ran } = made;
    let after = after(env, pre, public, state, &header, &script);
    Ok(Assembled { place, inbox: pre.ledger.inbox, header, batch, tape, data, availability, proofs, deposits, exits, after, script, results, ran })
}

/// The state after the batch with the certified header `h`, by its script: what [`assemble`] made, with none of its checks. Who has it from somebody else compares its [`DeskState::made`] with the one
/// that the committee signed.
pub fn again(env: &mut Env, pre: &DeskState, script: &Script, h: &Header) -> Result<DeskState, String> {
    let public = PublicPart::from_bytes(&script.public)?;
    let drawn = std::mem::replace(&mut env.drawn, script.drawn);
    *env.checks.get_mut() = Checks::Told(script.checks.iter().copied().collect());
    let made = env.with_tables(&public, |env| run(env, pre, &public, &script.opened, false));
    let told = std::mem::take(env.checks.get_mut());
    env.drawn = drawn;
    let made = made?;
    if !matches!(told, Checks::Told(l) if l.is_empty()) || made.header(pre, h.zoda)? != *h {
        return Err("a script that does not make the batch".into());
    }
    Ok(after(env, pre, &public, made.state, h, script))
}

/// The state that a batch leaves, when its header is known.
fn after(env: &Env, pre: &DeskState, public: &PublicPart, mut state: DeskState, h: &Header, script: &Script) -> DeskState {
    (state.seq, state.inbox_chain, state.tip, state.trail) = (pre.seq + 1, h.inbox_chain, h.tip, h.leaves(&HostKeccak256));
    state.seats.give(env, pre.seq, &public.seats);
    state.seats.take(env, pre.seq, &public.keys);
    state.made = script.follows(&pre.made, h);
    state
}

/// A batch that ran, before its data is published.
struct Run {
    place: Place,
    batch: Batch,
    tape: ProvingTape,
    data: Vec<u8>,
    proofs: Vec<Proof>,
    deposits: Vec<Deposit>,
    exits: Vec<Exit>,
    state: DeskState,
    results: Vec<Result<Value, String>>,
    ran: Vec<bool>,
}

impl Run {
    fn header(&self, pre: &DeskState, zoda: [u8; 144]) -> Result<Header, String> {
        header_of(&self.place, pre.ledger.inbox, &pre.ledger.commitment(), &wide(&self.tape.post), &self.tape.deposits, &self.exits, zoda).map_err(why)
    }
}

fn run(env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], prove: bool) -> Result<Run, String> {
    // A node that cannot check a payment says so. If it left the payment out, it would make another batch than the others.
    if !env.is_told() && public.items.iter().any(|i| matches!(i.action, MempoolAction::TreasuryPay { .. })) && !env.lacks(&pre.admitted)?.is_empty() {
        return Err("a treasury pays under a circuit whose certificate this node lacks".into());
    }
    // What was locked is made, whatever its proposer put in it, or no batch would ever follow: entries that are not the next ones, or more than a batch
    // can send back, are not taken in.
    let next = public.entries().ok().filter(|_| public.inbox == pre.ledger.inbox).unwrap_or_default();
    let mut d = Draft::new(env, pre, &next).or_else(|_| Draft::new(env, pre, &[]))?;
    // Results stay by the item's place in the public part.
    let mut results: Vec<Result<Value, String>> = Vec::new();
    let mut placed = Vec::new();
    for item in &public.items {
        let r = d.offer(env, item.clone());
        placed.push(r.is_ok());
        results.push(r.map(|()| Value::Null));
    }
    let (w, trades) = (d.w.clone(), d.results.clone());
    if let Err(e) = d.net(env, prove) {
        (d.w, d.results) = (w, trades);
        for i in d.swaps.iter().map(|s| s.item).chain(d.trades.iter().map(|t| t.item)) {
            d.results[i] = Err(format!("the pool did not trade: {e}"));
        }
    }
    d.trade_venues(env, prove);
    let told = std::mem::take(&mut d.results);
    results.iter_mut().zip(&placed).filter(|(_, p)| **p).zip(told).for_each(|((r, _), t)| *r = t);
    let prices = public.prices();
    let paid: Vec<bool> = blind.iter().map(|b| d.pay_blind(env, &prices, &b.order, b.void).is_ok()).collect();
    let ran = blind.iter().zip(paid).map(|(b, paid)| paid && b.holds.as_ref().is_some_and(|p| d.run_blind(env, b.order.bits, p).is_ok())).collect();

    let deposits = d.deposits;
    let Work { mut batch, proofs, mut state, gone, book } = d.w;
    let doors = state.doors_digest(env);
    book.seal(&mut state.names, &state.studio, &doors, &mut batch, pre.seq)?;
    let mut tape = batch.proving_tape();
    // The run is given them with the rest of its advice, and nothing in the tape points to them.
    let accounts = accounts_beside(&tape.published(), &state.svm, &gone)?;
    tape.far.extend(book.published());
    tape.far.extend(accounts);
    let data = tape.published();
    let exits: Vec<Exit> = tape.exits.iter().map(Exit::of).collect();
    let place = pre.place(env, public.slot).ok_or("a batch in a slot that is over")?;
    state.ledger = batch.ledger().clone();
    Ok(Run { place, batch, tape, data, proofs, deposits, exits, state, results, ran })
}

/// The deposits and exits of a batch, read from its published data: what whoever settles it for its operator tells L1. The caller
/// compares them with the header.
pub fn flows_of(data: &[u8]) -> Option<(Vec<Crossing>, Vec<Exit>)> {
    told_of(data).map(|t| (t.deposits, t.exits))
}

/// What a batch's tape says of the world outside its ledger.
struct Told {
    deposits: Vec<Crossing>,
    exits: Vec<Exit>,
    /// The accounts whose data came or changed, and the exits that are accounts: each with the digest it has then.
    accounts: Vec<(Root, Root)>,
}

fn told_of(data: &[u8]) -> Option<Told> {
    let words: Vec<u64> = data.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect();
    // Past the header's cells, each item is its tag's block and its own words.
    // The header has how many entries the ledger had taken in.
    let (mut t, first) = (words.get(20..)?, *words.get(14)?);
    let (mut deposits, mut exits) = (Vec::new(), Vec::new());
    let (mut there, mut gone) = (BTreeMap::new(), Vec::new());
    let root = |w: &[u64], at: usize| -> Option<Root> { w.get(at..at + 4)?.try_into().ok() };
    loop {
        let (tag, w) = (*t.first()?, t.get(4..)?);
        let entry = |to: usize, n: usize, kind: u64, data: Root| Some(Crossing { to: root(w, to)?, n: *w.get(n)?, kind, data });
        let mut back = |x: Crossing, at: usize| {
            let (back, what) = (root(w, at)?, root(w, at + 4)?);
            exits.push(Exit::of(&Crossing::given_back(back, x.n, first + deposits.len() as u64)));
            deposits.push(Crossing { data: carried(&back, &what), ..x });
            Some(())
        };
        let len = match tag {
            3 => return Some(Told { deposits, exits, accounts: there.into_iter().chain(gone).collect() }),
            4 => 0,
            5 => {
                deposits.push(entry(0, 24, VALUE, root(w, 28)?)?);
                32
            }
            6 => 12,
            7 => {
                let (key, was, is) = (root(w, 0)?, root(w, 4)?, root(w, 12)?);
                if is == EMPTY_DATA {
                    there.remove(&key);
                } else if is != was {
                    there.insert(key, is);
                }
                24
            }
            8 => 36,
            9 => {
                let x = Crossing { to: root(w, 0)?, n: *w.get(12)?, kind: *w.get(13)?, data: root(w, 8)? };
                gone.extend((x.kind == ACCOUNT).then_some((x.to, x.data)));
                exits.push(Exit::of(&x));
                16
            }
            10 => 4,
            11 => 36,
            12 => {
                deposits.push(entry(0, 12, VALUE, root(w, 16)?)?);
                20
            }
            13 => {
                back(entry(0, 28, VALUE, [0; 4])?, 32)?;
                40
            }
            16 => {
                deposits.push(entry(0, 12, CALL, carried(&root(w, 16)?, &root(w, 20)?))?);
                32
            }
            17 => {
                back(entry(0, 12, *w.get(13)?, [0; 4])?, 4)?;
                16
            }
            18 => {
                let (to, what) = (root(w, 0)?, root(w, 12)?);
                there.insert(to, what);
                deposits.push(entry(0, 4, ACCOUNT, carried(&root(w, 8)?, &what))?);
                16
            }
            14 => 20,
            15 => 8,
            _ => return None,
        };
        t = w.get(len..)?;
    }
}

/// What goes after the tape in a batch's published data: the bytes of each account that came down, changed or went home in it, so that whoever has
/// the data can run the ledger on, or land the account on L1. Nothing for a batch without any. Else they are in blocks of four words, and the last
/// word of all counts the words before it.
fn accounts_beside(tape: &[u8], svm: &BTreeMap<[u8; 32], Held>, gone: &[([u8; 32], Held)]) -> Result<Vec<Root>, String> {
    let told = told_of(tape).ok_or("a tape that does not read")?;
    if told.accounts.is_empty() {
        return Ok(vec![]);
    }
    let mut w = BinWriter::new();
    w.u32(told.accounts.len() as u32);
    for (k, what) in &told.accounts {
        let k = address_of(k);
        let h = svm.get(&k).into_iter().chain(gone.iter().filter(|g| g.0 == k).map(|g| &g.1)).find(|h| h.digest() == *what);
        w.fixed(&k);
        h.ok_or("an account whose bytes nobody has")?.write(&mut w);
    }
    let mut b = w.finish();
    b.resize((b.len() + 8).next_multiple_of(32) - 8, 0);
    b.extend((b.len() as u64 / 8).to_le_bytes());
    let words: Vec<u64> = b.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    Ok(words.as_chunks::<4>().0.to_vec())
}

/// The accounts that came down, changed or went home in a batch, by its published data. `None` when they are not the ones its tape has the digests of.
pub fn accounts_of(data: &[u8]) -> Option<Vec<([u8; 32], Held)>> {
    let told = told_of(data)?.accounts;
    if told.is_empty() {
        return Some(vec![]);
    }
    let (rest, count) = data.split_last_chunk::<8>()?;
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    let mut r = BinReader::new(&rest[from..]);
    let all = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<Vec<([u8; 32], Held)>>>()?;
    told.iter().copied().eq(all.iter().map(|(k, h)| (key_of(k), h.digest()))).then_some(all)
}

/// The names that a batch registered or changed, as it left them, the letters in it, and its pieces, by its published data. `None` for data that is no batch's.
pub fn names_of(data: &[u8]) -> Option<names::Published> {
    let after = if told_of(data)?.accounts.is_empty() { 0 } else { usize::try_from(u64::from_le_bytes(*data.last_chunk::<8>()?)).ok()?.checked_add(1)? };
    names::published_in(data, after)
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;

    mod across_tests;
    mod child_tests;
    mod doors_tests;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::load_ed25519_signing_key;
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::shielded_amm::NoteRecord;

    use panzk_zkvm::solana_squared::step::{HiddenBatch, Keys};

    const SOL: u64 = 1_000_000_000;

    /// The sequencer, which proves, and a member, which has neither the faucet's key nor the proofs, make the same header of a batch; its
    /// data says what it took in and paid; and its state reads back.
    struct Two {
        sequencer: Env,
        member: Env,
        state: DeskState,
        /// Of every batch so far, as a wallet's server has them.
        records: Vec<ShieldedRecordWire>,
    }

    impl Two {
        fn batch(&mut self, deposits: &[([u8; 32], u64)], actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
            self.take(deposits.iter().map(|(to, n)| Entry { of: Deposit::value(*n, solana_key(to)), brings: vec![] }).collect(), actions, blind)
        }

        fn take(&mut self, entries: Vec<Entry>, actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
            // The faucet signs for its payment's place among the others.
            let faucet = |a: &MempoolAction| matches!(a, MempoolAction::ShieldedFaucet { .. });
            let mut draft = actions.iter().any(faucet).then(|| Draft::new(&mut self.sequencer, &self.state, &entries).unwrap());
            let mut items = Vec::new();
            for action in actions {
                let seed = faucet(&action).then(|| hex::encode([3; 32]));
                let item = draft.as_ref().map_or_else(|| Ok(action.clone().into()), |d| d.item(&self.sequencer, action.clone(), seed)).unwrap();
                // One that is refused is in the batch all the same, where it does nothing.
                let _ = draft.as_mut().map(|d| d.offer(&mut self.sequencer, item.clone()));
                items.push(item);
            }
            let public = PublicPart {
                slot: self.state.tip.slot + 1,
                inbox: self.state.ledger.inbox,
                deposits: entries.iter().map(|e| hex::encode(e.to_bytes())).collect(),
                prices: [1, 1, 1_000],
                keys: vec![],
                seats: vec![],
                tables: self.sequencer.tables_in(&items),
                items,
            };
            // The member has its proofs checked beside it: it comes to all of them in one pass, and makes the batch in the next.
            let read = PublicPart::from_bytes(&public.to_bytes()).unwrap();
            let mut pass = || checked::deferring(|| assemble(&mut self.member, &self.state, &read, blind, false));
            let b = pass().or_else(|jobs| {
                jobs.into_iter().for_each(checked::Job::run);
                pass()
            });
            let b = b.expect("the first pass comes to every proof").unwrap();
            let a = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap();
            assert_eq!(a.header, b.header);
            // The member has the whole state after it, though it proved nothing, and so has whoever is told what the checks came to.
            let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
            let c = again(&mut self.member, &self.state, &told, &a.header).unwrap();
            assert_eq!((b.after.to_bytes(), c.to_bytes()), (a.after.to_bytes(), a.after.to_bytes()));
            // Another script makes another state, or none.
            let bends: [fn(&mut Script); 3] = [|s| s.checks.push(true), |s| s.checks.iter_mut().for_each(|c| *c = !*c), |s| s.drawn = Some([7; 4])];
            for bend in bends {
                let mut other = told.clone();
                bend(&mut other);
                assert!(again(&mut self.member, &self.state, &other, &a.header).map_or(true, |s| s.made != a.after.made));
            }
            assert_eq!((&a.ran, a.results.iter().map(Result::is_ok).collect::<Vec<_>>()), (&b.ran, b.results.iter().map(Result::is_ok).collect()));
            assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
            let bytes = a.after.to_bytes();
            let again = DeskState::from_bytes(&self.member, &bytes).unwrap();
            assert_eq!((again.to_bytes(), again.ledger.commitment()), (bytes, a.header.post_state));
            // Whoever has the data has the accounts that the batch changed, as the state has them.
            let accounts = accounts_of(&a.data).unwrap();
            assert!(accounts.iter().all(|(k, h)| a.after.svm.get(k) == Some(h) || a.exits.iter().any(|x| x.recipient == *k && x.data == h.digest())));
            // The claims of the batch have their proofs.
            self.member.prepare(a.batch.claims().iter().zip(&a.proofs)).unwrap();
            assert!(self.member.with_tables(&read, |env| stripped(&env.world, &env.of, a.batch.claims(), &a.proofs)).unwrap().is_empty());
            self.state = a.after.clone();
            self.records.extend(a.after.records.pool.clone());
            a
        }

        fn commitment(&self, k: &Root) -> Digest {
            self.state.ledger.get(k).unwrap().as_vk().unwrap().commitment
        }
    }

    const COUNTERS: [u8; 32] = [0xC0; 32];
    const COUNTER: [u8; 32] = [0xC1; 32];
    const HELD: u64 = 5_000_000;

    /// The counter goes down, is counted on by messages of a signer here and of L1's queue, and leaves. What the program or the ledger refuses changes
    /// nothing, and an entry that cannot be here goes back.
    /// Whoever is paid by a link has no account: it is made with the payment, and so is that of whoever takes it. A payment to an account that is there asks for none.
    #[test]
    fn an_account_is_made_with_the_payment_into_it() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        let (inst, plain) = (t.member.inst, [1, 0, 0, 0]);
        let of = |n: u8| {
            let k = Keys::new([n; 32]);
            (home_of(&k.vk(), None, &plain, 0), k)
        };
        let (a, link, b) = (of(1), of(2), of(3));
        let pays = |from: &(Root, Keys), to: &(Root, Keys), nonces: [u64; 2], slot: u64, n: u64, made: bool| {
            let (salt, keys) = ([n, slot, 7, 7], [from.0, to.0]);
            let tx = tx_of(&salt, &[], keys.into_iter());
            let sign = |k: &(Root, Keys), nonce: u64, n: i64| {
                let leg = Claim::Leg { tx, key: k.0, commitment: plain, moves: Moves::lamports(n), before: plain, vk: k.1.vk(), nonce, slot };
                hex::encode(k.1.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes())
            };
            MempoolAction::TransferOrExit {
                salt, from: from.0, from_new_commitment: plain, to: Some(to.0), to_new_commitment: Some(plain), to_new_vk: made.then(|| to.1.vk()), exit_recipient_hex: None,
                lamports: n, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: [sign(from, nonces[0], -(n as i64)), sign(to, nonces[1], n as i64)].join(","), signer_pubkey_hex: None,
            }
        };
        let create = MempoolAction::CreateAccount { vk: a.1.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
        t.batch(&[], vec![create], &[]);
        let slot = t.state.ledger.slot + 1;
        t.batch(&[(address_of(&a.0), 9_000)], vec![pays(&a, &link, [0, 0], slot, 5_000, true), pays(&link, &b, [1, 0], slot, 5_000, true)], &[]);
        let holds = |t: &Two, k: &Root| panzk_zkvm::solana_squared::net(&t.state.ledger.get(k).unwrap().holds(), NATIVE);
        assert_eq!([&a, &link, &b].map(|k| holds(&t, &k.0)), [4_000, 0, 5_000]);
        // An account that is there is not made again, so nobody's key is put in the place of another's.
        let slot = t.state.ledger.slot + 1;
        t.batch(&[], vec![pays(&a, &b, [1, 1], slot, 1_000, false)], &[]);
        assert_eq!([&a, &b].map(|k| holds(&t, &k.0)), [3_000, 6_000]);
        let slot = t.state.ledger.slot + 1;
        let public = PublicPart { slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, deposits: vec![], items: vec![pays(&a, &b, [2, 2], slot, 1_000, true).into()], prices: [1, 1, 1_000], tables: vec![], keys: vec![], seats: vec![] };
        let refused = assemble(&mut t.sequencer, &t.state, &public, &[], true).map(|a| a.results.iter().all(Result::is_err));
        assert!(refused.unwrap_or(true));
        // Nor does anything leave for the vault itself, which Solana would never pay.
        let mut out = pays(&a, &b, [2, 2], slot, 1_000, false);
        if let MempoolAction::TransferOrExit { to, to_new_commitment, exit_recipient_hex, .. } = &mut out {
            (*to, *to_new_commitment, *exit_recipient_hex) = (None, None, Some(hex::encode(made.manifest.vault_address().unwrap())));
        }
        let public = PublicPart { items: vec![out.into()], ..public };
        let why = match assemble(&mut t.sequencer, &t.state, &public, &[], true) {
            Ok(a) => a.results[0].clone().unwrap_err(),
            Err(e) => e,
        };
        assert!(why.contains("the vault's own address"), "{why}");
    }

    /// A change of key and the payment that the next key signs are one action, on a vault whose batches Solana checks by proof: both are in the batch, without a claim, or neither. Afterwards the
    /// account is where it was and its next key signs for it.
    #[test]
    fn a_change_of_key_goes_with_what_it_signs() {
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        assert!(t.member.claimless);
        let (inst, first, to) = (t.member.inst, Keys::new([1; 32]), [0xE1; 32]);
        let at = home_of(&first.vk(), None, &PLAIN, 0);
        // Lamports out to L1, by `keys` for `nonce`.
        let leaves = |keys: &Keys, nonce: u64, slot: u64, n: u64| {
            let salt = [n, slot, nonce, 7];
            let tx = tx_of(&salt, &[Crossing::value(key_of(&to), n)], std::iter::once(at));
            let leg = Claim::Leg { tx, key: at, commitment: PLAIN, moves: Moves::lamports(-(n as i64)), before: PLAIN, vk: keys.vk(), nonce, slot };
            MempoolAction::TransferOrExit {
                salt, from: at, from_new_commitment: PLAIN, to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode(to)), lamports: n, asset: NATIVE, token_amount: 0,
                fee: 0, auth_hex: hex::encode(keys.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes()), signer_pubkey_hex: None,
            }
        };
        let change = |from: &Keys, next: &Keys, nonce: u64, then: Option<MempoolAction>| MempoolAction::ChangeKey {
            account: at, next: next.vk(), auth_hex: hex::encode(from.changes(&at, &next.vk(), nonce, &inst).unwrap().to_bytes()), then: then.map(Box::new),
        };
        t.batch(&[], vec![MempoolAction::CreateAccount { vk: first.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
        let slot = t.state.ledger.slot + 1;
        t.batch(&[(address_of(&at), 9_000)], vec![leaves(&first, 0, slot, 1_000)], &[]);
        let has = |t: &Two| {
            let v = t.state.ledger.get(&at).unwrap().as_vk().unwrap();
            (narrow(&v.vk).unwrap(), v.nonce, net(&v.port, NATIVE))
        };
        assert_eq!(has(&t), (first.vk(), 1, 8_000));
        let next = first.next(1, 0).unwrap();
        // More than there is, or signed by the old key: the change is not made either.
        let slot = t.state.ledger.slot + 1;
        let bad = [change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 8_001))), change(&first, &next, 1, Some(leaves(&first, 1, slot, 10)))];
        // And one with something that waits for the batch's end.
        let waits = change(&first, &next, 1, Some(MempoolAction::NameLetter { envelope_hex: String::new() }));
        let a = t.batch(&[], bad.into_iter().chain([waits]).collect(), &[]);
        assert!(a.results.iter().all(Result::is_err), "{:?}", a.results);
        assert_eq!(has(&t), (first.vk(), 1, 8_000));
        let slot = t.state.ledger.slot + 1;
        let a = t.batch(&[], vec![change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 3_000)))], &[]);
        assert!(a.results.iter().all(Result::is_ok) && a.batch.claims().is_empty(), "{:?}", a.results);
        assert_eq!((a.exits.len(), has(&t)), (1, (next.vk(), 1_025, 5_000)));
        // What whoever settles the batch reads of its data has the exit after the change.
        assert_eq!(flows_of(&a.data).unwrap().1.len(), 1);
        // The next one alone; and the old key signs no more.
        let (slot, third) = (t.state.ledger.slot + 1, next.next(1_025, 3).unwrap());
        let a = t.batch(&[], vec![leaves(&next, 1_025, slot, 5), change(&next, &third, 1_026, None)], &[]);
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        assert_eq!(has(&t), (third.vk(), 2_048, 4_995));
        let slot = t.state.ledger.slot + 1;
        assert!(t.batch(&[], vec![leaves(&first, 1, slot, 5)], &[]).results[0].is_err());
    }

    /// Names on a vault whose batches Solana checks by proof: a batch that registers some leaves nothing to be shown, its proof has room, a member that makes it again gets
    /// the same root, and a ledger with another directory beside it does not read.
    #[test]
    fn a_batch_that_registers_names_leaves_their_root_and_no_claim() {
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        assert!(t.member.claimless);
        let scope = t.state.names.dir.directory_scope();
        use dsig_slab::micro_voleith::MicroVoleithProfile::{Fast128, Qrom128};
        let by = |tier, name: &str, n: u8, replaces: Option<u64>| {
            let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces, account: [n; 32], solana: [n; 32], payment: payment(n), name: name.into() };
            let tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(tier)).unwrap();
            MempoolAction::Name { tx_hex: hex::encode(tx.to_bytes()) }
        };
        let name = |name: &str, n: u8, replaces: Option<u64>| by(Qrom128, name, n, replaces);
        let before = t.state.names.clone();
        // Deposits to addresses that begin like the directory's account, before anybody has a name, do not take its place.
        let like = |n: u8| {
            let mut a = [0; 32];
            a[..4].copy_from_slice(&crate::book::address_of(&names::account())[..4]);
            a[31] = n;
            a
        };
        t.batch(&[(like(1), 1), (like(2), 1)], vec![], &[]);
        assert!([1, 2].iter().all(|n| t.state.ledger.get(&key_of(&like(*n))).is_none()), "they go back");
        let a = t.batch(&[], vec![name("alice", 1, None), name("alice", 2, None), name("bob", 2, None), by(Fast128, "carol", 3, None)], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, true, false], "a name is one owner's, and its proof is as strong as the network's");
        assert!(a.results[3].as_ref().unwrap_err().contains("Fast128"));
        assert!(a.batch.claims().is_empty());
        let entries = names_of(&a.data).unwrap().entries;
        assert_eq!(entries.len(), 2);
        let key = names::account();
        assert_eq!(t.commitment(&key), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
        // A batch without names keeps the root, and the next with some moves it again.
        let kept = t.commitment(&key);
        t.batch(&[([9; 32], 7_000)], vec![], &[]);
        assert_eq!(t.commitment(&key), kept);
        t.batch(&[], vec![name("alice", 1, Some(0))], &[]);
        assert_ne!(t.commitment(&key), kept);
        let mut other = t.state.clone();
        other.names = before;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    /// Pieces of the studio on a vault whose batches Solana checks by proof: they leave no claim, a batch's proof has room for as many as one takes, with a name beside
    /// them, and the root of both is in the one account.
    #[test]
    fn a_batch_that_mints_pieces_has_room_in_its_proof_and_leaves_no_claim() {
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        use panzk_zkvm::solana_squared::collection::{CollectionKey, Given, NewPiece, STUDIO, Secret};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        assert!(t.member.claimless);
        let (key, of, profile) = (CollectionKey::new(STUDIO), names::studio_of(&t.member.inst), t.member.of.profile);
        let mint = |k: u8| {
            let to = dsig_realcrypto::mlkem_diversified::Address(payment(k));
            let p = NewPiece::make(&key, &of, k % 3, &Secret { seed: [k.into(), 2, 3, 4], settings: 0x68 }, k % 2 == 0, &to, profile, &[k; 32], [k ^ 0x55; 32]).unwrap();
            MempoolAction::Piece { given_hex: hex::encode(Given::New(Box::new(p)).to_bytes()) }
        };
        let job = Job { secret: [1; 32], random: [2; 32], scope: t.state.names.dir.directory_scope(), guardians: [0; 32], replaces: None, account: [1; 32], solana: [1; 32], payment: payment(1), name: "alice".into() };
        let name = MempoolAction::Name { tx_hex: hex::encode(ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(dsig_slab::micro_voleith::MicroVoleithProfile::Qrom128)).unwrap().to_bytes()) };
        let all: Vec<_> = (0..=names::MOST_PIECES as u8).map(mint).chain([name]).collect();
        let a = t.batch(&[], all, &[]);
        // The last mint is one too many for a batch, and goes with the next.
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, true, true, true, false, true], "{:?}", a.results);
        assert!(a.batch.claims().is_empty());
        let told = names_of(&a.data).unwrap();
        assert_eq!((told.pieces.len(), told.entries.len(), t.state.studio.records.len()), (names::MOST_PIECES, 1, names::MOST_PIECES));
        let at = names::account();
        assert_eq!(t.commitment(&at), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
        // A ledger with another studio beside it does not read.
        let mut other = t.state.clone();
        other.studio = Arc::new(names::studio());
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    fn payment(n: u8) -> [u8; ADDRESS_BYTES] {
        let w = Wallet::from_seed(&[n; 32], &[n; 32]);
        w.address(&w.index(&[0; 8])).0
    }

    #[test]
    fn an_account_comes_down_is_changed_by_messages_and_leaves() {
        use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, message, release_data};
        let dir = tempfile::tempdir().unwrap();
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
        let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
        let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
        let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, programs, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let chain = member.solana.clone().unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        let alice = SigningKey::from_bytes(&[0x61; 32]);
        let hers = alice.verifying_key().to_bytes();
        let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
        // Entry number `index`: an account of the program `owner` at the address `to`, whose shell has it back.
        let account = |index: u64, to: [u8; 32], owner: [u8; 32], data: Vec<u8>| {
            let what = marked(index, &owner, &data);
            let of = Deposit { asset: NATIVE, amount: HELD, to: solana_key(&to), kind: ACCOUNT, back: [0x5e; 32], what };
            Entry { of, brings: [&owner[..], &data].concat() }
        };
        let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
        let signed = |m: Vec<u8>, by: &SigningKey| MempoolAction::Message { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) };

        // The counter at 3; and another account at its address, which goes back as it came.
        let purse = Entry { of: Deposit::value(100_000, solana_key(&hers)), brings: vec![] };
        let five = message(&chain, 0, &hers, &[count(5)]);
        let a = t.take(vec![purse, account(1, COUNTER, COUNTERS, counted(3)), account(2, COUNTER, [9; 32], vec![1])], vec![
            signed(five.clone(), &alice),
            signed(five, &alice),
            signed(message(&chain, 1, &hers, &[count(1)]), &SigningKey::from_bytes(&[0x62; 32])),
        ], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false], "once, and by its holder: {:?}", a.results);
        assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&[0x5e; 32]), HELD, 2))]);
        assert_eq!(t.state.svm, BTreeMap::from([(COUNTER, Held { owner: COUNTERS, data: counted(8), mark: 1 })]));
        // Its evidence is what a member reads from the network, and no proof is in it.
        let crossed = |a: &Assembled| -> Vec<Proof> {
            let read = |p: &Proof| {
                let mut w = BinWriter::new();
                crate::wire::write_claim_proof(&mut w, p).unwrap();
                let b = w.finish();
                println!("evidence on the network: {} bytes", b.len());
                let mut r = BinReader::new(&b);
                read_claim_proof(&mut r).filter(|_| r.is_empty()).unwrap()
            };
            a.proofs.iter().map(read).collect()
        };
        assert!(matches!(a.batch.claims(), [Claim::Stuck { kind: ACCOUNT, .. }, Claim::Evidence { .. }]));
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());

        // L1's queue orders a message, which its signer signed there; and one that the program refuses.
        let post = |m: Vec<u8>| Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
        let a = t.take(vec![post(message(&chain, 2, &hers, &[count(2)])), post(message(&chain, 3, &hers, &[count(0)]))], vec![], &[]);
        assert_eq!((a.exits.len(), &t.state.svm[&COUNTER].data), (1, &counted(10)), "the counter is made already, so the second goes back");
        assert_eq!(a.exits[0], Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 4)));
        // That the second does not run is shown to a member, and what shows it shows nothing about the first.
        let [ran @ Claim::Evidence { .. }, Claim::Stuck { root, to, what, lamports, kind: CALL }] = a.batch.claims() else { panic!("{:?}", a.batch.claims()) };
        let proofs = crossed(&a);
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
        let lie = Claim::Stuck { root: *root, to: *to, what: message_salt(&message(&chain, 2, &hers, &[count(2)])), lamports: *lamports, kind: CALL };
        assert!(stripped(&t.member.world, &t.member.of, &[ran.clone(), lie], &proofs).is_err());

        // It leaves with what it became, and its bytes are in the data that names it.
        let data = t.state.svm[&COUNTER].data.clone();
        let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
        let none = (SYSTEM_PROGRAM_ID, false, false);
        let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (hers, true, true)];
        let leave = Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() };
        let home = marked(1, &COUNTERS, &data);
        let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &home) };
        let a = t.batch(&[], vec![signed(message(&chain, 4, &hers, &[leave, release]), &alice)], &[]);
        assert_eq!(a.exits, [Exit { recipient: COUNTER, amount: HELD, kind: ACCOUNT, data: home }], "{:?}", a.results);
        assert_eq!(accounts_of(&a.data).unwrap(), [(COUNTER, Held { owner: COUNTERS, data, mark: 1 })]);
        assert!(t.state.svm.is_empty());

        // Other bytes than L1's chain has are no entry, and a state with other bytes than its ledger's does not read.
        let mut wrong = account(5, COUNTER, COUNTERS, counted(3));
        *wrong.brings.last_mut().unwrap() ^= 1;
        assert!(Draft::new(&mut t.member, &t.state, &[wrong]).is_err());
        t.take(vec![account(5, COUNTER, COUNTERS, counted(3))], vec![], &[]);

        // A message that makes a large account, at an address that came down for it, and then stops: that it does is shown with as much room.
        let place = [0xC3; 32];
        let large = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(place, true, true)], data: [&8u32.to_le_bytes()[..], &100_000u64.to_le_bytes()].concat() };
        let more = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(hers, true, true), (COUNTER, false, true)], data: [&2u32.to_le_bytes()[..], &(1u64 << 40).to_le_bytes()].concat() };
        let a = t.take(vec![account(6, place, SYSTEM_PROGRAM_ID, vec![]), post(message(&chain, 5, &hers, &[large, more]))], vec![], &[]);
        assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 7))]);
        let [Proof::Stuck(p)] = &a.proofs[..] else { panic!("what shows it") };
        assert!(p.accounts.len() > 100_000);
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());
        let mut other = t.state.clone();
        other.svm.get_mut(&COUNTER).unwrap().data[33] ^= 1;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
        other.svm.clear();
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    /// Somebody with shielded notes.
    struct Trader {
        sk: [u8; 32],
        wallet: Wallet,
        nonce: u8,
        /// Of its last offer: the note, what the spend makes, the offer's last slot, and the seed of its proof.
        last: Option<(amm::Owned, [DrgPool5Note; 3], u64, [u8; 32])>,
    }

    impl Trader {
        fn new(i: u8) -> Self {
            let sk = [0x20 + i; 32];
            Trader { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), nonce: 0, last: None }
        }

        fn payee(&mut self) -> dsig_realcrypto::mlkem_diversified::Address {
            self.nonce += 1;
            self.wallet.address(&self.wallet.index(&[self.nonce; 8]))
        }

        /// Its unspent notes of `asset`.
        fn notes(&self, t: &Two, asset: u64) -> Vec<amm::Owned> {
            let (usd, notes) = (t.member.pool.as_ref().unwrap().shielded.asset, t.state.notes.as_ref().unwrap());
            let mine = t.records.iter().flat_map(|r| {
                let of = NoteRecord {
                    kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
                    body: decode_hex_exact("", &r.body_hex).unwrap(),
                    cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
                };
                match &r.sealed_hex {
                    None => of.open(&self.wallet, &self.sk).into_iter().collect(),
                    Some(s) => of.open_swap(&self.wallet, &self.sk, &decode_hex_exact("", s).unwrap(), [NATIVE, usd]).map_or(vec![], |(a, b)| [Some(a), b].into_iter().flatten().collect()),
                }
            });
            mine.filter(|o: &amm::Owned| o.note.asset_id == amm::note_asset(asset) && t.state.spent.iter().all(|s| Some(s.0) != notes.nullifier(o))).collect()
        }

        /// Offer `amount` of its first note of what it gives, for at least `least`, until `until`: the action, and the intent.
        fn offer(&mut self, t: &Two, sell: bool, amount: u64, least: u64, until: u64) -> (MempoolAction, Intent) {
            let usd = t.member.pool.as_ref().unwrap().shielded.asset;
            let (gives, wants) = if sell { (usd, NATIVE) } else { (NATIVE, usd) };
            let owned = self.notes(t, gives)[0];
            let (to, back, m) = (self.payee(), self.payee(), self.nonce);
            let (blank, payout) = amm::pay_to(&to, wants, 0, &[m; 32]).unwrap();
            let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount, &[m ^ 0x80; 32]).unwrap();
            let offer = Offer::to(&blank, sell, amount, least);
            let made = panzk_zkvm::solana_squared::shielded_note::intent_notes(usd, &owned, &offer, (change.owner_root, change.salt)).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let x = notes.intend_to(&owned, offer, (change.owner_root, change.salt), until, t.member.profile(), [m; 32]).unwrap();
            assert_eq!(x.spend.made[1], made[1].commitment());
            self.last = Some((owned, made, until, [m; 32]));
            let action = MempoolAction::ShieldedSwap {
                sell,
                amount,
                least,
                owner_hex: hex::encode(offer.owner),
                salt_in_hex: hex::encode(offer.salt_in),
                salt_out_hex: hex::encode(offer.salt_out),
                until,
                spend_wire_hex: hex::encode(x.spend.to_bytes()),
                payout: wired(&payout),
                change: Some(wired(&kept)),
                admission_hex: None,
            };
            (action, x)
        }

        /// Take the note of `x` back: all of it becomes a new note.
        fn renew(&mut self, t: &Two, owned: &amm::Owned) -> MempoolAction {
            let (to, m) = (self.payee(), self.nonce);
            let usd = t.member.pool.as_ref().unwrap().shielded.asset;
            let asset = if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd };
            let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], t.state.tip.slot + 1, t.member.profile(), [m; 32]);
            let amm::Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
            MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
        }
    }

    fn wired(r: &NoteRecord) -> ShieldedRecordWire {
        ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
    }

    /// Five who give SOL and three who give the token trade at one price, mostly with each other, and what is over is one order to the public pool.
    /// A ninth asks for more than the price: it waits, no batch fills it after its last slot, and its note is its own all along.
    #[test]
    fn private_offers_cross_and_only_the_rest_meets_the_pool() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        let pool = t.member.pool.clone().unwrap();
        let usd = pool.shielded.asset;
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..9).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        // What a price of 9 tokens for 40 lamports makes of an amount, less 2 %.
        let fair = |sell: bool, n: u64| if sell { n / 9 * 40 } else { n / 40 * 9 };
        let gives: [(bool, u64); 8] =
            [(false, SOL), (false, 1_500_000_000), (false, 500_000_000), (false, 1_200_000_000), (false, 800_000_000), (true, 300_000_000), (true, 400_000_000), (true, 200_000_000)];
        let until = t.state.tip.slot + 2;
        let mut offers: Vec<(MempoolAction, Intent)> = gives.iter().zip(&mut who).map(|(&(sell, n), w)| w.offer(&t, sell, n, fair(sell, n) / 100 * 98, until)).collect();
        // This one wants a fifth more than the pool's price.
        offers.push(who[8].offer(&t, false, SOL, fair(false, SOL) / 5 * 6, until));
        let (waits, high) = (offers[8].0.clone(), offers[8].1.spend.made[0]);
        // What the sequencer reads of a spend without taking it apart.
        assert_eq!((intent_of(&waits), spends(&waits)), (Some(high), Some(offers[8].1.spend.nullifiers)));
        let had = who[8].notes(&t, NATIVE);
        let before = t.state.pool.unwrap();
        let clock = std::time::Instant::now();
        let a = t.batch(&[], offers.iter().map(|o| o.0.clone()).collect(), &[]);
        println!("nine private offers made into a batch, proved, and made again by a member: {:?}", clock.elapsed());
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        assert_eq!(a.results[8].as_ref().unwrap()["waits"], json!(true));
        assert_eq!(a.results[8].as_ref().unwrap()["met"], json!(false), "the price is not there");
        let c = t.state.cleared.clone().unwrap();
        assert_eq!((c.filled, &c.passed, &c.left_out, c.sell), (8, &vec![high], &vec![], false));
        assert_eq!(t.state.window, [Resting { intent: high, until }]);
        // 5 SOL and the worth of 4 SOL were offered. The pool sees the fifth that is over.
        assert!((900_000_000..1_100_000_000).contains(&c.amount), "{c:?}");
        let after = t.state.pool.unwrap();
        assert_eq!((after.lamports + after.fees - before.lamports - before.fees, before.tokens - after.tokens), (c.amount, c.paid));
        println!("the pool traded {} lamports of the {} that were offered, for {}; {} filled at {:?}", c.amount, 5 * SOL, c.paid, c.filled, c.rate);
        // Everybody has a note of what the one price gives. Together they have more than if each had traded with the pool in turn.
        let asks: Vec<Ask> = gives.iter().map(|&(sell, n)| Ask { sell, amount: n, least: 1 }).collect();
        let in_turn = fission::replay(&pool.amm, &before, &asks).unwrap().1;
        let (mut here, mut there) = (0, 0);
        let worth = |sell: bool, n: u64| if sell { u128::from(n) } else { u128::from(n) * 40 / 9 };
        for (((w, (sell, n)), r), turn) in who.iter().zip(gives).zip(&a.results).zip(in_turn) {
            let paid: u64 = r.as_ref().unwrap()["paid"].as_str().unwrap().parse().unwrap();
            let [x, y] = if sell { [c.rate[2], c.rate[3]] } else { [c.rate[1], c.rate[0]] };
            assert_eq!(u128::from(paid), u128::from(n) * u128::from(x) / u128::from(y));
            assert!(w.notes(&t, if sell { NATIVE } else { usd }).iter().any(|o| o.note.amount == paid), "its owner finds the payout");
            (here, there) = (here + worth(sell, paid), there + worth(sell, turn));
        }
        println!("all eight are paid the worth of {here} lamports; one after another, by the pool alone, {there}");
        assert!(here > there);
        // Nothing is made: the account has what all the unspent notes are worth, and what rounding left.
        let holds = |t: &Two, asset| net(&t.state.ledger.get(&pool.notes).unwrap().as_vk().unwrap().port, asset);
        for asset in [NATIVE, usd] {
            let live: i128 = who.iter().flat_map(|w| w.notes(&t, asset)).map(|o| i128::from(o.note.amount)).sum();
            assert!((0..=4096).contains(&(holds(&t, asset) - live)), "{asset}: {live}");
        }
        assert_eq!(who[8].notes(&t, NATIVE).iter().map(|o| o.note).collect::<Vec<_>>(), had.iter().map(|o| o.note).collect::<Vec<_>>(), "its note is as it was");

        // It is offered again and waits; past its last slot it is out of the window, and the same note is good for another offer at once.
        let again = t.batch(&[], vec![waits.clone()], &[]);
        assert!(again.results[0].as_ref().unwrap()["waits"] == json!(true) && t.state.window.len() == 1);
        let late = t.batch(&[], vec![waits.clone()], &[]);
        assert!(late.results[0].as_ref().unwrap_err().contains("past its last slot") && t.state.window.is_empty());
        let until = t.state.tip.slot + 9;
        let (reached, x) = who[8].offer(&t, false, SOL, fair(false, SOL) / 100 * 98, until);
        assert_eq!(x.spend.nullifiers[0], offers[8].1.spend.nullifiers[0]);

        // An owner takes a waiting offer back, whatever the batch would do with it. After that the offer is good for nothing.
        let (far, y) = who[0].offer(&t, false, SOL / 2, fair(false, SOL), until);
        let a = t.batch(&[], vec![reached, far.clone()], &[]);
        assert_eq!(a.results.iter().map(|r| r.as_ref().unwrap()["waits"] == json!(true)).collect::<Vec<_>>(), [false, true]);
        let note = *who[0].notes(&t, NATIVE).iter().find(|o| t.state.notes.as_ref().unwrap().nullifier(o) == Some(y.spend.nullifiers[0])).unwrap();
        let back = who[0].renew(&t, &note);
        let a = t.batch(&[], vec![far.clone(), back, far.clone()], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true, false]);
        assert!(a.results[0].as_ref().unwrap_err().contains("took the note back") && a.results[2].as_ref().unwrap_err().contains("spent before"));
        assert!(t.state.window.is_empty() && who[0].notes(&t, NATIVE).iter().any(|o| o.note.amount == note.note.amount && o.note != note.note));

        // A batch that clears without an offer that waits says so.
        let (far, y) = who[1].offer(&t, false, SOL / 2, fair(false, SOL), until);
        t.batch(&[], vec![far], &[]);
        let (near, _) = who[2].offer(&t, false, SOL / 2, 1, until);
        t.batch(&[], vec![near], &[]);
        assert_eq!(t.state.cleared.as_ref().unwrap().left_out, [y.spend.made[0]]);

        // Whole epochs of the account's nullifiers are all a wallet needs: by the state that the account's commitment is of, it knows the note that
        // was taken back as spent and the one that still waits as unspent, and nobody is told which it asked about.
        let notes = t.state.notes.as_ref().unwrap();
        let (first, now) = (notes.nullifiers().start(), notes.nullifiers().epoch());
        let state = amm::View::nullifiers_of(&notes.shown(), &short(&t.state.ledger.get(&pool.notes).unwrap().as_vk().unwrap().commitment)).unwrap();
        let mut w = panzk_zkvm::solana_squared::routed_nullifiers::ObliviousSync::starting(amm::LADDER, first);
        w.absorb(&t.state.buckets(w.from(), u64::MAX).unwrap(), &state).unwrap();
        assert!(t.state.spent.iter().all(|(nf, _)| w.history(nf).is_none()));
        let (tx, open) = w.history(&y.spend.nullifiers[0]).unwrap();
        notes.nullifiers().accept_opened(&tx, &open).unwrap();
        assert!(t.state.buckets(now + 1, u64::MAX).is_err());
        println!("{} nullifiers in epochs {first} to {now}, {} bytes", t.state.spent.len(), 32 * t.state.spent.len());
    }

    /// A child's order is bought with a proof of the pool's that each node makes itself, a new one at every try. What waits is the child's proofs and never that one, or the order would wait for ever; and
    /// nothing is in the draft before they are checked.
    #[test]
    fn a_childs_order_waits_for_the_childs_proofs_alone() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        let pool = t.member.pool.clone().unwrap();
        let code = t.member.child_of(&[0; 4]).code(&World::default()).unwrap();
        let (vk, plain) = (vk_of(&VkDesc::PrivateStep(code)), PLAIN);
        let child = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: plain, number: 0, signer_pubkey_hex: None };
        t.batch(&[(address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![create], &[]);
        t.batch(&[(address_of(&child), SOL)], vec![], &[]);

        let buy = Buy {
            pool: pool.shielded.pool, asset: pool.shielded.asset, lamports: 600_000, least: 1, fee: 5_000, until: t.state.ledger.slot + 5, owner: [9; 32], salt: [3; 24], shielded: pool.notes,
        };
        // Proofs of something else, which nobody knows before they are checked.
        let proof = fission::prove(&pool.amm, &t.state.pool.unwrap(), &[buy.ask()], t.member.profile(), [5; 32]).unwrap().1.proof;
        let of = |n: u64| private_l3::Hidden { root: [n; 4], proof: proof.clone() };
        let runs = private_l3::tier::TIERS[0].runs;
        let leg = PrivateLeg {
            chain: code,
            tier: 0,
            batch: HiddenBatch { post: [8, 0, 0, 0], claims: [0; 4], proof: proof.clone() },
            runs: (0..runs as u64).map(of).collect(),
            runtime: of(100),
            host: of(101),
            deposits: vec![],
            pays: vec![Pays::Order(buy)],
            nonce: 1,
            opening: Opening { exits: vec![], keys: vec![child, pool.notes, pool.pool] },
        };
        let mut w = BinWriter::new();
        crate::wire::write_claim_proof(&mut w, &Proof::PrivateStep(Box::new(leg))).unwrap();
        let settle = MempoolAction::PrivateL3Settle {
            child_account: child, funder_account: None, funder_auth_hex: None, funder_signer_pubkey_hex: None, private_leg_wire_hex: hex::encode(w.finish()),
        };
        let mut draft = Draft::new(&mut t.member, &t.state, &[]).unwrap();
        let jobs = checked::deferring(|| assert_eq!(draft.offer(&mut t.member, settle.clone().into()), Err(checked::WAITS.into()))).unwrap_err();
        // The child's batch, its runs and the runtime. The host's is of other runs than these, which shows without a check.
        assert_eq!((jobs.len(), draft.items().len()), (1 + runs + 1, 0));
        jobs.into_iter().for_each(checked::Job::run);
        let why = checked::deferring(|| draft.offer(&mut t.member, settle.into())).unwrap().unwrap_err();
        assert_eq!(draft.items().len(), 0);
        assert!(why.contains("the child's batch"), "{why}");
    }

    #[test]
    fn a_member_makes_the_sequencers_header_without_its_proofs() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two { sequencer, member, state, records: vec![] };
        let pool = t.member.pool.clone().unwrap();
        let (pool_address, usd) = (address_of(&pool.pool), pool.shielded.asset);

        // A user's account, and the genesis lamports.
        let user = SigningKey::from_bytes(&[0x61; 32]);
        let me = user.verifying_key().to_bytes();
        let (vk, plain) = (vk_of(&VkDesc::Signer(me)), PLAIN);
        let key = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: plain, number: 0, signer_pubkey_hex: Some(hex::encode(me)) };
        let g = m.genesis_pool.as_ref().unwrap();
        let first = t.batch(&[(pool.faucet, 1 << 44), (pool_address, g.pool_lamports)], vec![create.clone(), create], &[]);
        assert!(first.results[0].is_ok() && first.results[1].is_err(), "an account is made once");

        // The faucet pays two notes.
        let sk = [0x91; 32];
        let wallet = Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk));
        let address = wallet.address(&wallet.index(&[0; 8]));
        t.batch(&[(address_of(&key), 100 * SOL)], vec![MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(address.0) }], &[]);
        let records: Vec<NoteRecord> = t
            .state
            .records
            .pool
            .iter()
            .map(|r| NoteRecord {
                kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
                body: decode_hex_exact("", &r.body_hex).unwrap(),
                cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
            })
            .collect();
        let owned = amm::receive(&wallet, &sk, &records);
        assert_eq!(owned.iter().map(|o| o.1.note.amount).collect::<Vec<_>>(), pool.pays);

        // A swap of a note, a public order, and a sealed order that holds nothing, in one batch.
        let (slot, notes) = (t.state.ledger.slot + 1, t.state.notes.clone().unwrap());
        let offer = Offer { sell: false, amount: SOL, least: 1, owner: address.owner_root(), salt_in: [1; 24], salt_out: [2; 24] };
        let x = notes.intend(&owned[0].1, offer, [3; 24], slot + 5, t.member.profile(), [4; 32]).unwrap();
        let record = a_record;
        let swap = |x: &Intent| MempoolAction::ShieldedSwap {
            sell: x.offer.sell,
            amount: x.offer.amount,
            least: x.offer.least,
            owner_hex: hex::encode(x.offer.owner),
            salt_in_hex: hex::encode(x.offer.salt_in),
            salt_out_hex: hex::encode(x.offer.salt_out),
            until: x.until,
            spend_wire_hex: hex::encode(x.spend.to_bytes()),
            payout: record(&[0; 32]),
            change: Some(record(&x.spend.made[1])),
            admission_hex: None,
        };
        let order = Order { pool: wide(&pool.pool), asset: usd, ask: Ask { sell: false, amount: 2 * SOL, least: 1 }, fee: 500, until: slot };
        let trade = |signature: [u8; 64]| MempoolAction::FissionOrder {
            owner_key: key,
            signer_pubkey_hex: hex::encode(me),
            sell: false,
            amount: 2 * SOL,
            least: 1,
            fee: 500,
            until: slot,
            signature_hex: hex::encode(signature),
        };
        let signature = user.sign(&order.signed_digest(&t.member.inst, &key, 0)).to_bytes();
        let sealed = |nonce, slot, inst: &Root| {
            let (ciphertext, bits) = (vec![0xEE; 300], transfer_bits(1, 1));
            let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, 300, bits, 7).unwrap();
            let fee = blind_fee_message(inst, key, &me, &plain, nonce, slot, &ciphertext, lamports);
            (SealedOrder { ticket: 0, payer: me, ciphertext, bits, tip: 7, fee_signature: user.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] }, lamports)
        };
        let inst = t.member.inst;
        // Whoever sends a longer record would have every node keep it.
        let grown: [fn(&mut ShieldedRecordWire); 3] = [|r| r.ciphertext_hex.push_str("00"), |r| r.body_hex.push_str("00"), |r| r.sealed_hex = Some("00".repeat(17))];
        for grow in grown {
            let mut long = swap(&x);
            let MempoolAction::ShieldedSwap { change: Some(r), .. } = &mut long else { unreachable!() };
            grow(r);
            assert!(Draft::new(&mut t.sequencer, &t.state, &[]).unwrap().offer(&mut t.sequencer, long.into()).unwrap_err().contains("record"));
        }
        // One more swap of the same note, and an order with another's signature, are refused and change nothing.
        let (garbage, fee) = sealed(1, slot, &inst);
        let a = t.batch(&[], vec![swap(&x), swap(&x), trade([1; 64]), trade(signature)], &[Unsealed { order: garbage, holds: None, void: false }]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false, true]);
        assert_eq!(a.ran, [false]);
        let v = t.state.ledger.get(&key).unwrap().as_vk().unwrap().clone();
        assert_eq!((v.nonce, v.commitment), (2, wide(&plain)), "the order's leg, and the fee of what held nothing");
        assert_eq!(net(&v.port, NATIVE), i128::from(98 * SOL - 500 - fee));
        assert!(net(&v.port, usd) > 0 && t.state.pool.unwrap() != first.after.pool.unwrap());
        let told: u64 = a.results[0].as_ref().unwrap()["paid"].as_str().unwrap().parse().unwrap();
        // The record says what was paid to whoever had the offer's salt: its owner, and the nodes of the batch.
        let sealed: [u8; 16] = decode_hex_exact("", t.state.records.pool.iter().find_map(|r| r.sealed_hex.as_deref()).unwrap()).unwrap();
        assert!(told > 0 && seal_paid(&offer.salt_out, told_paid(told, 0)) == sealed);
        // The notes are the ledger's.
        assert_eq!(t.commitment(&pool.notes), wide(&t.state.notes.as_ref().unwrap().commitment()));

        // Out of the shielded account: the other note's lamports are tokens, so the change of the first pays.
        let o = owned[0].1;
        let made = panzk_zkvm::solana_squared::shielded_note::intent_notes(usd, &o, &x.offer, (o.note.owner_root, [3; 24])).unwrap();
        let change = amm::Owned { note: made[1], ..o };
        let notes = t.state.notes.clone().unwrap();
        let to = [0x77; 32];
        let exits = |to: [u8; 32]| {
            let spend = notes.exit(&change, key_of(&to), SOL, 9, [0; 4], [5; 24], slot + 1, t.member.profile(), [6; 32]).unwrap();
            let amm::Op::Exit { spend, .. } = spend.leg.op else { panic!("an exit") };
            (MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: SOL, fee: 9, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(record(&spend.made[0])), admission_hex: None }, spend)
        };
        let ((exit, spend), lost) = (exits(to), exits(t.member.instance).0);
        // One that shows that nothing is left of its note, or has another's record in its place, is refused.
        let bare = |with: Option<ShieldedRecordWire>| {
            let mut e = exit.clone();
            let MempoolAction::ShieldedExit { change, .. } = &mut e else { unreachable!() };
            *change = with;
            e
        };
        let a = t.batch(&[], vec![bare(None), bare(Some(record(&spend.made[1]))), lost, exit.clone(), exit, swap(&x)], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true, false, false]);
        assert!(a.results[0].as_ref().unwrap_err().contains("without its record"));
        // By whatever way lamports leave, they do not go to the vault itself.
        assert!(a.results[2].as_ref().unwrap_err().contains("the vault's own address"));
        assert_eq!(a.exits, [Exit::pay(to, SOL)]);

        // A state that says something else than its ledger does not read.
        let mut other = t.state.clone();
        other.spent.pop();
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
        let mut other = t.state.clone();
        other.pool.as_mut().unwrap().fees += 1;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }
}
