//! Cold, single-order Lair for an open SOL → EVM escrow. A trusted directory
//! orders decisions. The caller supplies independent keys and the original
//! admission pin. All portal effects remain private until publication.
use super::*;
use crate::anchor_powercall::{
    AnchorcallEmitCommits, AnchorcallHostIo, AnchorcallNullifierBurn, AsyncPowercallRequest,
};
use crate::layerless_spine::NullifierClass;
use crate::soonvar::SoonResolutionWitness;
use crate::wire::{WireError, WireReader, WireWriter};
use crate::zolean::{BusPortDir, ZoleanBusWitness};
use dreggference_wire::interchain::{
    CrossChainCoReceiptTerms as Terms, INTERCHAIN_NATIVE_ASSET, InterchainSettlementVerifier,
    SolanaOpenOrder,
};
use dreggference_wire::solana_fill::{
    SolanaFillLane,
    evidence::{self, Checkpoint},
    origin::Reservation,
};
use dsig_field::keccak::keccak256;
use std::path::Path;
pub(in crate::lair) mod archive;
mod decision;

type Id = [u8; 32];
type Key = [u8; MLDSA44_PK_LEN];
type Signature = [u8; MLDSA44_SIG_LEN];
type Result<T> = std::result::Result<T, WireError>;
const OWNER: &[u8] = b"lair/order/v1";
const FUND: &[u8] = b"lair/funded/v1";
const FINAL: &[u8] = b"lair/final/v1";
const PAID: &[u8] = b"lair/origin-paid/v1";
const FRAME: &[u8] = b"lair/frame/v1";
const NATIVE: u64 = 1;

fn hash(domain: &[u8], fields: &[&[u8]]) -> Id {
    digest50(domain, fields)[..32].try_into().unwrap()
}

fn require(ok: bool, why: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(WireError::Invalid(why))
    }
}

fn sign(signer: &dyn WormholeSigner, key: &Key, ctx: &[u8], msg: &Id) -> Result<Signature> {
    let sig = signer.sign(msg, ctx).map_err(WireError::nested)?;
    require(mldsa44_verify(key, msg, ctx, &sig), "signature")?;
    Ok(sig)
}

/// Supplied independently by the host. The authority for a finalized tip
/// is distinct from the owner, funding custodian and local latch signer.
pub struct Policy {
    pub kernel: Id,
    pub lair_id: LairId,
    pub lane: SolanaFillLane,
    pub order: SolanaOpenOrder,
    pub code_hash: Id,
    pub maker: Id,
    pub owner: Key,
    pub bank: Key,
    pub finalizer: Key,
    pub executor: Key,

    pub start: u64,
    pub expiry: u64,
    pub salt: [u64; 4],
}

/// Persist outside the controller's restore set. The funding key depends
/// on the input, never on a proposed callback, receiver or fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pin {
    pub funding: Id,
    pub admission: Id,
}

struct Pending {
    terms: Terms,
    funded_at: u64,
    request: AsyncPowercallRequest,
    handle: AsyncPowercallHandle,
    origin: [u8; 48],
}

/// A checkpoint can authorize a proposed bank action, never a local payout.
pub struct Evidence {
    pub absence: bool,
    pub checkpoint: [u8; 92],
    pub witness: Vec<u8>,
    pub certificate: Signature,
}

impl Evidence {
    // A receipt bundle is an RLP list, so this envelope is disjoint.
    const WALK: &[u8; 8] = b"LSOLHST1";

    /// Keep the original signed tip. Recheck the complete header walk on
    /// every replay. No authority signs the archive's intermediate hashes.
    pub fn with_history(mut self, headers: &[Vec<u8>]) -> Result<Self> {
        require(
            !headers.is_empty() && headers.len() <= evidence::history::MAX_LINKS as usize,
            "history length",
        )?;
        let mut w = WireWriter::new();
        w.raw(Self::WALK);
        w.u8(headers.len() as u8);
        for header in headers {
            require(header.len() <= 4096, "header size")?;
            w.blob(header);
        }
        w.blob(&self.witness);
        self.witness = w.finish();
        require(self.witness.len() <= 50000, "execution evidence size")?;
        Ok(self)
    }

    fn target(&self, spine: Id, tip: Checkpoint) -> Result<(Checkpoint, &[u8])> {
        require(self.witness.len() <= 50000, "execution evidence size")?;
        let Some(bytes) = self.witness.strip_prefix(Self::WALK) else {
            return Ok((tip, &self.witness));
        };
        let mut r = WireReader::new(bytes)?;
        let count = r.u8()?;
        require(
            (1..=evidence::history::MAX_LINKS).contains(&count),
            "history length",
        )?;
        let mut c = evidence::history::Cursor::new(spine, tip);
        for _ in 0..count {
            c = c.advance(r.blob(4096)?).map_err(WireError::nested)?;
        }
        let proof = r.blob(50000)?;
        r.end()?;
        c.check_target(proof).map_err(WireError::nested)?;
        Ok((c.pin, proof))
    }
}

pub struct Confirmed {
    pub proof: Evidence,
    pub bank_receipt: Signature,
}

/// Predicted account image for comparison with a fresh authoritative read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub terminal: Vec<u8>,
    pub destination_root: Option<Id>,
    pub account: Id,
    pub amount: u64,
    pub callback: AsyncPowercallHandle,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub intent: Id,
    pub original: AsyncPowercallHandle,
    pub response: [u8; 48],
    pub receipt: AnchorcallReceipt,
    pub latch_head: Digest50,
    pub confirmed: Plan,
}

struct Session<A: CallAuthenticator, F: FloorChecker> {
    home: Lair<A, F>,
    portal: AnchorPortalHost,
    source: InterchainSettlementVerifier,
    reservation: Reservation,
    pending: Pending,
}

impl Policy {
    fn portal(&self) -> Result<AnchorPortalHost> {
        AnchorPortalHost::new(self.kernel, self.start, 8, true).map_err(WireError::nested)
    }

    fn request(&self, mut terms: Terms) -> Result<AsyncPowercallRequest> {
        require(
            terms.sell_asset == INTERCHAIN_NATIVE_ASSET
                && terms.buy_asset == INTERCHAIN_NATIVE_ASSET
                && terms.target_proceeds_cm == [0; 32]
                && terms.owner_root == self.maker
                && self.maker != [0; 32]
                && self.code_hash != [0; 32],
            "open native policy",
        )?;
        // The bus is the only dependent field in this open-order projection.
        // An open solver is selected by the finalized leaf, never by the request.
        terms.drglink_bus_commit48 = [0; 48];
        let mut body = WireWriter::new();
        body.raw(b"LSOLEVM1");
        body.u64(self.lair_id);
        body.raw(&self.lane.spine_scope);
        body.raw(&self.code_hash);
        body.u64(self.start);
        for key in [&self.bank, &self.finalizer, &self.executor] {
            body.raw(&keccak256(key));
        }
        body.raw(&terms.encode());
        Ok(AsyncPowercallRequest {
            caller: keccak256(&self.owner),
            target_cell_or_class: self.kernel,
            method_tag: keccak256(b"LSOLEVM1"),
            payload: body.finish(),
            attached_asset: NATIVE,
            attached_amount: 0,
            return_asset: NATIVE,
            min_return_floor: 0,
            expiry_era: self.expiry,
            callback_target: terms.owner_root,
            bus_salt: self.salt,
        })
    }

    fn stage<A: CallAuthenticator, F: FloorChecker>(
        &self,
        mut home: Lair<A, F>,
        mut terms: Terms,
        funded_at: u64,
    ) -> Result<Session<A, F>> {
        require(
            home.lair_id == self.lair_id
                && home.latch.lair_id() == self.lair_id
                && home.latch.next_seq() == 0
                && home.vat.vat_id == self.lair_id
                && home.vat.mldsa44_pk == self.executor
                && home.latch.head()
                    == digest50(
                        b"lair.genesis.v1",
                        &[&words_bytes(&[self.lair_id, home.vat.principal])],
                    ),
            "dedicated Lair",
        )?;
        let mut portal = self.portal()?;
        let mut request = self.request(terms)?;
        request.payload.extend(home.latch.head());
        let handle = portal
            .powercall_send_async(request.clone())
            .map_err(WireError::nested)?;
        terms.drglink_bus_commit48 = handle.request_port_commit48;
        let record = self.attach(&mut home, &handle, self.start)?;
        let mut source = InterchainSettlementVerifier::new(self.lane.spine_scope, 0);
        source
            .escrow_open_solana_origin(self.lane.scope(), &self.order, terms, funded_at)
            .map_err(WireError::nested)?;
        let lane = &self.lane;
        let body = [
            terms.encode().as_slice(),
            &self.order.salt,
            &lane.genesis,
            &lane.origin_pool,
            &lane.chain_id.to_be_bytes(),
            &lane.vault,
            &lane.target_pool,
            &lane.spine_scope,
            &keccak256(&self.finalizer),
            &0u64.to_be_bytes(),
        ]
        .concat();
        let reservation = Reservation::reserve(lane.program, terms.owner_root, &body, funded_at)
            .ok_or(WireError::Invalid("native reservation"))?;
        let pending = Pending {
            terms,
            funded_at,
            request,
            handle,
            origin: record.origin_port.commit,
        };
        Ok(Session {
            home,
            portal,
            source,
            reservation,
            pending,
        })
    }

    fn attach<A: CallAuthenticator, F: FloorChecker>(
        &self,
        home: &mut Lair<A, F>,
        handle: &AsyncPowercallHandle,
        era: u64,
    ) -> Result<SoonRecord> {
        home.accept_powercall_async(
            handle,
            &MembraneRegistry::new(),
            digest50(b"LSOLEVM1/book", &[&self.kernel]),
            vec![],
            era,
            // SoonTable includes its last era. The portal excludes it.
            handle.expiry_era - 1,
            self.salt,
        )
        .map_err(WireError::nested)
    }

    /// Derive the actual request port for the recipient to review. This
    /// performs no signing or publication. The payer must compare the full
    /// reviewed terms with prepare's result before reserving the callback.
    pub fn propose<A: CallAuthenticator, F: FloorChecker>(
        &self,
        home: Lair<A, F>,
        terms: Terms,
        funded_at: u64,
    ) -> Result<Terms> {
        require(terms.drglink_bus_commit48 == [0; 48], "cyclic request")?;
        Ok(self.stage(home, terms, funded_at)?.pending.terms)
    }

    /// Persist these signed bytes before sending anything to the bank.
    pub fn prepare<A: CallAuthenticator, F: FloorChecker>(
        &self,
        home: Lair<A, F>,
        terms: Terms,
        funded_at: u64,
        owner: &dyn WormholeSigner,
    ) -> Result<(Vec<u8>, Terms)> {
        require(terms.drglink_bus_commit48 == [0; 48], "cyclic request")?;
        let s = self.stage(home, terms, funded_at)?;
        let mut body = s.pending.encode();
        body.extend(sign(owner, &self.owner, OWNER, &hash(OWNER, &[&body]))?);
        Ok((body, s.pending.terms))
    }

    fn check<A: CallAuthenticator, F: FloorChecker>(
        &self,
        home: Lair<A, F>,
        approved: &[u8],
    ) -> Result<Session<A, F>> {
        let mut r = WireReader::new(approved)?;
        let terms = Terms::decode(r.take(Terms::LEN)?).ok_or(WireError::Invalid("terms"))?;
        let s = self.stage(home, terms, r.u64()?)?;
        let body = s.pending.encode();
        require(
            approved.len() == body.len() + MLDSA44_SIG_LEN
                && approved.starts_with(&body)
                && mldsa44_verify(
                    &self.owner,
                    &hash(OWNER, &[&body]),
                    OWNER,
                    &approved[body.len()..],
                ),
            "original handle and owner approval",
        )?;
        Ok(s)
    }

    /// Verify the wallet order and reconstruct the only acceptable opening
    /// before signing the reservation transaction.
    pub fn opening<A: CallAuthenticator, F: FloorChecker>(
        &self,
        home: Lair<A, F>,
        approved: &[u8],
    ) -> Result<(Terms, Vec<u8>)> {
        let s = self.check(home, approved)?;
        let mut bytes = vec![0; s.reservation.space()];
        s.reservation
            .pack(&mut bytes)
            .ok_or(WireError::Invalid("opening"))?;
        Ok((s.pending.terms, bytes))
    }

    /// Reserve this dedicated Lair slot before the maker submits its bank
    /// transaction. A second correctly signed order is still a different job.
    /// A slot with an uncertain payment stays assigned.
    pub fn reserve_callback<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        home: Lair<A, F>,
        approved: &[u8],
    ) -> Result<(Terms, Vec<u8>)> {
        let opening = self.opening(home, approved)?;
        let (guard, slot) = self.latch_domain()?;
        archive::commit(&guard, dir, hash(OWNER, &[&slot]), approved)?;
        Ok(opening)
    }

    fn original(&self, dir: &Path) -> Result<(Id, Vec<u8>)> {
        let (guard, slot) = self.latch_domain()?;
        let id = archive::head(&guard, dir, hash(OWNER, &[&slot]))?
            .ok_or(WireError::Invalid("no reserved callback"))?;
        Ok((id, archive::read(dir, id)?))
    }

    /// Authenticate the exact bank opening only after checking the
    /// deployment, PDA and locked amount on the authoritative bank.
    pub fn fund<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        home: Lair<A, F>,
        approved: &[u8],
        account: &[u8],
        bank: &dyn WormholeSigner,
    ) -> Result<Pin> {
        let (id, original) = self.original(dir)?;
        require(original == approved, "another order owns this slot")?;
        let (terms, expected) = self.opening(home, approved)?;
        require(expected == account, "wrong bank opening")?;
        let portal = self.portal()?;
        let funding = slot(&terms);
        if let Some(admission) = archive::head(&portal, dir, funding)? {
            return self.lookup(dir, id, Pin { funding, admission });
        }
        let funded = sign(bank, &self.bank, FUND, &id)?;
        let admission = archive::commit(&portal, dir, funding, &[id.as_slice(), &funded].concat())?;
        Ok(Pin { funding, admission })
    }

    fn lookup(&self, dir: &Path, id: Id, pin: Pin) -> Result<Pin> {
        let bytes = archive::read(dir, pin.admission)?;
        require(
            bytes.len() == 32 + MLDSA44_SIG_LEN
                && bytes[..32] == id
                && mldsa44_verify(&self.bank, &id, FUND, &bytes[32..]),
            "different funded request",
        )?;
        Ok(pin)
    }

    pub fn find<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        home: Lair<A, F>,
        approved: &[u8],
    ) -> Result<Pin> {
        let (id, original) = self.original(dir)?;
        require(original == approved, "different approved request")?;
        let s = self.check(home, approved)?;
        let funding = slot(&s.pending.terms);
        let admission = archive::head(&s.portal, dir, funding)?
            .ok_or(WireError::Invalid("no funding decision"))?;
        self.lookup(dir, id, Pin { funding, admission })
    }

    fn load<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
    ) -> Result<Session<A, F>> {
        let (id, approved) = self.original(dir)?;
        self.lookup(dir, id, pin)?;
        let s = self.check(home, &approved)?;
        require(
            slot(&s.pending.terms) == pin.funding
                && archive::head(&s.portal, dir, pin.funding)? == Some(pin.admission),
            "funding guard",
        )?;
        Ok(s)
    }

    /// The bank adapter signs only after re-reading the settled PDA and
    /// checking its owner, address and actual payment in the same bank.
    pub fn acknowledge(
        &self,
        pin: Pin,
        terminal: &[u8],
        bank: &dyn WormholeSigner,
    ) -> Result<Signature> {
        sign(
            bank,
            &self.bank,
            PAID,
            &hash(PAID, &[&pin.admission, terminal]),
        )
    }

    pub fn certify_tip(
        &self,
        checkpoint: &[u8; 92],
        authority: &dyn WormholeSigner,
    ) -> Result<Signature> {
        sign(
            authority,
            &self.finalizer,
            FINAL,
            &hash(FINAL, &[&self.lane.spine_scope, checkpoint]),
        )
    }
}

fn slot(t: &Terms) -> Id {
    hash(FUND, &[&t.origin_chain_scope, &t.origin_nullifier])
}

// A cold verifier may replay only the two original messages. It never
// receives the executor secret or authority to sign another frame.
struct Saved<'a> {
    key: &'a Key,
    frame: Signature,
    latch: Signature,
}

impl WormholeSigner for Saved<'_> {
    fn public_key(&self) -> Key {
        *self.key
    }
    fn sign(&self, msg: &[u8], ctx: &[u8]) -> std::result::Result<Signature, CapTpError> {
        let sig = if ctx == FRAME {
            &self.frame
        } else if ctx == BELT_LATCH_MLDSA_CTX {
            &self.latch
        } else {
            return Err(CapTpError::SigningFailed);
        };
        mldsa44_verify(self.key, msg, ctx, sig)
            .then_some(*sig)
            .ok_or(CapTpError::SigningFailed)
    }
}

impl<A: CallAuthenticator, F: FloorChecker> Session<A, F> {
    fn reattach(&mut self, policy: &Policy, pin: Pin, era: u64) -> Result<AsyncPowercallHandle> {
        let old = self.pending.handle;
        require(era >= policy.start, "clock regression")?;
        if era == policy.start {
            return Ok(old);
        }
        let refunds = self.portal.advance_era(era).map_err(WireError::nested)?;
        self.home.tick_era(era, &MembraneRegistry::new());
        if era < old.expiry_era {
            return Ok(old);
        }
        // A callback timeout is unrelated to the chain's refund decision.
        require(
            self.home
                .soons
                .get(old.soon_id)
                .is_some_and(|r| r.is_broken())
                && refunds.iter().all(|r| r.refunded_amount == 0),
            "unexpected local refund",
        )?;
        let mut q = self.pending.request.clone();
        q.method_tag = keccak256(b"LSOLEVM1/reattach");
        q.payload = pin.admission.to_vec();
        q.expiry_era = era
            .checked_add(old.expiry_era - policy.start)
            .ok_or(WireError::Invalid("expiry"))?;
        let new = self
            .portal
            .powercall_send_async(q)
            .map_err(WireError::nested)?;
        policy.attach(&mut self.home, &new, era)?;
        Ok(new)
    }

    fn plan(&mut self, p: &Policy, pin: Pin, era: u64, fill: &Evidence) -> Result<Plan> {
        let t = self.pending.terms;
        let checkpoint =
            Checkpoint::decode(&fill.checkpoint).ok_or(WireError::Invalid("checkpoint"))?;
        require(
            checkpoint.code_hash == p.code_hash
                && checkpoint.chain_id == p.lane.chain_id
                && checkpoint.vault == p.lane.vault
                && mldsa44_verify(
                    &p.finalizer,
                    &hash(FINAL, &[&p.lane.spine_scope, &fill.checkpoint]),
                    FINAL,
                    &fill.certificate,
                ),
            "checkpoint authority",
        )?;
        let (checkpoint, witness) = fill.target(p.lane.spine_scope, checkpoint)?;
        let active = self.reattach(p, pin, era)?;
        if fill.absence {
            let empty = evidence::verify_empty(&checkpoint, witness).map_err(WireError::nested)?;
            require(
                empty.order[220..] == t.encode() && empty.order[156..188] == p.lane.spine_scope,
                "absence for another order",
            )?;
            let observation = [
                dreggference_wire::solana_fill::origin::ABSENCE_TAG.as_slice(),
                &p.lane.spine_scope,
                &empty.intent_id,
                &empty.checkpoint,
            ]
            .concat();
            self.reservation
                .refund(empty.timestamp, p.maker, Some(&observation))
                .ok_or(WireError::Invalid("native refund"))?;
            let mut terminal = vec![0; self.reservation.space()];
            self.reservation
                .pack(&mut terminal)
                .ok_or(WireError::Invalid("refund image"))?;
            return Ok(Plan {
                terminal,
                destination_root: None,
                account: p.maker,
                amount: u64::try_from(t.sell_amount).map_err(WireError::nested)?,
                callback: active,
            });
        }
        let verified = evidence::verify(&checkpoint, witness).map_err(WireError::nested)?;
        // The target authenticates scopes and nonce. The Spine is a local
        // routing choice and must be compared independently as well.
        require(
            verified.legacy[220..596] == t.encode()
                && verified.fill.claim.spine_scope == p.lane.spine_scope,
            "valid fill for another order",
        )?;
        let record = verified
            .record()
            .ok_or(WireError::Invalid("strict claim"))?;
        let mut open = verified.fill;
        let proof = [open.claim.fill_timestamp.to_be_bytes(), 0u64.to_be_bytes()].concat();
        // The strict adapter emits a singleton outbox only after verifying
        // insertion, the full payout, the frontier and immediately published root.
        open.claim.outbox_root = open.leaf_hash();
        self.source
            .finalized_outbox_roots
            .insert(open.claim.outbox_root);
        let payout = self
            .source
            .settle_open_solana_origin_and_apply(
                p.lane.scope(),
                &p.order,
                &t,
                &open,
                0,
                &[],
                |pay| {
                    self.reservation
                        .claim(pay.account, &proof, &record)
                        .ok_or(dreggference_wire::interchain::InterchainError::InvalidMerkleProof)
                },
            )
            .map_err(WireError::nested)?;
        require(
            self.reservation.status == self.source.escrows[&t.intent_id()].1,
            "origin verdict",
        )?;
        let mut terminal = vec![0; self.reservation.space()];
        self.reservation
            .pack_with_frontier(&mut terminal, &verified.frontier)
            .ok_or(WireError::Invalid("terminal frontier"))?;
        Ok(Plan {
            terminal,
            destination_root: Some(verified.committed_root),
            account: payout.account,
            amount: payout.amount,
            callback: active,
        })
    }

    fn apply(
        &mut self,
        p: &Policy,
        pin: Pin,
        era: u64,
        confirmed: &Confirmed,
        signer: &dyn WormholeSigner,
    ) -> Result<(Outcome, Signature, Signature)> {
        let plan = self.plan(p, pin, era, &confirmed.proof)?;
        require(
            mldsa44_verify(
                &p.bank,
                &hash(PAID, &[&pin.admission, &plan.terminal]),
                PAID,
                &confirmed.bank_receipt,
            ),
            "unconfirmed origin credit",
        )?;
        let t = self.pending.terms;
        let active = plan.callback;
        let result = hash(
            b"LSOLEVM1/result",
            &[
                &pin.admission,
                &t.intent_id(),
                &confirmed.proof.checkpoint,
                &plan.terminal,
                &plan.destination_root.unwrap_or_default(),
                &active.request_port_commit48,
            ],
        );
        let words = std::array::from_fn(|i| {
            u64::from_le_bytes(result[8 * i..8 * i + 8].try_into().unwrap())
        });
        let rec = self
            .home
            .soons
            .get(active.soon_id)
            .ok_or(WireError::Invalid("lost callback"))?;
        let value = self
            .home
            .soons
            .resolve_staged(
                active.soon_id,
                &rec.header.clone(),
                &[],
                &MembraneRegistry::new(),
                era,
                if confirmed.proof.absence {
                    super::interchain::REFUNDED_TO_MAKER
                } else {
                    super::interchain::SETTLED_TO_SOLVER
                },
                words,
                None,
                &SoonResolutionWitness {
                    causal_ancestor_commit48: Some(active.request_port_commit48),
                    ..Default::default()
                },
                |_, payload_words| {
                    Ok(ZoleanBusWitness {
                        direction: BusPortDir::Export,
                        schema: u64::from_le_bytes(*b"LSOLPAY1"),
                        payload_words,
                        salt: p.salt,
                    }
                    .to_public())
                },
            )
            .map_err(WireError::nested)?;
        let response = value.resolved_port.commit;
        // The origin has already paid. A local refund or payout would duplicate it.
        self.portal
            .fulfill_powercall(active.soon_id, 0, response, |id, bus, out, n| {
                id == active.soon_id
                    && bus == &active.request_port_commit48
                    && out == &response
                    && n == 0
            })
            .map_err(WireError::nested)?;
        let frame = AnchorcallFrame {
            vk_kernel: p.kernel,
            read_roots: self.portal.current_read_roots(),
            burn_nullifiers: vec![AnchorcallNullifierBurn {
                nullifier: digest50(b"LSOLEVM1/burn", &[&pin.funding]),
                class: NullifierClass::Eternal,
            }],
            emit_commits: AnchorcallEmitCommits {
                commitments: vec![digest50(
                    b"LSOLEVM1/credit",
                    &[&result, &plan.account, &response],
                )],
                da_payload_root: result,
            },
            host_io: AnchorcallHostIo {
                public_ptlc_signal_digest: result,
                ..Default::default()
            },
        };
        let auth = sign(signer, &p.executor, FRAME, &frame.statement_digest())?;
        let (eternal, mortal) = self
            .portal
            .prepare_burn_witnesses(&frame.burn_nullifiers)
            .map_err(WireError::nested)?;
        let (receipt, latch) = self
            .home
            .dispatch_anchorcall(
                &mut self.portal,
                &frame,
                eternal.as_ref(),
                &mortal,
                |vk, msg| vk == &p.kernel && mldsa44_verify(&p.executor, msg, FRAME, &auth),
                signer,
            )
            .map_err(WireError::nested)?;
        require(latch.verify(&p.executor), "latch signature")?;
        let out = Outcome {
            confirmed: plan,
            intent: t.intent_id(),
            original: self.pending.handle,
            response,
            receipt,
            latch_head: latch.next_head,
        };
        require(
            self.portal.has_ptlc_signal(&result)
                && self.portal.caller_balance(&out.confirmed.account, NATIVE) == 0,
            "observation must not mint",
        )?;
        Ok((out, auth, latch.signature))
    }
}

impl Policy {
    /// Dry run on a reconstructed Lair. A predicted terminal image
    /// is not evidence that the account was paid.
    pub fn plan<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
        era: u64,
        evidence: &Evidence,
    ) -> Result<Plan> {
        let mut s = self.load(dir, pin, home)?;
        require(
            archive::head(&s.portal, dir, pin.admission)?.is_none()
                && self.draft(dir, pin)?.is_none(),
            "already resolved",
        )?;
        s.plan(self, pin, era, evidence)
    }
}
