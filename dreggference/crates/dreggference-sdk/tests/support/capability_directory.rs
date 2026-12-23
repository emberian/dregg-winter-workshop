//! Two privately named solvers and an independent issuer in one embedded
//! Bushel. Synthetic keys. Only the encrypted challenge and response cross
//! the participant boundary.
use dark_pouw::{
    stream_reinspire::{BsgsPrestagedMasks, BsgsSubringConfig},
    xof::SeedSource,
};
use dregg_onion::hornet::{
    AffineBackwardPacket, AffineSurbMode, AffineSurbState, ClientCircuit, RelayNode, TickDedupSet,
    SURB_E2E_TAG_LEN,
};
use dreggference_sdk::{
    capability_directory::*,
    dreggfi_router::DreggFiClientWallet,
    named_recipient::ContactPin,
    oblivious_naming::{
        pinned_principal, principal_pin, DirectoryRoot, EpochPirClient, EpochPirMirror,
        NamingRecord, NamingScopeMode, ObliviousDirectory, OnlinePirResolution, PetnameBook,
    },
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dreggference_wire::interchain::CrossChainCoReceiptTerms as Terms;
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope};
use panzk_zkvm::{
    bushel_host::{cap_digest, cap_turn_message, AuthGrant, CapTable, CapTurn, GrantScope},
    spined::{SpinedGenesis, SpinedHost, MLDSA44_AUTH_CONTEXT},
};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

/// The issuer's ML-DSA-44 key pair.
fn issuer_keys() -> (Vec<u8>, MlDsaSigningKey) {
    ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[1; 32])
}

/// The service: its issuer is the principal the issuer's key names.
pub fn service() -> SolverService {
    SolverService {
        host_id: [95; 32],
        issuer: pinned_principal(&principal_pin(&issuer_keys().0)),
        target: dregg_authmesh::Target::index(51, 17),
    }
}
const LABELS: [&str; 2] = ["spruce", "willow"];
const SCOPE: [u8; 32] = [61; 32];

pub struct Fixture {
    pub host: SpinedHost,
    pub profiles: [SolverProfile; 2],
    /// The verifying keys the two solvers' names pin, and their principals.
    pub solver_keys: [[u8; MLDSA44_PK_LEN]; 2],
    pub holders: [u64; 2],
    pub root: DirectoryRoot,
    pub book: PetnameBook,
    keys: [MlDsaSigningKey; 3],
    mirror: EpochPirMirror,
    client: EpochPirClient,
    gap: BsgsPrestagedMasks,
    records: BsgsPrestagedMasks,
    relays: [RelayNode; 3],
    circuits: Vec<(ClientCircuit, AffineSurbState)>,
    seen: [TickDedupSet; 3],
    pub spent: std::collections::BTreeSet<[u8; 32]>,
}

fn secret(i: usize) -> [u8; 32] {
    [84 + i as u8; 32]
}
fn solver_sk(i: usize) -> MlDsaSigningKey {
    ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[2 + i as u8; 32]).1
}
fn mode(i: usize) -> NamingScopeMode {
    NamingScopeMode::ScopedSecret {
        secret_salt: [66 + i as u8; 32],
        label: LABELS[i].into(),
    }
}

pub fn contact(i: usize) -> ContactPin<'static> {
    let custody = FaceIdPrfCustody::from_prf_secret(secret(i)).unwrap();
    ContactPin {
        petname: LABELS[i],
        directory_scope: SCOPE,
        dir_id: custody.dir_id(),
        guardian_policy_root: [0; 32],
    }
}

impl Fixture {
    pub fn new(payouts: [[u8; 20]; 2]) -> Self {
        let svc = service();
        let issuer = svc.issuer;
        let mut genesis = SpinedGenesis::new(svc.host_id, issuer);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        let (issuer_pk, issuer_sk) = issuer_keys();
        assert_eq!(genesis.enroll(issuer_pk.try_into().unwrap()), issuer);
        let solver_keys: [[u8; MLDSA44_PK_LEN]; 2] = [2u8, 3].map(|seed| {
            let (pk, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
            pk.try_into().unwrap()
        });
        // A solver is the principal its key names; its name pins the same key.
        let holders = solver_keys.map(|pk| pinned_principal(&principal_pin(&pk)));
        for (pk, id) in solver_keys.iter().zip(holders) {
            assert_eq!(genesis.enroll(*pk), id);
        }
        let keys = [issuer_sk, solver_sk(0), solver_sk(1)];
        let mut host = genesis.build_host().unwrap();
        let edge = |root| AuthGrant {
            holder: issuer,
            ops_mask: 0,
            cap: 0,
            ..AuthGrant::own(root)
        };
        assert!(host.bushel_host_mut().install_cap_genesis(
            CapTable::genesis(&[
                (issuer, 0, AuthGrant::own(issuer)),
                (issuer, 1, edge(holders[0])),
                (issuer, 2, edge(holders[1]))
            ])
            .unwrap()
        ));

        let mut dir = ObliviousDirectory::new(SCOPE, 8, 50).unwrap();
        let mut book = PetnameBook::new();
        let relays = [100, 101, 102].map(RelayNode::new);
        let mut circuits = Vec::new();
        let profiles = [0, 1].map(|i| {
            let circuit = ClientCircuit::setup(&relays, 199, 1, 0, 100).unwrap();
            let profile = SolverProfile {
                service: service(),
                slot: 3,
                payout: payouts[i],
                intro_tick: 7 + i as u64,
            };
            let (surb, state) = circuit.build_affine_surb_envelope(
                AffineSurbMode::SingleMac,
                profile.intro_tick,
                SURB_E2E_TAG_LEN + NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES,
            );
            circuits.push((circuit, state));
            let wallet = DreggFiClientWallet::from_webauthn_prf(secret(i), None)
                .unwrap()
                .descriptor();
            let record = NamingRecord {
                ek_mlkem1024: wallet.ek_1024,
                pk_prf: wallet.pk_prf,
                onion_intro_surb: surb.to_bytes(),
                onion_surb_mode: AffineSurbMode::SingleMac,
                owner_cap_commit: principal_pin(&solver_keys[i]),
                lease_era: 100,
                record_seq: 0,
                solana2: None,
            };
            let name = mode(i);
            let NamingScopeMode::ScopedSecret { secret_salt, label } = &name else {
                unreachable!()
            };
            dir.register_scoped_secret(
                secret_salt,
                label,
                wallet.owner_root,
                &record,
                [70 + i as u8; 32],
            )
            .unwrap();
            book.pin_petname(
                label,
                wallet.owner_root,
                name.derive_name_key().unwrap(),
                None,
                0,
            )
            .unwrap();
            profile
        });
        let root = dir.finalize_epoch(20).unwrap();
        let cfg = BsgsSubringConfig::everyday80();
        let crs = [65; 32];
        let mirror =
            EpochPirMirror::compile_snapshot(&dir, cfg, 3, crs, &SeedSource::OsEntropy).unwrap();
        let client = EpochPirClient::new(cfg, crs, &SeedSource::OsEntropy).unwrap();
        let (gap, records) = mirror.prestage_client(&client).unwrap();
        Self {
            host,
            profiles,
            solver_keys,
            holders,
            root,
            book,
            keys,
            mirror,
            client,
            gap,
            records,
            relays,
            circuits,
            seen: std::array::from_fn(|_| TickDedupSet::with_capacity(8)),
            spent: Default::default(),
        }
    }
    /// Solver `i`'s reply: its named key and `signature`.
    pub fn answer<'a>(&'a self, i: usize, signature: &'a [u8]) -> Reply<'a> {
        Reply {
            key: &self.solver_keys[i],
            signature,
        }
    }
    pub fn turn(&mut self, action: CapTurn) {
        let host = self.host.bushel_host_mut();
        let issuer = service().issuer;
        let seq = host.cap_turn_seq(issuer);
        let tag = ml_dsa_sign_deterministic(
            &self.keys[0],
            &host.signing_message(&cap_turn_message(issuer, seq, &action)),
            MLDSA44_AUTH_CONTEXT,
        )
        .unwrap();
        host.cap_turn(issuer, seq, &action, &tag).unwrap();
    }
    pub fn delegate(&mut self, i: usize) {
        let p = self.profiles[i];
        self.turn(CapTurn::Delegate {
            cap_slot: 0,
            via_slot: 1 + i as u32,
            dst_slot: p.slot,
            child: AuthGrant {
                holder: self.holders[i],
                scope: GrantScope::on(service().target),
                ops_mask: 1 << ENDORSE_ORDER,
                cap: 0,
                expiry_era: 80,
                ..AuthGrant::own(service().issuer)
            },
        });
    }
    pub fn ask(
        &mut self,
        policy: RoutePolicy<'_>,
        i: usize,
        fee: u64,
    ) -> Result<Solicitation, RouteError> {
        policy.solicit(
            self.host.bushel_host(),
            &mut self.book,
            contact(i),
            &mode(i),
            OnlinePirResolution {
                client: &mut self.client,
                mirror: &self.mirror,
                prestaged_gap: &self.gap,
                prestaged_record: &self.records,
                trusted_root: &self.root,
                scoped_public_reader: None,
            },
            self.profiles[i],
            fee,
        )
    }
    // Local packet path. The solver's SURB and its private matching
    // circuit state are independent of its ML-KEM decryption key.
    pub fn deliver(&mut self, i: usize, q: &mut Solicitation) -> Vec<u8> {
        let packet = q.introduce(|id| self.spent.insert(id)).unwrap();
        let wire = packet.to_wire();
        let mut bwd = AffineBackwardPacket::from_wire(AffineSurbMode::SingleMac, &wire).unwrap();
        for (hop, next) in [(2, 101), (1, 100), (0, 0)] {
            assert_eq!(
                self.relays[hop]
                    .process_affine_backward_in_place_dedup(&mut bwd, &mut self.seen[hop])
                    .unwrap(),
                next
            );
        }
        let mut duplicate =
            AffineBackwardPacket::from_wire(AffineSurbMode::SingleMac, &wire).unwrap();
        assert!(self.relays[2]
            .process_affine_backward_in_place_dedup(&mut duplicate, &mut self.seen[2])
            .is_err());
        let (circuit, state) = &self.circuits[i];
        let delivered = circuit.open_affine_surb_reply(state, &bwd).unwrap();
        assert_eq!(delivered, q.encrypted());
        delivered
    }
    pub fn reply(&self, i: usize, wire: &[u8], policy: RoutePolicy<'_>, fee: u64) -> Vec<u8> {
        let p = self.profiles[i];
        let custody = FaceIdPrfCustody::from_prf_secret(secret(i)).unwrap();
        let q = Endorsement::open(
            &custody,
            p,
            self.holders[i],
            wire,
            self.host.bushel_host(),
            policy,
        )
        .unwrap();
        assert_eq!(*q.terms(), policy.offer(fee).unwrap());
        assert_eq!(q.fee(), fee);
        let slot = self
            .host
            .bushel_host()
            .caps()
            .slot(self.holders[i], p.slot)
            .unwrap();
        assert_eq!(cap_digest(slot), q.credential());
        ml_dsa_sign_deterministic(&self.keys[i + 1], &q.message(), MLDSA44_AUTH_CONTEXT).unwrap()
    }
}

fn exercise<T>(
    i: usize,
    terms: &Terms,
    fee: u64,
    now: u64,
    payout: [u8; 20],
    f: impl FnOnce(&ApprovedRoute<'_>) -> T,
) -> T {
    let mut payouts = [[91; 20], [92; 20]];
    payouts[i] = payout;
    let mut fixture = Fixture::new(payouts);
    fixture.delegate(0);
    fixture.delegate(1);
    let policy = RoutePolicy {
        service: service(),
        terms,
        principal: terms.sell_amount.checked_sub(u128::from(fee)).unwrap(),
        timestamp: now,
        era: 20,
    };
    let mut q = fixture.ask(policy, i, fee).unwrap();
    let delivered = fixture.deliver(i, &mut q);
    let tag = fixture.reply(i, &delivered, policy, fee);
    let selected = policy
        .select(
            fixture.host.bushel_host(),
            &fixture.book,
            &fixture.root,
            [(&q, contact(i), Some(fixture.answer(i, &tag)))],
        )
        .unwrap();
    assert_eq!(selected.payout(), payout);
    f(&selected)
}

#[allow(dead_code)]
pub fn with_route<T>(
    terms: &Terms,
    fee: u64,
    now: u64,
    payout: [u8; 20],
    f: impl FnOnce(&ApprovedRoute<'_>) -> T,
) -> T {
    exercise(0, terms, fee, now, payout, f)
}

#[allow(dead_code)]
pub fn with_backup_route<T>(
    terms: &Terms,
    fee: u64,
    now: u64,
    payout: [u8; 20],
    f: impl FnOnce(&ApprovedRoute<'_>) -> T,
) -> T {
    exercise(1, terms, fee, now, payout, f)
}
