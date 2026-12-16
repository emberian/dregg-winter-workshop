//! Independent payment segments, a folded suffix, and a local Lair publication.
//! Run with scripts/check-folded-journal. Public fixtures and deterministic seeds.
use dsig_sheetpan::transition::join::prefix::FoldProfile;
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost,
    bushel_host::{
        AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MacKeyring, MetaState,
        OrderingDomain, table_digest,
    },
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    fixed_point_recursion::checkpoint::EndpointJournal,
    lair::Lair,
    sem_vm::{HashSpongeKind, SemVmProgram},
    word_ivc::sem::{EndpointIvc, Invocation},
};
use std::{env, fs, time::Instant};
const PROFILE: FoldProfile = FoldProfile::ThreeStage;
type Root = [u64; 4];
const LANES: usize = 4;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
fn program() -> SemVmProgram {
    SemVmProgram::from_lean_book_bytes(include_bytes!("../tests/sem_payment/payment.sembook"))
        .unwrap()
        .with_hash_kind(HASH)
}
fn root([a, b, c]: [u64; 3]) -> Root {
    HASH.hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29])
}
fn fresh<'a>(key: &'a EndpointIvc<'a>, projected: bool) -> EndpointJournal<'a> {
    if projected {
        return EndpointJournal::projected(key, [7; 32], root([1_000_000, 0, 0])).unwrap();
    }
    EndpointJournal::segmented(key, [7; 32], root([1_000_000, 0, 0]), PROFILE).unwrap()
}
// Independent public arithmetic for the expected checkpoint. Only the
// producer gets the arena. Both alternatives occur in every block.
fn block(
    first: usize,
    issue: bool,
    mut state: [u64; 3],
) -> (
    Vec<(Invocation, Vec<u64>)>,
    Vec<(Invocation, Root)>,
    [u64; 3],
) {
    let mut witness = vec![];
    let mut requested = vec![];
    for i in first..first + LANES {
        let x = 17 + (i as u64 * 3) % 11;
        let y = if i % 3 == 1 { 23 } else { 0 };
        let op = Invocation {
            entry: usize::from(y > 0),
            args: [x, y],
        };
        let [a, b, c] = state;
        if issue {
            witness.push((op, vec![a, b, c, 0, 17, 19, 23, 29]));
        }
        let fees = 1 + u64::from(y > 0);
        state = [a - x - y - fees, b + x + y, c + fees];
        requested.push((op, root(state)));
    }
    (witness, requested, state)
}
struct NoUpgrades;
impl FloorChecker for NoUpgrades {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}
fn main() {
    let projected = env::args().nth(1).is_some_and(|s| s == "--project");
    let action = env::args().nth(if projected { 2 } else { 1 }).unwrap();
    let program = program();
    let key = EndpointIvc::register(&program, &[0, 1], LANES).unwrap();
    let mut journal = fresh(&key, projected);
    let (genesis, _) = journal.frontiers().unwrap();
    let mut requests = vec![];
    let mut state = [1_000_000, 0, 0];
    let issuing = match action.as_str() {
        "first" => Some(0),
        "second" => Some(1),
        "third" | "detached" => Some(2),
        _ => None,
    };
    let mut arenas = vec![];
    for n in 0..3 {
        let (w, r, next) = block(n * LANES, issuing == Some(n), state);
        requests.extend(r);
        arenas.extend(w);
        state = next;
    }
    let start_cursor = key.extend(genesis, &requests[..LANES]).unwrap();
    let start = Instant::now();
    match action.as_str() {
        "first" | "second" | "third" | "detached" => {
            let n = issuing.unwrap() * LANES;
            let mut cursor = key.extend(genesis, &requests[..n]).unwrap();
            if action == "detached" {
                cursor.history[1] ^= 1;
            }
            let (end, frame) = key
                .append(cursor, None, &arenas, [n as u8 + 1; 32])
                .unwrap();
            assert_eq!(end, key.extend(cursor, &requests[n..n + LANES]).unwrap());
            fs::write(&action, &frame).unwrap();
            println!("{action} {} bytes {:?}", frame.len(), start.elapsed());
        }
        "join" => {
            let (tip, proof) = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap()
                .prove(
                    &[
                        key.unframe(&fs::read("second").unwrap()).unwrap(),
                        key.unframe(&fs::read("third").unwrap()).unwrap(),
                    ],
                    [31; 32],
                )
                .unwrap();
            fs::write("bridge", &proof).unwrap();
            fs::write(
                "tip",
                tip.into_iter()
                    .flat_map(u64::to_le_bytes)
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            println!("bridge {} bytes {:?}", proof.len(), start.elapsed());
        }
        "checkpoint" => {
            let u = journal
                .verify_extension(&requests[..LANES], &fs::read("first").unwrap())
                .unwrap();
            journal.advance(&u).unwrap();
            assert_eq!(journal.frontiers().unwrap().1, start_cursor);
            fs::write("image", journal.checkpoint()).unwrap();
            fs::write("pin", journal.pin()).unwrap();
        }
        "fold" => {
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let tip = fs::read("tip").unwrap();
            let tip = core::array::from_fn(|i| {
                u64::from_le_bytes(tip[i * 8..i * 8 + 8].try_into().unwrap())
            });
            let folded = graph
                .fold_join(tip, &fs::read("bridge").unwrap(), [43; 32])
                .unwrap();
            fs::write("folded", &folded).unwrap();
            println!("folded {} bytes {:?}", folded.len(), start.elapsed());
        }
        "project" if projected => {
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let tip: [u8; 32] = fs::read("tip").unwrap().try_into().unwrap();
            let tip = core::array::from_fn(|i| {
                u64::from_le_bytes(tip[i * 8..i * 8 + 8].try_into().unwrap())
            });
            let projected = graph.register_projected().unwrap();
            let packet = projected
                .prove(tip, &fs::read("folded").unwrap(), [79; 32])
                .unwrap();
            fs::write("projected", &packet).unwrap();
            println!(
                "projected {} bytes {:?}, public query {} bytes",
                packet.len(),
                start.elapsed(),
                projected.query_bytes()
            );
        }
        "reject-detached" => {
            let mut wrong = key.extend(genesis, &requests[..2 * LANES]).unwrap();
            wrong.history[1] ^= 1;
            let tip = key
                .extend(wrong, &requests[2 * LANES..])
                .unwrap()
                .commitment();
            let packet = fs::read(if projected { "projected" } else { "folded" }).unwrap();
            let graph = key
                .segment_join(start_cursor, [LANES as u64; 2], PROFILE)
                .unwrap();
            let err = if projected {
                graph.register_projected().unwrap().verify(tip, &packet)
            } else {
                graph.verify_folded(tip, &packet)
            }
            .unwrap_err();
            assert!(matches!(err, dsig_sheetpan::StepError::Verifier(_)));
            println!(
                "refused disconnected segment with its actual tip {} bytes {err:?}",
                packet.len()
            );
        }
        "anchor" => {
            let image = fs::read("image").unwrap();
            let pin: [u8; 32] = fs::read("pin").unwrap().try_into().unwrap();
            let mut journal = journal.resume(&image, pin).unwrap();
            let bytes = fs::read(if projected { "projected" } else { "folded" }).unwrap();
            let steps = &requests[LANES..];
            let update = journal
                .verify_folded_extension(steps, LANES, &bytes)
                .unwrap();
            println!(
                "cold suffix {} bytes {:?}, count {}",
                bytes.len(),
                start.elapsed(),
                update.head().count()
            );
            let end = key.extend(genesis, &requests).unwrap();
            assert_eq!(update.state(), end.root);
            assert_eq!(update.head().digest(), end.history);
            assert_eq!(update.head().count() as usize, requests.len());
            let check =
                |s: &[(Invocation, Root)], n, b: &[u8]| journal.verify_folded_extension(s, n, b);
            let mut wrong = steps.to_vec();
            wrong[0].1[0] ^= 1;
            assert!(check(&wrong, LANES, &bytes).is_err());
            assert!(check(steps, LANES - 1, &bytes).is_err());
            let other = EndpointJournal::segmented(
                &key,
                [7; 32],
                root([1_000_000, 0, 0]),
                FoldProfile::Compact,
            )
            .unwrap();
            assert_ne!(other.registration(), journal.registration());
            assert!(other.resume(&image, pin).is_err());
            let mut strict =
                EndpointJournal::inductive(&key, [7; 32], root([1_000_000, 0, 0])).unwrap();
            assert!(
                strict
                    .verify_folded_extension(steps, LANES, &bytes)
                    .is_err()
            );
            assert!(strict.advance(&update).is_err());
            let other = fresh(&key, !projected);
            assert_ne!(other.registration(), journal.registration());
            assert!(other.resume(&image, pin).is_err());
            let mut altered = bytes.clone();
            altered[8] ^= 1;
            assert!(check(steps, LANES, &altered).is_err());
            assert!(
                fresh(&key, projected)
                    .verify_folded_extension(steps, LANES, &bytes)
                    .is_err()
            );
            assert_eq!(journal.pin(), pin);

            let signer = MlDsa44VatSigner::from_seed([16; 32]);
            let host = BushelHost::new(
                MacKeyring::new(),
                NoUpgrades,
                MetaState {
                    vk: table_digest(&[]),
                    floor_spec: [0; 50],
                    controller: 1,
                    default_domain: Some(OrderingDomain::LocalPeer),
                    min_conservation_grade: CertGrade::ImmediateZk,
                    transfer_hook: None,
                    method_table: Vec::new(),
                    layout: [1; 50],
                    layout_epoch: 0,
                    ratchet_min_drop: None,
                    current_measure: 0,
                },
                AnchorView {
                    root_era: 10,
                    now_era: 10,
                },
            );
            let mut home = Lair::new(42, 1, signer.public_key(), host);
            let kernel = home.journal_kernel(&journal);
            let mut portal = AnchorPortalHost::new(kernel, 16, 16, true).unwrap();
            let pk = signer.public_key();
            let observe = panzk_zkvm::lair::journal::JournalObservation {
                kernel,
                lair_id: 42,
                signer: &pk,
                next_seq: home.latch.next_seq(),
                latch_head: home.latch.head(),
                before: portal.current_read_roots(),
            };
            let (receipt, entry) = home
                .anchor_journal(&mut portal, &mut journal, &update, &signer)
                .unwrap();
            assert_eq!(receipt.eternal_burned, 1);
            assert!(observe.confirms(pin, journal.pin(), portal.current_read_roots(), &entry));
            assert!(
                home.anchor_journal(&mut portal, &mut journal, &update, &signer)
                    .is_err()
            );
            let mut stale = fresh(&key, projected).resume(&image, pin).unwrap();
            assert!(
                home.anchor_journal(&mut portal, &mut stale, &update, &signer)
                    .is_err()
            );
            assert_eq!(stale.pin(), pin);
            assert_eq!(home.latch.next_seq(), 1);
            assert_eq!(
                fresh(&key, projected)
                    .resume(&journal.checkpoint(), journal.pin())
                    .unwrap()
                    .frontiers()
                    .unwrap()
                    .1,
                end
            );
            println!("confirmed one local Anchorcall, stale pin and restored replay refused");
        }
        _ => panic!("unknown role"),
    }
}
