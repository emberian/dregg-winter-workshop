//! Exercise the actual resident client framing and pre-prompt authentication.
use super::*;
use dreggference_sdk::dreggfi_router::{ChainDomain, ChainShieldedPool};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use std::{io::Read, os::unix::net::UnixListener, time::Duration};

pub(super) fn order(
    dir: &std::path::Path,
    buyer: [u8; 32],
) -> (
    ReservationRequest,
    LiveLease,
    LiveLease,
    dreggference_sdk::provider_market::Acceptance,
) {
    let mut pool = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: [3; 32],
        },
        12,
    )
    .unwrap();
    let scope = pool.pool_scope();
    let terms =
        Pool5PayWordChannelTerms::open_from_seed(&[31; 32], 2, 3, 500, [41; 32], buyer).unwrap();
    let secret = [43; 32];
    let salt = [44; 24];
    // Use the real local ledger deposit and admission checks; the socket
    // peer cannot manufacture funding by naming an opening.
    let note = terms.channel_note(quote(), 6, &secret, salt);
    let leaf = note.commitment();
    let (index, _) = pool.deposit_note(note).unwrap();
    let lease =
        LiveLease::admit_local(&pool, scope, quote(), index.into(), terms, secret, salt, 20).unwrap();
    let server_lease =
        LiveLease::admit_local(&pool, scope, quote(), index.into(), terms, secret, salt, 20).unwrap();
    let key = ReceiptPqKey::from_xi(&[61; 32]);
    let request = Request {
        id: access::create(dir).unwrap(),
        model_plan: [46; 32],
        policy: [47; 32],
        scope,
        asset: quote(),
        buyer,
        deadline: 500,
    };
    let offer = Offer {
        request,
        payee: [41; 32],
        unit_price: 3,
        capacity: 2,
        ready_at: 20,
        slots_per_tick: 1,
    }
    .sign(
            dreggference_node::market_authority::workshop_standing(
                [5; 32],
                dreggference_node::market_authority::local_endpoint("/operator.sock").unwrap(),
            ),
            *key.pk(),
            |m, c| key.sign_message(m, c),
        )
    .unwrap();
    let plan = Market::default()
        .award(
            &request,
            &BuyerPolicy {
                ticks: 2,
                cap: 6,
                max_price: 3,
                incumbent: None,
                switch_cost: 0,
            },
            &[WorkerPin {
                key_hash: key.pk_hash(),
                payee: [41; 32],
            }],
            std::slice::from_ref(&offer),
            20,
        )
        .unwrap();
    let reservation = ReservationRequest::new(
        &plan,
        0,
        Reservation {
            operator: [48; 32],
            offer: &offer,
            terms,
            leaf,
            activate_before: 21,
        },
    )
    .unwrap();
    let digest = plan
        .reservation_digest(0, &reservation.reservation(), 20)
        .unwrap();
    let acceptance = key.sign_message(&digest, RESERVATION_DOMAIN).unwrap();
    (reservation, lease, server_lease, acceptance)
}

#[test]
fn resident_authentication_gates_prompt_bytes() {
    for valid_signature in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let (reservation, lease, server_lease, acceptance) =
            order(&dir.path().join("job"), [42; 32]);
        let request = reservation.plan.request;
        let challenge =
            SessionChallenge::for_lease(&reservation, &acceptance, &lease, 20, 20, [49; 32])
                .unwrap();
        let socket = dir.path().join("service.sock");
        let listener = UnixListener::bind(&socket).unwrap();
        let retained = reservation.clone();
        let peer = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            let (tag, start) =
                transport::recv(&mut stream, ReservationRequest::MAX_LEN + 141).unwrap();
            assert_eq!(tag, 3);
            let name_len = usize::from(start[40]);
            assert_eq!(&start[41..41 + name_len], b"job");
            assert_eq!(
                &start[41 + name_len..],
                retained.to_bytes().unwrap().as_slice()
            );
            let reconstructed = SessionChallenge::from_wire(
                &start[..40],
                &retained,
                &acceptance,
                &server_lease,
                20,
                20,
            )
            .unwrap();
            let key = ReceiptPqKey::from_xi(&[61; 32]);
            let mut signature = reconstructed.answer(&key).unwrap().to_bytes().to_vec();
            if !valid_signature {
                signature[0] ^= 1;
            }
            transport::send(&mut stream, 3, &signature).unwrap();
            if valid_signature {
                access::authorize(&mut stream, &retained, reconstructed.digest()).unwrap();
                let (tag, job) = transport::recv(&mut stream, 64).unwrap();
                assert_eq!(tag, 4);
                let expected: Vec<_> = [65536u32, 17, 29, 31]
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect();
                assert_eq!(job, expected);
                transport::send(&mut stream, 4, &[]).unwrap();
            } else {
                // Reading the raw stream (not just rejecting a malformed
                // prompt frame) proves that zero further bytes were sent.
                let mut after_signature = Vec::new();
                stream.read_to_end(&mut after_signature).unwrap();
                assert!(after_signature.is_empty());
            }
        });
        let result = resident::start(
            &socket,
            &dir.path().join("job"),
            &reservation,
            challenge,
            &lease,
            &[17, 29, 31],
            65536,
        );
        if valid_signature {
            let (_remote, verified) = result.unwrap();
            verified
                .check_lease(&lease, request.model_plan, 20)
                .unwrap();
        } else {
            assert!(result.is_err());
        }
        peer.join().unwrap();
    }
}
