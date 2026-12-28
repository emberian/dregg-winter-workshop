// SPDX-License-Identifier: AGPL-3.0-or-later
//! A synthesized pqtlsn session with a public profile, to run the receiver of web names on
//! (`panzk_zkvm::solana_squared::step::closing::directory::web`). Shared by `tests/web_attested_child.rs` and the recorders of the shapes.

#![allow(dead_code)]

pub use panzk_zkvm::solana_squared::step::closing::directory::web::*;

use dsig_field::keccak::Digest as D50;
use panzk_zktls::aead::chacha20_poly1305_encrypt;
use panzk_zktls::key_schedule::{record_nonce, traffic_key_and_iv};
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::digest::server_id;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::{ENGINE_AUTHENTICATED, Release, Shared, Statement};
use panzk_zktls::pqtlsn_receipt::{self as tls, PqtlsnKeccak, SeatSignature};
use panzk_zkvm::witnessed_call::{Direction, secret_commitment};

/// 2026-12-27T00:00:00Z.
pub const TIME: u64 = 1_798_329_600;
/// SHA-256 of the server certificate's SubjectPublicKeyInfo, as the seats read it off the chain.
pub const SPKI: [u8; 32] = [0xC3; 32];
/// Where the recorder writes the child's shape, under `artifacts/sem_vm/verifier/`.
pub const SHAPE: &str = "directory_web_child";

// A synthesized session.

fn seal(secret: &[u8; 32], pieces: &[(&[u8], u8)]) -> Vec<Vec<u8>> {
    let (key, iv) = traffic_key_and_iv(secret);
    pieces
        .iter()
        .enumerate()
        .map(|(seq, (body, content_type))| {
            let mut inner = body.to_vec();
            inner.push(*content_type);
            let total_len = (inner.len() + 16) as u16;
            let hdr = [23u8, 3, 3, (total_len >> 8) as u8, total_len as u8];
            let (ct, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq as u64), &hdr, &inner);
            [&hdr[..], &ct[..], &tag[..]].concat()
        })
        .collect()
}

/// A recorded pqtlsn statement, for its session id, split and binding bytes.
fn recorded() -> Shared {
    let bytes = include_bytes!("../../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pqtlsn");
    let pins = include_str!("../../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pins.hex")
        .lines()
        .map(|s| core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()))
        .collect::<Vec<[u8; 32]>>();
    let v = tls::verify_receipt(bytes, &pins).unwrap();
    tls::read_shared_statement(&v.statement_bytes).unwrap()
}

pub struct Session {
    pub statement: Vec<u8>,
    pub secret: [u8; 32],
    pub records: Vec<Vec<u8>>,
}

/// One session with `host`: the public request `request` (as its template only), a `200` whose
/// body is `body` ended by `close_notify`, and the relayed statement the seats sign of it.
pub fn session(base: &Shared, pins: &[[u8; 32]], host: &str, request: &[u8], body: &str, time_unix: u64) -> Session {
    let secret = [0x52u8; 32];
    let response = format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{}", body.len(), body);
    let records = seal(&secret, &[(response.as_bytes(), 23), (&[1u8, 0u8][..], 21)]);
    let mut st = *base;
    assert_eq!(st.engine, ENGINE_AUTHENTICATED);
    st.seats = pins.len() as u8;
    st.threshold = 2;
    st.core.group = 0x11EC;
    st.core.time_unix = time_unix;
    st.core.context = [0x57; 32];
    st.core.server_id = server_id(&PqtlsnKeccak, host.as_bytes(), &SPKI).unwrap();
    st.core.seat_keys = tls::seat_pins_digest(pins);
    // The one request, with no private range: `u32 len ‖ text ‖ u32 0` under the template domain.
    let mut encoded = (request.len() as u32).to_be_bytes().to_vec();
    encoded.extend_from_slice(request);
    encoded.extend_from_slice(&[0; 4]);
    st.core.template = dsig_field::keccak::keccak256(&[&b"pqtlsn/request-template"[..], &encoded[..]].concat());
    st.core.sats_commit = secret_commitment(Direction::Response, &secret);
    st.release = Release::Relayed { resp_commit: tls::response_commitment(&st.core.sid, &records).unwrap() };
    let statement = Statement::Shared(st).to_bytes().as_bytes().to_vec();
    Session { statement, secret, records }
}

pub struct World {
    pub keys: Vec<(Vec<u8>, dsig_mldsa::MlDsaSigningKey)>,
    pub pins: Vec<[u8; 32]>,
    pub base: Shared,
    pub stmt: D50,
    pub tag: D50,
    pub pinned: Pinned,
}

pub fn world() -> World {
    let keys: Vec<_> = (21..24u8).map(|b| tls::seat_key_pair(&[b; 32])).collect();
    let pins = keys.iter().map(|(pk, _)| tls::seat_key_digest(pk)).collect();
    let pinned = Pinned {
        edit_pin: [11; 4],
        gate_pin: [12; 4],
        studio_pin: [13; 4],
        web_pin: [14; 4],
        cred_shape: [15; 4],
        directory: [[21; 4], [22; 4], [23; 4], [24, 25, 26, 0], [27; 4]],
    };
    World { keys, pins, base: recorded(), stmt: [0x4d; 50], tag: [0x7a; 50], pinned }
}

impl World {
    pub fn policy(&self) -> Policy {
        Policy { pins: self.pins.clone(), threshold: 2, earliest: TIME - 3600, latest: TIME + 3600 }
    }

    pub fn sign(&self, seat: usize, s: &Session) -> SeatSignature {
        tls::seat_sign(seat, &self.keys[seat].0, &self.keys[seat].1, &s.statement).unwrap()
    }

    /// The profile of `handle` at github.com showing the challenge of the world's statement.
    pub fn github(&self, handle: &str) -> Session {
        self.github_under(&self.pins, handle)
    }

    pub fn github_under(&self, pins: &[[u8; 32]], handle: &str) -> Session {
        let (host, path, _) = endpoint("github.com", handle);
        let request = profile_get(&host, &path);
        let body = format!(
            "{{\"login\":\"{handle}\",\"id\":583231,\"bio\":\"{}\",\"public_repos\":8}}",
            web_challenge(&self.stmt)
        );
        session(&self.base, pins, &host, request.as_bytes(), &body, TIME)
    }

    pub fn witness<'a>(&'a self, handle: &'a str, s: &'a Session, signed_pins: &'a [[u8; 32]], sigs: &'a [SeatSignature]) -> Witness<'a> {
        Witness {
            origin: "github.com",
            handle,
            stmt: self.stmt,
            tag: self.tag,
            spki: SPKI,
            statement: &s.statement,
            signed_pins,
            signatures: sigs,
            withheld: &[],
            secret: &s.secret,
            records: &s.records,
        }
    }
}
