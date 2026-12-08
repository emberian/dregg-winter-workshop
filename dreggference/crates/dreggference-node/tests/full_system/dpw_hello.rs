// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A `DPW1` peer that completes `DPW_MSG_HELLO` with a real Ed448 key and ML-DSA-44 receipt key,
//! then answers every later frame with `DPW_MSG_ERROR` and records its type. A client entry point
//! that must refuse before talking to the worker is checked by the recorded list staying empty.

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::mpsc::{channel, Receiver};

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::dpw_packed_gpu::{DPW_MSG_ERROR, DPW_MSG_HELLO, DPW_MSG_OK, DPW_WIRE_MAGIC};
use dreggference_node::receipt_pq::ReceiptPqKey;

pub struct HelloPeer {
    pub addr: SocketAddr,
    pub ed448_pk: [u8; 57],
    pub mldsa44_pk_hash: [u8; 32],
    /// Types of the frames received after HELLO, in order.
    pub after_hello: Receiver<u32>,
}

fn write_frame(w: &mut TcpStream, msg_type: u32, payload: &[u8]) -> std::io::Result<()> {
    let mut hdr = [0u8; 16];
    hdr[0..4].copy_from_slice(&DPW_WIRE_MAGIC.to_le_bytes());
    hdr[4..8].copy_from_slice(&msg_type.to_le_bytes());
    hdr[8..16].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    w.write_all(&hdr)?;
    w.write_all(payload)?;
    w.flush()
}

fn read_frame(r: &mut TcpStream) -> std::io::Result<(u32, Vec<u8>)> {
    let mut hdr = [0u8; 16];
    r.read_exact(&mut hdr)?;
    let msg_type = u32::from_le_bytes(hdr[4..8].try_into().unwrap());
    let len = u64::from_le_bytes(hdr[8..16].try_into().unwrap()) as usize;
    let mut payload = vec![0u8; len];
    r.read_exact(&mut payload)?;
    Ok((msg_type, payload))
}

fn wire_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

/// Serve one connection as the worker whose Ed448 key derives from `seed`.
pub fn spawn(seed: [u8; 57]) -> HelloPeer {
    let sk = Ed448SigningKey::from_seed(seed);
    let ed448_pk = sk.verifying_key().0;
    let pq = ReceiptPqKey::from_ed448(&sk);
    let mldsa44_pk = *pq.pk();
    let mldsa44_pk_hash = pq.pk_hash();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let (tx, rx) = channel();
    std::thread::spawn(move || {
        let Ok((mut conn, _)) = listener.accept() else { return };
        let Ok((DPW_MSG_HELLO, _)) = read_frame(&mut conn) else { return };
        let mut ok = Vec::new();
        wire_str(&mut ok, "full-system-hello-peer");
        ok.extend_from_slice(&ed448_pk);
        ok.extend_from_slice(&[0u8; 32]);
        ok.extend_from_slice(&mldsa44_pk_hash);
        ok.extend_from_slice(&mldsa44_pk);
        if write_frame(&mut conn, DPW_MSG_OK, &ok).is_err() {
            return;
        }
        while let Ok((msg_type, _)) = read_frame(&mut conn) {
            let _ = tx.send(msg_type);
            let mut err = Vec::new();
            wire_str(&mut err, "hello peer answers nothing after HELLO");
            if write_frame(&mut conn, DPW_MSG_ERROR, &err).is_err() {
                return;
            }
        }
    });
    HelloPeer {
        addr,
        ed448_pk,
        mldsa44_pk_hash,
        after_hello: rx,
    }
}
