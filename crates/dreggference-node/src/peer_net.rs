// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-central-server peer-to-peer HTTP/TCP transport ([`PeerHttpServer`] + [`HttpPeerBus`])
//! for exchanging Ed25519-signed [`CustodyPartialShare`], [`WorkerResultPacket`], and
//! [`ErasureAttestationShare`] artifacts across separate hosts (LAN, Tailscale, or Devnet).
//!
//! Because every artifact carries a strict Ed25519 signature verified against on-chain Solana
//! public keys, peers are completely untrusted relays. Built strictly on `std::net::TcpListener`
//! + `ureq` with zero extra runtime dependencies.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

use crate::crypto::CustodyPartialShare;
use crate::custodian::{
    ErasureAttestationShare, InMemoryShareBus, PeerShareBus, WorkerResultPacket,
};
use crate::NodeError;

const MAX_HTTP_BODY: usize = 256 * 1024;

/// Lightweight HTTP/1.1 server exposing a node's local [`InMemoryShareBus`] to peer custodians
/// and permissionless workers across the network.
pub struct PeerHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl PeerHttpServer {
    /// Bind a TCP listener on `bind_addr` (pass `"127.0.0.1:0"` for an OS-assigned test port)
    /// and serve peer share routes on a background thread.
    pub fn start(bind_addr: &str, local_bus: InMemoryShareBus) -> Result<Self, NodeError> {
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
                        let _ = handle_http_conn(stream, &local_bus);
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(15));
                    }
                    Err(_) => break,
                }
            }
        });

        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn base_url(&self) -> String {
        format!("http://{}", self.addr)
    }

    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for PeerHttpServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn write_http_response(stream: &mut TcpStream, status: &str, body: &[u8]) -> std::io::Result<()> {
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

fn handle_http_conn(mut stream: TcpStream, bus: &InMemoryShareBus) -> std::io::Result<()> {
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut req_line = String::new();
    if reader.read_line(&mut req_line)? == 0 {
        return Ok(());
    }
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("");
    let path = parts.next().unwrap_or("");

    let mut content_len: usize = 0;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    if content_len > MAX_HTTP_BODY {
        return write_http_response(&mut stream, "413 Payload Too Large", br#"{"error":"too large"}"#);
    }
    let mut body = vec![0u8; content_len];
    if content_len > 0 {
        reader.read_exact(&mut body)?;
    }

    match (method, path) {
        ("GET", "/health") => write_http_response(&mut stream, "200 OK", br#"{"status":"ok"}"#),
        ("POST", "/shares") => match serde_json::from_slice::<CustodyPartialShare>(&body) {
            Ok(share) => {
                let _ = bus.publish_share(&share);
                write_http_response(&mut stream, "200 OK", br#"{"ok":true}"#)
            }
            Err(_) => write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad share"}"#),
        },
        ("POST", "/results") => match serde_json::from_slice::<WorkerResultPacket>(&body) {
            Ok(pkt) => {
                let _ = bus.publish_worker_result(&pkt);
                write_http_response(&mut stream, "200 OK", br#"{"ok":true}"#)
            }
            Err(_) => write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad result"}"#),
        },
        ("POST", "/erasure-sigs") => match serde_json::from_slice::<ErasureAttestationShare>(&body) {
            Ok(sig) => {
                let _ = bus.publish_erasure_sig(&sig);
                write_http_response(&mut stream, "200 OK", br#"{"ok":true}"#)
            }
            Err(_) => write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad erasure sig"}"#),
        },
        ("GET", p) if p.starts_with("/shares/") => {
            if let Ok(job_id) = p.trim_start_matches("/shares/").parse::<u64>() {
                let shares = bus.load_shares(job_id).unwrap_or_default();
                let payload = serde_json::to_vec(&shares).unwrap_or_else(|_| b"[]".to_vec());
                write_http_response(&mut stream, "200 OK", &payload)
            } else {
                write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad job_id"}"#)
            }
        }
        ("GET", p) if p.starts_with("/results/") => {
            if let Ok(job_id) = p.trim_start_matches("/results/").parse::<u64>() {
                let pkt = bus.load_worker_result(job_id).unwrap_or(None);
                let payload = serde_json::to_vec(&pkt).unwrap_or_else(|_| b"null".to_vec());
                write_http_response(&mut stream, "200 OK", &payload)
            } else {
                write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad job_id"}"#)
            }
        }
        ("GET", p) if p.starts_with("/erasure-sigs/") => {
            if let Ok(job_id) = p.trim_start_matches("/erasure-sigs/").parse::<u64>() {
                let sigs = bus.load_erasure_sigs(job_id).unwrap_or_default();
                let payload = serde_json::to_vec(&sigs).unwrap_or_else(|_| b"[]".to_vec());
                write_http_response(&mut stream, "200 OK", &payload)
            } else {
                write_http_response(&mut stream, "400 Bad Request", br#"{"error":"bad job_id"}"#)
            }
        }
        _ => write_http_response(&mut stream, "404 Not Found", br#"{"error":"not found"}"#),
    }
}

/// Decentralized HTTP peer-mesh [`PeerShareBus`] combining a node's local [`InMemoryShareBus`]
/// with direct HTTP fan-out/aggregation across any list of peer URLs (`http://host:port`).
#[derive(Clone)]
pub struct HttpPeerBus {
    local: InMemoryShareBus,
    peers: Vec<String>,
    agent: ureq::Agent,
}

impl HttpPeerBus {
    pub fn new(local: InMemoryShareBus, peer_urls: Vec<String>) -> Self {
        let peers = peer_urls
            .into_iter()
            .map(|u| u.trim_end_matches('/').to_string())
            .filter(|u| !u.is_empty())
            .collect();
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(3))
            .timeout_read(Duration::from_secs(5))
            .timeout_write(Duration::from_secs(5))
            .build();
        Self {
            local,
            peers,
            agent,
        }
    }

    pub fn local_bus(&self) -> &InMemoryShareBus {
        &self.local
    }
}

impl PeerShareBus for HttpPeerBus {
    fn publish_share(&self, share: &CustodyPartialShare) -> Result<(), NodeError> {
        self.local.publish_share(share)?;
        for peer in &self.peers {
            let _ = self
                .agent
                .post(&format!("{peer}/shares"))
                .set("Content-Type", "application/json")
                .send_json(share);
        }
        Ok(())
    }

    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyPartialShare>, NodeError> {
        let mut by_idx = std::collections::BTreeMap::new();
        for s in self.local.load_shares(job_id)? {
            by_idx.insert(s.committee_idx, s);
        }
        for peer in &self.peers {
            if let Ok(resp) = self.agent.get(&format!("{peer}/shares/{job_id}")).call() {
                if let Ok(list) = resp.into_json::<Vec<CustodyPartialShare>>() {
                    for s in list {
                        by_idx.entry(s.committee_idx).or_insert(s);
                    }
                }
            }
        }
        Ok(by_idx.into_values().collect())
    }

    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        self.local.publish_worker_result(packet)?;
        for peer in &self.peers {
            let _ = self
                .agent
                .post(&format!("{peer}/results"))
                .set("Content-Type", "application/json")
                .send_json(packet);
        }
        Ok(())
    }

    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        if let Some(pkt) = self.local.load_worker_result(job_id)? {
            return Ok(Some(pkt));
        }
        for peer in &self.peers {
            if let Ok(resp) = self.agent.get(&format!("{peer}/results/{job_id}")).call() {
                if let Ok(Some(pkt)) = resp.into_json::<Option<WorkerResultPacket>>() {
                    let _ = self.local.publish_worker_result(&pkt);
                    return Ok(Some(pkt));
                }
            }
        }
        Ok(None)
    }

    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        self.local.publish_erasure_sig(share)?;
        for peer in &self.peers {
            let _ = self
                .agent
                .post(&format!("{peer}/erasure-sigs"))
                .set("Content-Type", "application/json")
                .send_json(share);
        }
        Ok(())
    }

    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        let mut by_idx = std::collections::BTreeMap::new();
        for s in self.local.load_erasure_sigs(job_id)? {
            by_idx.insert(s.committee_idx, s);
        }
        for peer in &self.peers {
            if let Ok(resp) = self
                .agent
                .get(&format!("{peer}/erasure-sigs/{job_id}"))
                .call()
            {
                if let Ok(list) = resp.into_json::<Vec<ErasureAttestationShare>>() {
                    for s in list {
                        by_idx.entry(s.committee_idx).or_insert(s);
                    }
                }
            }
        }
        Ok(by_idx.into_values().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::{compute_custody_partial_share, encrypt_prompt_for_committee};
    use solana_keypair::Keypair;
    use solana_signer::Signer;

    #[test]
    fn http_peer_bus_exchanges_signed_shares_over_real_tcp_sockets() {
        let c0 = Keypair::new();
        let c1 = Keypair::new();
        let c2 = Keypair::new();
        let worker = Keypair::new();
        let committee = [
            *c0.pubkey().as_array(),
            *c1.pubkey().as_array(),
            *c2.pubkey().as_array(),
        ];

        let local0 = InMemoryShareBus::new();
        let local1 = InMemoryShareBus::new();
        let local2 = InMemoryShareBus::new();
        let srv0 = PeerHttpServer::start("127.0.0.1:0", local0.clone()).unwrap();
        let srv1 = PeerHttpServer::start("127.0.0.1:0", local1.clone()).unwrap();
        let srv2 = PeerHttpServer::start("127.0.0.1:0", local2.clone()).unwrap();

        let bus0 = HttpPeerBus::new(local0, vec![srv1.base_url(), srv2.base_url()]);
        let bus1 = HttpPeerBus::new(local1, vec![srv0.base_url(), srv2.base_url()]);
        let bus2 = HttpPeerBus::new(local2, vec![srv0.base_url(), srv1.base_url()]);
        let worker_bus = HttpPeerBus::new(
            InMemoryShareBus::new(),
            vec![srv0.base_url(), srv1.base_url(), srv2.base_url()],
        );

        let env = encrypt_prompt_for_committee(&committee, 1, b"cross-host tcp prompt", [0x55; 32])
            .unwrap();
        bus0.publish_share(&compute_custody_partial_share(&c0, &committee, 9, 1, &env).unwrap())
            .unwrap();
        bus1.publish_share(&compute_custody_partial_share(&c1, &committee, 9, 1, &env).unwrap())
            .unwrap();
        bus2.publish_share(&compute_custody_partial_share(&c2, &committee, 9, 1, &env).unwrap())
            .unwrap();

        let gathered = worker_bus.load_shares(9).unwrap();
        assert_eq!(gathered.len(), 3);

        let pkt = WorkerResultPacket::sign(&worker, 9, 1, [0xAA; 32], b"encrypted-resp".to_vec());
        worker_bus.publish_worker_result(&pkt).unwrap();
        let seen_by_c0 = bus0.load_worker_result(9).unwrap().unwrap();
        assert_eq!(seen_by_c0, pkt);
        seen_by_c0.verify().unwrap();
    }
}
