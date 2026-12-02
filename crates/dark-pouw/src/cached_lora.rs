//! Cached secret adapter products. Each role keeps its own preprocessing, keys and call counter.
use crate as protocol_api;
#[allow(dead_code, unused_imports)]
#[path = "bin/bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[allow(dead_code)]
#[path = "bin/bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use super::{ds, BatchCounter, SeedSource, Ts};
use mpc::ring::{Arith, AuthRing, ZmExt2};
use net::{Link, Mesh, Traffic};
use std::time::Instant;

type Residue = (u64, u64);

#[derive(Clone, Debug)]
pub struct RssLoraTiming {
    pub offline_deal_ms: f64,
    pub online_a_ms: f64,
    pub online_b_ms: f64,
    pub mac_verify_ms: f64,
    pub online_total_ms: f64,
    pub weight_traffic_bytes_per_tok: usize,
    pub online_act_bytes_per_custodian: usize,
}

pub struct CachedRssLora {
    links: Vec<Link>,
    k: usize,
    n: usize,
}

fn role(mesh: Mesh, k: usize, rank: usize, n: usize) -> Result<(), String> {
    let mut mesh = mesh;
    let mut pair = [[0; 32]; 3];
    for (peer, seed) in pair.iter_mut().enumerate() {
        if mesh.id < peer {
            *seed = net::os_random_32();
            mesh.send_to(peer, seed.to_vec(), Traffic::Offline);
        } else if mesh.id > peer {
            *seed = mesh
                .recv_from(peer, Traffic::Offline)
                .try_into()
                .map_err(|_| "pair seed length")?;
        }
    }
    let mut party = mpc::Party::new(mesh, pair, net::os_random_32());
    let weights = party.recv_masked_input_r::<ZmExt2>(k * rank + rank * n, "lora/adapter")?;
    let weights = party.to_pair_r(&weights, 0);
    let a = party.cache_right_r(0, &weights.range(0..k * rank), k, rank);
    let b = party.cache_right_r(0, &weights.range(k * rank..weights.len()), rank, n);
    party.flush();
    party.net.client.send(b"ready").map_err(|e| e.to_string())?;
    while let Ok(req) = party.net.client.recv() {
        if req.len() != 9 {
            return Err("invalid LoRA request".into());
        }
        let t = usize::try_from(u64::from_le_bytes(req[..8].try_into().unwrap()))
            .map_err(|_| "rows")?;
        let online_sent = |p: &mpc::Party| {
            p.net
                .stats
                .values()
                .map(|stage| stage.online_sent)
                .sum::<u64>()
        };
        let start_bytes = online_sent(&party);
        let x = party
            .recv_masked_input_r::<ZmExt2>(t.checked_mul(k).ok_or("shape")?, "lora/activation")?;
        let start = Instant::now();
        let mut xa = party.matmul_cached_right_r(&x, &a, t, false);
        if req[8] == 1 && party.id == 1 {
            xa.v[0] = ZmExt2::add(xa.v[0], ZmExt2::from_i128(1));
        }
        let first = start.elapsed();
        let y = party.matmul_cached_right_r(&xa, &b, t, true);
        let second = start.elapsed() - first;
        party.flush();
        party.send_output_macs_r::<ZmExt2>(&y);
        party
            .net
            .client
            .send(&ZmExt2::enc(&y.v))
            .map_err(|e| e.to_string())?;
        let stats = [
            first.as_nanos() as u64,
            second.as_nanos() as u64,
            online_sent(&party) - start_bytes,
        ];
        party
            .net
            .client
            .send(&net::enc_u64(&stats))
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

impl CachedRssLora {
    pub fn setup(
        a: &[i8],
        b: &[i8],
        k: usize,
        rank: usize,
        n: usize,
    ) -> Result<(Self, f64), String> {
        if k == 0
            || rank == 0
            || n == 0
            || k.checked_mul(rank) != Some(a.len())
            || rank.checked_mul(n) != Some(b.len())
        {
            return Err("invalid adapter dimensions".into());
        }
        let start = Instant::now();
        let (roles, mut links) = Mesh::local_three().map_err(|e| e.to_string())?;
        for mesh in roles {
            std::thread::spawn(move || role(mesh, k, rank, n));
        }
        let weights: Vec<_> = a
            .iter()
            .chain(b)
            .map(|&v| ZmExt2::from_i128(v as i128))
            .collect();
        if !mpc::client_masked_input_r::<ZmExt2>(&mut links, &weights)? {
            return Err("adapter input authentication".into());
        }
        for link in &mut links {
            if link.recv().map_err(|e| e.to_string())? != b"ready" {
                return Err("adapter setup failed".into());
            }
        }
        Ok((Self { links, k, n }, start.elapsed().as_secs_f64() * 1e3))
    }

    pub fn eval_online(
        &mut self,
        x: &[Vec<Residue>; 3],
        t: usize,
        tamper: bool,
    ) -> Result<([Vec<u64>; 3], RssLoraTiming), String> {
        if t == 0 || x.iter().any(|s| t.checked_mul(self.k) != Some(s.len())) {
            return Err("activation shape".into());
        }
        if x.iter()
            .flatten()
            .any(|&(p, q)| p >= super::P61 || q >= super::M61)
        {
            return Err("noncanonical activation share".into());
        }
        let count = t.checked_mul(self.n).ok_or("output shape")?;
        // An interrupted exchange consumes its keys. Restore the connections only after authentication.
        let mut links = std::mem::take(&mut self.links);
        if links.len() != 3 {
            return Err("LoRA session retired".into());
        }
        let start = Instant::now();
        let mut req = (t as u64).to_le_bytes().to_vec();
        req.push(u8::from(tamper));
        for link in &mut links {
            link.send(&req).map_err(|e| e.to_string())?;
        }
        if !mpc::ringmpc::client_masked_input_shares::<ZmExt2>(
            &mut links,
            &x.each_ref().map(Vec::as_slice),
        )? {
            return Err("activation authentication failed".into());
        }
        let mut parts = Vec::new();
        let mut macs = Vec::new();
        let (mut a, mut b, mut sent) = (0, 0, 0);
        for link in &mut links {
            macs.push(link.recv().map_err(|_| "LoRA MAC check aborted")?);
            let bytes = link.recv().map_err(|e| e.to_string())?;
            if count.checked_mul(ZmExt2::BYTES) != Some(bytes.len()) {
                return Err("output shape".into());
            }
            parts.push(ZmExt2::dec(&bytes));
            let stats = net::dec_u64(&link.recv().map_err(|e| e.to_string())?);
            if stats.len() != 3 {
                return Err("timing response".into());
            }
            a = a.max(stats[0]);
            b = b.max(stats[1]);
            sent = sent.max(stats[2]);
        }
        let verify = Instant::now();
        if !mpc::ringmpc::client_verify_output_shares::<ZmExt2>(
            &parts.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            &macs,
        ) {
            return Err("output authentication failed".into());
        }
        let mac_verify_ms = verify.elapsed().as_secs_f64() * 1e3;
        let parts: [Vec<Residue>; 3] = parts.try_into().unwrap();
        self.links = links;
        Ok((
            parts.map(|s| s.into_iter().map(|(p, _)| p).collect()),
            RssLoraTiming {
                offline_deal_ms: 0.0,
                online_a_ms: a as f64 * 1e-6,
                online_b_ms: b as f64 * 1e-6,
                mac_verify_ms,
                online_total_ms: start.elapsed().as_secs_f64() * 1e3,
                weight_traffic_bytes_per_tok: 0,
                online_act_bytes_per_custodian: sent as usize,
            },
        ))
    }
}

pub fn share_x_rns(x: &[i8], seeds: &SeedSource) -> [Vec<Residue>; 3] {
    static CALL: BatchCounter = BatchCounter::new();
    let mut h = Ts::new(ds::NOISE);
    h.absorb(&seeds.draw(b"adapter/input"))
        .absorb_u64(CALL.next());
    let mut stream = net::Stream::new(&h.digest(), "input-shares", 0);
    let mut shares = std::array::from_fn(|_| Vec::with_capacity(x.len()));
    for &v in x {
        let a = ZmExt2::rand(&mut stream);
        let b = ZmExt2::rand(&mut stream);
        for (out, part) in shares.iter_mut().zip([
            a,
            b,
            ZmExt2::sub(ZmExt2::sub(ZmExt2::from_i128(v as i128), a), b),
        ]) {
            out.push(part);
        }
    }
    shares
}

#[cfg(test)]
mod session_tests {
    use super::*;

    #[test]
    fn cached_calls_refresh_shares_and_retire_after_failure() {
        let (mut cache, _) = CachedRssLora::setup(&[2, -1], &[3], 2, 1, 1).unwrap();
        let x = share_x_rns(&[4, 5], &SeedSource::OsEntropy);
        let (first, _) = cache.eval_online(&x, 1, false).unwrap();
        let (second, _) = cache.eval_online(&x, 1, false).unwrap();
        assert_ne!(first, second);
        for result in [first, second] {
            assert_eq!(
                result
                    .iter()
                    .fold(0, |acc, s| dark_nonlin::field61::fp61_add(acc, s[0])),
                9
            );
        }
        assert!(cache.eval_online(&x, 1, true).is_err());
        assert!(cache.eval_online(&x, 1, false).is_err());
    }
}
