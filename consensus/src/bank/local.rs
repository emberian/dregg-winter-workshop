//! Enroll only the fresh private validator, through a trusted loopback RPC.
//! The stopped-ledger exporter supplies evidence and cannot change this pin.
use super::program;
use serde_json::{json, Value};
use std::{
    io::{Read, Write},
    net::{Ipv4Addr, TcpStream},
    time::Duration,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn rpc(method: &str, params: Value) -> Result<Value> {
    let mut socket = TcpStream::connect((Ipv4Addr::LOCALHOST, 28792))?;
    let timeout = Some(Duration::from_secs(4));
    socket.set_read_timeout(timeout)?;
    socket.set_write_timeout(timeout)?;
    let request =
        serde_json::to_vec(&json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))?;
    write!(socket, "POST / HTTP/1.0\r\nHost: 127.0.0.1:28792\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", request.len())?;
    socket.write_all(&request)?;
    let mut bytes = Vec::new();
    socket.take(1 << 20).read_to_end(&mut bytes)?;
    let start = bytes
        .windows(4)
        .position(|s| s == b"\r\n\r\n")
        .ok_or("missing HTTP headers")?
        + 4;
    let mut response: Value = serde_json::from_slice(&bytes[start..])?;
    if let Some(error) = response.get("error") {
        return Err(format!("{method} failed: {error}").into());
    }
    Ok(response
        .get_mut("result")
        .ok_or("missing RPC result")?
        .take())
}

fn decode<const N: usize>(v: &Value) -> Result<[u8; N]> {
    Ok(bs58::decode(v.as_str().ok_or("missing key")?)
        .into_vec()?
        .try_into()
        .map_err(|_| "incorrect key length")?)
}

pub fn sole_voter(rank: &Value) -> Result<(&Value, [u8; 48])> {
    let [v] = rank["validators"]
        .as_array()
        .ok_or("validators")?
        .as_slice()
    else {
        return Err("one validator only".into());
    };
    if rank["epoch"] != 0
        || v["rank"] != 0
        || rank["totalStake"] != v["stake"]
        || v["stake"].as_u64().unwrap_or_default() == 0
    {
        return Err("validator rank".into());
    }
    Ok((v, decode(&v["blsPubkeyCompressed"])?))
}

fn enroll(genesis: &Value, rank: &Value, nodes: &Value, approved: [u8; 32]) -> Result<Value> {
    let (v, key) = sole_voter(rank)?;
    let id = decode::<32>(&v["nodePubkey"])?;
    let [node] = nodes.as_array().ok_or("cluster nodes")?.as_slice() else {
        return Err("expected isolated cluster".into());
    };
    if id != decode::<32>(&node["pubkey"])? {
        return Err("cluster identity mismatch".into());
    }
    let version = u16::try_from(node["shredVersion"].as_u64().ok_or("shred version")?)?;
    Ok(
        json!({"genesis":hex::encode(decode::<32>(genesis)?), "version":version,
        "key":hex::encode(key), "stake":v["stake"], "program":hex::encode(program()),
        "elf":hex::encode(approved)}),
    )
}

/// Run once before the first order is funded. The controller provides
/// the approved ELF hash from outside the capture and retains this result.
pub fn local_anchor(approved: [u8; 32]) -> Result<Value> {
    enroll(
        &rpc("getGenesisHash", json!([]))?,
        &rpc("getVatActiveSetRankMap", json!([0]))?["value"],
        &rpc("getClusterNodes", json!([]))?,
        approved,
    )
}

#[test]
fn enrollment_requires_the_single_live_node_and_its_entire_stake() {
    let b58 = |x: &[u8]| bs58::encode(x).into_string();
    let g = json!(b58(&[1; 32]));
    let id = b58(&[2; 32]);
    let v = json!({"rank":0, "nodePubkey":id, "blsPubkeyCompressed":b58(&[3;48]),"stake":42});
    let mut ranks = json!({"epoch":0,"totalStake":42,"validators":[v]});
    let node = json!({"pubkey":id,"shredVersion":13});
    let nodes = json!([node]);
    let pin = |r: &Value, ns: &Value| enroll(&g, r, ns, [4; 32]);
    assert_eq!(pin(&ranks, &nodes).unwrap()["stake"], 42);
    assert!(pin(&ranks, &json!([node, node])).is_err());
    assert!(pin(&ranks, &json!([{"pubkey":g,"shredVersion":13}])).is_err());
    assert!(pin(&ranks, &json!([{"pubkey":id,"shredVersion":65536}])).is_err());
    ranks["totalStake"] = json!(43);
    assert!(pin(&ranks, &nodes).is_err());
}
