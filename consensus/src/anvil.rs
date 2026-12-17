//! Workshop Osaka fixture. The sole RPC target is an ephemeral Anvil
//! child in a fresh private directory, reached over a Unix socket.
use serde_json::{json, Value};
use std::{
    io::{BufReader, Read, Write},
    os::unix::net::UnixStream,
    path::Path,
    process::{Child, Command, Stdio},
    thread,
    time::Duration,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn quantity(v: &Value) -> Result<u64> {
    Ok(u64::from_str_radix(
        v.as_str()
            .and_then(|s| s.strip_prefix("0x"))
            .ok_or("expected quantity")?,
        16,
    )?)
}

pub struct Anvil {
    child: Child,
    socket: std::path::PathBuf,
}

impl Drop for Anvil {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Anvil {
    pub fn current(dir: &Path) -> Result<Self> {
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?;
        Self::start(dir, now.as_secs())
    }

    pub fn start(dir: &Path, timestamp: u64) -> Result<Self> {
        let dir = dir.canonicalize()?;
        let socket = dir.join("node.ipc");
        if socket.try_exists()? {
            return Err("choose a fresh Anvil directory".into());
        }
        let child = Command::new("anvil")
            .args([
                "--host",
                "127.0.0.1",
                "--port",
                "0",
                "--hardfork",
                "osaka",
                "--quiet",
                "--threads",
                "2",
                "--timestamp",
                &timestamp.to_string(),
                "--ipc",
            ])
            .arg(&socket)
            .current_dir(dir)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()?;
        let mut node = Self { child, socket };
        for _ in 0..100 {
            if node.child.try_wait()?.is_some() {
                return Err("local Anvil exited".into());
            }
            if node.socket.exists() && node.rpc("eth_chainId", json!([]))? == "0x7a69" {
                return Ok(node);
            }
            thread::sleep(Duration::from_millis(50));
        }
        Err("local Osaka node unavailable".into())
    }

    pub fn rpc(&self, method: &str, params: Value) -> Result<Value> {
        let mut wire = UnixStream::connect(&self.socket)?;
        wire.set_read_timeout(Some(Duration::from_secs(10)))?;
        wire.set_write_timeout(Some(Duration::from_secs(10)))?;
        writeln!(
            wire,
            "{}",
            json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})
        )?;
        let mut reply = serde_json::Deserializer::from_reader(BufReader::new(wire.take(2 << 20)))
            .into_iter::<Value>()
            .next()
            .ok_or("no RPC reply")??;
        if reply["id"] != 1 || reply.get("result").is_none() {
            return Err(format!("local {method}: {}", reply["error"]).into());
        }
        Ok(reply["result"].take())
    }

    pub fn send(
        &self,
        from: &str,
        to: Option<&str>,
        value: u64,
        data: &[u8],
        nonce: Option<u64>,
    ) -> Result<Value> {
        let gas = if data.is_empty() {
            "0x5208"
        } else {
            "0x1000000"
        };
        let mut tx = json!({"from":from,"data":format!("0x{}",hex::encode(data)),
                            "value":format!("{value:#x}"),"gas":gas});
        if let Some(address) = to {
            tx["to"] = json!(address);
        }
        if let Some(n) = nonce {
            tx["nonce"] = json!(format!("{n:#x}"));
        }
        self.rpc("eth_sendTransaction", json!([tx]))
    }

    pub fn execute(&self, from: &str, to: Option<&str>, value: u64, data: &[u8]) -> Result<Value> {
        self.execute_status(from, to, value, data, true)
    }

    pub fn execute_status(
        &self,
        from: &str,
        to: Option<&str>,
        value: u64,
        data: &[u8],
        success: bool,
    ) -> Result<Value> {
        let tx = self.send(from, to, value, data, None)?;
        for _ in 0..100 {
            let receipt = self.rpc("eth_getTransactionReceipt", json!([tx]))?;
            if !receipt.is_null() {
                if quantity(&receipt["status"])? != u64::from(success) {
                    return Err("unexpected transaction status".into());
                }
                return Ok(receipt);
            }
            thread::sleep(Duration::from_millis(20));
        }
        Err("missing transaction receipt".into())
    }

    pub fn mine(&self, timestamp: u64) -> Result<Value> {
        self.rpc("evm_setNextBlockTimestamp", json!([timestamp]))?;
        self.rpc("evm_mine", json!([]))?;
        let block = self.rpc("eth_getBlockByNumber", json!(["latest", false]))?;
        if quantity(&block["timestamp"])? != timestamp {
            return Err("wrong block time".into());
        }
        Ok(block)
    }
}
