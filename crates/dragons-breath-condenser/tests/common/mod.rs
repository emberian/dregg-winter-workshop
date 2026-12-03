//! Child processes that are stopped through their own handles, and a scratch directory.
#![allow(dead_code)] // each test binary uses a subset

use std::io::{BufRead, BufReader};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};

pub struct Daemon {
    child: Child,
    pub addr: SocketAddr,
}

impl Daemon {
    /// Spawn `command` and wait for its `LISTENING <addr>` line.
    pub fn spawn(command: &mut Command) -> Daemon {
        let mut child = command.stdout(Stdio::piped()).spawn().expect("spawn daemon");
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).expect("read address");
        let addr = line.trim().strip_prefix("LISTENING ").and_then(|a| a.parse().ok());
        match addr {
            Some(addr) => Daemon { child, addr },
            None => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("daemon did not report an address: {line:?}");
            }
        }
    }
    pub fn pid(&self) -> u32 {
        self.child.id()
    }
    /// Wait for the process to exit by itself.
    pub fn finish(&mut self) -> bool {
        self.child.wait().expect("wait for daemon").success()
    }
}

impl Drop for Daemon {
    fn drop(&mut self) {
        if matches!(self.child.try_wait(), Ok(None)) {
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
    }
}

pub struct Scratch(pub PathBuf);

impl Scratch {
    pub fn new(tag: &str) -> Scratch {
        let p = std::env::temp_dir().join(format!("dragons-breath-{tag}-{}", std::process::id()));
        std::fs::create_dir(&p).expect("fresh scratch directory");
        Scratch(p)
    }
    pub fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Pearson chi-square of the top four bits of field elements against uniform (15 degrees of freedom).
pub fn chi2_top_nibble(values: &[u32], shift: u32) -> f64 {
    let mut h = [0f64; 16];
    values.iter().for_each(|&v| h[(v >> shift) as usize & 15] += 1.0);
    let e = values.len() as f64 / 16.0;
    h.iter().map(|c| (c - e) * (c - e) / e).sum()
}
