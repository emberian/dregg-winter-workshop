//! `keygate-broker`: the async half of keygate.
//!
//! [`Broker`] is the engine (admission, tickets, audit-before-effect,
//! upstream relay). [`unix`] speaks the framed socket protocol with peer
//! credentials, [`gateway`] is the opt-in loopback HTTP listener, and
//! [`client`] is the socket client the CLI and tests use.

pub mod anon_tab;
pub mod channel_vault;
pub mod client;
pub mod engine;
pub mod gateway;
pub mod guardrail;
pub mod harden;
mod provider;
pub mod solana_vault;
pub mod toolcall;
pub mod unix;
pub mod vault;
pub mod wire;

pub use channel_vault::{
    AnonPoolEnrollment, ChannelStatus, ChannelVaultError, LatchedTabReleaseAttempt,
    NullifierLogFloor, PasskeyEnrollment, ReleasedTabTick, BELT_LATCH_IDLE_BYTES,
    BELT_LATCH_LATCHED_BYTES, MAX_ANON_POOLS, MAX_POOL_NULLIFIERS_FILE_BYTES,
};
pub use engine::{
    Authorized, Broker, BrokerOptions, BufferedReply, Caller, HeaderMode, LiveStream, StreamItem,
    StreamOutcome,
};
pub use guardrail::{
    akia_descriptor_pin, xmss_pk_pin, GuardrailVerifier, PqGuardrailReceipt, PqGuardrailVerifier,
};
pub use keygate_core as core;
pub use keygate_solana_policy as solana_policy;
pub use solana_vault::{
    AppendOnlyFileSeal, AtomicSlotSource, FnOraclePriceSource, FnSlotSource, FnVaultBalanceOracle,
    InMemoryMonotonicSeal, MonotonicSeal, OraclePriceSource, RpcAccountSnapshot, SignedVaultAction,
    SlotSource, SolanaVaultError, SolanaVaultSigner, StaticOraclePriceSource,
    StaticVaultBalanceOracle, VaultBalanceOracle,
};
pub use vault::RowEpoch;

use std::net::SocketAddr;
use std::path::PathBuf;

#[derive(Debug, thiserror::Error)]
pub enum BootError {
    #[error("config: {0}")]
    Config(String),
    #[error(transparent)]
    ConfigFile(#[from] keygate_core::config::ConfigError),
    #[error(transparent)]
    Seal(#[from] keygate_core::seal::SealError),
    #[error(transparent)]
    Journal(#[from] keygate_core::journal::JournalError),
    #[error("io: {0}")]
    Io(#[from] std::io::Error),
}

/// The broker's bound listeners, ready to serve.
pub struct Listeners {
    pub socket_path: PathBuf,
    pub http_addr: Option<SocketAddr>,
    unix: tokio::net::UnixListener,
    http: Option<tokio::net::TcpListener>,
}

impl Listeners {
    /// Bind the Unix socket and, if configured, the loopback HTTP gateway.
    pub async fn bind(broker: &Broker) -> std::io::Result<Self> {
        let cfg = broker.config();
        let socket_path = trusted_socket_path(&broker.state_dir().join(&cfg.socket))?;
        let unix = unix::bind(&socket_path, cfg.socket_mode)?;
        let http = match cfg.http_listen {
            Some(addr) => match gateway::bind(addr).await {
                Ok(listener) => Some(listener),
                Err(e) => {
                    let _ = std::fs::remove_file(&socket_path);
                    return Err(e);
                }
            },
            None => None,
        };
        let http_addr = http.as_ref().map(|l| l.local_addr()).transpose()?;
        Ok(Listeners {
            socket_path,
            http_addr,
            unix,
            http,
        })
    }

    /// Serve until one listener fails.
    pub async fn run(self, broker: Broker) -> std::io::Result<()> {
        match self.http {
            Some(http) => tokio::select! {
                done = unix::serve(broker.clone(), self.unix) => done,
                done = gateway::serve(broker, http) => done,
            },
            None => unix::serve(broker, self.unix).await,
        }
    }
}

/// The socket path with its directory resolved, after checking that directory the way the
/// state directory is checked: whoever can write it, or any directory above it, can rename
/// the bound socket away and listen at the path themselves.
fn trusted_socket_path(configured: &std::path::Path) -> std::io::Result<PathBuf> {
    let invalid = || {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("socket path {} names no file", configured.display()),
        )
    };
    let name = configured.file_name().ok_or_else(invalid)?;
    let parent = configured
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .ok_or_else(invalid)?;
    let dir = std::fs::canonicalize(parent)?;
    harden::check_trusted_dirs(&dir, harden::effective_uid())?;
    Ok(dir.join(name))
}

pub mod git_target;
