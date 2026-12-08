//! `keygate`: broker daemon and CLI.
//!
//! Secrets and tokens never appear in argv: `set` reads the secret from
//! stdin, and commands that need a macaroon take it from `KEYGATE_TOKEN`
//! or `--token-file` (`-` for stdin).

use clap::{Args, Parser, Subcommand};
use keygate_broker::client::{Client, ExpectedBroker};
use keygate_broker::engine::CONFIG_FILE;
use keygate_broker::harden;
use keygate_broker::solana_policy::{
    custody_root_id, settle_dom, ChannelPolicy, RequireConjunctivePqSignature,
    SignedChannelPolicy, TabTickRelease,
};
use keygate_broker::{Broker, BrokerOptions, Listeners};
use keygate_core::config::{self, Config, Deployment};
use keygate_core::macaroon::{Caveat, GuardrailPolicy, MacaroonV1};
use keygate_core::proto::{Call, Request, Response, ServiceAuthorize};
use keygate_core::{unix_time, Namespace};
use ring::signature::{Ed25519KeyPair, KeyPair};
use std::error::Error;
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;
use zeroize::Zeroize;

type Fallible<T> = Result<T, Box<dyn Error>>;

#[derive(Parser)]
#[command(
    name = "keygate",
    version,
    about = "Capability-membrane and streaming secret custody broker"
)]
struct Cli {
    /// State directory (master key, config, sealed rows, journal, audit log).
    #[arg(long, env = "KEYGATE_STATE", global = true)]
    state: Option<PathBuf>,
    /// Broker socket; defaults to <state>/keygate.sock.
    #[arg(long, env = "KEYGATE_SOCKET", global = true)]
    socket: Option<PathBuf>,
    /// The uid the broker must be running as. Without it, the listener is
    /// trusted only if it owns the socket file in a directory nobody else
    /// can write.
    #[arg(long, env = "KEYGATE_BROKER_UID", global = true)]
    broker_uid: Option<u32>,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Create the state directory, a master key and a starter keygate.toml.
    Init,
    /// Run the broker.
    Serve,
    /// Show how the broker sees this caller.
    Hello,
    /// Operator: load or rotate a row's secret, read from stdin.
    Set {
        namespace: Namespace,
        row: String,
        /// Also cut streams still running on the previous secret.
        #[arg(long)]
        cut_existing: bool,
        /// Also drop the row's retired secrets (the old key is already
        /// invalid upstream and need not be withheld from responses).
        #[arg(long)]
        forget_retired: bool,
    },
    /// Operator: stop using a row's secret and cut every stream on it. The
    /// secret stays sealed as a retired guard pattern until `forget`.
    Revoke {
        namespace: Namespace,
        row: String,
        /// Destroy the secret outright instead of retiring it.
        #[arg(long)]
        forget: bool,
    },
    /// Operator: drop a row's retired secrets. They stop being withheld
    /// from responses and are removed from disk.
    Forget { namespace: Namespace, row: String },
    /// Operator: invalidate every macaroon minted for a seat so far.
    RevokeSeat { seat: String },
    /// Operator: list rows and their epochs.
    Ls,
    /// Operator: broker status.
    Status,
    /// Inference-channel signing with a broker-held key.
    #[command(subcommand)]
    Channel(ChannelCommand),
    /// Operator: mint a root macaroon for a seat.
    Mint {
        #[arg(long)]
        seat: String,
        /// Bind the token to this Unix peer uid.
        #[arg(long)]
        uid: Option<u32>,
        #[command(flatten)]
        caveats: CaveatArgs,
    },
    /// Append caveats to a token. Offline: needs no broker and no key.
    Attenuate {
        #[command(flatten)]
        token: TokenArgs,
        #[command(flatten)]
        caveats: CaveatArgs,
    },
    /// Print a token's seat binding and caveats (offline, unverified).
    Inspect {
        #[command(flatten)]
        token: TokenArgs,
    },
    /// Check a call and reserve its ticket without sending it.
    Authorize {
        #[command(flatten)]
        call: CallArgs,
        /// For service rows: authorize the stream operation.
        #[arg(long)]
        stream: bool,
    },
    /// Reconcile this exact Git land call against the authoritative ref.
    ReconcileGitPush {
        #[arg(long)]
        ticket: keygate_core::journal::TicketId,
        #[command(flatten)]
        call: CallArgs,
    },
    /// Send a buffered call; the reply body goes to stdout.
    Forward {
        #[command(flatten)]
        call: CallArgs,
    },
    /// Open a stream; chunks go to stdout as they arrive.
    Stream {
        #[command(flatten)]
        call: CallArgs,
    },
}

#[derive(Subcommand)]
enum ChannelCommand {
    /// Operator: print the broker's tab authority public key for a key id.
    Key {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        key_id: [u8; 32],
    },
    /// Offline: print the settlement domain of one deployment of the tab program, from its
    /// program id and the cluster's genesis hash (both as 64 hex digits).
    SettleDom {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        program_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        genesis_hash: [u8; 32],
    },
    /// Operator: derive the deterministic `DRGTAB01` PayWord `pay_root` for
    /// `(key_id, tab_id, chain_id, settle_dom, max_ticks)`.
    PayRoot {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        key_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        tab_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        chain_id: [u8; 32],
        /// From `channel settle-dom`.
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        settle_dom: [u8; 32],
        #[arg(long)]
        max_ticks: u32,
    },
    /// Offline, owner: sign a `DRGTAB01` tab policy with the owner's Ed25519 seed,
    /// read from stdin as 64 hex digits. Prints the signed policy as hex.
    SignPolicy(PolicyArgs),
    /// Operator: install or replace a signed policy (hex, file or `-`).
    SetPolicy {
        #[arg(long)]
        policy_file: PathBuf,
    },
    /// Offline: print the custody root id of a passkey credential and its post-quantum `Baggy`
    /// key, the value to list in `[broker] channel_passkey_roots` before pinning.
    PasskeyRootId {
        /// Uncompressed SEC1 point, `04 || x || y`, as 130 hex digits.
        #[arg(long, value_name = "HEX130")]
        credential_pubkey: String,
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        pq_pk_seed: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        pq_pk_root: [u8; 32],
    },
    /// Operator: pin an owner custody root (WebAuthn P-256 passkey credential plus the
    /// post-quantum `Baggy` key every root action must also be signed with) and the ceilings
    /// channels enrolled under it stay inside. The root id must already be listed in
    /// `[broker] channel_passkey_roots`. Prints the root id.
    PasskeyPin {
        /// Uncompressed SEC1 point, `04 || x || y`, as 130 hex digits.
        #[arg(long, value_name = "HEX130")]
        credential_pubkey: String,
        /// SHA-256 of the relying party id.
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        rp_id_hash: [u8; 32],
        #[arg(long)]
        origin: String,
        #[arg(long)]
        deposit_cap: u64,
        #[arg(long)]
        max_fee_per_prompt: u64,
        #[arg(long)]
        max_window_secs: u64,
        #[arg(long)]
        window_fee_cap: u64,
        /// `pk_seed` of the root's post-quantum `Baggy` key.
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        pq_pk_seed: [u8; 32],
        /// `pk_root` of the root's post-quantum `Baggy` key.
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        pq_pk_root: [u8; 32],
    },
    /// Operator: enroll a `DRGTAB01` tab under a pinned custody root, or move it to a later epoch,
    /// on either a zero-knowledge `panzk-passkey` `DRGDEL02` bundle or a scoped WebAuthn assertion,
    /// together with the root's post-quantum signature over the same delegation challenge.
    PasskeyEnroll {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        passkey_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        channel_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        allowance_id: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        chain_id: [u8; 32],
        /// From `channel settle-dom`.
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        settle_dom: [u8; 32],
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        key_id: [u8; 32],
        #[arg(long)]
        agent_uid: u32,
        #[arg(long)]
        epoch: u64,
        /// Inclusive final epoch authorized by this delegation (`>= epoch`).
        #[arg(long)]
        expiry_epoch: u64,
        #[arg(long)]
        max_ticks: u32,
        #[arg(long)]
        unit_price: u64,
        #[arg(long)]
        deposit_cap: u64,
        #[arg(long)]
        max_fee_per_prompt: u64,
        #[arg(long)]
        window_secs: u64,
        #[arg(long)]
        window_fee_cap: u64,
        /// Path to a binary `DRGDEL02` zero-knowledge delegation bundle file (or `-` for stdin).
        #[arg(long, requires = "commitment_blind")]
        zk_bundle_file: Option<PathBuf>,
        /// 32-byte per-tab `commitment_blind` as 64 hex digits (paired with `--zk-bundle-file`).
        #[arg(long, value_name = "HEX64", value_parser = hex32, requires = "zk_bundle_file")]
        commitment_blind: Option<[u8; 32]>,
        /// `authenticatorData` as hex (direct assertion mode).
        #[arg(long, conflicts_with = "zk_bundle_file")]
        authenticator_data: Option<String>,
        /// `clientDataJSON` as hex (direct assertion mode).
        #[arg(long, conflicts_with = "zk_bundle_file")]
        client_data_json: Option<String>,
        /// ASN.1 DER signature as hex (direct assertion mode).
        #[arg(long, conflicts_with = "zk_bundle_file")]
        signature: Option<String>,
        /// Path to the binary wire-encoded `Baggy` signature by the root's post-quantum key over
        /// `"DRGCHN/ROOT-PQ-LEG/v1" || root_id || delegation_challenge`.
        #[arg(long)]
        pq_signature_file: PathBuf,
    },
    /// Agent: release the next `DRGTAB01` (`DTIK0001`) PayWord tick preimage.
    ReleaseTick {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        tab_id: [u8; 32],
        #[arg(long)]
        tick: u32,
        #[arg(long)]
        delta_ticks: u32,
        #[arg(long)]
        cum_fee: u64,
        #[arg(long)]
        delta_fee: u64,
        /// State that the response being paid for passed verification. The
        /// broker refuses without it and cannot check it.
        #[arg(long)]
        settled_freivalds_ok: bool,
    },
    /// Agent or operator: show a `DRGTAB01` tab's limits and position.
    Status {
        #[arg(long, value_name = "HEX64", value_parser = hex32)]
        channel_id: [u8; 32],
    },
}

#[derive(Args)]
struct PolicyArgs {
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    channel_id: [u8; 32],
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    allowance_id: [u8; 32],
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    chain_id: [u8; 32],
    /// The deployment (program and cluster) this policy spends on, from `channel settle-dom`.
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    settle_dom: [u8; 32],
    /// The broker's derived `DRGTAB01` `pay_root` from `channel pay-root`.
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    pay_root: [u8; 32],
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    key_id: [u8; 32],
    /// The broker's key for `key_id`, from `channel key`.
    #[arg(long, value_name = "HEX64", value_parser = hex32)]
    broker_pubkey: [u8; 32],
    #[arg(long)]
    policy_version: u64,
    /// Last custody epoch (days since the Unix epoch, on the broker's clock) in which the policy
    /// opens a tab or releases a tick. `18446744073709551615` signs a policy with no expiry.
    #[arg(long)]
    expiry_epoch: u64,
    #[arg(long)]
    max_ticks: u32,
    #[arg(long)]
    unit_price: u64,
    #[arg(long)]
    deposit_cap: u64,
    #[arg(long)]
    max_fee_per_prompt: u64,
    #[arg(long)]
    window_secs: u64,
    #[arg(long)]
    window_fee_cap: u64,
    /// The one uid that may ask for PayWord ticks.
    #[arg(long)]
    agent_uid: u32,
}

impl PolicyArgs {
    fn sign(self) -> Fallible<SignedChannelPolicy> {
        let mut text = Vec::new();
        std::io::stdin().lock().read_to_end(&mut text)?;
        let mut seed = [0u8; 32];
        let decoded = hex::decode_to_slice(text.trim_ascii(), &mut seed);
        text.zeroize();
        decoded.map_err(|_| "owner seed on stdin must be 64 hex digits")?;
        let owner = Ed25519KeyPair::from_seed_unchecked(&seed);
        seed.zeroize();
        let owner = owner.map_err(|_| "owner seed rejected")?;
        let policy = ChannelPolicy {
            channel_id: self.channel_id,
            allowance_id: self.allowance_id,
            chain_id: self.chain_id,
            settle_dom: self.settle_dom,
            pay_root: self.pay_root,
            key_id: self.key_id,
            owner_pubkey: owner.public_key().as_ref().try_into()?,
            broker_pubkey: self.broker_pubkey,
            policy_version: self.policy_version,
            expiry_epoch: self.expiry_epoch,
            max_ticks: self.max_ticks,
            unit_price: self.unit_price,
            deposit_cap: self.deposit_cap,
            max_fee_per_prompt: self.max_fee_per_prompt,
            window_secs: self.window_secs,
            window_fee_cap: self.window_fee_cap,
            agent_uid: self.agent_uid,
        };
        Ok(SignedChannelPolicy::sign(policy, &owner)?)
    }
}

async fn channel(target: &Target, command: ChannelCommand) -> Fallible<()> {
    let request = match command {
        ChannelCommand::SignPolicy(args) => {
            println!("{}", hex::encode(args.sign()?.to_bytes()));
            return Ok(());
        }
        ChannelCommand::Key { key_id } => Request::ChannelKey { key_id },
        ChannelCommand::SettleDom {
            program_id,
            genesis_hash,
        } => {
            println!("{}", hex::encode(settle_dom(&program_id, &genesis_hash)));
            return Ok(());
        }
        ChannelCommand::PayRoot {
            key_id,
            tab_id,
            chain_id,
            settle_dom,
            max_ticks,
        } => Request::TabPayRoot {
            key_id,
            tab_id,
            chain_id,
            settle_dom,
            max_ticks,
        },
        ChannelCommand::SetPolicy { policy_file } => Request::ChannelSetPolicy {
            signed_policy: hex::decode(read_source(&policy_file)?.trim_ascii())?,
        },
        ChannelCommand::PasskeyRootId {
            credential_pubkey,
            pq_pk_seed,
            pq_pk_root,
        } => {
            let credential_pubkey: [u8; 65] = hex::decode(credential_pubkey.trim())?
                .try_into()
                .map_err(|_| "credential_pubkey must be 65 bytes")?;
            let custody = RequireConjunctivePqSignature::from_key_parts(pq_pk_seed, pq_pk_root);
            println!("{}", hex::encode(custody_root_id(&credential_pubkey, &custody)));
            return Ok(());
        }
        ChannelCommand::PasskeyPin {
            credential_pubkey,
            rp_id_hash,
            origin,
            deposit_cap,
            max_fee_per_prompt,
            max_window_secs,
            window_fee_cap,
            pq_pk_seed,
            pq_pk_root,
        } => Request::ChannelPasskeyPin {
            credential_pubkey: hex::decode(credential_pubkey.trim())?,
            rp_id_hash,
            origin,
            deposit_cap,
            max_fee_per_prompt,
            max_window_secs,
            window_fee_cap,
            pq_pk_seed,
            pq_pk_root,
        },
        ChannelCommand::PasskeyEnroll {
            passkey_id,
            channel_id,
            allowance_id,
            chain_id,
            settle_dom,
            key_id,
            agent_uid,
            epoch,
            expiry_epoch,
            max_ticks,
            unit_price,
            deposit_cap,
            max_fee_per_prompt,
            window_secs,
            window_fee_cap,
            zk_bundle_file,
            commitment_blind,
            authenticator_data,
            client_data_json,
            signature,
            pq_signature_file,
        } => {
            let pq_signature = Some(read_source(&pq_signature_file)?);
            let (authenticator_data, client_data_json, signature, zk_bundle, commitment_blind) =
                match (zk_bundle_file, commitment_blind) {
                    (Some(path), Some(blind)) => {
                        (Vec::new(), Vec::new(), Vec::new(), Some(read_source(&path)?), Some(blind))
                    }
                    (None, None) => (
                        hex::decode(
                            authenticator_data
                                .ok_or("pass either --zk-bundle-file + --commitment-blind or --authenticator-data + --client-data-json + --signature")?
                                .trim(),
                        )?,
                        hex::decode(
                            client_data_json
                                .ok_or("missing --client-data-json")?
                                .trim(),
                        )?,
                        hex::decode(signature.ok_or("missing --signature")?.trim())?,
                        None,
                        None,
                    ),
                    _ => return Err("provide both --zk-bundle-file and --commitment-blind".into()),
                };
            Request::ChannelPasskeyEnroll {
                passkey_id,
                channel_id,
                allowance_id,
                chain_id,
                settle_dom,
                key_id,
                agent_uid,
                epoch,
                expiry_epoch,
                max_ticks,
                unit_price,
                deposit_cap,
                max_fee_per_prompt,
                window_secs,
                window_fee_cap,
                authenticator_data,
                client_data_json,
                signature,
                zk_bundle,
                commitment_blind,
                pq_signature,
            }
        }
        ChannelCommand::ReleaseTick {
            tab_id,
            tick,
            delta_ticks,
            cum_fee,
            delta_fee,
            settled_freivalds_ok,
        } => Request::TabTickRelease {
            action: TabTickRelease {
                tab_id,
                tick,
                delta_ticks,
                cum_fee,
                delta_fee,
                settled_freivalds_ok,
            }
            .to_dcbor_bytes(),
        },
        ChannelCommand::Status { channel_id } => Request::ChannelStatus { channel_id },
    };
    let mut client = connect(target).await?;
    print_json(&accepted(client.call(&request).await?)?)
}

#[derive(Args)]
struct TokenArgs {
    /// File holding the kgm_ token, or `-` for stdin. Defaults to $KEYGATE_TOKEN.
    #[arg(long)]
    token_file: Option<PathBuf>,
}

fn hex32(text: &str) -> Result<[u8; 32], String> {
    let mut out = [0u8; 32];
    hex::decode_to_slice(text, &mut out)
        .map_err(|_| "expected 64 hexadecimal digits (32 bytes)".to_owned())?;
    Ok(out)
}

#[derive(Args)]
struct CaveatArgs {
    #[arg(long, requires = "git_ref")]
    git_repo: Option<String>,
    #[arg(long, requires = "git_repo")]
    git_ref: Option<String>,
    /// Require a verified guardrail receipt for this 32-byte policy id (64 hex digits).
    #[arg(
        long,
        value_name = "HEX64",
        value_parser = hex32,
        requires_all = ["guardrail_descriptor_pin", "guardrail_pk"]
    )]
    guardrail_policy: Option<[u8; 32]>,
    /// Expected 32-byte compiled guardrail descriptor pin (64 hex digits).
    #[arg(
        long,
        value_name = "HEX64",
        value_parser = hex32,
        requires_all = ["guardrail_policy", "guardrail_pk"]
    )]
    guardrail_descriptor_pin: Option<[u8; 32]>,
    /// Expected 32-byte guardrail verifier public key (64 hex digits).
    #[arg(
        long,
        value_name = "HEX64",
        value_parser = hex32,
        requires_all = ["guardrail_policy", "guardrail_descriptor_pin"]
    )]
    guardrail_pk: Option<[u8; 32]>,
    /// Require the token's seat to be exactly this.
    #[arg(long)]
    bind_seat: Option<String>,
    #[arg(long)]
    namespace: Option<Namespace>,
    #[arg(long, value_delimiter = ',')]
    rows: Vec<String>,
    #[arg(long, value_delimiter = ',')]
    methods: Vec<String>,
    #[arg(long, value_delimiter = ',')]
    path_prefixes: Vec<String>,
    #[arg(long, value_delimiter = ',')]
    models: Vec<String>,
    #[arg(long)]
    max_request_bytes: Option<usize>,
    /// Cumulative spend ceiling for this token and everything attenuated from it.
    #[arg(long)]
    max_spend_micro_usd: Option<u64>,
    /// Absolute expiry, Unix seconds.
    #[arg(long)]
    expires_at: Option<u64>,
    /// Expiry relative to now, seconds.
    #[arg(long, conflicts_with = "expires_at")]
    ttl_s: Option<u64>,
}

impl CaveatArgs {
    fn caveats(self) -> Fallible<Vec<Caveat>> {
        // A relative expiry needs a working clock; there is no fallback.
        let expires_at = match (self.expires_at, self.ttl_s) {
            (Some(at), _) => Some(at),
            (None, Some(ttl)) => Some(unix_time()?.saturating_add(ttl)),
            (None, None) => None,
        };
        Ok(self.caveat_list(expires_at))
    }

    fn caveat_list(self, expires_at: Option<u64>) -> Vec<Caveat> {
        let list = |items: Vec<String>, make: fn(Vec<String>) -> Caveat| {
            (!items.is_empty()).then(|| make(items))
        };
        let guardrail = match (
            self.guardrail_policy,
            self.guardrail_descriptor_pin,
            self.guardrail_pk,
        ) {
            (Some(policy_id), Some(descriptor_pin), Some(verifier_pk)) => {
                Some(Caveat::GuardrailPolicy(GuardrailPolicy {
                    policy_id,
                    descriptor_pin,
                    verifier_pk,
                }))
            }
            _ => None,
        };
        [
            self.git_repo
                .zip(self.git_ref)
                .map(|(repo, reference)| Caveat::GitRef { repo, reference }),
            guardrail,
            self.bind_seat.map(Caveat::Seat),
            self.namespace.map(Caveat::Namespace),
            list(self.rows, Caveat::Rows),
            list(self.methods, Caveat::Methods),
            list(self.path_prefixes, Caveat::PathPrefixes),
            list(self.models, Caveat::Models),
            self.max_request_bytes.map(Caveat::MaxRequestBytes),
            self.max_spend_micro_usd.map(Caveat::MaxSpendMicroUsd),
            expires_at.map(Caveat::ExpiresAtUnixS),
        ]
        .into_iter()
        .flatten()
        .collect()
    }
}

#[derive(Args)]
struct CallArgs {
    namespace: Namespace,
    row: String,
    method: String,
    /// Plain upstream path, e.g. /v1/messages
    path: String,
    #[arg(long)]
    query: Option<String>,
    /// Extra header, `name: value`. Repeatable; must be allowed by the row.
    #[arg(short = 'H', long = "header")]
    headers: Vec<String>,
    /// Request body file, or `-` for stdin.
    #[arg(long)]
    body_file: Option<PathBuf>,
    /// Binary guardrail verification receipt file.
    #[arg(long)]
    guardrail_receipt_file: Option<PathBuf>,
    /// Distinguishes deliberate repeats of an otherwise identical request.
    #[arg(long)]
    request_id: Option<String>,
    #[arg(long)]
    last_event_id: Option<String>,
    #[command(flatten)]
    token: TokenArgs,
}

fn read_source(path: &Path) -> Fallible<Vec<u8>> {
    let mut bytes = Vec::new();
    if path == Path::new("-") {
        std::io::stdin().lock().read_to_end(&mut bytes)?;
    } else {
        std::fs::File::open(path)?.read_to_end(&mut bytes)?;
    }
    Ok(bytes)
}

impl TokenArgs {
    fn load(&self) -> Fallible<String> {
        let mut raw = match &self.token_file {
            Some(path) => {
                let bytes = read_source(path)?;
                match String::from_utf8(bytes) {
                    Ok(text) => text,
                    Err(e) => {
                        let utf8 = e.utf8_error();
                        let mut bad = e.into_bytes();
                        bad.zeroize();
                        return Err(format!("token file is not valid UTF-8: {utf8}").into());
                    }
                }
            }
            None => std::env::var("KEYGATE_TOKEN")
                .map_err(|_| "no token: set KEYGATE_TOKEN or pass --token-file")?,
        };
        let trimmed = raw.trim().to_owned();
        raw.zeroize();
        Ok(trimmed)
    }
}

impl CallArgs {
    fn into_call(self) -> Fallible<(Namespace, Call)> {
        let token = self.token.load()?;
        let headers = self
            .headers
            .iter()
            .map(|h| {
                let (name, value) = h
                    .split_once(':')
                    .ok_or_else(|| format!("header {h:?} is not `name: value`"))?;
                Ok((name.trim().to_owned(), value.trim().to_owned()))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let body = match &self.body_file {
            Some(path) => read_source(path)?,
            None => Vec::new(),
        };
        let guardrail_receipt = match &self.guardrail_receipt_file {
            Some(path) => Some(read_source(path)?),
            None => None,
        };
        let call = Call {
            token,
            row: self.row,
            method: self.method.to_ascii_uppercase(),
            path: self.path,
            query: self.query,
            headers,
            body,
            request_id: self.request_id,
            last_event_id: self.last_event_id,
            guardrail_receipt,
        };
        Ok((self.namespace, call))
    }
}

fn state_dir(cli_state: &Option<PathBuf>) -> Fallible<&Path> {
    cli_state
        .as_deref()
        .ok_or_else(|| "no state directory: pass --state or set KEYGATE_STATE".into())
}

/// Where the broker is and who it must be.
struct Target {
    state: Option<PathBuf>,
    socket: Option<PathBuf>,
    broker_uid: Option<u32>,
}

async fn connect(target: &Target) -> Fallible<Client> {
    let socket = match (&target.socket, &target.state) {
        (Some(socket), _) => socket.clone(),
        (None, Some(state)) => state.join("keygate.sock"),
        (None, None) => {
            return Err(
                "no broker socket: pass --socket/--state or set KEYGATE_SOCKET/KEYGATE_STATE"
                    .into(),
            )
        }
    };
    let expected = target
        .broker_uid
        .map_or(ExpectedBroker::SocketOwner, ExpectedBroker::Uid);
    Client::connect_expecting(&socket, expected)
        .await
        .map_err(|e| format!("cannot reach the broker at {}: {e}", socket.display()).into())
}

/// Turn a refusal frame into an error; pass everything else through.
fn accepted(response: Response) -> Fallible<Response> {
    match response {
        Response::Error(refusal) => Err(Box::new(refusal)),
        other => Ok(other),
    }
}

fn print_json<T: serde::Serialize>(value: &T) -> Fallible<()> {
    println!("{}", serde_json::to_string_pretty(value)?);
    Ok(())
}

fn init(state: &Path) -> Fallible<()> {
    match Broker::init_state(state) {
        Ok(()) => {}
        Err(keygate_broker::BootError::Seal(keygate_core::seal::SealError::Io(e)))
            if e.kind() == std::io::ErrorKind::AlreadyExists =>
        {
            return Err(format!("{} is already initialized", state.display()).into());
        }
        Err(e) => return Err(e.into()),
    }
    let config = state.join(CONFIG_FILE);
    // `create_new(true)` (`O_CREAT | O_EXCL`) refuses both existing files and
    // symlinks atomically without following them.
    match std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&config)
    {
        Ok(mut file) => {
            // The initializing user is the broker's uid and its first operator.
            file.write_all(config::example(harden::effective_uid()).as_bytes())?;
            file.sync_all()?;
            keygate_core::seal::sync_parent(&config)?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e.into()),
    }
    println!("initialized {}", state.display());
    println!("edit {} and run `keygate serve`", config.display());
    println!(
        "run the broker under its own uid; callers need another uid and a socket they can reach"
    );
    Ok(())
}

async fn serve(state: &Path) -> Fallible<()> {
    // Before any key is read: no core dumps, no same-uid ptrace or
    // /proc/<pid>/mem, private files.
    let hardening = harden::harden_process();
    let uid = harden::effective_uid();
    let config_path = state.join(CONFIG_FILE);
    let text = harden::read_config(&config_path, uid)
        .map_err(|e| format!("{}: {e}", config_path.display()))?;
    let config = Config::parse(&text)?;
    let deployment = config.broker.deployment;
    match deployment {
        Deployment::Separated if !(hardening.not_dumpable && hardening.no_core) => {
            return Err(format!(
                "cannot make this process's memory private to it ({hardening:?}); a separated \
                 deployment does not start without that"
            )
            .into());
        }
        Deployment::Separated => {}
        Deployment::Development => eprintln!(
            "keygate: WARNING: development deployment. Any process of uid {uid} can read the \
             master key, and plain-http loopback upstreams are allowed. Not for shared hosts."
        ),
    }
    let grace = Duration::from_millis(config.broker.shutdown_grace_ms);
    let reachable_by_others = config.broker.socket_mode & 0o077 != 0;
    let gateway = config.broker.http_listen.is_some();
    let broker = Broker::open(state, config, BrokerOptions::default())?;
    let listeners = Listeners::bind(&broker).await?;
    let socket_path = listeners.socket_path.clone();
    eprintln!(
        "keygate: listening on {} as uid {uid} ({} deployment)",
        socket_path.display(),
        broker.status_deployment()
    );
    if let Some(addr) = listeners.http_addr {
        eprintln!("keygate: loopback gateway on http://{addr}");
    }
    if deployment == Deployment::Separated && !reachable_by_others && !gateway {
        eprintln!(
            "keygate: note: the socket is private to uid {uid}, which is not served as a caller; \
             set socket/socket_mode (or http_listen) so callers under other uids can connect"
        );
    }
    for row in broker.rows() {
        eprintln!(
            "keygate: {}/{} -> {} [{}]",
            row.namespace, row.row, row.origin, row.state
        );
    }

    let mut terminate = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
    let outcome = tokio::select! {
        served = listeners.run(broker.clone()) => served.map_err(Into::into),
        _ = tokio::signal::ctrl_c() => Ok(()),
        _ = terminate.recv() => Ok(()),
    };
    // The listeners are gone. Cut what is in flight and give each call a
    // moment to record how it ended; what does not make it is `InFlight`
    // on disk and comes back `Uncertain`, never re-sent.
    let unrecorded = broker.shutdown(grace).await;
    if unrecorded > 0 {
        eprintln!("keygate: {unrecorded} call(s) did not record an outcome before exit; they will be Uncertain");
    }
    let _ = std::fs::remove_file(&socket_path);
    outcome
}

async fn set(
    client: &mut Client,
    namespace: Namespace,
    row: String,
    cut_existing: bool,
    forget_retired: bool,
) -> Fallible<()> {
    use base64::Engine;
    let mut secret = Vec::new();
    std::io::stdin().lock().read_to_end(&mut secret)?;
    while matches!(secret.last(), Some(b'\n' | b'\r')) {
        secret.pop();
    }
    let secret_b64 = base64::engine::general_purpose::STANDARD.encode(&secret);
    secret.zeroize();
    let mut request = Request::Set {
        namespace,
        row,
        secret_b64,
        cut_existing,
        forget_retired,
    };
    let response = client.call(&request).await;
    if let Request::Set { secret_b64, .. } = &mut request {
        secret_b64.zeroize();
    }
    accepted(response?)?;
    println!("ok");
    Ok(())
}

async fn run(cli: Cli) -> Fallible<ExitCode> {
    let Cli {
        state,
        socket,
        broker_uid,
        command,
    } = cli;
    let target = Target {
        state,
        socket,
        broker_uid,
    };
    let state = &target.state;
    match command {
        Command::Init => init(state_dir(state)?)?,
        Command::Serve => serve(state_dir(state)?).await?,
        Command::Channel(command) => channel(&target, command).await?,
        Command::Attenuate { token, caveats } => {
            let narrowed = caveats
                .caveats()?
                .into_iter()
                .try_fold(MacaroonV1::decode(&token.load()?)?, MacaroonV1::attenuate)?;
            println!("{}", narrowed.encode());
        }
        Command::Inspect { token } => {
            let token = MacaroonV1::decode(&token.load()?)?;
            let root = token.root();
            print_json(&serde_json::json!({
                "seat": root.seat,
                "allowed_uid": root.allowed_uid,
                "root_epoch": root.root_epoch,
                "caveats": token.caveats(),
            }))?;
        }
        Command::Hello => {
            let mut client = connect(&target).await?;
            print_json(&accepted(client.call(&Request::Hello).await?)?)?;
        }
        Command::Ls => {
            let mut client = connect(&target).await?;
            if let Response::Rows { rows } = accepted(client.call(&Request::Ls).await?)? {
                for row in rows {
                    println!(
                        "{}\t{}\t{}\tgen={}\tfloor={}\tretired={}\t{}",
                        row.namespace,
                        row.row,
                        row.state,
                        row.generation,
                        row.revoked_floor,
                        row.retired,
                        row.origin
                    );
                }
            }
        }
        Command::Status => {
            let mut client = connect(&target).await?;
            print_json(&accepted(client.call(&Request::Status).await?)?)?;
        }
        Command::Set {
            namespace,
            row,
            cut_existing,
            forget_retired,
        } => {
            let mut client = connect(&target).await?;
            set(&mut client, namespace, row, cut_existing, forget_retired).await?;
        }
        Command::Revoke {
            namespace,
            row,
            forget,
        } => {
            let mut client = connect(&target).await?;
            let request = Request::Revoke {
                namespace,
                row,
                forget,
            };
            accepted(client.call(&request).await?)?;
            println!("revoked");
            if !forget {
                println!(
                    "the old secret is still withheld from responses; `keygate forget` drops it"
                );
            }
        }
        Command::Forget { namespace, row } => {
            let mut client = connect(&target).await?;
            accepted(client.call(&Request::Forget { namespace, row }).await?)?;
            println!("forgotten");
        }
        Command::RevokeSeat { seat } => {
            let mut client = connect(&target).await?;
            accepted(client.call(&Request::RevokeSeat { seat }).await?)?;
            println!("revoked");
        }
        Command::Mint { seat, uid, caveats } => {
            let mut client = connect(&target).await?;
            let request = Request::MintMacaroon {
                seat,
                allowed_uid: uid,
                caveats: caveats.caveats()?,
            };
            if let Response::Token { token } = accepted(client.call(&request).await?)? {
                println!("{token}");
            }
        }
        Command::Authorize { call, stream } => {
            let mut client = connect(&target).await?;
            let (namespace, call) = call.into_call()?;
            let request = match namespace {
                Namespace::Provider => Request::ProviderAuthorize(call),
                Namespace::Service => Request::ServiceAuthorize(ServiceAuthorize { call, stream }),
            };
            print_json(&accepted(client.call(&request).await?)?)?;
        }
        Command::ReconcileGitPush { ticket, call } => {
            let (ns, call) = call.into_call()?;
            if ns != Namespace::Service {
                return Err("Git land requires a service row".into());
            }
            let mut client = connect(&target).await?;
            print_json(&accepted(
                client
                    .call(&Request::ReconcileGitPush { ticket, call })
                    .await?,
            )?)?;
        }
        Command::Forward { call } => {
            let mut client = connect(&target).await?;
            let (namespace, call) = call.into_call()?;
            let request = match namespace {
                Namespace::Provider => Request::ProviderForward(call),
                Namespace::Service => Request::ServiceForward(call),
            };
            if let Response::Reply {
                ticket,
                status,
                body,
                replayed,
                ..
            } = accepted(client.call(&request).await?)?
            {
                eprintln!("keygate: status={status} ticket={ticket} replayed={replayed}");
                std::io::stdout().write_all(&body)?;
            }
        }
        Command::Stream { call } => {
            let mut client = connect(&target).await?;
            let (namespace, call) = call.into_call()?;
            let request = match namespace {
                Namespace::Provider => Request::ProviderStream(call),
                Namespace::Service => Request::ServiceStream(call),
            };
            client.send(&request).await?;
            let mut stdout = std::io::stdout();
            loop {
                match accepted(client.recv().await?)? {
                    Response::Head { ticket, status, .. } => {
                        eprintln!("keygate: status={status} ticket={ticket}")
                    }
                    Response::Chunk { data } => {
                        stdout.write_all(&data)?;
                        stdout.flush()?;
                    }
                    Response::End { summary, spent, .. } => {
                        eprintln!(
                            "keygate: stream ended spent={spent} {}",
                            serde_json::to_string(&summary)?
                        );
                        return Ok(if summary.complete && !spent {
                            ExitCode::SUCCESS
                        } else {
                            ExitCode::from(3)
                        });
                    }
                    _ => return Err("unexpected frame in stream".into()),
                }
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}

#[tokio::main]
async fn main() -> ExitCode {
    match run(Cli::parse()).await {
        Ok(code) => code,
        Err(e) => {
            eprintln!("keygate: {e}");
            ExitCode::FAILURE
        }
    }
}
