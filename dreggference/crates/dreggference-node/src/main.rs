// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runnable `dreggference-node` CLI binary for localnet (`http://127.0.0.1:8899`) and
//! Solana Devnet (`https://api.devnet.solana.com`). Strictly blocks Solana Mainnet-Beta.

use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use dark_pouw::stream_reinspire::{
    derive_epoch_stream_crs, ksk_upload_dispute58_root, DirectStreamSketch, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamPending, StreamQuery, StreamResponse,
};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::Ed448SigningKey;
use dregg_onion::blind_stream::{
    decode_public_key, encode_public_key, BlindEgressRelay, BlindIngressRelay, BlindRelayPolicy,
    BLIND_PUBLIC_KEY_LEN,
};
use dregg_onion::hornet::{
    Decaf448Point, Decaf448Scalar, MlKem768DecapsKey, WorkerKeypair, WorkerPublicKey,
};
use dreggference_node::binwire::{QueryBinReq, SessionSigner};
use dreggference_node::cli_total;
use dreggference_node::chain::{derive_ata, load_keypair_file, ChainClient, RpcChainClient};
use dreggference_node::channel::{
    PqTabPayer, PqTabSessionError, PqTabTerms, StreamAnswer, RECEIPT_MAX_SLOT_SKEW,
};
use dreggference_node::court_watcher::{
    defend_case, list_worker_cases, CourtWatcherConfig, DEFAULT_COURT_POLL,
};
use dreggference_node::http_node::{
    qauth_key_bind_message, submit_tab_claim, HttpWorkerClient, TabClaimRequest, TabSweepPolicy,
    WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServeConfig, WorkerServerConfig,
    DEFAULT_DEFENSE_CACHE_CAPACITY,
    STREAM_CRS,
};
use dreggference_node::dsketch::{
    bonsai_dsketch_spec_from_gguf, build_direct_dsketch_from_ptq1, build_dsketch_bank_from_gguf,
    build_dsketch_from_gguf, direct_dsketch_entry_name, retire_entry, DsketchReader, SketchMacKey,
    DEFAULT_DSKETCH_PACKED_ROWS, SKETCH_BANK_MAX_SLOTS,
};
use dreggference_node::inference::{
    ClientTier, MobileEdgeSpecRunner, Ptq1MatrixWorker, SecurityTier, StreamReinsPireClient,
    DEFAULT_DIM_K,
};
use dreggference_node::operator_keys::{
    derive_operator_keys_from_file, derive_operator_keys_from_keypair,
};
use dreggference_node::gguf_import::w_matrix_root_from_ptq1_tiles;
use dreggference_node::preflight::{run_preflight, PreflightSpec};
use dreggference_node::slot_clock::SlotClock;
use dreggference_node::stream_dispute::{SignedStreamQueryAuth, SignedStreamReceipt};
use dreggference_node::verified_receipt::{
    sketch_verify_direct, ReceiptExpectation, VerifiedReceipt,
};
use dreggference_node::worker_ed448::{WorkerQueryAuth, DEFAULT_SIGNER_CACHE_CAPACITY};
use dreggference_node::operator_enrolment::{register_identity, EnrolmentReport};
use dreggference_sdk::ed448_slash::{node_id_pda, register_node_id_args};
use dreggference_sdk::pay_channel::{
    ix_close_vault, ix_open_pay_channel, ix_open_vault, pay_channel_pda, user_vault_pda,
};
use dreggference_sdk::pq_tab::{ix_finalize_tab_expiry, ix_initiate_tab_expiry, tab_token, TabToken};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_close_operator, ix_init_config,
    ix_register_model, ix_register_stream_model, ix_request_unbond, ix_withdraw_unbond,
    token_2022_program_address,
};
use dreggference_wire::ed448_slash::{OperatorNodeIdentity, NODE_ID_DISC};
use dreggference_node::settlement::settle_pay_channel_ixs;
use dreggference_wire::pay_channel::{
    channel_payer, channel_verifier, release_commitment, ChannelTerms, OpenVaultArgs, PayChannel,
    SettleChannelArgs, UserVault, PAY_CHANNEL_DISC, USER_VAULT_DISC,
};
use dreggference_wire::tab_escrow::{TabEscrow, TabEscrowStatus, MIN_CLAIM_GRACE_SLOTS, PQ_TAB_DISC};
use dreggference_wire::tab_voucher::merkle::{keccak256_block104, MERKLE_TICK_MAX_WIRE_BYTES};
use dreggference_wire::tab_voucher::{TabTickFrame, TabTickVoucher, TAB_VOUCHER_WIRE_BYTES};
use dreggference_wire::protocol::{
    close_operator_accounts, disc, CloseOperatorBlock, InitConfigArgs, ModelRecord, OperatorBond,
    ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs,
    DEFAULT_DISPUTE_OPEN_SLOTS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_DISPUTE_WINDOW_SLOTS,
    NATIVE_SOL_MINT,
};
use dreggference_wire::tab_escrow::MAX_CLAIM_STEP_TICKS;
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
use ed25519_dalek::{Signer as _, SigningKey};
use rand_core::{OsRng, RngCore};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_signer::Signer;
use zeroize::{Zeroize, Zeroizing};

fn print_usage() {
    eprintln!(
        r#"dreggference-node — Post-Quantum Confidential AI Inference Node (Localnet / Devnet)

USAGE:
  dreggference-node [--rpc-url <URL>] [--program-id <PUBKEY>] <SUBCOMMAND> [OPTIONS]

GLOBAL OPTIONS:
  --rpc-url <URL>        Solana JSON-RPC URL (default: $DREGG_RPC_URL or http://127.0.0.1:8899)
  --program-id <PUBKEY>  Deployed dreggference-program ID (or $DREGG_PROGRAM_ID)

ON-CHAIN ADMIN, PREFLIGHT, USERVAULT/PAYCHANNEL & DRGTAB01 ESCROWS:
  preflight              Check all 4 Devnet/localnet deployment phases before serving real traffic
                         ([--rpc-url URL] [--program-id ID] [--court-id ID] [--zk-verifier-id ID]
                          [--operator PUBKEY | --keypair KP] [--ed448-key FILE] [--mldsa44-pk-hash HEX64])
  operator-keys          Derive deterministic single-seed Ed25519 + Ed448 + X448 + ML-DSA-44 operator keys
                         (--keypair KP_OR_SEED [--write-ed448-key FILE])
  init-config            Initialize the ProtocolConfig PDA (DRGCONF5, 174 B); --challenge-window-slots
                         defaults to 14,400 and is refused below 1,500 without --unsafe-dev-short-window
  register-model         Register a stream-disputable PTQ1_0 model with non-zero Dispute58 w_mat_root
                         (--w-mat-root-hex HEX64 | --weights PTQ1 | --matrix K:N:PATH... | --import-dir DIR |
                          --dsketch DRGSKT04; pass --registry-only for a non-stream record that cannot back tabs)
  bond                   Bond Token-2022 $DREGG stake into an OperatorBondVault PDA (DRGOPBD4)
  unbond                 Start the unbond cooldown for N atoms of bonded stake (--keypair KP --amount N)
  withdraw-unbond        Withdraw the unbonding stake once its cooldown and any dispute lock have passed
                         (--keypair KP [--dregg-mint MINT] [--operator-ata ATA])
  close-operator         Close a fully drained operator (nothing bonded or unbonding, no open dispute, past
                         every withdraw lock and replaced-key slash window): closes the bond, its vault,
                         the OperatorNodeIdentity and pending PoP jobs, returning all their rent
                         (--keypair KP [--operator-ata ATA] for any residual vault $DREGG)
  register-node-id       Register the bonded operator's Ed448 + ML-DSA-44 identity on chain (DRGNDID1) and
                         prove possession of it (--keypair KP [--ed448-key FILE --x448-pk HEX --ed448-pq-root HEX];
                         omitting --ed448-key derives Ed448 + X448 + pq_root + ML-DSA-44 deterministically from --keypair;
                         resumes an interrupted registration from the chain; an all-zero pq_root is refused)
  enrol                  From nothing to listed in the registry: register the model if absent, bond $DREGG,
                         register and prove the node identity, publish the endpoint record (DRGOPEP1)
                         (--keypair KP; a confidential worker's --offer-url https://… with --session-url wss://…
                         [--session-url …], a market operator's --route iroh://…, or both;
                         [--bond ATOMS] [--dregg-account ATA] [--model-id N] [register-node-id key flags]
                         [register-model flags, used only when the model record is absent]; resumable)
  open-vault             Open a dynamic UserVault PDA (DRGUVLT1) in SOL or Token-2022 $DREGG/SPL
                         (--keypair KP --deposit ATOMS [--mint MINT [--owner-token ATA] --decimals D] [--nonce HEX64])
  open-channel           Open a PayChannel PDA (DRGPCHN1) backed by Merkle PayWord ticks against a UserVault
                         (--keypair KP --vault PDA --payee PUBKEY --cap-ticks N --unit-price ATOMS
                          [--log2-len 6] [--log2-chains 6] [--split-recipient PUBKEY --split-bps N]
                          --session-out FILE [--resume-open])
  settle-channel         Settle N Merkle PayWord ticks of a PayChannel in 1 tx (--keypair KP --channel-session FILE
                         --ticks N [--release])
  close-vault            Close an empty-channel UserVault PDA and reclaim free balance + rent
                         (--keypair KP --vault PDA [--owner-token ATA])
  open-tab               Open a post-quantum DRGTAB01 PayWord escrow (SOL, or Token-2022 $DREGG / SPL with
                         --mint) and write the payer session file (--keypair KP --worker PUBKEY --model-id ID
                         --max-ticks N --unit-price ATOMS --expiry-slots N [--claim-grace-slots N]
                         [--mint MINT [--payer-token ACCOUNT] --decimals D] [--payer-pq-root HEX]
                         --session-out FILE [--resume-open])
                         For an uncertain open-tab or open-channel, repeat the original command
                         with --resume-open. The stored terms and absolute expiry stay fixed.
  expire-tab             Refund an expired escrow to its payer: INITIATE_TAB_EXPIRY, then FINALIZE_TAB_EXPIRY
                         once the public window has elapsed (--keypair KP --tab PDA [--payer-token ACCOUNT])
  claim-tab              Land a PayWord voucher as CLAIM_PQ_TAB_TICKS checkpoints; funds go to the escrow's
                         committed payees (--keypair KP --tab PDA --voucher HEX216 | --tick N --preimage HEX)
  status                 Inspect live DRGCONF5 ProtocolConfig, OperatorBonds, Identities, UserVaults, PayChannels, and DRGTAB01 escrows

OFF-CHAIN PREPARATION:
  import-gguf            Transcode the PTQ1_0 projection tensors of a GGUF v3 file into column-tile .ptq1
                         files plus import.json (--gguf FILE --out-dir DIR [--layers A..B | A..=B]
                         [--compute-court-roots] [--security 80|128])
  export-sketch          Export indexed DRGSKT04 direct zero-weight client verification entries
                         (--weights FILE --dim-k K --dim-n N | --matrix K:N:FILE ... | --import-dir DIR --out model.dsketch)
                         and print the Dispute58 w_mat_root the cache is bound to
  attest-raa-sketch      Registrar: sign matrix I's RAA PIR sketch root for thin clients (--matrix K:N:FILE ...
                         | --import-dir DIR --matrix-idx I --model-id N --keypair REGISTRAR --out att.json
                         [--ed448-key FILE] [--packed-rows R] [--security 80|128] [--cluster-genesis HEX64 [--crs-epoch N]]);
                         signs with the ML-DSA-44 key the registrar's OperatorNodeIdentity pins
  fetch-dsketch          Zero-weight client: fetch a packed SketchBank over 1-server RAA PIR (--pir-fetch-sketch
                         WORKER_URL --pir-attestation att.json --model-id N --matrix-idx I --out bank.dsketch
                         [--packed-rows R] [--slots S] [--sketch-keyfile FILE] [--cluster-genesis HEX64 [--crs-epoch N]]);
                         the attestation is checked against the on-chain ModelRecord before any PIR query.
                         Workers serve RAA PIR with `serve --raa-pir-rows R`.
  build-dsketch          Stream-build packed DRGSKT04 entries from a Bonsai GGUF
                         (--gguf FILE --out FILE [--security everyday80|standard128] [--packed-rows 1|2|4|8]
                         [--bank-slots N]: N independent single-use probe slots per matrix (SketchBank))
                         Both take [--sketch-keyfile FILE] [--cluster-genesis HEX64 [--crs-epoch N]]: every
                         cache is MACed under the client secret (default: auto-created 0600
                         sketch-mac.key in the user state dir) and tagged with the derived epoch CRS.

NETWORKED BINARY (`DRGBIN01`) & HTTP/1.1 KEEP-ALIVE NODES:
  blind-relay          Run a DRGBLND1 tunnel hop (--role ingress|egress --listen HOST:PORT
                         --key-file FILE --allow-next HOST:PORT... [--allow-ingress PK_HEX]...).
                         Creates a 120-byte key seed if FILE does not exist and prints the 2,480-hex
                         hybrid public key. Next hops are refused unless listed; an egress relay
                         serves only the ingress relays whose public keys it is given.
  serve                  Run GPU worker (--listen HOST:PORT --weights FILE [--matrix K:N:FILE ...] --keypair KP
                         [--derive-operator-keys --ed448-journal FILE | --ed448-key FILE --ed448-journal FILE]
                         [--ed448-epoch N] [--ed448-pq-root HEX] [--ed448-cache-capacity N]
                         [--defense-cache-capacity N >= 4096] [--court-id ID] [--court-poll-secs N]
                         [--min-unit-price ATOMS] [--min-claim-payout ATOMS] [--claim-sweep-secs N]
                         [--claim-expiry-margin-slots N] [--admin-token-file FILE])
                         --stapled-gguf FILE attaches chat. Paid workers require --allow-unbilled-chat
                         to serve chat without charging a tab.
                         Answers every Dispute58 case against --keypair from its retained defenses
                         (court from --court-id or the on-chain ProtocolConfig) and claims its escrows.
                         --signer-socket PATH [--signer-uid UID] [--worker-journal FILE] instead of the
                         key flags: hold no private key, sign through a running signer-daemon
  signer-daemon          Hold the operator keys out of the worker process (--socket PATH --keypair KP
                         [--derive-operator-keys --ed448-journal FILE | --ed448-key FILE --ed448-journal FILE]
                         [--ed448-epoch N] [--ed448-pq-root HEX] [--ed448-cache-capacity N]
                         [--court-id ID ...] [--allow-uid UID ...] [--max-cu-price MICROLAMPORTS]
                         [--max-solana-signatures-per-minute N]); the socket is 0600 in a private
                         directory and serves only the daemon's own uid and --allow-uid peers
  defend                 Answer Dispute58 cases against --keypair without serving: same key, weight and
                         --ed448-journal flags as serve (defenses replay from the journal); [--once]
                         defends the live cases and exits
  query                  Stream verified confidential queries, paying each verified answer in DTIK0001
                         PayWord ticks (--worker URL --tab-session FILE --keypair PAYER [--claim] ...)
                         --discover-workers URL[,URL...] --model-id N [--min-bond N] replaces --worker:
                         each URL's signed DRGWADV1 advert is admitted only if its operator is verified,
                         bonded (>= --min-bond), not unbonding, and pinned to the advert's Ed448 and
                         ML-DSA-44 keys on chain for this model; a bond-weighted draw over operators
                         hosting --matrix-idx is re-checked live, and the worker must answer with the
                         advert's identity
                         Tiers: --client-tier laptop (mmap --weights) | mobile (--dsketch|--dsketch-cache + EdgeSovereignHead/SpecBatcher T=8)
                                | browser (--dsketch|--dsketch-cache only, 0 B weights).
                         A cache must verify under the client secret (--sketch-keyfile FILE, default the
                         auto-created 0600 sketch-mac.key), carry the --cluster-genesis/--crs-epoch CRS, and
                         be bound to the escrow model's on-chain w_mat_root; otherwise the query is refused.
                         --security 80|128 pins the exact StreamReinsPIRe profile (default 80).
                         This buys a direct encrypted matrix answer over DRGBIN01 with wavefront
                         KSK pre-staging and b*-only downlink. Staged keys remain in the worker's
                         bounded cache until replacement or LRU eviction. For BSGS or stapled generation,
                         use bonsai-infer --in-process-dev.
"#
    );
    eprintln!("{}", cli_total::USAGE);
}

struct ArgParser {
    args: Vec<String>,
    idx: usize,
}

impl ArgParser {
    fn new(args: Vec<String>) -> Self {
        Self { args, idx: 0 }
    }
    fn peek(&self) -> Option<&str> {
        self.args.get(self.idx).map(String::as_str)
    }
    fn next(&mut self) -> Option<String> {
        if self.idx < self.args.len() {
            let s = self.args[self.idx].clone();
            self.idx += 1;
            Some(s)
        } else {
            None
        }
    }
    fn take_val(&mut self, flag: &str) -> Result<String, String> {
        self.next()
            .ok_or_else(|| format!("missing value for {flag}"))
    }
}

/// Fault-injection and insecure-parameter flags exist only in a build with the
/// `fault-injection` feature. Any other build refuses them, and has no code that acts on them.
fn fault_flag(flag: &str) -> Result<(), String> {
    if cfg!(feature = "fault-injection") {
        Ok(())
    } else {
        Err(format!("{flag} needs a build with --features fault-injection"))
    }
}

fn parse_addr(s: &str, name: &str) -> Result<Address, String> {
    s.parse::<Address>()
        .map_err(|e| format!("invalid {name} pubkey '{s}': {e}"))
}

fn parse_hex_fixed<const N: usize>(s: &str, name: &str) -> Result<[u8; N], String> {
    let clean = s.strip_prefix("0x").unwrap_or(s);
    if clean.len() != N * 2 {
        return Err(format!("{name} must be {} hex chars", N * 2));
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&clean[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("invalid hex in {name}: {e}"))?;
    }
    Ok(out)
}

fn hex_of(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn load_ed448_signing_key(path: &std::path::Path) -> Result<Ed448SigningKey, String> {
    let raw = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if raw.len() == 57 {
        let seed: [u8; 57] = raw.try_into().expect("57");
        return Ok(Ed448SigningKey::from_seed(seed));
    }
    if let Ok(s) = std::str::from_utf8(&raw) {
        let trimmed = s.trim();
        if let Ok(seed) = parse_hex_fixed::<57>(trimmed, "ed448-key") {
            return Ok(Ed448SigningKey::from_seed(seed));
        }
        if let Ok(bytes) = serde_json::from_str::<Vec<u8>>(trimmed) {
            if bytes.len() == 57 || bytes.len() == 114 {
                let seed: [u8; 57] = bytes[..57].try_into().expect("57");
                return Ok(Ed448SigningKey::from_seed(seed));
            }
        }
    }
    Err(format!(
        "{}: expected 57-byte Ed448 seed (57 raw bytes, 114 hex chars, or 57/114-byte JSON array)",
        path.display()
    ))
}

fn run() -> Result<(), String> {
    let raw: Vec<String> = env::args().skip(1).collect();
    if raw.is_empty() || raw.iter().any(|a| a == "-h" || a == "--help") {
        print_usage();
        return Ok(());
    }

    let mut rpc_url =
        env::var("DREGG_RPC_URL").unwrap_or_else(|_| "http://127.0.0.1:8899".to_string());
    let mut program_id_opt = env::var("DREGG_PROGRAM_ID").ok();

    let mut p = ArgParser::new(raw);
    while let Some(tok) = p.peek() {
        match tok {
            "--rpc-url" => {
                p.next();
                rpc_url = p.take_val("--rpc-url")?;
            }
            "--program-id" => {
                p.next();
                program_id_opt = Some(p.take_val("--program-id")?);
            }
            _ => break,
        }
    }

    let sub = p
        .next()
        .ok_or_else(|| "missing subcommand (run with --help)".to_string())?;

    if cli_total::handles(&sub) {
        let rest = std::iter::from_fn(|| p.next()).collect();
        return cli_total::run(&sub, &rpc_url, program_id_opt.as_deref(), rest);
    }

    // Offline preparation subcommands do not require RPC or --program-id.
    match sub.as_str() {
        "import-gguf" => return cmd_import_gguf(&mut p),
        "export-sketch" => return cmd_export_sketch(&mut p),
        "build-dsketch" => return cmd_build_dsketch(&mut p),
        "blind-relay" => return cmd_blind_relay(&mut p),
        "operator-keys" => return cmd_operator_keys(&mut p),
        "preflight" => return cmd_preflight(rpc_url, program_id_opt, &mut p),
        _ => {}
    }

    let program_id = parse_addr(
        program_id_opt
            .as_deref()
            .ok_or("missing --program-id (or DREGG_PROGRAM_ID)")?,
        "program-id",
    )?;

    match sub.as_str() {
        "serve" => return cmd_serve(rpc_url, program_id, &mut p, ServeMode::Serve),
        "signer-daemon" => return cmd_signer_daemon(rpc_url, program_id, &mut p),
        "defend" => return cmd_serve(rpc_url, program_id, &mut p, ServeMode::Defend),
        "query" => return cmd_query(rpc_url, program_id, &mut p),
        _ => {}
    }

    let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;

    match sub.as_str() {
        "init-config" => cmd_init_config(&mut rpc, program_id, &mut p),
        "fetch-dsketch" => cmd_fetch_dsketch(&rpc, program_id, &mut p),
        "attest-raa-sketch" => cmd_attest_raa_sketch(&rpc, program_id, &mut p),
        "register-model" => cmd_register_model(&mut rpc, program_id, &mut p),
        "bond" => cmd_bond(&mut rpc, program_id, &mut p),
        "unbond" => cmd_unbond(&mut rpc, program_id, &mut p),
        "withdraw-unbond" => cmd_withdraw_unbond(&mut rpc, program_id, &mut p),
        "close-operator" => cmd_close_operator(&mut rpc, program_id, &mut p),
        "register-node-id" => cmd_register_node_id(&mut rpc, program_id, &mut p),
        "enrol" => cmd_enrol(&mut rpc, program_id, &mut p),
        "open-vault" => cmd_open_vault(&mut rpc, program_id, &mut p),
        "open-channel" => cmd_open_channel(&mut rpc, program_id, &mut p),
        "settle-channel" => cmd_settle_channel(&mut rpc, program_id, &mut p),
        "close-vault" => cmd_close_vault(&mut rpc, program_id, &mut p),
        "open-tab" => cmd_open_tab(&mut rpc, program_id, &mut p),
        "expire-tab" => cmd_expire_tab(&mut rpc, program_id, &mut p),
        "claim-tab" => cmd_claim_tab(&mut rpc, program_id, &mut p),
        "status" => cmd_status(&rpc, program_id, &genesis),
        other => Err(format!("unknown subcommand '{other}' (run with --help)")),
    }
}

/// `fetch-dsketch --pir-fetch-sketch URL`: a zero-weight client obtains a packed SketchBank for one
/// matrix over 1-server RAA PIR. The registrar's attestation is checked against the on-chain
/// `ModelRecord` and the server's layer before the first PIR query; the bank is MACed under the
/// client secret and bound to the attested weight commitment.
fn cmd_fetch_dsketch(rpc: &RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    use dreggference_node::sketch_pir::{
        fetch_pir_sketch_bank, fetch_registrar_identity, HttpRaaPirOracle, PirSketchExpectation, RaaSketchAttestation,
    };
    let mut url: Option<String> = None;
    let mut attestation: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut model_id: Option<u64> = None;
    let mut matrix_idx: u32 = 0;
    let mut packed_rows: usize = DEFAULT_DSKETCH_PACKED_ROWS;
    let mut slots: usize = dreggference_node::dsketch::DEFAULT_SKETCH_BANK_SLOTS;
    let mut keyfile: Option<PathBuf> = None;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--pir-fetch-sketch" => url = Some(p.take_val("--pir-fetch-sketch")?),
            "--pir-attestation" => attestation = Some(PathBuf::from(p.take_val("--pir-attestation")?)),
            "--out" => out = Some(PathBuf::from(p.take_val("--out")?)),
            "--model-id" => model_id = Some(p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?),
            "--matrix-idx" => matrix_idx = p.take_val("--matrix-idx")?.parse().map_err(|e| format!("{e}"))?,
            "--packed-rows" => packed_rows = p.take_val("--packed-rows")?.parse().map_err(|_| "bad --packed-rows")?,
            "--slots" => slots = p.take_val("--slots")?.parse().map_err(|_| "bad --slots")?,
            "--sketch-keyfile" => keyfile = Some(PathBuf::from(p.take_val("--sketch-keyfile")?)),
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(&p.take_val("--cluster-genesis")?, "cluster-genesis")?
            }
            "--crs-epoch" => crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?,
            other => return Err(format!("unknown option for fetch-dsketch: '{other}'")),
        }
    }
    let url = url.ok_or("missing --pir-fetch-sketch <worker URL>")?;
    let out = out.ok_or("missing --out <bank.dsketch>")?;
    let model_id = model_id.ok_or("missing --model-id")?;
    if !(1..=SKETCH_BANK_MAX_SLOTS).contains(&slots) {
        return Err(format!("--slots takes 1..={SKETCH_BANK_MAX_SLOTS}"));
    }
    let att = RaaSketchAttestation::load(&attestation.ok_or("missing --pir-attestation <registrar attestation JSON>")?)
        .map_err(|e| e.to_string())?;
    let crs = epoch_stream_crs(&cluster_genesis, crs_epoch)?;
    let key = SketchMacKey::load_or_create(keyfile.as_deref()).map_err(|e| e.to_string())?;
    let model = rpc.fetch_model(&program_id, model_id).map_err(|e| format!("ModelRecord {model_id}: {e}"))?;
    let slot = rpc.get_slot().map_err(|e| format!("getSlot: {e}"))?;
    let registrar_identity = fetch_registrar_identity(rpc, &program_id, &Address::from(model.registrar))
        .map_err(|e| e.to_string())?;
    let oracle = HttpRaaPirOracle::connect(&url, matrix_idx, packed_rows, false).map_err(|e| e.to_string())?;
    let expect = PirSketchExpectation {
        program_id: program_id.to_bytes(),
        model: &model,
        crs,
        attestation: &att,
        registrar_identity: &registrar_identity,
        slot,
    };
    let bytes = fetch_pir_sketch_bank(
        &out,
        &key,
        &direct_dsketch_entry_name(matrix_idx),
        &oracle,
        &expect,
        slots,
        &SeedSource::OsEntropy,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "fetch-dsketch OK | format=DRGSKT04 SketchBank model_id={model_id} matrix={matrix_idx} packed_rows={packed_rows} slots={slots} raa_root={} w_mat_root={} bytes={bytes} out={}",
        hex_of(&oracle.raa_root),
        hex_of(&model.w_mat_root),
        out.display()
    );
    Ok(())
}

/// `attest-raa-sketch`: the model registrar (holding the weights and the registering keypair)
/// derives matrix `I`'s packed layer and RAA sketch root and signs the attestation thin clients
/// check before fetching sketches over PIR, with the `ML-DSA-44` key its `OperatorNodeIdentity`
/// pins (derived from `--ed448-key` when given, else from `--keypair` as `register-node-id` does).
fn cmd_attest_raa_sketch(rpc: &RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    use dark_pouw::stream_reinspire::{default_packed_block_cols, PackedStreamServerLayer};
    use dreggference_node::gguf_import::w_matrix_root_from_ptq1_tiles;
    use dreggference_node::receipt_pq::ReceiptPqKey;
    use dreggference_node::sketch_pir::{fetch_registrar_identity, raa_sketch_root, RaaSketchAttestation};
    let mut specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut keypair: Option<PathBuf> = None;
    let mut ed448_key: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut model_id: Option<u64> = None;
    let mut matrix_idx: usize = 0;
    let mut packed_rows: usize = DEFAULT_DSKETCH_PACKED_ROWS;
    let mut security = SecurityTier::Everyday80;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--matrix" => specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--import-dir" => {
                let dir = PathBuf::from(p.take_val("--import-dir")?);
                let m = dreggference_node::gguf_import::ImportManifest::load(&dir).map_err(|e| e.to_string())?;
                specs.extend(m.matrix_specs(&dir));
            }
            "--keypair" => keypair = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--ed448-key" => ed448_key = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--out" => out = Some(PathBuf::from(p.take_val("--out")?)),
            "--model-id" => model_id = Some(p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?),
            "--matrix-idx" => matrix_idx = p.take_val("--matrix-idx")?.parse().map_err(|e| format!("{e}"))?,
            "--packed-rows" => packed_rows = p.take_val("--packed-rows")?.parse().map_err(|_| "bad --packed-rows")?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|_| "bad --security")?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(&p.take_val("--cluster-genesis")?, "cluster-genesis")?
            }
            "--crs-epoch" => crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?,
            other => return Err(format!("unknown option for attest-raa-sketch: '{other}'")),
        }
    }
    let model_id = model_id.ok_or("missing --model-id")?;
    let out = out.ok_or("missing --out <attestation.json>")?;
    let kp = load_keypair_file(&keypair.ok_or("missing --keypair <registrar keypair>")?).map_err(|e| e.to_string())?;
    let seed: [u8; 32] = kp.to_bytes()[..32].try_into().map_err(|_| "bad registrar keypair")?;
    let registrar = SigningKey::from_bytes(&seed);
    let model = rpc.fetch_model(&program_id, model_id).map_err(|e| format!("ModelRecord {model_id}: {e}"))?;
    if model.registrar != registrar.verifying_key().to_bytes() {
        return Err(format!("--keypair is not model {model_id}'s on-chain registrar"));
    }
    let registrar_pq = match &ed448_key {
        Some(path) => ReceiptPqKey::from_ed448(&load_ed448_signing_key(path)?),
        None => derive_operator_keys_from_keypair(&kp).mldsa44,
    };
    let identity = fetch_registrar_identity(rpc, &program_id, &Address::from(model.registrar))
        .map_err(|e| e.to_string())?;
    let slot = rpc.get_slot().map_err(|e| format!("getSlot: {e}"))?;
    if identity.verified != 1 || !identity.accepts_mldsa_pin_at(slot, &registrar_pq.pk_hash()) {
        return Err(format!(
            "the registrar's OperatorNodeIdentity does not pin this ML-DSA-44 key ({}); run register-node-id first",
            hex_of(&registrar_pq.pk_hash())
        ));
    }
    let workers = specs
        .iter()
        .map(|(k, n, path)| Ptq1MatrixWorker::from_mmap(1, *k, *n, path).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, String>>()?;
    if matrix_idx >= workers.len() {
        return Err(format!("--matrix-idx {matrix_idx} names none of the {} --matrix files", workers.len()));
    }
    let entries = workers
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let (root, _) = w_matrix_root_from_ptq1_tiles(w.weight_tiles(), w.k_cols as usize, w.n_cols as usize)
                .map_err(|e| e.to_string())?;
            Ok(ManifestEntry { matrix_idx: i as u32, dim_k: w.k_cols, dim_n: w.n_cols, matrix_ptq1_root: root })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let (model_root, path) = dreggference_wire::receipt::manifest_tree(sha256, &entries, matrix_idx)
        .ok_or("invalid ModelManifest entries")?;
    if model_root != model.w_mat_root {
        return Err(format!("these matrices' Dispute58 commitment {} is not model {model_id}'s w_mat_root", hex_of(&model_root)));
    }
    let crs = epoch_stream_crs(&cluster_genesis, crs_epoch)?;
    let iw = workers[matrix_idx].to_int_weight(&format!("matrix-{matrix_idx}")).map_err(|e| e.to_string())?;
    let params = security.stream_profile().params();
    let bc = default_packed_block_cols(params.n, iw.k, packed_rows).ok_or("no packed geometry for this matrix")?;
    let (srv, _mask) = PackedStreamServerLayer::setup(&params, &crs, matrix_idx as u64, &iw, packed_rows, bc)
        .map_err(|e| format!("{e:?}"))?;
    let raa_root = raa_sketch_root(&srv.public, &iw).map_err(|e| e.to_string())?;
    let att = RaaSketchAttestation::sign(
        &registrar_pq,
        model.registrar,
        program_id.to_bytes(),
        model_id,
        matrix_idx as u32,
        &srv.public,
        entries[matrix_idx].matrix_ptq1_root,
        raa_root,
        if entries.len() == 1 { Vec::new() } else { path },
    );
    std::fs::write(&out, serde_json::to_vec_pretty(&att.to_json()).map_err(|e| e.to_string())?)
        .map_err(|e| format!("{}: {e}", out.display()))?;
    println!(
        "attest-raa-sketch OK | model_id={model_id} matrix={matrix_idx} packed_rows={packed_rows} raa_root={} out={}",
        hex_of(&raa_root),
        out.display()
    );
    Ok(())
}

fn parse_matrix_spec(spec: &str) -> Result<(u32, u32, PathBuf), String> {
    let mut parts = spec.splitn(3, ':');
    let k: u32 = parts
        .next()
        .ok_or("bad --matrix spec (expected K:N:PATH)")?
        .parse()
        .map_err(|_| "bad K in --matrix K:N:PATH")?;
    let n: u32 = parts
        .next()
        .ok_or("bad --matrix spec (expected K:N:PATH)")?
        .parse()
        .map_err(|_| "bad N in --matrix K:N:PATH")?;
    let path = PathBuf::from(
        parts
            .next()
            .ok_or("bad --matrix spec (expected K:N:PATH)")?,
    );
    Ok((k, n, path))
}

/// `A..B` (half-open) or `A..=B` (inclusive) block range.
fn parse_layer_range(s: &str) -> Result<std::ops::Range<u32>, String> {
    let bad = || format!("bad --layers '{s}' (expected A..B or A..=B)");
    let (a, b, inclusive) = match s.split_once("..=") {
        Some((a, b)) => (a, b, true),
        None => {
            let (a, b) = s.split_once("..").ok_or_else(bad)?;
            (a, b, false)
        }
    };
    let (a, b): (u32, u32) = (a.parse().map_err(|_| bad())?, b.parse().map_err(|_| bad())?);
    let end = if inclusive { b.checked_add(1).ok_or_else(bad)? } else { b };
    if a >= end {
        return Err(bad());
    }
    Ok(a..end)
}

fn cmd_import_gguf(p: &mut ArgParser) -> Result<(), String> {
    let (mut gguf, mut out_dir, mut layers) = (None, None, None);
    let mut opts = dreggference_node::gguf_import::ImportOptions::default();
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--gguf" => gguf = Some(PathBuf::from(p.take_val("--gguf")?)),
            "--out-dir" => out_dir = Some(PathBuf::from(p.take_val("--out-dir")?)),
            "--layers" => layers = Some(parse_layer_range(&p.take_val("--layers")?)?),
            "--compute-court-roots" => opts.compute_court_roots = true,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|_| "bad --security")?;
                opts.security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--allow-insecure-test-ring" => {
                fault_flag("--allow-insecure-test-ring")?;
                let n: usize = p
                    .take_val("--allow-insecure-test-ring")?
                    .parse()
                    .map_err(|_| "bad --allow-insecure-test-ring")?;
                opts.stream_params_override = Some(StreamParams::insecure_test(n));
            }
            other => return Err(format!("unknown option for import-gguf: '{other}'")),
        }
    }
    let gguf = gguf.ok_or("missing --gguf <path>")?;
    let out_dir = out_dir.ok_or("missing --out-dir <dir>")?;
    let m = dreggference_node::gguf_import::import_gguf_with_options(&gguf, &out_dir, layers, opts)
        .map_err(|e| e.to_string())?;
    for x in &m.matrices {
        println!(
            "  [{}] {} K={} N={} mode={:?} col_scales={} max_step={:.6e} scale_rel_err max={:.4} mean={:.5} rms={:.5} root={}{}{}",
            x.matrix_idx,
            x.tensor,
            x.dim_k,
            x.dim_n,
            x.scale_mode,
            x.col_scales.len(),
            x.scale_step,
            x.max_scale_rel_err,
            x.mean_scale_rel_err,
            x.rms_scale_rel_err,
            x.weight_root,
            x.w_mat_root
                .as_deref()
                .map(|r| format!(" w_mat_root={r}"))
                .unwrap_or_default(),
            x.h_mat_root
                .as_deref()
                .map(|r| format!(" h_mat_root={r}"))
                .unwrap_or_default()
        );
    }
    println!(
        "import-gguf OK | arch={} hadamard_v={} block={} mtp={} court_roots={} matrices={} manifest_root={} out={}",
        m.architecture.as_deref().unwrap_or("?"),
        m.hadamard.as_ref().map(|h| h.version).unwrap_or(0),
        m.hadamard.as_ref().map(|h| h.block_size).unwrap_or(0),
        m.has_mtp,
        opts.compute_court_roots,
        m.matrices.len(),
        m.manifest_root,
        out_dir.display()
    );
    Ok(())
}

/// The public matrix seed of deployment `cluster_genesis` at `crs_epoch` (the base seed when both are zero).
fn epoch_stream_crs(cluster_genesis: &[u8; 32], crs_epoch: u64) -> Result<[u8; 32], String> {
    if crs_epoch != 0 && cluster_genesis == &[0u8; 32] {
        return Err("--crs-epoch requires a nonzero --cluster-genesis".into());
    }
    Ok(derive_epoch_stream_crs(&STREAM_CRS, cluster_genesis, crs_epoch))
}

fn cmd_build_dsketch(p: &mut ArgParser) -> Result<(), String> {
    let mut gguf: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut security = SecurityTier::Everyday80;
    let mut packed_rows = DEFAULT_DSKETCH_PACKED_ROWS;
    let mut bank_slots: Option<usize> = None;
    let mut keyfile: Option<PathBuf> = None;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--gguf" => gguf = Some(PathBuf::from(p.take_val("--gguf")?)),
            "--bank-slots" => {
                let n: usize = p.take_val("--bank-slots")?.parse().map_err(|_| "bad --bank-slots")?;
                if !(1..=SKETCH_BANK_MAX_SLOTS).contains(&n) {
                    return Err(format!("--bank-slots takes 1..={SKETCH_BANK_MAX_SLOTS}"));
                }
                bank_slots = Some(n);
            }
            "--sketch-keyfile" => keyfile = Some(PathBuf::from(p.take_val("--sketch-keyfile")?)),
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(&p.take_val("--cluster-genesis")?, "cluster-genesis")?
            }
            "--crs-epoch" => crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?,
            "--out" => out = Some(PathBuf::from(p.take_val("--out")?)),
            "--security" => {
                security = match p.take_val("--security")?.to_ascii_lowercase().as_str() {
                    "everyday80" | "80" => SecurityTier::Everyday80,
                    "standard128" | "128" => SecurityTier::Standard128,
                    _ => return Err("--security expects everyday80 or standard128".into()),
                };
            }
            "--packed-rows" => {
                packed_rows = p.take_val("--packed-rows")?.parse().map_err(|_| "bad --packed-rows")?;
                if !matches!(packed_rows, 1 | 2 | 4 | 8) {
                    return Err("--packed-rows takes 1, 2, 4, or 8".into());
                }
            }
            other => return Err(format!("unknown option for build-dsketch: '{other}'")),
        }
    }
    let gguf = gguf.ok_or("missing --gguf <path>")?;
    let out = out.ok_or("missing --out <model.dsketch>")?;
    let stream_crs = epoch_stream_crs(&cluster_genesis, crs_epoch)?;
    let key = SketchMacKey::load_or_create(keyfile.as_deref()).map_err(|e| e.to_string())?;
    let spec = bonsai_dsketch_spec_from_gguf(
        &gguf,
        security.stream_profile().params(),
        stream_crs,
        packed_rows,
        true,
    )
    .map_err(|e| e.to_string())?;
    let entries = spec.tensors.len();
    let report = match bank_slots {
        Some(slots) => build_dsketch_bank_from_gguf(&gguf, &out, &key, &spec, slots, &SeedSource::OsEntropy),
        None => build_dsketch_from_gguf(&gguf, &out, &key, &spec, &SeedSource::OsEntropy),
    }
    .map_err(|e| e.to_string())?;
    println!(
        "build-dsketch OK | format=DRGSKT04 entries={} bank_slots={} tier={} crs={} packed_rows={} bytes={} max_tensor_bytes={} out={}",
        entries,
        bank_slots.unwrap_or(0),
        security.name(),
        hex_of(&stream_crs),
        packed_rows,
        report.file_bytes,
        report.max_tensor_bytes,
        out.display()
    );
    Ok(())
}

fn cmd_export_sketch(p: &mut ArgParser) -> Result<(), String> {
    let mut weights_path: Option<PathBuf> = None;
    let mut matrix_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = DEFAULT_DIM_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: usize = 1;
    let mut security = SecurityTier::Everyday80;
    let mut test_ring_n: Option<usize> = None;
    let mut keyfile: Option<PathBuf> = None;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--sketch-keyfile" => keyfile = Some(PathBuf::from(p.take_val("--sketch-keyfile")?)),
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(&p.take_val("--cluster-genesis")?, "cluster-genesis")?
            }
            "--crs-epoch" => crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?,
            "--matrix" => matrix_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--import-dir" => {
                let dir = PathBuf::from(p.take_val("--import-dir")?);
                let m = dreggference_node::gguf_import::ImportManifest::load(&dir).map_err(|e| e.to_string())?;
                matrix_specs.extend(m.matrix_specs(&dir));
            }
            "--out" => out_path = Some(PathBuf::from(p.take_val("--out")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|_| "bad --dim-k")?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|_| "bad --dim-n")?,
            "--max-rows" => max_rows = p.take_val("--max-rows")?.parse().map_err(|_| "bad --max-rows")?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|_| "bad --security")?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--allow-insecure-test-ring" => {
                fault_flag("--allow-insecure-test-ring")?;
                test_ring_n = Some(
                    p.take_val("--allow-insecure-test-ring")?
                        .parse()
                        .map_err(|_| "bad --allow-insecure-test-ring")?,
                );
            }
            other => return Err(format!("unknown option for export-sketch: '{other}'")),
        }
    }

    let out = out_path.ok_or("missing --out <model.dsketch>")?;
    let mut workers = Vec::new();
    if let Some(wp) = weights_path {
        workers.push(
            Ptq1MatrixWorker::from_mmap(max_rows as u32, dim_k, dim_n, &wp)
                .map_err(|e| e.to_string())?,
        );
    }
    for (mk, mn, mp) in matrix_specs {
        workers.push(
            Ptq1MatrixWorker::from_mmap(max_rows as u32, mk, mn, &mp).map_err(|e| e.to_string())?,
        );
    }
    if workers.is_empty() {
        return Err("provide --weights <PTQ1> or at least one --matrix K:N:PATH".into());
    }
    let entries: Vec<ManifestEntry> = workers
        .iter()
        .enumerate()
        .map(|(i, w)| {
            Ok(ManifestEntry {
                matrix_idx: i as u32,
                dim_k: w.k_cols,
                dim_n: w.n_cols,
                matrix_ptq1_root: w.weight_root().map_err(|e| e.to_string())?,
            })
        })
        .collect::<Result<_, String>>()?;
    let model_manifest_root = manifest_root(sha256, &entries)
        .ok_or("failed to compute ModelManifest root")?;
    let params = test_ring_n
        .map(StreamParams::insecure_test)
        .unwrap_or_else(|| security.stream_profile().params());
    let stream_crs = epoch_stream_crs(&cluster_genesis, crs_epoch)?;
    let key = SketchMacKey::load_or_create(keyfile.as_deref()).map_err(|e| e.to_string())?;
    let report = build_direct_dsketch_from_ptq1(&out, &key, &params, &stream_crs, max_rows, &workers)
        .map_err(|e| e.to_string())?;
    let bound_root = DsketchReader::open(&out, &key)
        .map_err(|e| e.to_string())?
        .provenance()
        .model_w_mat_root()
        .ok_or("export-sketch: cache lacks a complete Dispute58 weight commitment")?;
    println!(
        "export-sketch OK | format=DRGSKT04 model_id={} matrices={} tier={} crs={} manifest_root={} w_mat_root={} bytes={} out={}",
        model_id,
        workers.len(),
        security.name(),
        hex_of(&stream_crs),
        hex_of(&model_manifest_root),
        hex_of(&bound_root),
        report.file_bytes,
        out.display()
    );
    Ok(())
}

fn cmd_init_config(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint = dregg_mint_address();
    let mut treasury: Option<Address> = None;
    let mut court: Option<Address> = None;
    let mut unbond_slots: Option<u64> = None;
    let mut challenge_window_slots: u64 = DEFAULT_DISPUTE_OPEN_SLOTS;
    let mut unsafe_short_window = false;
    let mut max_bond_cap: u64 = 100_000_000_000;
    let mut min_operator_bond: u64 = 1_000_000_000;
    let mut dregg_decimals: u8 = 6;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => dregg_mint = parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?,
            "--treasury" => treasury = Some(parse_addr(&p.take_val("--treasury")?, "treasury")?),
            "--col-dispute-program" => {
                court = Some(parse_addr(
                    &p.take_val("--col-dispute-program")?,
                    "col-dispute-program",
                )?)
            }
            "--unbond-slots" => {
                unbond_slots = Some(p.take_val("--unbond-slots")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--challenge-window-slots" => {
                challenge_window_slots = p
                    .take_val("--challenge-window-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--unsafe-dev-short-window" => unsafe_short_window = true,
            "--max-bond-cap" => {
                max_bond_cap = p.take_val("--max-bond-cap")?.parse().map_err(|e| format!("{e}"))?
            }
            "--min-bond" => {
                min_operator_bond = p.take_val("--min-bond")?.parse().map_err(|e| format!("{e}"))?
            }
            "--dregg-decimals" => {
                dregg_decimals = p
                    .take_val("--dregg-decimals")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            other => return Err(format!("unknown flag for init-config: {other}")),
        }
    }

    if challenge_window_slots < MIN_DISPUTE_WINDOW_SLOTS && !unsafe_short_window {
        return Err(format!(
            "--challenge-window-slots {challenge_window_slots} is below {MIN_DISPUTE_WINDOW_SLOTS}: a bond-direct dispute needs seven sequential transactions, so no receipt could be challenged in time (pass --unsafe-dev-short-window for a disposable localnet)"
        ));
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let treasury_addr = treasury.unwrap_or_else(|| kp.pubkey());
    // The program refuses an unbond delay shorter than the dispute and court windows it must cover.
    let min_unbond_slots = ProtocolConfig::min_required_unbond_slots(challenge_window_slots)
        .ok_or("--challenge-window-slots overflows")?;
    let unbond_slots = unbond_slots.unwrap_or(min_unbond_slots);
    if unbond_slots < min_unbond_slots {
        return Err(format!(
            "--unbond-slots {unbond_slots} is below the protocol minimum {min_unbond_slots} for --challenge-window-slots {challenge_window_slots}"
        ));
    }
    let ix = ix_init_config(
        &program_id,
        &kp.pubkey(),
        &InitConfigArgs {
            col_dispute_program_id: *court.ok_or("missing --col-dispute-program")?.as_array(),
            dregg_mint: *dregg_mint.as_array(),
            builder_treasury: *treasury_addr.as_array(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots,
            challenge_window_slots,
            max_bond_cap,
            min_operator_bond,
            dregg_decimals,
        },
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "init-config OK | challenge_window_slots={challenge_window_slots} unbond_slots={unbond_slots} sig={} slot={} cu={}",
        tx.signature, tx.slot, tx.compute_units
    );
    Ok(())
}

struct BuiltRegisterModel {
    ix: solana_instruction::Instruction,
    model_id: u64,
    num_layers: u32,
    dim_k: u32,
    dim_n: u32,
    w_mat_root: [u8; 32],
    registry_only: bool,
}

struct MatrixRoots {
    ptq1: [u8; 32],
    w: [u8; 32],
    h: [u8; 32],
}

// Registration and serving must use the same ordering and dimensions. The
// manifest helper also handles the single-matrix, bare-root convention.
fn matrix_roots(
    workers: &[Ptq1MatrixWorker],
    h_params: Option<(&StreamParams, &[u8; 32])>,
) -> Result<MatrixRoots, String> {
    let mut tiles = Vec::with_capacity(workers.len());
    let mut columns = Vec::with_capacity(workers.len());
    let mut masks = Vec::new();
    for (i, w) in workers.iter().enumerate() {
        let entry = ManifestEntry {
            matrix_idx: u32::try_from(i).map_err(|_| "too many matrices")?,
            dim_k: w.k_cols,
            dim_n: w.n_cols,
            matrix_ptq1_root: w.weight_root().map_err(|e| e.to_string())?,
        };
        tiles.push(entry);
        let (root, _) = w_matrix_root_from_ptq1_tiles(
            w.weight_tiles(), w.k_cols as usize, w.n_cols as usize,
        ).map_err(|e| e.to_string())?;
        columns.push(ManifestEntry { matrix_ptq1_root: root, ..entry });
        if let Some((params, crs)) = h_params {
            let iw = w.to_int_weight(&format!("ptq1-layer-{i}")).map_err(|e| e.to_string())?;
            let (h, _) = dark_pouw::stream_reinspire::h_matrix_root_ntt(params, crs, i as u64, &iw)
                .map_err(|e| format!("matrix {i} packing commitment: {e:?}"))?;
            masks.push(ManifestEntry { matrix_ptq1_root: h, ..entry });
        }
    }
    Ok(MatrixRoots {
        ptq1: manifest_root(sha256, &tiles).ok_or("invalid PTQ1 manifest")?,
        w: manifest_root(sha256, &columns).ok_or("invalid Dispute58 W manifest")?,
        h: if masks.is_empty() { [0; 32] } else {
            manifest_root(sha256, &masks).ok_or("invalid Dispute58 H manifest")?
        },
    })
}

fn verify_served_matrices(
    model: &ModelRecord,
    workers: &[Ptq1MatrixWorker],
    params: &StreamParams,
    crs: &[u8; 32],
) -> Result<(), String> {
    let first = workers.first().ok_or("no matrices")?;
    if workers.len() != model.num_layers as usize
        || (model.dim_k, model.dim_n) != (first.k_cols, first.n_cols)
    {
        return Err("matrix count or first matrix dimensions disagree with registration".into());
    }
    let has_h = model.h_mat_root != [0; 32];
    let case_a_len = if has_h { params.ell * params.n } else { 0 };
    if model.case_a_len as usize != case_a_len {
        return Err("registered Case A length disagrees with serving parameters".into());
    }
    let roots = matrix_roots(workers, has_h.then_some((params, crs)))?;
    if roots.ptq1 != model.ptq1_merkle_root || roots.w != model.w_mat_root || roots.h != model.h_mat_root {
        return Err("ordered matrix commitments disagree with PTQ1 or Dispute58 registration".into());
    }
    // Having authenticated the ordered roster, check each tile under its
    // matrix root. A manifest root cannot substitute for a tile tree root.
    for (i, w) in workers.iter().enumerate() {
        let entry = ModelRecord {
            num_layers: 1,
            dim_k: w.k_cols,
            dim_n: w.n_cols,
            ptq1_merkle_root: w.weight_root().map_err(|e| e.to_string())?,
            ..*model
        };
        dreggference_node::admissibility::ModelAdmissibilityGate::strict()
            .check_with_weights(&entry, Some(w))
            .map_err(|e| format!("matrix {i}: {e}"))?;
    }
    Ok(())
}

fn build_register_model_instruction(
    program_id: Address,
    registrar: Address,
    p: &mut ArgParser,
    keypair_out: &mut Option<PathBuf>,
) -> Result<BuiltRegisterModel, String> {
    let mut model_id: u64 = 1;
    let mut merkle_root: Option<[u8; 32]> = None;
    let mut w_mat_root_opt: Option<[u8; 32]> = None;
    let mut h_mat_root: [u8; 32] = [0u8; 32];
    let mut case_a_len: u32 = 0;
    let mut scale_mode: u8 = 0;
    let mut scale_shift_s: i8 = 0;
    let mut dim_m: u32 = 1;
    let mut requested_k: Option<u32> = None;
    let mut requested_n: Option<u32> = None;
    let mut num_layers: u32 = 1;
    let mut num_layers_explicit = false;
    let mut creator: Option<Address> = None;
    let mut royalty_bps: u16 = 0;
    let mut weights_path: Option<PathBuf> = None;
    let mut matrix_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut dsketch_path: Option<PathBuf> = None;
    let mut sketch_keyfile: Option<PathBuf> = None;
    let mut registry_only = false;
    let mut stream_flags_seen = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => *keypair_out = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--merkle-root-hex" => {
                merkle_root = Some(parse_hex_fixed::<32>(
                    &p.take_val("--merkle-root-hex")?,
                    "merkle-root-hex",
                )?)
            }
            "--w-mat-root-hex" => {
                stream_flags_seen = true;
                w_mat_root_opt = Some(parse_hex_fixed::<32>(
                    &p.take_val("--w-mat-root-hex")?,
                    "w-mat-root-hex",
                )?)
            }
            "--h-mat-root-hex" => {
                stream_flags_seen = true;
                h_mat_root = parse_hex_fixed::<32>(
                    &p.take_val("--h-mat-root-hex")?,
                    "h-mat-root-hex",
                )?;
            }
            "--case-a-len" => {
                stream_flags_seen = true;
                case_a_len = p.take_val("--case-a-len")?.parse().map_err(|e| format!("{e}"))?;
            }
            "--scale-mode" => {
                stream_flags_seen = true;
                scale_mode = p.take_val("--scale-mode")?.parse().map_err(|e| format!("{e}"))?;
            }
            "--scale-shift-s" => {
                stream_flags_seen = true;
                scale_shift_s = p.take_val("--scale-shift-s")?.parse().map_err(|e| format!("{e}"))?;
            }
            "--weights" => {
                stream_flags_seen = true;
                weights_path = Some(PathBuf::from(p.take_val("--weights")?));
            }
            "--matrix" => {
                stream_flags_seen = true;
                matrix_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?);
            }
            "--import-dir" => {
                stream_flags_seen = true;
                let dir = PathBuf::from(p.take_val("--import-dir")?);
                let m = dreggference_node::gguf_import::ImportManifest::load(&dir)
                    .map_err(|e| e.to_string())?;
                matrix_specs.extend(m.matrix_specs(&dir));
            }
            "--dsketch" => {
                stream_flags_seen = true;
                dsketch_path = Some(PathBuf::from(p.take_val("--dsketch")?));
            }
            "--sketch-keyfile" => {
                sketch_keyfile = Some(PathBuf::from(p.take_val("--sketch-keyfile")?));
            }
            "--registry-only" => registry_only = true,
            "--dim-m" => dim_m = p.take_val("--dim-m")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => requested_k = Some(p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?),
            "--dim-n" => requested_n = Some(p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?),
            "--num-layers" => {
                num_layers = p.take_val("--num-layers")?.parse().map_err(|e| format!("{e}"))?;
                num_layers_explicit = true;
            }
            "--creator" => creator = Some(parse_addr(&p.take_val("--creator")?, "creator")?),
            "--royalty-bps" => {
                royalty_bps = p.take_val("--royalty-bps")?.parse().map_err(|e| format!("{e}"))?
            }
            other => return Err(format!("unknown flag for register-model: {other}")),
        }
    }

    if registry_only && stream_flags_seen {
        return Err(
            "--registry-only cannot be combined with stream model commitment flags (--w-mat-root-hex, --weights, --matrix, --import-dir, --dsketch, --h-mat-root-hex, --case-a-len, --scale-mode, --scale-shift-s)".into(),
        );
    }

    let mut dim_k = requested_k.unwrap_or(DEFAULT_DIM_K as u32);
    let mut dim_n = requested_n.unwrap_or(128);
    let creator_addr = creator.unwrap_or(registrar);
    if registry_only {
        let ptq1_merkle_root = merkle_root.ok_or("missing --merkle-root-hex")?;
        let ix = ix_register_model(
            &program_id,
            &registrar,
            &RegisterModelArgs {
                model_id,
                ptq1_merkle_root,
                dim_m,
                dim_k,
                dim_n,
                dim_r: 128,
                num_layers,
                block_admissible_flag: 1,
                creator_royalty_pubkey: *creator_addr.as_array(),
                royalty_bps,
            },
        );
        return Ok(BuiltRegisterModel {
            ix,
            model_id,
            num_layers,
            dim_k,
            dim_n,
            w_mat_root: [0u8; 32],
            registry_only: true,
        });
    }

    // Derive Dispute58 w_mat_root (and optional ptq1_merkle_root) from any weight files / manifest.
    let mut workers = Vec::new();
    if let Some(wp) = weights_path {
        workers.push(
            Ptq1MatrixWorker::from_mmap(1, dim_k, dim_n, &wp).map_err(|e| e.to_string())?,
        );
    }
    for (mk, mn, mp) in matrix_specs {
        workers.push(Ptq1MatrixWorker::from_mmap(1, mk, mn, &mp).map_err(|e| e.to_string())?);
    }
    let mut derived_w_mat_root: Option<[u8; 32]> = None;
    if !workers.is_empty() {
        let count = u32::try_from(workers.len())
            .map_err(|_| "matrix count exceeds u32".to_string())?;
        if num_layers_explicit && num_layers != count {
            return Err(format!(
                "--num-layers {num_layers} does not match the {count} weight matrix file(s) provided"
            ));
        }
        num_layers = count;
        // A heterogeneous manifest's public base dimensions name entry zero.
        dim_k = workers[0].k_cols;
        dim_n = workers[0].n_cols;
        if requested_k.is_some_and(|k| k != dim_k) || requested_n.is_some_and(|n| n != dim_n) {
            return Err(format!("--dim-k/--dim-n disagree with first matrix {dim_k}x{dim_n}"));
        }
        let roots = matrix_roots(&workers, None)?;
        if merkle_root.is_some_and(|root| root != roots.ptq1) {
            return Err("--merkle-root-hex disagrees with the ordered PTQ1 matrices".into());
        }
        merkle_root = Some(roots.ptq1);
        derived_w_mat_root = Some(roots.w);
    }

    if let Some(path) = dsketch_path {
        let key = SketchMacKey::load_or_create(sketch_keyfile.as_deref())
            .map_err(|e| e.to_string())?;
        let reader = DsketchReader::open(&path, &key).map_err(|e| e.to_string())?;
        let dsketch_root = reader
            .provenance()
            .model_w_mat_root()
            .ok_or("dsketch provenance lacks a complete Dispute58 w_mat_root")?;
        if let Some(prev) = derived_w_mat_root {
            if prev != dsketch_root {
                return Err("Dispute58 w_mat_root from --dsketch disagrees with --weights/--matrix".into());
            }
        }
        derived_w_mat_root = Some(dsketch_root);
    }

    let w_mat_root = match (w_mat_root_opt, derived_w_mat_root) {
        (Some(explicit), Some(derived)) => {
            if explicit != derived {
                return Err(format!(
                    "--w-mat-root-hex {} disagrees with derived weight commitment {}",
                    hex_of(&explicit),
                    hex_of(&derived)
                ));
            }
            explicit
        }
        (Some(explicit), None) => explicit,
        (None, Some(derived)) => derived,
        (None, None) => {
            return Err(
                "refusing to register a stream model with all-zero w_mat_root: pass --w-mat-root-hex <HEX64>, --weights <PTQ1>, --matrix <K:N:PATH>, --import-dir <DIR>, or --dsketch <DRGSKT04> (or --registry-only for a non-stream record that cannot back DRGTAB01 escrows)".into(),
            );
        }
    };
    if w_mat_root == [0u8; 32] {
        return Err(
            "refusing all-zero w_mat_root for a stream-disputable model (pass a real Dispute58 commitment or --registry-only)".into(),
        );
    }
    if scale_mode > 2 {
        return Err(format!("invalid --scale-mode {scale_mode} (expected 0, 1, or 2)"));
    }
    if (h_mat_root == [0u8; 32]) != (case_a_len == 0) {
        return Err(
            "--h-mat-root-hex and --case-a-len must either both be zero or both be non-zero".into(),
        );
    }

    let ptq1_merkle_root = merkle_root.ok_or("missing --merkle-root-hex (or --weights/--matrix)")?;
    let ix = ix_register_stream_model(
        &program_id,
        &registrar,
        &RegisterStreamModelArgs {
            base: RegisterModelArgs {
                model_id,
                ptq1_merkle_root,
                dim_m,
                dim_k,
                dim_n,
                dim_r: 128,
                num_layers,
                block_admissible_flag: 1,
                creator_royalty_pubkey: *creator_addr.as_array(),
                royalty_bps,
            },
            w_mat_root,
            h_mat_root,
            case_a_len,
            scale_mode,
            scale_shift_s,
        },
    );
    Ok(BuiltRegisterModel {
        ix,
        model_id,
        num_layers,
        dim_k,
        dim_n,
        w_mat_root,
        registry_only: false,
    })
}

fn cmd_register_model(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    // Peek/parse all arguments cleanly, loading --keypair first to obtain the registrar address.
    let raw_args: Vec<String> = std::iter::from_fn(|| p.next()).collect();
    let mut keypair_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < raw_args.len() {
        if raw_args[i] == "--keypair" && i + 1 < raw_args.len() {
            keypair_path = Some(PathBuf::from(&raw_args[i + 1]));
            i += 2;
        } else {
            i += 1;
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let mut replay = ArgParser::new(raw_args);
    let mut ignored_kp = None;
    let built = build_register_model_instruction(program_id, kp.pubkey(), &mut replay, &mut ignored_kp)?;
    let tx = rpc
        .send_and_confirm(&[built.ix], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "register-model OK | model_id={} num_layers={} dims={}x{} mode={} w_mat_root={} sig={} slot={} cu={}",
        built.model_id,
        built.num_layers,
        built.dim_k,
        built.dim_n,
        if built.registry_only { "registry-only" } else { "stream" },
        hex_of(&built.w_mat_root),
        tx.signature,
        tx.slot,
        tx.compute_units
    );
    Ok(())
}

fn cmd_bond(rpc: &mut RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint_opt: Option<Address> = None;
    let mut operator_ata_opt: Option<Address> = None;
    let mut amount: u64 = 10_000_000_000;
    let mut auto_compound = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => {
                dregg_mint_opt = Some(parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?)
            }
            "--operator-ata" => {
                operator_ata_opt = Some(parse_addr(&p.take_val("--operator-ata")?, "operator-ata")?)
            }
            "--amount" => amount = p.take_val("--amount")?.parse().map_err(|e| format!("{e}"))?,
            "--auto-compound" => auto_compound = true,
            other => return Err(format!("unknown flag for bond: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let dregg_mint = dregg_mint_opt.unwrap_or_else(|| Address::new_from_array(cfg.dregg_mint));
    let operator_ata = operator_ata_opt
        .unwrap_or_else(|| derive_ata(&kp.pubkey(), &dregg_mint, &token_2022_program_address()));
    let ix = ix_bond_operator(
        &program_id,
        &kp.pubkey(),
        &operator_ata,
        &dregg_mint,
        amount,
        auto_compound,
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "bond OK | operator={} amount={amount} auto_compound={auto_compound} sig={} slot={} cu={}",
        kp.pubkey(),
        tx.signature,
        tx.slot,
        tx.compute_units
    );
    Ok(())
}

fn cmd_unbond(rpc: &mut RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut amount: Option<u64> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--amount" => amount = Some(p.take_val("--amount")?.parse().map_err(|e| format!("{e}"))?),
            other => return Err(format!("unknown flag for unbond: {other}")),
        }
    }
    let amount = amount.ok_or("missing --amount")?;
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let bond = rpc
        .fetch_operator_bond(&program_id, &kp.pubkey())
        .map_err(|e| e.to_string())?;
    if bond.unbonding_amount != 0 {
        return Err(format!(
            "an unbond of {} is already pending (ready at slot {}): run withdraw-unbond first",
            bond.unbonding_amount, bond.unbond_ready_slot
        ));
    }
    if amount == 0 || amount > bond.bonded_amount {
        return Err(format!("--amount {amount} must be in 1..={}", bond.bonded_amount));
    }
    let ix = ix_request_unbond(&program_id, &kp.pubkey(), amount);
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    let after = rpc
        .fetch_operator_bond(&program_id, &kp.pubkey())
        .map_err(|e| e.to_string())?;
    println!(
        "unbond OK | operator={} unbonding={} bonded={} ready_slot={} withdraw_locked_until_slot={} sig={} slot={}",
        kp.pubkey(),
        after.unbonding_amount,
        after.bonded_amount,
        after.unbond_ready_slot,
        after.withdraw_locked_until_slot,
        tx.signature,
        tx.slot
    );
    Ok(())
}

fn cmd_withdraw_unbond(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint_opt: Option<Address> = None;
    let mut operator_ata_opt: Option<Address> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => {
                dregg_mint_opt = Some(parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?)
            }
            "--operator-ata" => {
                operator_ata_opt = Some(parse_addr(&p.take_val("--operator-ata")?, "operator-ata")?)
            }
            other => return Err(format!("unknown flag for withdraw-unbond: {other}")),
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let bond = rpc
        .fetch_operator_bond(&program_id, &kp.pubkey())
        .map_err(|e| e.to_string())?;
    if bond.unbonding_amount == 0 {
        return Err("no unbond is pending: run unbond first".into());
    }
    let ready = bond.unbond_ready_slot.max(bond.withdraw_locked_until_slot);
    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    if now < ready {
        return Err(format!(
            "unbond of {} is not withdrawable until slot {ready} (now {now}; cooldown ready {}, dispute lock {})",
            bond.unbonding_amount, bond.unbond_ready_slot, bond.withdraw_locked_until_slot
        ));
    }
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let dregg_mint = dregg_mint_opt.unwrap_or_else(|| Address::new_from_array(cfg.dregg_mint));
    let operator_ata = operator_ata_opt
        .unwrap_or_else(|| derive_ata(&kp.pubkey(), &dregg_mint, &token_2022_program_address()));
    let ix = ix_withdraw_unbond(&program_id, &kp.pubkey(), &operator_ata, &dregg_mint);
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "withdraw-unbond OK | operator={} amount={} to={operator_ata} sig={} slot={}",
        kp.pubkey(),
        bond.unbonding_amount,
        tx.signature,
        tx.slot
    );
    Ok(())
}

/// The mint and token program of a token escrow, read from the chain (`None` for lamports).
fn escrow_token(rpc: &RpcChainClient, escrow: &TabEscrow) -> Result<Option<TabToken>, String> {
    if escrow.is_native_sol() {
        return Ok(None);
    }
    let mint = Address::new_from_array(escrow.payment_mint);
    let owner = rpc
        .get_account_owner(&mint)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("mint {mint} missing"))?;
    Ok(tab_token(escrow, &owner))
}

/// `--ed448-pq-root HEX`, refusing the all-zero root: it commits to no key, so every receipt the
/// worker signs would fail `NodeIdentityInvalid` when disputed (GLM-PE-O-10). The program refuses
/// it too.
fn parse_pq_root(hex: &str) -> Result<[u8; 32], String> {
    let root = parse_hex_fixed::<32>(hex, "ed448-pq-root")?;
    if root == [0u8; 32] {
        return Err("--ed448-pq-root is all zero: pass the 32-byte pq_root the Ed448 identity commits to".into());
    }
    Ok(root)
}

fn cmd_close_operator(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut operator_ata_opt: Option<Address> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--operator-ata" => {
                operator_ata_opt = Some(parse_addr(&p.take_val("--operator-ata")?, "operator-ata")?)
            }
            other => return Err(format!("unknown flag for close-operator: {other}")),
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let operator = kp.pubkey();
    let bond = rpc
        .fetch_operator_bond(&program_id, &operator)
        .map_err(|e| e.to_string())?;
    let node_id = node_id_pda(&program_id, &operator).0;
    let identity = rpc
        .get_account_data(&node_id)
        .map_err(|e| e.to_string())?
        .map(|d| OperatorNodeIdentity::unpack(&d).ok_or("OperatorNodeIdentity does not decode"))
        .transpose()?;
    let replaced_keys_until = identity.map_or(0, |id| id.prev_valid_until_slot);
    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    if let Some(block) = bond.close_block(replaced_keys_until, now) {
        return Err(match block {
            CloseOperatorBlock::Bonded(n) => format!("{n} atoms are still bonded: unbond them, then withdraw-unbond"),
            CloseOperatorBlock::Unbonding(n) => format!("an unbond of {n} is pending: run withdraw-unbond first"),
            CloseOperatorBlock::OpenDisputes(n) => format!("{n} disputes or fraud jobs against this operator are still open"),
            CloseOperatorBlock::WithdrawLocked(slot) => format!("a tab or court lock holds the bond until slot {slot} (now {now})"),
            CloseOperatorBlock::ReplacedKeysSlashable(slot) => {
                format!("the node keys the last rotation replaced stay slashable until slot {slot} (now {now})")
            }
        });
    }
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let dregg_mint = Address::new_from_array(cfg.dregg_mint);
    let operator_ata = operator_ata_opt
        .unwrap_or_else(|| derive_ata(&operator, &dregg_mint, &token_2022_program_address()));
    let generation = identity.map_or(0, |id| id.generation);
    let ix = ix_close_operator(&program_id, &operator, &operator_ata, &dregg_mint, generation);
    // Everything the close returns to the operator: each closed account's whole balance.
    let mut reclaimable = 0u64;
    for (i, meta) in ix.accounts.iter().enumerate() {
        if [close_operator_accounts::BOND, close_operator_accounts::VAULT, close_operator_accounts::NODE_ID,
            close_operator_accounts::POP_JOB, close_operator_accounts::ROTATE_JOB]
            .contains(&i)
        {
            reclaimable += rpc.get_lamports(&meta.pubkey).map_err(|e| e.to_string())?;
        }
    }
    let before = rpc.get_lamports(&operator).map_err(|e| e.to_string())?;
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    let after = rpc.get_lamports(&operator).map_err(|e| e.to_string())?;
    println!(
        "close-operator OK | operator={operator} reclaimed_lamports={reclaimable} balance_before={before} balance_after={after} identity_closed={} sig={} slot={}",
        identity.is_some(),
        tx.signature,
        tx.slot
    );
    Ok(())
}

/// `--ed448-key`, `--x448-pk` and `--ed448-pq-root` of `register-node-id` and `enrol`: the node
/// keys an operator registers, signed into a proof of possession for `operator`.
#[derive(Default)]
struct NodeKeyFlags {
    ed448_key: Option<PathBuf>,
    x448_hex: Option<String>,
    pq_root_hex: Option<String>,
}

impl NodeKeyFlags {
    /// Take one node-key flag; `false` if `flag` is not one.
    fn take(&mut self, flag: &str, p: &mut ArgParser) -> Result<bool, String> {
        match flag {
            "--ed448-key" => self.ed448_key = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--x448-pk" => self.x448_hex = Some(p.take_val("--x448-pk")?),
            "--ed448-pq-root" => self.pq_root_hex = Some(p.take_val("--ed448-pq-root")?),
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn args(self, kp: &solana_keypair::Keypair) -> Result<dreggference_wire::ed448_slash::RegisterNodeIdArgs, String> {
        let (ed448_sk, x448_pk, pq_root, mldsa44_pk_hash) = match self.ed448_key {
            Some(path) => {
                let ed448_sk = load_ed448_signing_key(&path)?;
                let x448_pk = parse_hex_fixed::<56>(self.x448_hex.as_deref().ok_or("missing --x448-pk")?, "x448-pk")?;
                let pq_root = parse_pq_root(self.pq_root_hex.as_deref().ok_or("missing --ed448-pq-root")?)?;
                let mldsa44_pk_hash = dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&ed448_sk).pk_hash();
                (ed448_sk, x448_pk, pq_root, mldsa44_pk_hash)
            }
            None => {
                let derived = derive_operator_keys_from_keypair(kp);
                let x448_pk = match self.x448_hex {
                    Some(h) => parse_hex_fixed::<56>(&h, "x448-pk")?,
                    None => derived.x448_public_key().0,
                };
                let pq_root = match self.pq_root_hex {
                    Some(h) => parse_pq_root(&h)?,
                    None => derived.pq_root,
                };
                let mldsa44_pk_hash = derived.mldsa44_pk_hash();
                (derived.ed448, x448_pk, pq_root, mldsa44_pk_hash)
            }
        };
        Ok(register_node_id_args(&kp.pubkey(), &ed448_sk, x448_pk, pq_root, mldsa44_pk_hash))
    }
}

fn cmd_register_node_id(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut keys = NodeKeyFlags::default();
    while let Some(flag) = p.next() {
        if flag == "--keypair" {
            kp_path = Some(PathBuf::from(p.take_val("--keypair")?));
        } else if !keys.take(&flag, p)? {
            return Err(format!("unknown flag for register-node-id: {flag}"));
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let args = keys.args(&kp)?;
    let mut report = EnrolmentReport::default();
    register_identity(rpc, &program_id, &kp, &args, &mut report, &mut |line| {
        eprintln!("register-node-id | {line}")
    })?;
    print_identity("register-node-id", rpc, &program_id, &kp.pubkey(), &report)
}

fn print_identity(
    command: &str,
    rpc: &RpcChainClient,
    program_id: &Address,
    operator: &Address,
    report: &EnrolmentReport,
) -> Result<(), String> {
    let id = rpc
        .get_account_data(&node_id_pda(program_id, operator).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or("OperatorNodeIdentity missing after finalize")?;
    println!(
        "{command} OK | operator={operator} operator_id={} ed448_pk={} mldsa44_pk_hash={} verified={} identity_transactions={} cu={}",
        hex_of(&id.operator_id),
        hex_of(&id.ed448_pk),
        hex_of(&id.mldsa44_pk_hash),
        id.verified,
        report.identity_transactions,
        report.compute_units,
    );
    Ok(())
}

/// `enrol`: from nothing to listed in the registry, resumable at any point
/// ([`dreggference_node::operator_enrolment`]). Flags: `--keypair` (the operator's Solana key,
/// which owns the bond), `--bond ATOMS` (least `$DREGG` bonded), `--dregg-account`, the
/// `register-node-id` key flags, the endpoint record's entries, `--model-id N`; any other flags
/// are `register-model`'s and are used only when the model record is absent. The record names a
/// confidential worker's `--offer-url https://…` with one or more `--session-url wss://…`, any
/// `--route iroh://…` (an iroh route, as a `market-node` operator's
/// `provider` file prints it, where buyers on a registry roster reach the operator), or both.
fn cmd_enrol(rpc: &mut RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    use dreggference_wire::operator_endpoint::{kind, push_entry};
    let mut kp_path: Option<PathBuf> = None;
    let mut keys = NodeKeyFlags::default();
    let mut bond: Option<u64> = None;
    let mut dregg_account = None;
    let mut model_id: u64 = 1;
    let mut offer_url: Option<String> = None;
    let mut sessions: Vec<String> = Vec::new();
    let mut routes: Vec<String> = Vec::new();
    let mut model_flags: Vec<String> = Vec::new();
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--bond" => bond = Some(p.take_val("--bond")?.parse().map_err(|e| format!("--bond: {e}"))?),
            "--dregg-account" => dregg_account = Some(parse_addr(&p.take_val("--dregg-account")?, "dregg-account")?),
            "--offer-url" => offer_url = Some(p.take_val("--offer-url")?),
            "--session-url" => sessions.push(p.take_val("--session-url")?),
            "--route" => routes.push(p.take_val("--route")?),
            "--model-id" => {
                let v = p.take_val("--model-id")?;
                model_id = v.parse().map_err(|e| format!("--model-id: {e}"))?;
                model_flags.extend(["--model-id".to_string(), v]);
            }
            _ if keys.take(&flag, p)? => {}
            _ => {
                model_flags.push(flag);
                if let Some(v) = p.peek().filter(|v| !v.starts_with("--")) {
                    model_flags.push(v.to_string());
                    p.next();
                }
            }
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?).map_err(|e| e.to_string())?;
    let served = offer_url.as_ref().is_some_and(|u| u.starts_with("https://"))
        && !sessions.is_empty()
        && sessions.iter().all(|s| s.starts_with("wss://"));
    if !served && (offer_url.is_some() || !sessions.is_empty() || routes.is_empty()) {
        return Err("give --offer-url https:// with at least one --session-url wss://, or a --route iroh://, or both".into());
    }
    let mut endpoints = Vec::new();
    if let Some(offer_url) = &offer_url {
        push_entry(&mut endpoints, kind::OFFER, offer_url.as_bytes()).ok_or("--offer-url is empty or over 255 bytes")?;
    }
    for s in &sessions {
        push_entry(&mut endpoints, kind::SESSION, s.as_bytes()).ok_or("--session-url is empty or over 255 bytes")?;
    }
    for r in &routes {
        let route = dreggference_wire::operator_endpoint::Route::parse(r).map_err(|e| format!("--route {r}: {e:?}"))?;
        endpoints.extend(route.to_entries());
    }
    dreggference_wire::operator_endpoint::check_entries(&endpoints)
        .map_err(|e| format!("endpoint record: {e:?} (at most 256 bytes of entries)"))?;
    let register_model = if rpc.fetch_model(&program_id, model_id).is_err() && model_flags.len() > 2 {
        let mut ignored = None;
        let mut replay = ArgParser::new(model_flags);
        Some(build_register_model_instruction(program_id, kp.pubkey(), &mut replay, &mut ignored)?.ix)
    } else {
        None
    };
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let want = dreggference_node::operator_enrolment::Enrolment {
        model_id,
        register_model,
        bond: bond.unwrap_or(cfg.min_operator_bond),
        dregg_account,
        node: keys.args(&kp)?,
        endpoints,
    };
    let report = dreggference_node::operator_enrolment::enrol(rpc, &program_id, &kp, &want, &mut |line| {
        eprintln!("enrol | {line}")
    })?;
    let model = rpc.fetch_model(&program_id, model_id).map_err(|e| e.to_string())?;
    // The supervisor's or market operator's offer.json names the registry entry its offers are
    // checked against.
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?.parse::<Address>().map_err(|e| e.to_string())?;
    let mut offer = serde_json::json!({
        "program_id": hex_of(&program_id.to_bytes()),
        "cluster_genesis": hex_of(&genesis.to_bytes()),
        "operator": hex_of(&kp.pubkey().to_bytes()),
        "model_id": model_id,
        "model_root": hex_of(&model.ptq1_merkle_root),
    });
    if let Some(session) = sessions.first() {
        offer["session_url"] = serde_json::json!(session);
    }
    println!("enrol offer.json | {offer}");
    eprintln!(
        "enrol | registered_model={} bonded={} published_endpoint={}",
        report.registered_model, report.bonded, report.published_endpoint
    );
    print_identity("enrol", rpc, &program_id, &kp.pubkey(), &report)
}

fn cmd_operator_keys(p: &mut ArgParser) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut write_ed448: Option<PathBuf> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--write-ed448-key" => write_ed448 = Some(PathBuf::from(p.take_val("--write-ed448-key")?)),
            other => return Err(format!("unknown flag for operator-keys: {other}")),
        }
    }
    let path = kp_path.ok_or("missing --keypair <SOLANA_KP_OR_32B_SEED>")?;
    let keys = derive_operator_keys_from_file(&path).map_err(|e| e.to_string())?;
    if let Some(out) = write_ed448 {
        let mut opts = std::fs::OpenOptions::new();
        opts.write(true).create(true).truncate(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let mut f = opts
            .open(&out)
            .map_err(|e| format!("{}: {e}", out.display()))?;
        f.write_all(keys.ed448.as_seed())
            .map_err(|e| format!("{}: {e}", out.display()))?;
        f.sync_all().map_err(|e| format!("{}: {e}", out.display()))?;
    }
    println!(
        "operator-keys OK | operator={} operator_id={} ed448_pk={} x448_pk={} pq_root={} mldsa44_pk_hash={}",
        keys.operator_address(),
        hex_of(&keys.operator_id().0),
        hex_of(&keys.ed448_verifying_key().0),
        hex_of(&keys.x448_public_key().0),
        hex_of(&keys.pq_root),
        hex_of(&keys.mldsa44_pk_hash()),
    );
    Ok(())
}

fn cmd_preflight(
    mut rpc_url: String,
    mut program_id_opt: Option<String>,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut court_id_opt: Option<Address> = None;
    let mut zk_verifier_opt: Option<Address> = None;
    let mut operator_opt: Option<Address> = None;
    let mut keypair_path: Option<PathBuf> = None;
    let mut ed448_key_path: Option<PathBuf> = None;
    let mut expected_mldsa44_hash: Option<[u8; 32]> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--rpc-url" => rpc_url = p.take_val("--rpc-url")?,
            "--program-id" => program_id_opt = Some(p.take_val("--program-id")?),
            "--court-id" => {
                court_id_opt = Some(parse_addr(&p.take_val("--court-id")?, "court-id")?)
            }
            "--zk-verifier-id" => {
                zk_verifier_opt = Some(parse_addr(
                    &p.take_val("--zk-verifier-id")?,
                    "zk-verifier-id",
                )?)
            }
            "--operator" => {
                operator_opt = Some(parse_addr(&p.take_val("--operator")?, "operator")?)
            }
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--ed448-key" => ed448_key_path = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--mldsa44-pk-hash" => {
                expected_mldsa44_hash = Some(parse_hex_fixed::<32>(
                    &p.take_val("--mldsa44-pk-hash")?,
                    "mldsa44-pk-hash",
                )?)
            }
            other => return Err(format!("unknown flag for preflight: {other}")),
        }
    }

    let program_id = parse_addr(
        program_id_opt
            .as_deref()
            .ok_or("missing --program-id (or DREGG_PROGRAM_ID)")?,
        "program-id",
    )?;

    let mut expected_ed448_pk: Option<[u8; 57]> = None;
    if let Some(kp_file) = keypair_path {
        let derived = derive_operator_keys_from_file(&kp_file).map_err(|e| e.to_string())?;
        let derived_addr = derived.operator_address();
        if let Some(given_op) = operator_opt {
            if given_op != derived_addr {
                return Err(format!(
                    "--operator {given_op} does not match --keypair address {derived_addr}"
                ));
            }
        } else {
            operator_opt = Some(derived_addr);
        }
        if ed448_key_path.is_none() {
            expected_ed448_pk = Some(derived.ed448_verifying_key().0);
            if expected_mldsa44_hash.is_none() {
                expected_mldsa44_hash = Some(derived.mldsa44_pk_hash());
            }
        }
    }
    if let Some(ed448_file) = ed448_key_path {
        let sk = load_ed448_signing_key(&ed448_file)?;
        expected_ed448_pk = Some(sk.verifying_key().0);
        if expected_mldsa44_hash.is_none() {
            expected_mldsa44_hash =
                Some(dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&sk).pk_hash());
        }
    }

    let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let genesis_hash = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;
    let report = run_preflight(
        &rpc,
        &PreflightSpec {
            rpc_url,
            genesis_hash,
            program_id,
            court_id: court_id_opt,
            zk_verifier_id: zk_verifier_opt,
            operator: operator_opt,
            expected_ed448_pk,
            expected_mldsa44_pk_hash: expected_mldsa44_hash,
        },
    )?;
    println!("{}", report.render());
    if report.is_ok() {
        Ok(())
    } else {
        Err(format!("preflight failed ({} issue(s))", report.failures.len()))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct PayChannelSessionFile {
    program_id: String,
    vault: String,
    channel: String,
    channel_id_hex: String,
    payee: String,
    cap_ticks: u32,
    unit_price: u64,
    log2_len: u8,
    log2_chains: u8,
    pay_seed_hex: String,
    release_secret_hex: String,
    split_recipient: Option<String>,
    split_bps: u16,
}

fn vault_token_info(rpc: &RpcChainClient, vault: &UserVault) -> Result<Option<TabToken>, String> {
    if vault.asset == NATIVE_SOL_MINT {
        return Ok(None);
    }
    let mint = Address::new_from_array(vault.asset);
    let token_program = rpc
        .get_account_owner(&mint)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("vault mint {mint} missing"))?;
    Ok(Some(TabToken { mint, token_program }))
}

fn cmd_open_vault(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut deposit: Option<u64> = None;
    let mut mint: Option<Address> = None;
    let mut owner_token: Option<Address> = None;
    let mut decimals: Option<u8> = None;
    let mut nonce_hex: Option<String> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--deposit" => deposit = Some(p.take_val("--deposit")?.parse().map_err(|e| format!("{e}"))?),
            "--mint" => mint = Some(parse_addr(&p.take_val("--mint")?, "mint")?),
            "--owner-token" => {
                owner_token = Some(parse_addr(&p.take_val("--owner-token")?, "owner-token")?)
            }
            "--decimals" => {
                decimals = Some(p.take_val("--decimals")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--nonce" => nonce_hex = Some(p.take_val("--nonce")?),
            other => return Err(format!("unknown flag for open-vault: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let deposit = deposit.ok_or("missing --deposit ATOMS")?;
    let nonce = match nonce_hex {
        Some(h) => parse_hex_fixed::<32>(&h, "nonce")?,
        None => {
            let mut n = [0u8; 32];
            OsRng.fill_bytes(&mut n);
            n
        }
    };
    let (token, asset_decimals) = match mint {
        None => {
            if owner_token.is_some() || decimals.is_some_and(|d| d != 9) {
                return Err("--owner-token / --decimals require --mint (SOL vaults use 9 decimals)".into());
            }
            (None, 9)
        }
        Some(mint) => {
            let token_program = rpc
                .get_account_owner(&mint)
                .map_err(|e| e.to_string())?
                .ok_or_else(|| format!("mint {mint} missing"))?;
            let ata = owner_token.unwrap_or_else(|| derive_ata(&kp.pubkey(), &mint, &token_program));
            let d = decimals.ok_or("token vaults require --decimals D")?;
            (Some((TabToken { mint, token_program }, ata)), d)
        }
    };
    let args = OpenVaultArgs {
        nonce,
        deposit,
        decimals: asset_decimals,
    };
    let vault = user_vault_pda(&program_id, &kp.pubkey(), &nonce).0;
    let tx = rpc
        .send_and_confirm(&[ix_open_vault(&program_id, &kp.pubkey(), &args, token)], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "open-vault OK | vault={vault} owner={} mint={} deposit={} nonce={} sig={} cu={}",
        kp.pubkey(),
        mint.map(|m| m.to_string()).unwrap_or_else(|| "SOL".into()),
        deposit,
        hex_of(&nonce),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn channel_matches(channel: &PayChannel, terms: &ChannelTerms) -> bool {
    *terms == ChannelTerms {
        channel_id: channel.channel_id,
        payee: channel.payee,
        seg_root: channel.seg_root,
        release_commit: channel.release_commit,
        split_recipient: channel.split_recipient,
        unit_price: channel.unit_price,
        cap_ticks: channel.cap_ticks,
        split_bps: channel.split_bps,
        log2_len: channel.log2_len,
        log2_chains: channel.log2_chains,
    }
}

fn cmd_open_channel(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut vault_addr: Option<Address> = None;
    let mut payee_addr: Option<Address> = None;
    let mut cap_ticks: Option<u32> = None;
    let mut unit_price: Option<u64> = None;
    let mut log2_len: u8 = 6;
    let mut log2_chains: u8 = 6;
    let mut split_recipient: Option<Address> = None;
    let mut split_bps: u16 = 0;
    let mut session_out: Option<PathBuf> = None;
    let mut resume_open = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--vault" => vault_addr = Some(parse_addr(&p.take_val("--vault")?, "vault")?),
            "--payee" => payee_addr = Some(parse_addr(&p.take_val("--payee")?, "payee")?),
            "--cap-ticks" => {
                cap_ticks = Some(p.take_val("--cap-ticks")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--unit-price" => {
                unit_price = Some(p.take_val("--unit-price")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--log2-len" => log2_len = p.take_val("--log2-len")?.parse().map_err(|e| format!("{e}"))?,
            "--log2-chains" => {
                log2_chains = p.take_val("--log2-chains")?.parse().map_err(|e| format!("{e}"))?
            }
            "--split-recipient" => {
                split_recipient = Some(parse_addr(
                    &p.take_val("--split-recipient")?,
                    "split-recipient",
                )?)
            }
            "--split-bps" => {
                split_bps = p.take_val("--split-bps")?.parse().map_err(|e| format!("{e}"))?
            }
            "--resume-open" => resume_open = true,
            "--session-out" => session_out = Some(PathBuf::from(p.take_val("--session-out")?)),
            other => return Err(format!("unknown flag for open-channel: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let vault = vault_addr.ok_or("missing --vault PDA")?;
    let payee = payee_addr.ok_or("missing --payee PUBKEY")?;
    let cap_ticks = cap_ticks.ok_or("missing --cap-ticks N")?;
    let unit_price = unit_price.ok_or("missing --unit-price ATOMS")?;
    let session_out = session_out.ok_or("missing --session-out FILE")?;
    if !resume_open && session_out.exists() {
        return Err(format!(
            "{} exists: refusing to overwrite an existing PayChannel session file",
            session_out.display()
        ));
    }

    let info = rpc.get_account_info(&vault).map_err(|e| e.to_string())?
        .ok_or_else(|| format!("UserVault {vault} missing on chain"))?;
    let mut vault_state = UserVault::unpack(&info.data).ok_or("invalid UserVault")?;
    if info.owner != program_id || vault_state.owner != kp.pubkey().to_bytes()
        || vault_state.settle_dom != program_id.to_bytes()
    {
        return Err("vault program or owner mismatch".into());
    }
    let saved: Option<PayChannelSessionFile> = if resume_open {
        let raw = Zeroizing::new(std::fs::read(&session_out).map_err(|e| e.to_string())?);
        Some(serde_json::from_slice(&raw).map_err(|e| format!("invalid session: {e}"))?)
    } else {
        None
    };
    let mut pay_seed = Zeroizing::new([0u8; 32]);
    let mut release_secret = Zeroizing::new([0u8; 32]);
    let channel_id = if let Some(ref prior) = saved {
        *pay_seed = parse_hex_fixed::<32>(&prior.pay_seed_hex, "pay_seed")?;
        *release_secret = parse_hex_fixed::<32>(&prior.release_secret_hex, "release_secret")?;
        parse_hex_fixed::<32>(&prior.channel_id_hex, "channel_id")?
    } else {
        let mut id_entropy = [0u8; 24];
        OsRng.fill_bytes(&mut id_entropy);
        OsRng.fill_bytes(&mut *pay_seed);
        OsRng.fill_bytes(&mut *release_secret);
        vault_state.next_channel_id(&id_entropy).map_err(|e| format!("next_channel_id: {e:?}"))?
    };

    let settle_dom = *program_id.as_array();
    let vault_id = *vault.as_array();
    let (_, seg_root) = channel_payer(
        &settle_dom,
        &vault_id,
        &channel_id,
        log2_len,
        log2_chains,
        cap_ticks,
        *pay_seed,
    )
    .map_err(|e| format!("channel_payer: {e:?}"))?;
    let release_commit =
        release_commitment(&vault_id, &channel_id, &*release_secret, keccak256_block104);
    let terms = ChannelTerms {
        channel_id,
        payee: *payee.as_array(),
        seg_root,
        release_commit,
        split_recipient: split_recipient.map(|a| *a.as_array()).unwrap_or([0u8; 32]),
        unit_price,
        cap_ticks,
        split_bps,
        log2_len,
        log2_chains,
    };
    let channel = pay_channel_pda(&program_id, &vault, &channel_id).0;
    let session = PayChannelSessionFile {
        program_id: program_id.to_string(),
        vault: vault.to_string(),
        channel: channel.to_string(),
        channel_id_hex: hex_of(&channel_id),
        payee: payee.to_string(),
        cap_ticks,
        unit_price,
        log2_len,
        log2_chains,
        pay_seed_hex: hex_of(&*pay_seed),
        release_secret_hex: hex_of(&*release_secret),
        split_recipient: split_recipient.map(|a| a.to_string()),
        split_bps,
    };
    if let Some(prior) = saved {
        if prior != session {
            return Err("saved PayChannel does not match requested terms or address".into());
        }
        if let Some(info) = rpc.get_account_info(&channel).map_err(|e| e.to_string())? {
            let existing = PayChannel::unpack(&info.data).ok_or("invalid PayChannel")?;
            if info.owner != program_id || !channel_matches(&existing, &terms) {
                return Err("PayChannel PDA is occupied by incompatible terms".into());
            }
            println!("open-channel already landed | channel={channel} settled_tick={}", existing.settled_tick);
            return Ok(());
        }
    }
    // Refuse a closed or superseded ID even if its PDA is now empty.
    let bump = pay_channel_pda(&program_id, &vault, &channel_id).1;
    vault_state.open_channel(&terms, bump).map_err(|e| format!("cannot open channel: {e:?}"))?;
    if !resume_open {
        let session_json =
            Zeroizing::new(serde_json::to_vec_pretty(&session).map_err(|e| e.to_string())?);
        let mut opts = std::fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let mut f = opts
            .open(&session_out)
            .map_err(|e| format!("{}: {e}", session_out.display()))?;
        f.write_all(&session_json)
            .map_err(|e| format!("{}: {e}", session_out.display()))?;
        f.sync_all()
            .map_err(|e| format!("{}: {e}", session_out.display()))?;
        let parent = session_out.parent().filter(|d| !d.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        std::fs::File::open(parent).and_then(|d| d.sync_all()).map_err(|e| e.to_string())?;
    }

    let tx = rpc
        .send_and_confirm(
            &[ix_open_pay_channel(&program_id, &kp.pubkey(), &vault, &terms)],
            &kp,
            &[&kp],
        )
        .map_err(|e| format!("OPEN_PAY_CHANNEL outcome uncertain ({e}); retry with --resume-open"))?;
    println!(
        "open-channel OK | channel={channel} vault={vault} payee={payee} cap_ticks={cap_ticks} unit_price={unit_price} channel_id={} session={} sig={} cu={}",
        hex_of(&channel_id),
        session_out.display(),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn cmd_settle_channel(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut session_path: Option<PathBuf> = None;
    let mut ticks: Option<u32> = None;
    let mut release_flag = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--channel-session" => {
                session_path = Some(PathBuf::from(p.take_val("--channel-session")?))
            }
            "--ticks" => ticks = Some(p.take_val("--ticks")?.parse().map_err(|e| format!("{e}"))?),
            "--release" => release_flag = true,
            other => return Err(format!("unknown flag for settle-channel: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let session_path = session_path.ok_or("missing --channel-session FILE")?;
    let raw = Zeroizing::new(
        std::fs::read_to_string(&session_path)
            .map_err(|e| format!("{}: {e}", session_path.display()))?,
    );
    let session: PayChannelSessionFile =
        serde_json::from_str(&raw).map_err(|e| format!("parse channel session: {e}"))?;
    let target_tick = ticks.ok_or("missing --ticks N")?;
    if target_tick == 0 || target_tick > session.cap_ticks {
        return Err(format!(
            "--ticks {target_tick} must be in 1..={}",
            session.cap_ticks
        ));
    }

    let vault_addr = parse_addr(&session.vault, "vault")?;
    let channel_id = parse_hex_fixed::<32>(&session.channel_id_hex, "channel_id")?;
    let channel_addr = pay_channel_pda(&program_id, &vault_addr, &channel_id).0;
    if session.program_id != program_id.to_string() {
        return Err(format!(
            "channel session targets program {}, but --program-id is {program_id}",
            session.program_id
        ));
    }
    if session.channel != channel_addr.to_string() {
        return Err(format!(
            "channel session address {} != derived PDA {channel_addr}",
            session.channel
        ));
    }
    let pay_seed = Zeroizing::new(parse_hex_fixed::<32>(&session.pay_seed_hex, "pay_seed")?);
    let release_secret = Zeroizing::new(parse_hex_fixed::<32>(
        &session.release_secret_hex,
        "release_secret",
    )?);

    let mut vault = rpc
        .get_account_data(&vault_addr)
        .map_err(|e| e.to_string())?
        .and_then(|d| UserVault::unpack(&d))
        .ok_or_else(|| format!("UserVault {vault_addr} missing on chain"))?;
    let mut channel = rpc
        .get_account_data(&channel_addr)
        .map_err(|e| e.to_string())?
        .and_then(|d| PayChannel::unpack(&d))
        .ok_or_else(|| format!("PayChannel {channel_addr} missing on chain"))?;
    let onchain_payee = Address::new_from_array(channel.payee).to_string();
    if session.payee != onchain_payee
        || session.unit_price != channel.unit_price
        || session.split_bps != channel.split_bps
        || session
            .split_recipient
            .as_deref()
            .is_some_and(|s| s != Address::new_from_array(channel.split_recipient).to_string())
    {
        return Err(format!(
            "channel session terms do not match on-chain PayChannel {channel_addr}"
        ));
    }
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;

    let settle_dom = *program_id.as_array();
    let vault_id = *vault_addr.as_array();
    let (mut tree, _) = channel_payer(
        &settle_dom,
        &vault_id,
        &channel_id,
        session.log2_len,
        session.log2_chains,
        session.cap_ticks,
        *pay_seed,
    )
    .map_err(|e| format!("channel_payer: {e:?}"))?;
    let mut verifier = channel_verifier(&settle_dom, &vault_id, &channel)
        .map_err(|e| format!("channel_verifier: {e:?}"))?;
    let mut wire = [0u8; MERKLE_TICK_MAX_WIRE_BYTES];
    for _ in 0..target_tick {
        let tick = tree.next_tick().map_err(|e| format!("next_tick: {e:?}"))?;
        let len = tick.write_wire_bytes(&mut wire);
        verifier
            .verify_wire_tick(&wire[..len])
            .map_err(|e| format!("verify_wire_tick: {e:?}"))?;
    }
    let voucher = verifier
        .cold_voucher()
        .ok_or("failed to build cold Merkle voucher")?;
    let release = release_flag.then_some(*release_secret);
    let fee_bps = if vault.asset == cfg.dregg_mint {
        0
    } else {
        cfg.treasury_bps
    };
    let channel_before = channel;
    let settled = vault
        .settle(
            &vault_id,
            &mut channel,
            voucher.tick,
            &voucher.preimage,
            voucher.path(),
            release.as_ref(),
            fee_bps,
            keccak256_block104,
        )
        .map_err(|e| format!("local settle simulation failed: {e:?}"))?;

    let token = vault_token_info(rpc, &vault)?;
    let payee_pk = Address::new_from_array(channel.payee);
    if release.is_some() && kp.pubkey() != payee_pk {
        return Err(format!(
            "a settlement with the release secret must be signed by the channel's payee {payee_pk}, not {}",
            kp.pubkey()
        ));
    }
    let args = SettleChannelArgs::new(voucher.tick, voucher.preimage, release, voucher.path())
        .ok_or("voucher Merkle path too long")?;
    // A token vault's first settlement creates the recipients' token accounts it pays.
    let ixs = settle_pay_channel_ixs(
        &*rpc,
        &program_id,
        &kp.pubkey(),
        &vault_addr,
        &vault,
        &channel_id,
        &channel_before,
        &cfg,
        token,
        &args,
    )
    .map_err(|e| e.to_string())?;
    let tx = rpc.send_and_confirm(&ixs, &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "settle-channel OK | vault={vault_addr} channel={channel_addr} settled_tick={} paid={} payee_out={} fee={} split={} closed={} sig={} cu={}",
        voucher.tick,
        settled.paid,
        settled.split.payee,
        settled.split.fee,
        settled.split.split,
        settled.released.is_some(),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn cmd_close_vault(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut vault_addr: Option<Address> = None;
    let mut owner_token: Option<Address> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--vault" => vault_addr = Some(parse_addr(&p.take_val("--vault")?, "vault")?),
            "--owner-token" => {
                owner_token = Some(parse_addr(&p.take_val("--owner-token")?, "owner-token")?)
            }
            other => return Err(format!("unknown flag for close-vault: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let vault_addr = vault_addr.ok_or("missing --vault PDA")?;
    let vault = rpc
        .get_account_data(&vault_addr)
        .map_err(|e| e.to_string())?
        .and_then(|d| UserVault::unpack(&d))
        .ok_or_else(|| format!("UserVault {vault_addr} missing on chain"))?;
    let refund = vault
        .close()
        .map_err(|e| format!("vault cannot close yet: {e:?}"))?;
    let token = vault_token_info(rpc, &vault)?.map(|t| {
        let ata = owner_token.unwrap_or_else(|| derive_ata(&kp.pubkey(), &t.mint, &t.token_program));
        (t, ata)
    });
    let tx = rpc
        .send_and_confirm(
            &[ix_close_vault(&program_id, &kp.pubkey(), &vault_addr, token)],
            &kp,
            &[&kp],
        )
        .map_err(|e| e.to_string())?;
    println!(
        "close-vault OK | vault={vault_addr} owner={} refunded={refund} sig={} cu={}",
        kp.pubkey(),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

/// Return the original instruction only when the saved payer-funded opening
/// is unused, still admissible and absent at its canonical address.
fn tab_open_retry(
    session: &PqTabPayer,
    account: Option<&dreggference_node::chain::AccountInfoSummary>,
    now: u64,
) -> Result<Option<solana_instruction::Instruction>, String> {
    use dreggference_sdk::pq_tab::{pq_tab_pda, pq_tab_vault_pda};
    let ix = session.open_ix().ok_or("cannot reopen a pool-funded tab")?;
    let a = session.open_args();
    let (tab, bump) = pq_tab_pda(&session.program(), &session.payer(), &a.nonce);
    let (mint, vault_bump) = session.token().map_or((NATIVE_SOL_MINT, 0), |(token, _)| {
        (token.mint.to_bytes(), pq_tab_vault_pda(&session.program(), &tab).1)
    });
    if let Some(info) = account {
        let landed = TabEscrow::unpack(&info.data).ok_or("invalid escrow at saved PDA")?;
        let mut expected = TabEscrow::opened(
            sha256, tab.as_array(), session.payer().to_bytes(), session.worker().to_bytes(),
            a, mint, bump, vault_bump,
        );
        // These fields may progress after landing. The opening is immutable.
        expected.settled_tick = landed.settled_tick;
        expected.last_preimage = landed.last_preimage;
        expected.expiry_initiated_slot = landed.expiry_initiated_slot;
        expected.status = landed.status;
        if info.owner != session.program() || landed != expected {
            return Err("escrow PDA is occupied by incompatible terms".into());
        }
        return Ok(None);
    }
    if session.released_ticks() != 0 || session.accepted_fee() != 0
        || session.next_seq() != 1 || session.qauth_next_seq() != 1
    {
        return Err("refusing to reopen a used escrow session".into());
    }
    a.validate(now, &mint).map_err(|e| format!("saved escrow no longer admissible: {e:?}"))?;
    Ok(Some(ix))
}

fn cmd_open_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut worker_pk: Option<Address> = None;
    let mut model_id: u64 = 1;
    let mut max_ticks: Option<u32> = None;
    let mut unit_price: Option<u64> = None;
    let mut expiry_slots: Option<u64> = None;
    let mut claim_grace_slots: u64 = MIN_CLAIM_GRACE_SLOTS;
    let mut mint: Option<Address> = None;
    let mut payer_token: Option<Address> = None;
    let mut decimals: Option<u8> = None;
    let mut session_out: Option<PathBuf> = None;
    let mut resume_open = false;
    let mut payer_pq_root_hex: Option<String> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--worker" => worker_pk = Some(parse_addr(&p.take_val("--worker")?, "worker")?),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--max-ticks" => {
                max_ticks = Some(p.take_val("--max-ticks")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--unit-price" => {
                unit_price = Some(p.take_val("--unit-price")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--expiry-slots" => {
                expiry_slots =
                    Some(p.take_val("--expiry-slots")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--claim-grace-slots" => {
                claim_grace_slots =
                    p.take_val("--claim-grace-slots")?.parse().map_err(|e| format!("{e}"))?
            }
            "--mint" => mint = Some(parse_addr(&p.take_val("--mint")?, "mint")?),
            "--payer-token" => {
                payer_token = Some(parse_addr(&p.take_val("--payer-token")?, "payer-token")?)
            }
            "--decimals" => {
                decimals = Some(p.take_val("--decimals")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--resume-open" => resume_open = true,
            "--session-out" => session_out = Some(PathBuf::from(p.take_val("--session-out")?)),
            "--payer-pq-root" => payer_pq_root_hex = Some(p.take_val("--payer-pq-root")?),
            other => return Err(format!("unknown flag for open-tab: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let worker = worker_pk.ok_or("missing --worker")?;
    let session_out = session_out.ok_or("missing --session-out FILE")?;
    if !resume_open && session_out.exists() {
        return Err(format!(
            "{} exists: a session file holds the secret PayWord seed of a funded escrow and is never overwritten",
            session_out.display()
        ));
    }
    let token = match mint {
        None => {
            if payer_token.is_some() || decimals.is_some_and(|d| d != 9) {
                return Err("--payer-token / --decimals need --mint (a SOL escrow has 9 decimals)".into());
            }
            None
        }
        Some(mint) => {
            let token_program = rpc
                .get_account_owner(&mint)
                .map_err(|e| e.to_string())?
                .ok_or_else(|| format!("mint {mint} missing"))?;
            let ata = payer_token.unwrap_or_else(|| derive_ata(&kp.pubkey(), &mint, &token_program));
            Some((TabToken { mint, token_program }, ata))
        }
    };
    let payment_decimals = match (&token, decimals) {
        (None, _) => 9,
        (Some(_), Some(d)) => d,
        (Some(_), None) => return Err("a token escrow needs --decimals (the mint's decimals)".into()),
    };

    if resume_open {
        // Resume the fixed absolute expiry. Reapplying the relative duration
        // would silently authorize a different lease on every retry.
        let session = PqTabPayer::resume(&session_out).map_err(|e| e.to_string())?;
        let args = session.open_args();
        let now = rpc.get_slot().map_err(|e| e.to_string())?;
        let requested_root = payer_pq_root_hex.as_deref()
            .map(|h| parse_hex_fixed::<32>(h, "payer-pq-root")).transpose()?;
        if session.program() != program_id || session.payer() != kp.pubkey()
            || session.worker() != worker || session.token() != token
            || args.model_id != model_id || Some(args.max_ticks) != max_ticks
            || Some(args.unit_price) != unit_price || args.payment_decimals != payment_decimals
            || args.claim_grace_slots != claim_grace_slots
            || requested_root.is_some_and(|root| root != args.payer_pq_root)
            || args.expiry_slot > now.saturating_add(expiry_slots.ok_or("missing --expiry-slots")?)
        {
            return Err("saved escrow does not match the requested funding terms".into());
        }
        let account = rpc.get_account_info(&session.tab()).map_err(|e| e.to_string())?;
        if let Some(ix) = tab_open_retry(&session, account.as_ref(), now)? {
            let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp])
                .map_err(|e| format!("OPEN_PQ_TAB outcome uncertain ({e}); retry with --resume-open"))?;
            println!("open-tab resumed | tab={} sig={} cu={}", session.tab(), tx.signature, tx.compute_units);
        } else {
            println!("open-tab already landed | tab={} expiry_slot={}", session.tab(), args.expiry_slot);
        }
        return Ok(());
    }

    // The escrow commits to the worker's Ed448 operator identity registered on chain.
    let node_id = rpc
        .get_account_data(&node_id_pda(&program_id, &worker).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or_else(|| format!("worker {worker} has no OperatorNodeIdentity on chain"))?;
    if node_id.verified != 1 {
        return Err(format!("worker {worker} has not proven possession of its Ed448 identity"));
    }

    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    let mut nonce = [0u8; 32];
    let mut allowance_id = [0u8; 32];
    let mut pay_seed = [0u8; 32];
    OsRng.fill_bytes(&mut nonce);
    OsRng.fill_bytes(&mut allowance_id);
    OsRng.fill_bytes(&mut pay_seed);
    // Without --payer-pq-root no post-quantum authority key is delegated allowances under this
    // escrow: the committed root is a fresh random value that no key signs for.
    let payer_pq_root = match payer_pq_root_hex {
        Some(h) => parse_hex_fixed::<32>(&h, "payer-pq-root")?,
        None => {
            let mut r = [0u8; 32];
            OsRng.fill_bytes(&mut r);
            r
        }
    };
    let terms = PqTabTerms {
        nonce,
        allowance_id,
        max_ticks: max_ticks.ok_or("missing --max-ticks")?,
        unit_price: unit_price.ok_or("missing --unit-price")?,
        expiry_slot: now
            .checked_add(expiry_slots.ok_or("missing --expiry-slots")?)
            .ok_or("--expiry-slots overflows")?,
        claim_grace_slots,
        payer_pq_root,
        worker_ed448_id: node_id.operator_id,
        model_id,
        payment_decimals,
    };
    // Validate before creating a durable session for an impossible opening.
    let session = PqTabPayer::new(program_id, &kp.pubkey(), worker, terms, token, pay_seed)
        .map_err(|e| e.to_string())?;
    let mint_id = mint.map(|m| m.to_bytes()).unwrap_or(NATIVE_SOL_MINT);
    session.open_args().validate(now, &mint_id).map_err(|e| format!("invalid tab: {e:?}"))?;
    let session = session.persist_to(&session_out).map_err(|e| e.to_string())?;
    let tx = rpc
        .send_and_confirm(&[session.open_ix().expect("payer-funded session")], &kp, &[&kp])
        .map_err(|e| format!("OPEN_PQ_TAB outcome uncertain ({e}); retry with --resume-open using {}", session_out.display()))?;
    println!(
        "open-tab OK | tab={} worker={} model={} mint={} max_ticks={} unit_price={} deposit={} expiry_slot={} session={} sig={} cu={}",
        session.tab(),
        worker,
        model_id,
        mint.map(|m| m.to_string()).unwrap_or_else(|| "SOL".into()),
        terms.max_ticks,
        terms.unit_price,
        u64::from(terms.max_ticks) * terms.unit_price,
        terms.expiry_slot,
        session_out.display(),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn cmd_expire_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut tab_addr: Option<Address> = None;
    let mut payer_token: Option<Address> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--tab" => tab_addr = Some(parse_addr(&p.take_val("--tab")?, "tab")?),
            "--payer-token" => {
                payer_token = Some(parse_addr(&p.take_val("--payer-token")?, "payer-token")?)
            }
            other => return Err(format!("unknown flag for expire-tab: {other}")),
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tab = tab_addr.ok_or("missing --tab PDA")?;
    let fetch = |rpc: &RpcChainClient| {
        rpc.fetch_tab(&tab)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("escrow {tab} not found on chain"))
    };
    let mut escrow = fetch(rpc)?;
    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    if escrow.status == TabEscrowStatus::Open as u8 {
        let deadline = escrow.expiry_slot.saturating_add(escrow.claim_grace_slots);
        if now <= deadline {
            return Err(format!(
                "escrow {tab} cannot expire yet: slot {now}, expiry may be initiated after slot {deadline}"
            ));
        }
        let tx = rpc
            .send_and_confirm(&[ix_initiate_tab_expiry(&program_id, &tab)], &kp, &[&kp])
            .map_err(|e| e.to_string())?;
        println!("expire-tab initiated | tab={tab} sig={} cu={}", tx.signature, tx.compute_units);
        escrow = fetch(rpc)?;
    }
    let earliest = escrow.expiry_initiated_slot.saturating_add(MIN_CLAIM_GRACE_SLOTS);
    if rpc.get_slot().map_err(|e| e.to_string())? < earliest {
        println!(
            "expire-tab pending | tab={tab} finalize is allowed from slot {earliest}; run expire-tab again then"
        );
        return Ok(());
    }
    let payer = Address::new_from_array(escrow.payer);
    let token = escrow_token(rpc, &escrow)?.map(|t| {
        let ata = payer_token.unwrap_or_else(|| derive_ata(&payer, &t.mint, &t.token_program));
        (t, ata)
    });
    let refund = escrow.remaining_deposit().map_err(|e| format!("{e:?}"))?;
    let tx = rpc
        .send_and_confirm(&[ix_finalize_tab_expiry(&program_id, &tab, &payer, token)], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "expire-tab OK | tab={tab} payer={payer} refunded={refund} settled_tick={} sig={} cu={}",
        escrow.settled_tick, tx.signature, tx.compute_units
    );
    Ok(())
}

/// Strict post-verify tick release for direct `StreamReinsPIRe` CLI queries:
/// 1. `VerifiedReceipt::verify` (Ed25519 + pinned non-zero ML-DSA-44 + QAUTH + response roots + clock),
/// 2. `PqTabPayer::verify_stream` (pre-decrypt sketch check with `sk_reads == 0`, releases 0 ticks),
/// 3. `sketch_verify_direct` (`verify_and_decrypt`, consuming `pending` and producing `SketchVerifiedOutput`),
/// 4. `VerifiedReceipt::into_payment` (binds the verified receipt to the decrypted output),
/// 5. ONLY after all four succeed, `PqTabPayer::pay` releases PayWord ticks.
#[allow(clippy::too_many_arguments)]
fn verify_decrypt_and_pay_direct_reply(
    payer: &mut PqTabPayer,
    client: &StreamReinsPireClient,
    pending: StreamPending,
    stream_query: &StreamQuery,
    lp: &StreamLayerParams,
    mask: &StreamMaskPublic,
    sketch: &DirectStreamSketch,
    receipt: &SignedStreamReceipt,
    resp: &StreamResponse,
    expected: ReceiptExpectation<[u8; 32]>,
    stream_qauth: &SignedStreamQueryAuth,
    clock: &SlotClock,
    min_slot: u64,
    max_fee: u64,
    dsketch_path: Option<&std::path::Path>,
    sketch_key: Option<&SketchMacKey>,
    direct_entry: &str,
) -> Result<(Vec<i64>, Vec<TabTickFrame>), String> {
    let seq = payer.next_seq();
    let verified_receipt = VerifiedReceipt::verify(receipt, expected, stream_qauth, resp, clock)
        .map_err(|e| format!("prompt {seq} receipt rejected before decrypt (0 sk reads, 0 ticks released): {e}"))?;

    let accepted_fee = match payer.verify_stream(&StreamAnswer {
        pending: &pending,
        query: stream_query,
        lp,
        mask,
        sketch,
        ksk: client.upload(),
        min_slot,
        max_fee,
        receipt,
        resp,
    }) {
        Ok(fee) => fee,
        Err(PqTabSessionError::CompactCheckFailed { row }) => {
            if let (Some(path), Some(key)) = (dsketch_path, sketch_key) {
                retire_entry(path, key, direct_entry).map_err(|e| {
                    format!("direct check rejected; failed to retire {direct_entry:?}: {e}")
                })?;
            }
            return Err(format!(
                "ALERT: direct check REJECTED row={row} seq={seq} (0 sk reads, 0 ticks released, sketch retired); \
                 the worker-signed receipt commits to y_root={}",
                hex_of(&resp.y_root)
            ));
        }
        Err(e) => {
            return Err(format!(
                "prompt {seq} rejected before decrypt (0 sk reads, 0 ticks released): {e}"
            ))
        }
    };

    let (clear, sketch_output) =
        match sketch_verify_direct(client.session(), pending, lp, resp, mask, sketch) {
            Ok(out) => out,
            Err(e) => {
                if sketch.is_retired() {
                    if let (Some(path), Some(key)) = (dsketch_path, sketch_key) {
                        retire_entry(path, key, direct_entry).map_err(|re| {
                            format!("StreamReinsPIRe reject: {e:?}; failed to retire {direct_entry:?}: {re}")
                        })?;
                    }
                }
                return Err(format!(
                    "StreamReinsPIRe reject (0 ticks released): {e:?}"
                ));
            }
        };

    let _verified_payment = verified_receipt.bind_decrypted_output(sketch_output).map_err(|e| {
        format!("prompt {seq} payment binding rejected (0 ticks released): {e}")
    })?;

    let ticks = payer.pay_at(seq, accepted_fee).map_err(|e| e.to_string())?;
    Ok((clear, ticks))
}

fn cmd_claim_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut tab_addr: Option<Address> = None;
    let mut tick: Option<u32> = None;
    let mut preimage_hex: Option<String> = None;
    let mut voucher_hex: Option<String> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--tab" => tab_addr = Some(parse_addr(&p.take_val("--tab")?, "tab")?),
            "--tick" => tick = Some(p.take_val("--tick")?.parse().map_err(|e| format!("{e}"))?),
            "--preimage" => preimage_hex = Some(p.take_val("--preimage")?),
            "--voucher" => voucher_hex = Some(p.take_val("--voucher")?),
            other => return Err(format!("unknown flag for claim-tab: {other}")),
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tab = tab_addr.ok_or("missing --tab PDA")?;
    let escrow = rpc
        .fetch_tab(&tab)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("escrow {tab} not found on chain"))?;
    let voucher = match voucher_hex {
        Some(hex) => {
            if tick.is_some() || preimage_hex.is_some() {
                return Err("--voucher already carries the tick and preimage".into());
            }
            let wire = parse_hex_fixed::<TAB_VOUCHER_WIRE_BYTES>(hex.trim(), "voucher")?;
            TabTickVoucher::from_wire_bytes(&wire).map_err(|e| format!("--voucher: {e}"))?
        }
        None => TabTickVoucher {
            tab_id: escrow.payword_id,
            allowance_id: escrow.allowance_id,
            tick: tick.ok_or("missing --tick (or --voucher HEX)")?,
            preimage: parse_hex_fixed::<32>(
                preimage_hex.as_deref().ok_or("missing --preimage (or --voucher HEX)")?,
                "preimage",
            )?,
        },
    };
    if voucher.tick <= escrow.settled_tick {
        println!("claim-tab: tick {} is already settled (settled_tick={})", voucher.tick, escrow.settled_tick);
        return Ok(());
    }
    let claim = submit_tab_claim(rpc, &program_id, &kp, &tab, &voucher).map_err(|e| e.to_string())?;
    for sig in &claim.signatures {
        println!("claim-tab checkpoint OK | tab={tab} sig={sig}");
    }
    println!(
        "claim-tab OK | tab={tab} settled_tick={} claimed_ticks={} gross_payout={} checkpoints={} cu={}",
        claim.settled_tick,
        claim.claimed_ticks,
        claim.payout,
        claim.signatures.len(),
        claim.compute_units
    );
    Ok(())
}

/// Solana's base fee per signature; every claim checkpoint is one fee-payer signature.
const SIGNATURE_FEE_LAMPORTS: u64 = 5_000;
/// Smallest lamport `unit_price` at which a full claim checkpoint (`MAX_CLAIM_STEP_TICKS` ticks)
/// still pays its signature fee after the 15% treasury share (`2` lamports).
const DEFAULT_MIN_UNIT_PRICE: u64 =
    (SIGNATURE_FEE_LAMPORTS * 100).div_ceil(MAX_CLAIM_STEP_TICKS as u64 * 85);
/// Claim an escrow once it owes fifty signature fees, so fees stay under 2% of what is claimed.
const DEFAULT_MIN_CLAIM_PAYOUT: u64 = 50 * SIGNATURE_FEE_LAMPORTS;
const DEFAULT_CLAIM_SWEEP_SECS: u64 = 60;
/// Claim whatever is owed once the escrow is within ten minutes of its last claim slot.
const DEFAULT_CLAIM_EXPIRY_MARGIN_SLOTS: u64 = 1_500;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ServeMode {
    Serve,
    /// Load the same worker state, answer court cases, serve nothing.
    Defend,
}

fn read_admin_token(path: &std::path::Path) -> Result<String, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(raw.trim().to_string())
}

/// The court program: `--court-id`, else the one the protocol's `ProtocolConfig` names.
fn resolve_court_id(rpc_url: &str, program_id: &Address, explicit: Option<Address>) -> Result<Address, String> {
    if let Some(c) = explicit {
        return Ok(c);
    }
    let rpc = RpcChainClient::new(rpc_url).map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(program_id).map_err(|e| format!("read ProtocolConfig: {e}"))?;
    Ok(Address::new_from_array(cfg.col_dispute_program_id))
}

/// The keypair of `--keypair FILE`, and the persistent Ed448 signer configured by `--ed448-key FILE` /
/// `--derive-operator-keys`, each with `--ed448-journal FILE`, or none. A key without its journal, or
/// two keys, is refused before any key is read.
fn local_signing_keys(
    keypair: Option<&std::path::Path>,
    ed448_key: Option<&std::path::Path>,
    journal: Option<PathBuf>,
    derive_op_keys: bool,
    epoch: u64,
    pq_root: Option<[u8; 32]>,
    max_entries: usize,
) -> Result<(solana_keypair::Keypair, Option<WorkerEd448PersistentConfig>), String> {
    match (ed448_key, &journal, derive_op_keys) {
        (Some(_), _, true) => return Err("--derive-operator-keys and --ed448-key are mutually exclusive".into()),
        (None, None, true) => {
            return Err(
                "--derive-operator-keys requires --ed448-journal for crash-persistent anti-equivocation journaling".into(),
            );
        }
        (Some(_), None, false) => {
            return Err("--ed448-key requires --ed448-journal for crash-persistent anti-equivocation journaling".into());
        }
        (None, Some(_), false) => return Err("--ed448-journal requires --ed448-key".into()),
        (Some(_), Some(_), false) | (None, Some(_), true) | (None, None, false) => {}
    }
    let kp = load_keypair_file(keypair.ok_or("missing --keypair")?).map_err(|e| e.to_string())?;
    let Some(journal_path) = journal else { return Ok((kp, None)) };
    let (signing_key, pq_root) = match (ed448_key, pq_root) {
        (Some(path), Some(root)) => (load_ed448_signing_key(path)?, root),
        (Some(_), None) => return Err("--ed448-key requires --ed448-pq-root: the pq_root the on-chain identity commits to (receipts signed under an all-zero root fail NodeIdentityInvalid when disputed)".into()),
        (None, root) => {
            let derived = derive_operator_keys_from_keypair(&kp);
            (derived.ed448, root.unwrap_or(derived.pq_root))
        }
    };
    Ok((kp, Some(WorkerEd448PersistentConfig { signing_key, epoch, pq_root, journal_path, max_entries })))
}

#[cfg(unix)]
fn connect_signer_daemon(
    socket: &std::path::Path,
    uid: Option<u32>,
) -> Result<std::sync::Arc<dyn dreggference_node::worker_signer::WorkerSigner>, String> {
    use dreggference_node::signer_daemon::RemoteUnixWorkerSigner;
    let signer = match uid {
        Some(uid) => RemoteUnixWorkerSigner::connect_as(socket, uid),
        None => RemoteUnixWorkerSigner::connect(socket),
    }
    .map_err(|e| format!("signer-daemon at {}: {e}", socket.display()))?;
    Ok(std::sync::Arc::new(signer))
}

#[cfg(not(unix))]
fn connect_signer_daemon(
    _socket: &std::path::Path,
    _uid: Option<u32>,
) -> Result<std::sync::Arc<dyn dreggference_node::worker_signer::WorkerSigner>, String> {
    Err("--signer-socket needs a Unix host".into())
}

#[cfg(unix)]
fn cmd_signer_daemon(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    use dreggference_node::signer_daemon::{SignerDaemon, SignerDaemonConfig, SolanaTxPolicy};
    use dreggference_node::worker_signer::LocalWorkerSigner;

    let mut socket: Option<PathBuf> = None;
    let mut keypair_path: Option<PathBuf> = None;
    let mut ed448_key_path: Option<PathBuf> = None;
    let mut derive_op_keys = false;
    let mut journal: Option<PathBuf> = None;
    let mut epoch = 0u64;
    let mut pq_root: Option<[u8; 32]> = None;
    let mut cache_capacity = DEFAULT_SIGNER_CACHE_CAPACITY;
    let mut courts: Vec<Address> = Vec::new();
    let mut allow_uids: Vec<u32> = Vec::new();
    let mut max_cu_price: Option<u64> = None;
    let mut max_signatures: Option<usize> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--socket" => socket = Some(PathBuf::from(p.take_val("--socket")?)),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--ed448-key" => ed448_key_path = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--derive-operator-keys" => derive_op_keys = true,
            "--ed448-journal" => journal = Some(PathBuf::from(p.take_val("--ed448-journal")?)),
            "--ed448-epoch" => epoch = p.take_val("--ed448-epoch")?.parse().map_err(|e| format!("{e}"))?,
            "--ed448-pq-root" => {
                pq_root = Some(parse_hex_fixed::<32>(&p.take_val("--ed448-pq-root")?, "ed448-pq-root")?)
            }
            "--ed448-cache-capacity" => {
                cache_capacity = p.take_val("--ed448-cache-capacity")?.parse().map_err(|e| format!("{e}"))?
            }
            "--court-id" => courts.push(parse_addr(&p.take_val("--court-id")?, "court-id")?),
            "--allow-uid" => allow_uids.push(p.take_val("--allow-uid")?.parse().map_err(|e| format!("{e}"))?),
            "--max-cu-price" => {
                max_cu_price = Some(p.take_val("--max-cu-price")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--max-solana-signatures-per-minute" => {
                max_signatures = Some(
                    p.take_val("--max-solana-signatures-per-minute")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                )
            }
            other => return Err(format!("unknown flag for signer-daemon: {other}")),
        }
    }
    let socket = socket.ok_or("missing --socket")?;
    let (kp, ed448) = local_signing_keys(
        keypair_path.as_deref(),
        ed448_key_path.as_deref(),
        journal,
        derive_op_keys,
        epoch,
        pq_root,
        cache_capacity,
    )?;
    if courts.is_empty() {
        courts.push(
            resolve_court_id(&rpc_url, &program_id, None)
                .map_err(|e| format!("no --court-id given and the ProtocolConfig court is unreadable: {e}"))?,
        );
    }
    let mut policy = SolanaTxPolicy::new(program_id, courts);
    if let Some(price) = max_cu_price {
        policy.max_compute_unit_price = price;
    }
    let mut cfg = SignerDaemonConfig::new(&socket, policy);
    cfg.allowed_uids.extend(allow_uids);
    if let Some(n) = max_signatures {
        cfg.max_solana_signatures_per_minute = n;
    }
    let signer = LocalWorkerSigner::open(kp, ed448).map_err(|e| e.to_string())?;
    let daemon = SignerDaemon::bind(cfg, signer).map_err(|e| format!("bind {}: {e}", socket.display()))?;
    let keys = daemon.public_keys();
    println!(
        "signer-daemon | socket={} operator={} ed448_pubkey={} mldsa44_pk_hash={}",
        socket.display(),
        keys.address(),
        keys.ed448
            .map(|id| hex_of(id.verifying_key.as_bytes()))
            .as_deref()
            .unwrap_or("disabled"),
        hex_of(&keys.mldsa44_pk_hash()),
    );
    daemon.serve().map_err(|e| e.to_string())
}

#[cfg(not(unix))]
fn cmd_signer_daemon(_rpc_url: String, _program_id: Address, _p: &mut ArgParser) -> Result<(), String> {
    Err("signer-daemon needs a Unix host".into())
}

fn cmd_serve(
    rpc_url: String,
    program_id: Address,
    p: &mut ArgParser,
    mode: ServeMode,
) -> Result<(), String> {
    let mut listen = "127.0.0.1:8080".to_string();
    let mut listen_given = false;
    let mut court_id_opt: Option<Address> = None;
    let mut court_poll = DEFAULT_COURT_POLL;
    let mut defend_once = false;
    let mut min_unit_price = DEFAULT_MIN_UNIT_PRICE;
    let mut min_claim_payout = DEFAULT_MIN_CLAIM_PAYOUT;
    let mut claim_sweep_secs = DEFAULT_CLAIM_SWEEP_SECS;
    let mut claim_expiry_margin_slots = DEFAULT_CLAIM_EXPIRY_MARGIN_SLOTS;
    let mut admin_token_path: Option<PathBuf> = None;
    let mut weights_path: Option<PathBuf> = None;
    let mut extra_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut allow_unregistered_model = false;
    let mut dim_k: u32 = DEFAULT_DIM_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: u32 = 1;
    let mut security = SecurityTier::Everyday80;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    let mut fee: u64 = 1_000;
    let mut cheat_cell: Option<(usize, usize)> = None;
    let mut test_ring_n: Option<usize> = None;
    let mut relay_exits: Vec<std::net::IpAddr> = Vec::new();
    let mut ed448_key_path: Option<PathBuf> = None;
    let mut derive_op_keys = false;
    let mut ed448_journal_path: Option<PathBuf> = None;
    let mut ed448_epoch: u64 = 0;
    let mut ed448_pq_root: Option<[u8; 32]> = None;
    let mut ed448_cache_capacity: usize = DEFAULT_SIGNER_CACHE_CAPACITY;
    let mut defense_cache_capacity = DEFAULT_DEFENSE_CACHE_CAPACITY;
    let mut signer_socket: Option<PathBuf> = None;
    let mut signer_uid: Option<u32> = None;
    let mut worker_journal: Option<PathBuf> = None;
    let mut raa_pir_rows: Vec<usize> = Vec::new();
    let mut stapled_gguf: Option<PathBuf> = None;
    let mut allow_unbilled_chat = false;
    let mut stapled_model_name: Option<String> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--raa-pir-rows" => {
                let r: usize = p.take_val("--raa-pir-rows")?.parse().map_err(|_| "bad --raa-pir-rows")?;
                if !matches!(r, 1 | 2 | 4 | 8) {
                    return Err("--raa-pir-rows takes 1, 2, 4, or 8".into());
                }
                raa_pir_rows.push(r);
            }
            "--signer-socket" => signer_socket = Some(PathBuf::from(p.take_val("--signer-socket")?)),
            "--signer-uid" => {
                signer_uid = Some(p.take_val("--signer-uid")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--worker-journal" => worker_journal = Some(PathBuf::from(p.take_val("--worker-journal")?)),
            "--listen" => {
                listen = p.take_val("--listen")?;
                listen_given = true;
            }
            "--court-id" => court_id_opt = Some(parse_addr(&p.take_val("--court-id")?, "court-id")?),
            "--court-poll-secs" => {
                let secs: u64 = p.take_val("--court-poll-secs")?.parse().map_err(|e| format!("{e}"))?;
                if secs == 0 {
                    return Err("--court-poll-secs must be at least 1".into());
                }
                court_poll = std::time::Duration::from_secs(secs);
            }
            "--once" if mode == ServeMode::Defend => defend_once = true,
            "--min-unit-price" => {
                min_unit_price = p.take_val("--min-unit-price")?.parse().map_err(|e| format!("{e}"))?
            }
            "--min-claim-payout" => {
                min_claim_payout =
                    p.take_val("--min-claim-payout")?.parse().map_err(|e| format!("{e}"))?
            }
            "--claim-sweep-secs" => {
                claim_sweep_secs =
                    p.take_val("--claim-sweep-secs")?.parse().map_err(|e| format!("{e}"))?;
                if claim_sweep_secs == 0 {
                    return Err("--claim-sweep-secs must be at least 1".into());
                }
            }
            "--claim-expiry-margin-slots" => {
                claim_expiry_margin_slots = p
                    .take_val("--claim-expiry-margin-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--admin-token-file" => {
                admin_token_path = Some(PathBuf::from(p.take_val("--admin-token-file")?))
            }
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix" => extra_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--allow-unregistered-model" => {
                fault_flag("--allow-unregistered-model")?;
                allow_unregistered_model = true;
            }
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--max-rows" => max_rows = p.take_val("--max-rows")?.parse().map_err(|e| format!("{e}"))?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|e| format!("{e}"))?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--fee" => fee = p.take_val("--fee")?.parse().map_err(|e| format!("{e}"))?,
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(
                    &p.take_val("--cluster-genesis")?,
                    "cluster-genesis",
                )?
            }
            "--crs-epoch" => {
                crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?
            }
            "--onion-exit" => relay_exits.push(
                p.take_val("--onion-exit")?
                    .parse()
                    .map_err(|_| "--onion-exit expects an IP address")?,
            ),
            "--cheat-cell" => {
                fault_flag("--cheat-cell")?;
                let spec = p.take_val("--cheat-cell")?;
                let (r, c) = spec
                    .split_once(':')
                    .ok_or("--cheat-cell expects 'row:col'")?;
                cheat_cell = Some((
                    r.parse().map_err(|_| "bad cheat row")?,
                    c.parse().map_err(|_| "bad cheat col")?,
                ));
            }
            "--allow-insecure-test-ring" => {
                fault_flag("--allow-insecure-test-ring")?;
                test_ring_n = Some(
                    p.take_val("--allow-insecure-test-ring")?
                        .parse()
                        .map_err(|_| "bad test ring")?,
                );
            }
            "--ed448-key" => ed448_key_path = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--derive-operator-keys" => derive_op_keys = true,
            "--ed448-journal" => {
                ed448_journal_path = Some(PathBuf::from(p.take_val("--ed448-journal")?))
            }
            "--ed448-epoch" => {
                ed448_epoch = p
                    .take_val("--ed448-epoch")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--ed448-pq-root" => {
                ed448_pq_root = Some(parse_pq_root(&p.take_val("--ed448-pq-root")?)?)
            }
            "--ed448-cache-capacity" => {
                ed448_cache_capacity = p
                    .take_val("--ed448-cache-capacity")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--defense-cache-capacity" => {
                defense_cache_capacity = p
                    .take_val("--defense-cache-capacity")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--allow-unbilled-chat" => allow_unbilled_chat = true,
            "--stapled-gguf" => stapled_gguf = Some(PathBuf::from(p.take_val("--stapled-gguf")?)),
            "--stapled-model-name" => stapled_model_name = Some(p.take_val("--stapled-model-name")?),
            other => return Err(format!("unknown flag for serve/defend: {other}")),
        }
    }
    if crs_epoch != 0 && cluster_genesis == [0u8; 32] {
        return Err("--crs-epoch requires a nonzero --cluster-genesis".into());
    }
    if mode == ServeMode::Defend {
        if listen_given {
            return Err("defend serves nothing: --listen is not accepted".into());
        }
        if ed448_journal_path.is_none() && worker_journal.is_none() {
            return Err(
                "defend answers from the retained defense journal: pass --ed448-journal (or --worker-journal with --signer-socket)"
                    .into(),
            );
        }
        // The worker state is loaded behind an unreachable loopback listener.
        listen = "127.0.0.1:0".into();
    }

    // With `--signer-socket` this process never reads or derives a private key.
    let local_keys = if signer_socket.is_some() {
        if keypair_path.is_some() || ed448_key_path.is_some() || derive_op_keys || ed448_journal_path.is_some() {
            return Err(
                "--signer-socket keeps every key in signer-daemon: pass --keypair, --ed448-key, --derive-operator-keys and --ed448-journal to signer-daemon (the worker's own journals take --worker-journal)"
                    .into(),
            );
        }
        None
    } else {
        if worker_journal.is_some() || signer_uid.is_some() {
            return Err(
                "--worker-journal and --signer-uid need --signer-socket; a local signer's journals sit beside --ed448-journal"
                    .into(),
            );
        }
        Some(local_signing_keys(
            keypair_path.as_deref(),
            ed448_key_path.as_deref(),
            ed448_journal_path,
            derive_op_keys,
            ed448_epoch,
            ed448_pq_root,
            ed448_cache_capacity,
        )?)
    };
    let weights = Ptq1MatrixWorker::from_mmap(
        max_rows,
        dim_k,
        dim_n,
        &weights_path.ok_or("missing --weights")?,
    )
    .map_err(|e| e.to_string())?;
    let mut workers = Vec::with_capacity(1 + extra_specs.len());
    workers.push(weights);
    for (mk, mn, mp) in extra_specs {
        workers.push(Ptq1MatrixWorker::from_mmap(max_rows, mk, mn, &mp).map_err(|e| e.to_string())?);
    }
    if allow_unregistered_model {
        eprintln!("WARNING: --allow-unregistered-model: serving weights with no admissible on-chain model record");
    } else {
        let model = RpcChainClient::new(&rpc_url)
            .map_err(|e| e.to_string())?
            .fetch_model(&program_id, model_id)
            .map_err(|e| format!("model {model_id} is not readable on chain: {e}"))?;
        let params = test_ring_n.map(StreamParams::insecure_test)
            .unwrap_or_else(|| security.stream_profile().params());
        let crs = derive_epoch_stream_crs(&STREAM_CRS, &cluster_genesis, crs_epoch);
        verify_served_matrices(&model, &workers, &params, &crs)
            .map_err(|e| format!("refusing to serve model {model_id}: {e}"))?;
    }
    let num_layers = workers.len();
    let weights = workers.remove(0);
    let extra_matrices = workers;
    let (srv, has_defense_journal) = match local_keys {
        Some((kp, ed448_signer)) => {
            let journaled = ed448_signer.is_some();
            let srv = WorkerHttpServer::start(
                &listen,
                WorkerServerConfig {
                    program_id,
                    model_id,
                    worker_keypair: kp,
                    weights,
                    extra_matrices,
                    security,
                    stream_params_override: test_ring_n.map(StreamParams::insecure_test),
                    cluster_genesis,
                    crs_epoch,
                    fee_per_prompt: fee,
                    rpc_url: Some(rpc_url.clone()),
                    defense_cache_capacity,
                    ed448_signer,
                },
            )
            .map_err(|e| e.to_string())?;
            (srv, journaled)
        }
        None => {
            let socket = signer_socket.ok_or("remote signer mode without --signer-socket")?;
            let signer = connect_signer_daemon(&socket, signer_uid)?;
            let journaled = worker_journal.is_some();
            let srv = WorkerHttpServer::start_with_signer(
                &listen,
                WorkerServeConfig {
                    program_id,
                    model_id,
                    weights,
                    extra_matrices,
                    security,
                    stream_params_override: test_ring_n.map(StreamParams::insecure_test),
                    cluster_genesis,
                    crs_epoch,
                    fee_per_prompt: fee,
                    rpc_url: Some(rpc_url.clone()),
                    defense_cache_capacity,
                    journal_base: worker_journal,
                },
                signer,
            )
            .map_err(|e| e.to_string())?;
            (srv, journaled)
        }
    };
    srv.set_unbilled_chat_enabled(allow_unbilled_chat || fee == 0);
    let worker_pk = Address::new_from_array(srv.worker_ed25519_pubkey());
    for &rows in &raa_pir_rows {
        for idx in 0..num_layers {
            let root = srv.enable_raa_pir(idx, rows).map_err(|e| e.to_string())?;
            println!("raa-pir | matrix={idx} packed_rows={rows} raa_sketch_root={}", hex_of(&root));
        }
    }
    let defender = srv.worker_solana_signer();
    srv.set_min_unit_price(min_unit_price);
    if let Some(path) = admin_token_path.as_deref() {
        srv.set_admin_token(Some(&read_admin_token(path)?))
            .map_err(|e| e.to_string())?;
    }
    if let Some(gguf_path) = stapled_gguf.as_deref() {
        let model = std::sync::Arc::new(
            dreggference_node::bonsai_engine::BonsaiGgufModel::load(gguf_path, true)
                .map_err(|e| format!("load --stapled-gguf {}: {e}", gguf_path.display()))?,
        );
        let name = stapled_model_name
            .clone()
            .unwrap_or_else(|| model.config.name.clone());
        let regime = if model.is_algebraic() {
            format!("Algebraic3({})", model.algebraic.stage)
        } else {
            "stock".to_string()
        };
        let commit = srv
            .attach_stapled_model(&name, model)
            .map_err(|e| format!("attach --stapled-gguf: {e}"))?;
        println!(
            "stapled-model | name={name} regime={regime} model_commitment={}",
            hex_of(&commit)
        );
    }

    if mode == ServeMode::Defend {
        let court_id = resolve_court_id(&rpc_url, &program_id, court_id_opt)?;
        if defend_once {
            let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
            rpc.verify_not_mainnet().map_err(|e| e.to_string())?;
            let cases = list_worker_cases(&rpc, &court_id, &worker_pk)?;
            println!("defend | court={court_id} worker={worker_pk} live_cases={}", cases.len());
            let source = srv.case_defense_source();
            let mut failed = 0usize;
            for case in &cases {
                match defend_case(&mut rpc, &program_id, &court_id, case, &*defender, source.as_ref()) {
                    Ok(verdict) => println!("defend | case={} verdict={verdict:?}", case.pda),
                    Err(e) => {
                        failed += 1;
                        eprintln!("defend | case={} FAILED: {e}", case.pda);
                    }
                }
            }
            return if failed == 0 {
                Ok(())
            } else {
                Err(format!("{failed} of {} cases could not be defended", cases.len()))
            };
        }
        let watcher = srv
            .spawn_court_watcher(CourtWatcherConfig {
                rpc_url,
                program_id,
                court_id,
                poll: court_poll,
            })
            .map_err(|e| e.to_string())?;
        println!("defending | court={court_id} worker={worker_pk} poll={}s", court_poll.as_secs());
        watcher.join();
        return Ok(());
    }

    // A payer accepts receipts only under the ML-DSA-44 key of the operator's on-chain identity,
    // which derives from its Ed448 key.
    if fee > 0 && srv.ed448_verifying_key().is_none() {
        return Err("a paid worker signs receipts with the ML-DSA-44 key of its registered Ed448 identity, or no payer accepts its answers: pass --derive-operator-keys (or --ed448-key) with --ed448-journal, or --fee 0".into());
    }
    #[cfg(feature = "fault-injection")]
    srv.set_cheat_cell(cheat_cell);
    for relay in relay_exits {
        srv.trust_relay(relay);
    }
    println!(
        "worker serving | url={} pubkey={} ed448_pubkey={} model_id={} layers={} dims={}x{} security={} root={} drgbin=true cheat={:?}",
        srv.base_url(),
        worker_pk,
        srv.ed448_verifying_key()
            .map(|vk| hex_of(vk.as_bytes()))
            .as_deref()
            .unwrap_or("disabled"),
        model_id,
        num_layers,
        dim_k,
        dim_n,
        security.name(),
        hex_of(&srv.manifest_root()),
        cheat_cell
    );
    if !has_defense_journal {
        eprintln!(
            "WARNING: no --ed448-journal: Dispute58 defenses are kept in memory only. A restart before a challenge closes leaves that receipt unanswerable, which the court slashes as a worker timeout."
        );
    }
    let _watcher = match resolve_court_id(&rpc_url, &program_id, court_id_opt) {
        Ok(court_id) => {
            let w = srv
                .spawn_court_watcher(CourtWatcherConfig {
                    rpc_url: rpc_url.clone(),
                    program_id,
                    court_id,
                    poll: court_poll,
                })
                .map_err(|e| e.to_string())?;
            println!("court watcher | court={court_id} poll={}s", court_poll.as_secs());
            Some(w)
        }
        Err(e) => {
            eprintln!(
                "WARNING: Dispute58 court watcher NOT running ({e}). Any case opened against {worker_pk} goes unanswered and is slashed as a worker timeout; pass --court-id."
            );
            None
        }
    };
    let policy = TabSweepPolicy {
        min_claim_payout,
        expiry_margin_slots: claim_expiry_margin_slots,
    };
    println!(
        "claim sweeper | every={claim_sweep_secs}s min_claim_payout={min_claim_payout} expiry_margin_slots={claim_expiry_margin_slots} min_unit_price={min_unit_price}"
    );
    loop {
        std::thread::sleep(std::time::Duration::from_secs(claim_sweep_secs));
        let report = srv.sweep_tab_claims(&policy);
        for (tab, rep) in &report.claimed {
            println!(
                "claim sweeper | tab={} settled_tick={} claimed_ticks={} payout={} checkpoints={}",
                hex_of(tab),
                rep.settled_tick,
                rep.claimed_ticks,
                rep.payout,
                rep.signatures.len()
            );
        }
        for (tab, e) in &report.errors {
            eprintln!("claim sweeper | tab={} error: {e}", hex_of(tab));
        }
    }
}

const BLIND_KEY_SEED_LEN: usize = 64 + 56;

fn blind_keypair_from_seed(seed: &[u8; BLIND_KEY_SEED_LEN]) -> Result<WorkerKeypair, String> {
    let d: &[u8; 32] = seed[..32].try_into().expect("32-byte ML-KEM d");
    let z: &[u8; 32] = seed[32..64].try_into().expect("32-byte ML-KEM z");
    let dh_bytes: &[u8; 56] = seed[64..].try_into().expect("56-byte Decaf448 scalar");
    let dh_sk = Decaf448Scalar::from_canonical_bytes(dh_bytes)
        .ok_or("blind relay key file has a non-canonical Decaf448 scalar")?;
    let kem_dk = MlKem768DecapsKey::keygen_from_seed(d, z);
    let decaf448_pk = Decaf448Point::mul_base(&dh_sk);
    if decaf448_pk.is_identity() {
        return Err("blind relay key file has the identity Decaf448 key".into());
    }
    let public = WorkerPublicKey {
        mlkem768_ek: *kem_dk.encapsulation_key(),
        decaf448_pk,
    };
    Ok(WorkerKeypair {
        kem_dk: std::sync::Arc::new(kem_dk),
        dh_sk,
        public,
    })
}

fn load_or_create_blind_keypair(path: &std::path::Path) -> Result<WorkerKeypair, String> {
    if path.exists() {
        let raw = Zeroizing::new(std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?);
        let mut seed = [0u8; BLIND_KEY_SEED_LEN];
        if raw.len() == BLIND_KEY_SEED_LEN {
            seed.copy_from_slice(&raw);
        } else if let Ok(text) = std::str::from_utf8(&raw) {
            seed = parse_hex_fixed::<BLIND_KEY_SEED_LEN>(text.trim(), "blind relay key file")?;
        } else {
            return Err(format!(
                "{}: expected {BLIND_KEY_SEED_LEN} raw bytes or {} hex chars",
                path.display(),
                BLIND_KEY_SEED_LEN * 2
            ));
        }
        let result = blind_keypair_from_seed(&seed);
        seed.zeroize();
        return result;
    }

    let mut seed = Zeroizing::new([0u8; BLIND_KEY_SEED_LEN]);
    OsRng.fill_bytes(&mut seed[..64]);
    let mut wide = Zeroizing::new([0u8; 112]);
    OsRng.fill_bytes(&mut *wide);
    let dh = Decaf448Scalar::from_bytes_mod_order_wide(&wide);
    seed[64..].copy_from_slice(&dh.to_bytes());
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    match opts.open(path) {
        Ok(mut file) => {
            file.write_all(&seed[..]).map_err(|e| format!("{}: {e}", path.display()))?;
            file.sync_all().map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            return load_or_create_blind_keypair(path);
        }
        Err(e) => return Err(format!("{}: {e}", path.display())),
    }
    blind_keypair_from_seed(&seed)
}

fn cmd_blind_relay(p: &mut ArgParser) -> Result<(), String> {
    let mut role: Option<String> = None;
    let mut listen: Option<String> = None;
    let mut key_file: Option<PathBuf> = None;
    let mut allow_next = Vec::new();
    let mut allow_ingress = Vec::new();
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--allow-ingress" => {
                let raw: [u8; BLIND_PUBLIC_KEY_LEN] =
                    parse_hex_fixed(&p.take_val("--allow-ingress")?, "--allow-ingress")?;
                allow_ingress.push(decode_public_key(&raw).map_err(|e| format!("--allow-ingress: {e}"))?);
            }
            "--role" => role = Some(p.take_val("--role")?),
            "--listen" => listen = Some(p.take_val("--listen")?),
            "--key-file" => key_file = Some(PathBuf::from(p.take_val("--key-file")?)),
            "--allow-next" => allow_next.push(p.take_val("--allow-next")?),
            other => return Err(format!("unknown flag for blind-relay: {other}")),
        }
    }
    let role = role.ok_or("missing --role ingress|egress")?;
    if role != "ingress" && role != "egress" {
        return Err("--role must be ingress or egress".into());
    }
    let listen = listen.ok_or("missing --listen HOST:PORT")?;
    let keypair = load_or_create_blind_keypair(&key_file.ok_or("missing --key-file FILE")?)?;
    let public_key = hex_of(&encode_public_key(&keypair.public));
    let listener = std::net::TcpListener::bind(&listen).map_err(|e| format!("listen {listen}: {e}"))?;
    let bound_addr = listener.local_addr().map_err(|e| e.to_string())?;
    if allow_next.is_empty() {
        return Err("missing --allow-next HOST:PORT: a blind relay with no next hop listed refuses every stream".into());
    }
    if role == "egress" && allow_ingress.is_empty() {
        return Err("missing --allow-ingress PK_HEX: an egress relay serves only pinned ingress relays".into());
    }
    if role == "ingress" && !allow_ingress.is_empty() {
        return Err("--allow-ingress applies to --role egress only".into());
    }
    let policy = BlindRelayPolicy::only(allow_next);
    let _handle = match role.as_str() {
        "ingress" => BlindIngressRelay::new(keypair, policy).spawn(listener),
        "egress" => allow_ingress
            .into_iter()
            .fold(BlindEgressRelay::new(keypair, policy), BlindEgressRelay::with_ingress)
            .spawn(listener),
        _ => unreachable!(),
    }
    .map_err(|e| format!("start blind relay: {e}"))?;
    println!(
        "blind-relay | role={role} listen={bound_addr} public_key={public_key} public_key_hex_chars={}",
        BLIND_PUBLIC_KEY_LEN * 2
    );
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    loop {
        std::thread::park();
    }
}

fn check_query_proof(value: &str) -> Result<(), String> {
    match dreggference_node::verifiable_math::ProveMode::parse(value)? {
        dreggference_node::verifiable_math::ProveMode::None => Ok(()),
        dreggference_node::verifiable_math::ProveMode::Stapled => Err(
            "query cannot bind --prove=stapled to a matrix purchase; use bonsai-infer --in-process-dev --prove=stapled for local replay".into(),
        ),
    }
}

fn query_profile(
    requested: Option<SecurityTier>,
    actual: StreamParams,
    allow_insecure: bool,
) -> Result<&'static str, String> {
    // The explicit fault-injection fixture cannot stand in for either tier.
    if requested.is_none() && allow_insecure && actual.profile().is_none() {
        return Ok("insecure-test");
    }
    let tier = requested.unwrap_or_default();
    if actual != tier.stream_profile().params() {
        return Err(format!(
            "query --security {} requires {} parameters; worker offered {:?} (n={})",
            tier.bits(), tier.name(), actual.profile(), actual.n
        ));
    }
    Ok(tier.name())
}

fn cmd_query(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut worker_url: Option<String> = None;
    let mut discover_seeds: Vec<String> = Vec::new();
    let mut discover_model_id: Option<u64> = None;
    let mut discover_min_bond: u64 = 1;
    let mut session_path: Option<PathBuf> = None;
    let mut payer_kp_path: Option<PathBuf> = None;
    let mut claim_after = false;
    let mut worker_admin_token_path: Option<PathBuf> = None;
    let mut client_tier_opt: Option<ClientTier> = None;
    let mut security = None;
    let mut dsketch_path: Option<PathBuf> = None;
    let mut dsketch_cache_path: Option<PathBuf> = None;
    let mut sketch_keyfile: Option<PathBuf> = None;
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    let mut weights_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut matrix_idx: u32 = 0;
    let mut prompts: usize = 1;
    let mut max_fee: u64 = 100_000;
    let mut allow_insecure = false;
    let mut edge_head_vocab: Option<usize> = None;
    let mut spec_batch_enabled = false;

    while let Some(flag) = p.next() {
        if let Some(val) = flag.strip_prefix("--prove=") {
            check_query_proof(val)?;
            continue;
        }
        match flag.as_str() {
            "--prove" => check_query_proof(&p.take_val("--prove")?)?,
            "--bsgs" => return Err("query cannot buy a BSGS answer; use bonsai-infer --in-process-dev --bsgs for local inference".into()),
            "--worker" => worker_url = Some(p.take_val("--worker")?),
            "--discover-workers" => discover_seeds.extend(
                p.take_val("--discover-workers")?.split(',').filter(|u| !u.is_empty()).map(str::to_string),
            ),
            "--model-id" => {
                discover_model_id = Some(p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--min-bond" => {
                discover_min_bond = p.take_val("--min-bond")?.parse().map_err(|e| format!("{e}"))?
            }
            "--tab-session" => session_path = Some(PathBuf::from(p.take_val("--tab-session")?)),
            "--keypair" => payer_kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--claim" => claim_after = true,
            "--worker-admin-token-file" => {
                worker_admin_token_path =
                    Some(PathBuf::from(p.take_val("--worker-admin-token-file")?))
            }
            "--client-tier" => {
                client_tier_opt = Some(
                    ClientTier::parse(&p.take_val("--client-tier")?).map_err(|e| e.to_string())?,
                );
            }
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|e| format!("{e}"))?;
                security = Some(SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?);
            }
            "--dsketch" => dsketch_path = Some(PathBuf::from(p.take_val("--dsketch")?)),
            "--dsketch-cache" => {
                dsketch_cache_path = Some(PathBuf::from(p.take_val("--dsketch-cache")?))
            }
            "--sketch-keyfile" => sketch_keyfile = Some(PathBuf::from(p.take_val("--sketch-keyfile")?)),
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix-idx" => {
                matrix_idx = p.take_val("--matrix-idx")?.parse().map_err(|e| format!("{e}"))?
            }
            "--input" => input_path = Some(PathBuf::from(p.take_val("--input")?)),
            "--out" => out_path = Some(PathBuf::from(p.take_val("--out")?)),
            "--prompts" => prompts = p.take_val("--prompts")?.parse().map_err(|e| format!("{e}"))?,
            "--max-fee" => max_fee = p.take_val("--max-fee")?.parse().map_err(|e| format!("{e}"))?,
            "--cluster-genesis" => {
                cluster_genesis = parse_hex_fixed::<32>(&p.take_val("--cluster-genesis")?, "cluster-genesis")?
            }
            "--crs-epoch" => {
                crs_epoch = p.take_val("--crs-epoch")?.parse().map_err(|e| format!("{e}"))?
            }
            "--allow-insecure-test-dim" => {
                fault_flag("--allow-insecure-test-dim")?;
                allow_insecure = true;
            }
            "--spec-batch" => spec_batch_enabled = true,
            "--edge-head-vocab" => {
                edge_head_vocab = Some(
                    p.take_val("--edge-head-vocab")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                );
                spec_batch_enabled = true;
            }
            other => return Err(format!("unknown flag for query: {other}")),
        }
    }

    if dsketch_path.is_some() && dsketch_cache_path.is_some() {
        return Err("--dsketch and --dsketch-cache are mutually exclusive".into());
    }
    let auto_build_dsketch_cache = dsketch_cache_path.is_some();
    let effective_dsketch_path = dsketch_path.or(dsketch_cache_path);

    let client_tier = client_tier_opt.unwrap_or_else(|| {
        if weights_path.is_some() {
            ClientTier::Laptop
        } else if spec_batch_enabled {
            ClientTier::Mobile
        } else {
            ClientTier::Browser
        }
    });

    // Enforce tier weight discipline: Mobile (Tier M) and Browser (Tier P) MUST run with 0 B raw weights!
    if matches!(client_tier, ClientTier::Mobile | ClientTier::Browser)
        && effective_dsketch_path.is_none()
    {
        return Err(format!(
            "--client-tier {} requires --dsketch or --dsketch-cache <model.dsketch> (0 B raw trunk weights on client!)",
            client_tier.name()
        ));
    }

    // With --discover-workers the worker is the one the chain vouches for: a verified, bonded,
    // non-unbonding operator serving this model and matrix, re-checked live before use.
    let discovered = if discover_seeds.is_empty() {
        None
    } else {
        if worker_url.is_some() {
            return Err("--worker and --discover-workers are mutually exclusive".into());
        }
        let model_id = discover_model_id.ok_or("--discover-workers needs --model-id N")?;
        let layer = u16::try_from(matrix_idx).map_err(|_| "--matrix-idx exceeds the advert layer range")?;
        Some(discover_worker(&rpc_url, &program_id, &cluster_genesis, model_id, discover_min_bond, layer, &discover_seeds)?)
    };
    let worker_url = match &discovered {
        Some(w) => w.advert.endpoint_url().to_string(),
        None => worker_url.ok_or("missing --worker URL (or --discover-workers URL[,URL...])")?,
    };
    let worker_client = HttpWorkerClient::new(worker_url);
    let info = worker_client.info().map_err(|e| e.to_string())?;
    if let Some(w) = &discovered {
        let answered = info
            .ed448_pubkey_hex
            .as_deref()
            .map(|h| parse_hex_fixed::<57>(h, "worker ed448_pubkey"))
            .transpose()?;
        if answered != Some(w.advert.ed448_pk) || info.model_id != w.advert.payload.model_id {
            return Err(format!(
                "the worker at {} does not answer with the identity and model of the advert it was selected by",
                w.endpoint
            ));
        }
        println!(
            "discover | operator={} endpoint={} bonded={} price={} load_permille={}",
            Address::new_from_array(w.operator),
            w.endpoint,
            w.bonded_amount,
            w.effective_price,
            w.load_permille
        );
    }
    let worker_pk = parse_addr(&info.worker_pubkey, "worker_pubkey")?;
    // Check the actual wire profile before touching the tab session, registering
    // the payer's query key, creating caches or uploading any key material.
    let stream_wire = worker_client
        .stream_params_for_matrix(matrix_idx)
        .map_err(|e| e.to_string())?;
    // Range-checked and self-consistent, but still the worker's word: nothing below decrypts under
    // it until it equals a record this client derived from weights or loaded from its own cache.
    let (worker_lp, worker_mask) = stream_wire
        .to_layer_and_mask(allow_insecure)
        .map_err(|e| e.to_string())?;
    let profile = query_profile(security, worker_lp.params, allow_insecure)?;
    // The public matrix seed is the client's choice of deployment and epoch, not the worker's: a
    // worker on another cluster or an older epoch is refused before any cached sketch is reused.
    if crs_epoch != 0 && cluster_genesis == [0u8; 32] {
        return Err("--crs-epoch requires a nonzero --cluster-genesis".into());
    }
    let stream_crs = derive_epoch_stream_crs(&STREAM_CRS, &cluster_genesis, crs_epoch);
    let worker_genesis = parse_hex_fixed::<32>(&stream_wire.cluster_genesis_hex, "worker cluster_genesis")?;
    if stream_wire.crs_epoch != crs_epoch || worker_genesis != cluster_genesis || worker_lp.seed != stream_crs {
        return Err(format!(
            "worker StreamReinsPIRe record is for cluster {} epoch {}, this client expects cluster {} epoch {crs_epoch} (--cluster-genesis/--crs-epoch)",
            stream_wire.cluster_genesis_hex,
            stream_wire.crs_epoch,
            hex_of(&cluster_genesis),
        ));
    }
    let mut payer = PqTabPayer::resume(session_path.ok_or("missing --tab-session FILE (written by open-tab)")?)
        .map_err(|e| e.to_string())?;
    if payer.worker() != worker_pk {
        return Err(format!(
            "session escrow {} pays worker {}, but {} answers at this URL",
            payer.tab(),
            payer.worker(),
            worker_pk
        ));
    }
    let tab_pk = payer.tab();
    // A worker that bills stages key material only for a session the escrow's payer signed.
    // All query, QAUTH, session-bind, and receipt bindings name the canonical escrow PDA `tab_pk`
    // (never `payword_id`), so both direct and pool-funded tabs satisfy `TabPayerProof` on slash.
    let (payer_key, session_signer, query_key, qauth_key_sig) = match payer_kp_path {
        Some(path) => {
            let kp = load_keypair_file(&path).map_err(|e| e.to_string())?;
            let seed: [u8; 32] = kp.to_bytes()[..32]
                .try_into()
                .map_err(|_| "bad payer keypair")?;
            let payer_key = SigningKey::from_bytes(&seed);
            let mut query_seed = [0u8; 57];
            let mut derive = blake3::Hasher::new_derive_key("dreggference/tab/qauth-ed448/v1");
            derive.update(&seed);
            derive.finalize_xof().fill(&mut query_seed);
            let query_key = Ed448SigningKey::from_seed(query_seed);
            query_seed.zeroize();
            let sig = payer_key
                .sign(&qauth_key_bind_message(
                    tab_pk.as_array(),
                    &query_key.verifying_key().0,
                ))
                .to_bytes();
            (
                Some(payer_key.clone()),
                Some(SessionSigner::new(tab_pk.to_bytes(), payer_key)),
                Some(query_key),
                Some(sig),
            )
        }
        None if info.fee_per_prompt > 0 => {
            return Err("this worker bills its queries: pass --keypair FILE (the escrow's payer) to bind sessions to the escrow".into());
        }
        None => (None, None, None, None),
    };
    // Bind the query key in the same registration flow, including an idempotent retry after crash.
    if let (Some(query_key), Some(sig)) = (&query_key, &qauth_key_sig) {
        worker_client
            .register_tab_with_qauth(tab_pk.as_array(), &query_key.verifying_key().0, sig)
            .map_err(|e| format!("worker refused escrow {tab_pk}: {e}"))?;
    } else {
        worker_client
            .register_tab(tab_pk.as_array())
            .map_err(|e| format!("worker refused escrow {tab_pk}: {e}"))?;
    }
    let rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let worker_node_id = rpc
        .get_account_data(&node_id_pda(&program_id, &worker_pk).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or_else(|| format!("worker {worker_pk} has no OperatorNodeIdentity on chain"))?;
    if worker_node_id.verified != 1 || worker_node_id.mldsa44_pk_hash == [0u8; 32] {
        return Err(format!(
            "worker {worker_pk} lacks a verified non-zero on-chain ML-DSA-44 identity pin"
        ));
    }

    let direct_entry = direct_dsketch_entry_name(matrix_idx);
    let dsketch_path = effective_dsketch_path;
    let sketch_key = match &dsketch_path {
        Some(_) => Some(SketchMacKey::load_or_create(sketch_keyfile.as_deref()).map_err(|e| e.to_string())?),
        None if sketch_keyfile.is_some() => return Err("--sketch-keyfile authenticates --dsketch / --dsketch-cache".into()),
        None => None,
    };
    let cached_sketch = match (&dsketch_path, &sketch_key) {
        (Some(path), Some(key)) => {
            if auto_build_dsketch_cache && !path.exists() {
                if let Some(wp) = &weights_path {
                    let lw = Ptq1MatrixWorker::from_mmap(1, info.dim_k, info.dim_n, wp)
                        .map_err(|e| e.to_string())?;
                    build_direct_dsketch_from_ptq1(path, key, &worker_lp.params, &stream_crs, 1, &[lw])
                        .map_err(|e| e.to_string())?;
                }
            }
            let mut reader = DsketchReader::open(path, key).map_err(|e| e.to_string())?;
            // Before any query: the cache is this client's (MAC), for this deployment and epoch
            // (CRS), and built from the weights the escrow's model commits on chain (w_mat_root).
            reader.provenance().require_crs(&stream_crs).map_err(|e| e.to_string())?;
            let model_id = payer.open_args().model_id;
            let model = rpc.fetch_model(&program_id, model_id).map_err(|e| format!("ModelRecord {model_id}: {e}"))?;
            reader.provenance().check_model_record(&model).map_err(|e| e.to_string())?;
            let bundle = reader.load_direct(&direct_entry).map_err(|e| e.to_string())?;
            if bundle.layer != worker_lp {
                return Err(format!(
                    "DRGSKT04 entry {direct_entry:?} does not match the worker's direct layer parameters"
                ));
            }
            Some(bundle)
        }
        _ => None,
    };

    // Tier L (Laptop): POSIX mmap local weights with zero heap copy!
    let local_worker = if matches!(client_tier, ClientTier::Laptop) {
        match &weights_path {
            Some(wp) => Some(
                Ptq1MatrixWorker::from_mmap(1, info.dim_k, info.dim_n, wp)
                    .map_err(|e| e.to_string())?,
            ),
            None => None,
        }
    } else {
        None
    };

    let (eff_k, eff_n) = match &cached_sketch {
        Some(bundle) => (bundle.layer.k, bundle.layer.n_cols),
        None => (info.dim_k as usize, info.dim_n as usize),
    };

    let input_bytes = match &input_path {
        Some(ip) => std::fs::read(ip).map_err(|e| format!("read --input: {e}"))?,
        None => (0..eff_k as usize)
            .map(|i| ((((i * 37) % 7) as i8) - 3) as u8)
            .collect(),
    };
    let k = eff_k as usize;
    if input_bytes.is_empty() || input_bytes.len() % k != 0 {
        return Err(format!(
            "input length {} must be a positive multiple of K={k}",
            input_bytes.len()
        ));
    }
    let m_rows = input_bytes.len() / k;
    let x_i8: Vec<i8> = input_bytes.iter().map(|&b| b as i8).collect();

    let mut final_output: Vec<i64> = Vec::new();

    {
        let (lp, mask, sketch) = if let Some(bundle) = cached_sketch {
            // The cache entry's layer record (equal to the worker's, checked on load) carries the
            // mask digest of the build that wrote the cache; `verify_and_decrypt` holds the
            // worker's mask to that digest.
            (bundle.layer, worker_mask, bundle.sketch)
        } else {
            let lw = local_worker
                .as_ref()
                .ok_or("provide --dsketch <DRGSKT04> (0 B weights) or --weights <PTQ1> (Tier L)")?;
            let iw = lw.to_int_weight("stream-layer").map_err(|e| e.to_string())?;
            // Derive the layer record and `A_1, A_2` from the local weight and require the
            // worker's wire record to equal them exactly.
            let (lp, mask) = stream_wire
                .to_layer_and_mask_from_weight(allow_insecure, &stream_crs, u64::from(matrix_idx), &iw)
                .map_err(|e| e.to_string())?;
            let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy)
                .map_err(|e| format!("{e:?}"))?;
            (lp, mask, sketch)
        };
        // One sketch serves every prompt of this run and retires on its first failed check.
        let sketch = &sketch;

        let amp = lp.x_abs_max().min(127) as i8;
        let clamped_x: Vec<i8> = x_i8.iter().map(|&v| v.clamp(-amp, amp)).collect();

        for p_idx in 0..prompts {
            let seq = payer.next_seq();
            let min_slot = rpc.get_slot().map_err(|e| e.to_string())?;
            let client = StreamReinsPireClient::new(&lp.params, &lp.seed, m_rows)
                .map_err(|e| e.to_string())?;
            let sid = format!("{}-{seq}", hex_of(&tab_pk.to_bytes()[..8]));
            let fee = info
                .fee_per_prompt
                .saturating_mul(m_rows.max(1) as u64);
            if fee > max_fee {
                return Err(format!(
                    "row-scaled query fee {fee} exceeds --max-fee {max_fee}"
                ));
            }

            // Prepare the full signed request before occupying a worker KSK slot.
            let bind = session_signer
                .as_ref()
                .map(|signer| signer.bind_at(&sid, client.upload(), min_slot))
                .transpose()
                .map_err(|e| e.to_string())?;
            let (query, stream_query, pending) =
                client.encrypt(&lp, &clamped_x).map_err(|e| e.to_string())?;
            let qauth = query_key.as_ref().map(|key| {
                let query_root = stream_query
                    .dispute58_query_root()
                    .ok_or("non-canonical stream query residues")?;
                let ksk_root = ksk_upload_dispute58_root(client.upload())
                    .ok_or("non-canonical staged KSK residues")?;
                Ok::<_, &'static str>(WorkerQueryAuth::sign(
                    tab_pk.to_bytes(),
                    seq,
                    query_root,
                    ksk_root,
                    min_slot,
                    fee,
                    key,
                ))
            }).transpose()?;
            let auth_sk_owned;
            let auth_sk = match payer_key.as_ref() {
                Some(sk) => sk,
                None => {
                    let mut tmp_seed = [0u8; 32];
                    OsRng.fill_bytes(&mut tmp_seed);
                    auth_sk_owned = SigningKey::from_bytes(&tmp_seed);
                    &auth_sk_owned
                }
            };
            let stream_qauth = SignedStreamQueryAuth::sign(
                tab_pk.to_bytes(),
                seq,
                &stream_query,
                client.upload(),
                min_slot,
                fee,
                auth_sk,
            )?;

            let matrix = u16::try_from(matrix_idx).map_err(|_| "matrix index exceeds DRGBIN01")?;
            // Direct DRGBIN01 has no authenticated unstage instruction. The server
            // retains staged keys under this tab/session until replacement or
            // bounded LRU eviction. Reuse the same ID for this sequence.
            let staged_error = |error: String| {
                format!("{error} (KSK session {sid} may remain cached until replacement or LRU eviction)")
            };
            worker_client
                .stage_ksk_bin(matrix, &sid, client.upload(), bind.as_ref())
                .map_err(|e| staged_error(e.to_string()))?;
            let (receipt, resp, wire_bytes) = worker_client
                .query_compact_bin(
                    matrix,
                    &QueryBinReq {
                        tab: tab_pk.to_bytes(),
                        seq,
                        fee,
                        min_slot,
                        m_rows: m_rows as u32,
                        session_id: Some(sid.clone()),
                        qauth,
                        query,
                    },
                )
                .map_err(|e| staged_error(e.to_string()))?;

            let observed_slot = rpc.get_slot().map_err(|e| staged_error(e.to_string()))?;
            let clock = SlotClock::manual(observed_slot);
            let expected = ReceiptExpectation {
                expected_worker_pk: worker_pk.to_bytes(),
                expected_model_id: payer.open_args().model_id,
                expected_matrix_idx: matrix_idx,
                expected_m_rows: m_rows as u32,
                non_zero_mldsa44_pin: worker_node_id.mldsa44_pk_hash,
                max_slot_skew: RECEIPT_MAX_SLOT_SKEW,
            };
            let (clear, ticks) = verify_decrypt_and_pay_direct_reply(
                &mut payer,
                &client,
                pending,
                &stream_query,
                &lp,
                &mask,
                sketch,
                &receipt,
                &resp,
                expected,
                &stream_qauth,
                &clock,
                min_slot,
                max_fee,
                dsketch_path.as_deref(),
                sketch_key.as_ref(),
                &direct_entry,
            ).map_err(staged_error)?;

            // Deliver newly released PayWord ticks ONLY after VerifiedReceipt + verify_and_decrypt succeeded.
            let mut paid_tick = payer.released_ticks();
            for tick in &ticks {
                paid_tick = worker_client.pay_tab_tick_bin(tick).map_err(|e| staged_error(e.to_string()))?.highest_tick;
            }
            println!(
                "query OK [{}/{}] | tier={} transport=bin mode=StreamReinsPIRe({}) seq={} accepted_fee={} paid_tick={} downlink={}B tcp_conns={} sk_reads={}",
                p_idx + 1,
                prompts,
                client_tier.name(),
                profile,
                seq,
                payer.accepted_fee(),
                paid_tick,
                wire_bytes,
                worker_client.tcp_connections_opened(),
                client.sk_reads(),
            );
            final_output = clear;
        }

        // Tier M (Mobile): optional local EdgeSovereignHead + constant-shape SpecBatcher (T = 8)!
        if matches!(client_tier, ClientTier::Mobile) && spec_batch_enabled {
            let vocab = edge_head_vocab.unwrap_or(64);
            let hidden = ((eff_n as usize).max(1024) / 1024) * 1024;
            let runner = MobileEdgeSpecRunner::deterministic_for_dim(vocab, hidden)
                .map_err(|e| e.to_string())?;
            let mut hidden_rows = vec![0.0f32; runner.batch_rows() * hidden];
            for r in 0..runner.batch_rows() {
                for c in 0..hidden {
                    let v = final_output[c % final_output.len().max(1)];
                    hidden_rows[r * hidden + c] = (v as f32) * 1e-3;
                }
            }
            let verified = runner.verify_spec_batch(1, &hidden_rows);
            println!(
                "mobile EdgeSovereignHead + SpecBatcher OK | T={} vocab={} hidden={} emitted={:?} accepted={}",
                runner.batch_rows(),
                vocab,
                hidden,
                verified.emitted,
                verified.accepted()
            );
        }
    }

    if let Some(ref out) = out_path {
        let mut f = std::fs::File::create(out).map_err(|e| e.to_string())?;
        for &v in &final_output {
            f.write_all(&v.to_le_bytes()).map_err(|e| e.to_string())?;
        }
    }

    if claim_after {
        // The worker lands claims only for its operator: a claim spends the worker's fees.
        let admin_token = read_admin_token(
            worker_admin_token_path
                .as_deref()
                .ok_or("--claim asks the worker to spend its own fees: pass the operator's --worker-admin-token-file")?,
        )?;
        let rep = worker_client
            .claim_tab(&TabClaimRequest {
                tab_hex: hex_of(tab_pk.as_array()),
                admin_token: Some(admin_token),
            })
            .map_err(|e| e.to_string())?;
        println!(
            "tab claimed | tab={tab_pk} settled_tick={} claimed_ticks={} payout={} checkpoints={} cu={}",
            rep.settled_tick,
            rep.claimed_ticks,
            rep.payout,
            rep.signatures.len(),
            rep.compute_units
        );
    }

    Ok(())
}


/// Fetch each seed's signed advert, admit those the chain backs into a
/// [`WorkerClusterDirectory`](dreggference_node::worker_discovery::WorkerClusterDirectory), and
/// draw a primary hosting `layer`, re-checked against live chain state. A seed that is down or
/// whose advert fails a check is reported and skipped.
fn discover_worker(
    rpc_url: &str,
    program_id: &Address,
    cluster_genesis: &[u8; 32],
    model_id: u64,
    min_bond: u64,
    layer: u16,
    seeds: &[String],
) -> Result<dreggference_node::worker_discovery::VerifiedWorker, String> {
    use dreggference_node::worker_discovery::WorkerClusterDirectory;
    let chain = RpcChainClient::new(rpc_url).map_err(|e| e.to_string())?;
    let model = chain.fetch_model(program_id, model_id).map_err(|e| format!("model {model_id}: {e}"))?;
    let slot = chain.get_slot().map_err(|e| e.to_string())?;
    let mut dir = WorkerClusterDirectory::new(
        *cluster_genesis,
        program_id.to_bytes(),
        model_id,
        model.ptq1_merkle_root,
        min_bond,
    );
    for seed in seeds {
        let advert = match HttpWorkerClient::new(seed.clone()).worker_advert() {
            Ok(a) => a,
            Err(e) => {
                eprintln!("discover | skip {seed}: {e}");
                continue;
            }
        };
        if let Err(e) = dir.ingest_from_chain(&chain, &advert, slot) {
            eprintln!("discover | skip {seed}: {e:?}");
        }
    }
    let mut client_seed = [0u8; 32];
    OsRng.fill_bytes(&mut client_seed);
    dir.select_primary_live(&chain, &client_seed, 0, Some((layer, 1)), slot)
        .map_err(|e| format!("no discovered worker serves model {model_id} layer {layer}: {e:?}"))
}

fn cmd_status(rpc: &RpcChainClient, program_id: Address, genesis: &str) -> Result<(), String> {
    let slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    println!(
        "dreggference status | rpc={} genesis={} slot={slot} program={program_id}",
        rpc.rpc_url(),
        genesis
    );
    println!(
        "  config (DRGCONF5, {} B): col_dispute={} dregg_mint={} treasury_bps={} (0 in $DREGG) slash_bps={} min_bond={}",
        ProtocolConfig::LEN,
        Address::new_from_array(cfg.col_dispute_program_id),
        Address::new_from_array(cfg.dregg_mint),
        cfg.treasury_bps,
        cfg.slash_bps,
        cfg.min_operator_bond,
    );
    for acc in rpc
        .get_program_accounts(&program_id, &disc::MODEL)
        .unwrap_or_default()
    {
        if let Some(m) = ModelRecord::unpack(&acc.data) {
            println!(
                "  model #{}: layers={} dims={}x{} admissible={} royalty_bps={} root={}",
                m.model_id,
                m.num_layers,
                m.dim_k,
                m.dim_n,
                m.block_admissible_flag,
                m.royalty_bps,
                hex_of(&m.ptq1_merkle_root)
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &disc::OPERATOR)
        .unwrap_or_default()
    {
        if let Some(b) = OperatorBond::unpack(&acc.data) {
            println!(
                "  operator {}: bonded={} unbonding={} unbond_ready_slot={} withdraw_locked_until_slot={} active={} active_disputes={} slashed={} challenges={} weight={}",
                Address::new_from_array(b.operator),
                b.bonded_amount,
                b.unbonding_amount,
                b.unbond_ready_slot,
                b.withdraw_locked_until_slot,
                b.active,
                b.active_disputes,
                b.slashed_count,
                b.active_challenges,
                b.reputation_weight,
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &NODE_ID_DISC)
        .unwrap_or_default()
    {
        if let Some(id) = OperatorNodeIdentity::unpack(&acc.data) {
            println!(
                "  identity {}: verified={} operator_id={} mldsa44_pk_hash={}",
                Address::new_from_array(id.operator),
                id.verified,
                hex_of(&id.operator_id),
                hex_of(&id.mldsa44_pk_hash),
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &USER_VAULT_DISC)
        .unwrap_or_default()
    {
        if let Some(v) = UserVault::unpack(&acc.data) {
            println!(
                "  vault {}: owner={} asset={} free={} reserved={} open_channels={}",
                acc.address,
                Address::new_from_array(v.owner),
                if v.asset == NATIVE_SOL_MINT {
                    "SOL".into()
                } else {
                    Address::new_from_array(v.asset).to_string()
                },
                v.free_balance,
                v.reserved_balance,
                v.open_channels,
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &PAY_CHANNEL_DISC)
        .unwrap_or_default()
    {
        if let Some(c) = PayChannel::unpack(&acc.data) {
            println!(
                "  channel {}: payee={} settled_tick={}/{} unit_price={}",
                acc.address,
                Address::new_from_array(c.payee),
                c.settled_tick,
                c.cap_ticks,
                c.unit_price,
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &PQ_TAB_DISC)
        .unwrap_or_default()
    {
        if let Some(t) = TabEscrow::unpack(&acc.data) {
            println!(
                "  tab {}: payer={} worker={} model={} mint={} unit_price={} settled_tick={}/{} expiry_slot={} status={}",
                acc.address,
                Address::new_from_array(t.payer),
                Address::new_from_array(t.worker),
                t.model_id,
                if t.is_native_sol() {
                    "SOL".into()
                } else {
                    Address::new_from_array(t.payment_mint).to_string()
                },
                t.unit_price,
                t.settled_tick,
                t.max_ticks,
                t.expiry_slot,
                if t.status == TabEscrowStatus::Open as u8 { "open" } else { "expiring" },
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resume_open_tab_reuses_original_instruction_or_recognizes_landing() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("session");
        let program = Address::new_unique();
        let payer = Address::new_unique();
        let worker = Address::new_unique();
        let terms = PqTabTerms {
            nonce: [1; 32], allowance_id: [2; 32], max_ticks: 4, unit_price: 100,
            expiry_slot: 10_000, claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: [3; 32], worker_ed448_id: [4; 32], model_id: 1, payment_decimals: 9,
        };
        let session = PqTabPayer::new(program, &payer, worker, terms, None, [5; 32])
            .unwrap().persist_to(&path).unwrap();
        let ix = session.open_ix().unwrap();
        let tab = session.tab();
        drop(session);
        let original = std::fs::read(&path).unwrap();
        let mut session = PqTabPayer::resume(&path).unwrap();
        assert_eq!(session.tab(), tab);
        let retry = tab_open_retry(&session, None, 100).unwrap().unwrap();
        assert_eq!(retry.data, ix.data);
        assert_eq!(retry.accounts, ix.accounts);
        assert!(tab_open_retry(&session, None, 10_000).is_err());
        let bump = dreggference_sdk::pq_tab::pq_tab_pda(&program, &payer, &terms.nonce).1;
        let mut escrow = TabEscrow::opened(sha256, tab.as_array(), payer.to_bytes(),
            worker.to_bytes(), session.open_args(), NATIVE_SOL_MINT, bump, 0);
        let mut account = dreggference_node::chain::AccountInfoSummary {
            owner: program, lamports: 400, executable: false, data: vec![0; TabEscrow::LEN],
        };
        escrow.pack(&mut account.data).unwrap();
        assert!(tab_open_retry(&session, Some(&account), 100).unwrap().is_none());
        escrow.unit_price += 1;
        escrow.pack(&mut account.data).unwrap();
        assert!(tab_open_retry(&session, Some(&account), 100).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), original);
        session.prepay(100).unwrap();
        assert!(tab_open_retry(&session, None, 100).is_err());
    }

    #[test]
    fn resume_open_channel_requires_same_terms_and_unused_id() {
        let mut vault = UserVault::opened([1; 32], [2; 32], [0; 32], 9, [3; 32], 100, [0; 2]).unwrap();
        let terms = ChannelTerms {
            channel_id: vault.next_channel_id(&[6; 24]).unwrap(),
            payee: [7; 32], seg_root: [8; 32], release_commit: [9; 32],
            split_recipient: [0; 32], unit_price: 2, cap_ticks: 5,
            split_bps: 0, log2_len: 6, log2_chains: 6,
        };
        let landed = vault.open_channel(&terms, 1).unwrap();
        assert!(channel_matches(&landed, &terms));
        assert!(!channel_matches(&landed, &ChannelTerms { unit_price: 3, ..terms }));
        assert!(vault.open_channel(&terms, 1).is_err());
    }

    #[test]
    fn query_admission_matches_the_complete_stream_profile() {
        use SecurityTier::{Everyday80, Standard128};
        let everyday = Everyday80.stream_profile().params();
        let standard = Standard128.stream_profile().params();
        assert_eq!(query_profile(None, everyday, false).unwrap(), "Everyday80");
        assert_eq!(query_profile(Some(Standard128), standard, false).unwrap(), "Standard128");
        assert!(query_profile(Some(Standard128), everyday, true).is_err());
        assert!(query_profile(Some(Everyday80), standard, false).is_err());
        let mut changed = standard;
        changed.ell += 1;
        assert!(query_profile(Some(Standard128), changed, false).is_err());
        let fixture = StreamParams::insecure_test(128);
        assert!(query_profile(None, fixture, false).is_err());
        assert!(query_profile(Some(Standard128), fixture, true).is_err());
        assert_eq!(query_profile(None, fixture, true).unwrap(), "insecure-test");
    }

    #[test]
    fn query_admission_refuses_unrelated_work_before_worker_or_session_access() {
        for args in [
            vec!["--prove=stapled"],
            vec!["--prove", "4r"],
            vec!["--bsgs"],
        ] {
            let mut p = ArgParser::new(args.into_iter().map(String::from).collect());
            let err = cmd_query(String::new(), Address::new_unique(), &mut p).unwrap_err();
            assert!(err.contains("bonsai-infer --in-process-dev"), "{err}");
        }
        assert!(check_query_proof("none").is_ok());
    }

    #[test]
    fn init_config_refuses_short_challenge_window_without_unsafe_flag() {
        let mut rpc = RpcChainClient::new("http://127.0.0.1:1").unwrap();
        let program = Address::new_unique();
        let mut short = ArgParser::new(vec!["--challenge-window-slots".into(), "10".into()]);
        let err = cmd_init_config(&mut rpc, program, &mut short).unwrap_err();
        assert!(err.contains("is below 1500"), "{err}");
        // The floor passes with the explicit dev flag, and by default (14,400 slots).
        let mut dev = ArgParser::new(vec![
            "--challenge-window-slots".into(),
            "10".into(),
            "--unsafe-dev-short-window".into(),
        ]);
        assert_eq!(cmd_init_config(&mut rpc, program, &mut dev).unwrap_err(), "missing --keypair");
        let mut default = ArgParser::new(Vec::new());
        assert_eq!(cmd_init_config(&mut rpc, program, &mut default).unwrap_err(), "missing --keypair");
        assert_eq!(DEFAULT_MIN_UNIT_PRICE, 2);
    }

    #[test]
    fn defend_serves_nothing_and_needs_the_defense_journal() {
        let mut listen = ArgParser::new(vec!["--listen".into(), "0.0.0.0:1".into()]);
        let err = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut listen, ServeMode::Defend)
            .unwrap_err();
        assert!(err.contains("--listen is not accepted"), "{err}");
        let mut bare = ArgParser::new(Vec::new());
        let err = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut bare, ServeMode::Defend)
            .unwrap_err();
        assert!(err.contains("--ed448-journal"), "{err}");
        let mut once = ArgParser::new(vec!["--once".into()]);
        let err = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut once, ServeMode::Serve)
            .unwrap_err();
        assert!(err.contains("unknown flag"), "--once belongs to defend only: {err}");
    }

    #[test]
    fn serve_refuses_ed448_key_without_persistent_journal() {
        let mut p = ArgParser::new(vec![
            "--ed448-key".into(),
            "worker.ed448".into(),
        ]);
        let err = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p, ServeMode::Serve)
            .unwrap_err();
        assert_eq!(
            err,
            "--ed448-key requires --ed448-journal for crash-persistent anti-equivocation journaling"
        );

        let mut p2 = ArgParser::new(vec![
            "--ed448-journal".into(),
            "worker.journal".into(),
        ]);
        let err2 = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p2, ServeMode::Serve)
            .unwrap_err();
        assert_eq!(err2, "--ed448-journal requires --ed448-key");
    }

    #[test]
    fn load_ed448_signing_key_parses_raw_hex_and_json_formats() {
        let dir = tempfile::tempdir().unwrap();
        let seed = [0x3Au8; 57];
        let expected_vk = Ed448SigningKey::from_seed(seed).verifying_key();

        let raw_p = dir.path().join("raw.key");
        std::fs::write(&raw_p, seed).unwrap();
        assert_eq!(load_ed448_signing_key(&raw_p).unwrap().verifying_key(), expected_vk);

        let hex_p = dir.path().join("hex.key");
        std::fs::write(&hex_p, format!("0x{}\n", hex_of(&seed))).unwrap();
        assert_eq!(load_ed448_signing_key(&hex_p).unwrap().verifying_key(), expected_vk);

        let json57_p = dir.path().join("json57.key");
        std::fs::write(&json57_p, serde_json::to_vec(&seed.to_vec()).unwrap()).unwrap();
        assert_eq!(load_ed448_signing_key(&json57_p).unwrap().verifying_key(), expected_vk);

        let mut kp114 = seed.to_vec();
        kp114.extend_from_slice(expected_vk.as_bytes());
        let json114_p = dir.path().join("json114.key");
        std::fs::write(&json114_p, serde_json::to_vec(&kp114).unwrap()).unwrap();
        assert_eq!(load_ed448_signing_key(&json114_p).unwrap().verifying_key(), expected_vk);

        let bad_p = dir.path().join("bad.key");
        std::fs::write(&bad_p, b"not-a-valid-key").unwrap();
        assert!(load_ed448_signing_key(&bad_p).is_err());
    }

    #[test]
    fn serve_derive_operator_keys_enforces_journal_and_exclusivity() {
        let mut p1 = ArgParser::new(vec!["--derive-operator-keys".into()]);
        assert_eq!(
            cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p1, ServeMode::Serve).unwrap_err(),
            "--derive-operator-keys requires --ed448-journal for crash-persistent anti-equivocation journaling"
        );
        let mut p2 = ArgParser::new(vec![
            "--derive-operator-keys".into(),
            "--ed448-key".into(),
            "worker.ed448".into(),
            "--ed448-journal".into(),
            "worker.journal".into(),
        ]);
        assert_eq!(
            cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p2, ServeMode::Serve).unwrap_err(),
            "--derive-operator-keys and --ed448-key are mutually exclusive"
        );
    }

    #[test]
    fn operator_keys_cli_writes_matching_57b_ed448_seed() {
        let dir = tempfile::tempdir().unwrap();
        let seed_path = dir.path().join("operator.seed");
        let ed448_out = dir.path().join("operator.ed448");
        let seed = [0x91u8; 32];
        std::fs::write(&seed_path, seed).unwrap();
        let mut p = ArgParser::new(vec![
            "--keypair".into(),
            seed_path.to_string_lossy().into_owned(),
            "--write-ed448-key".into(),
            ed448_out.to_string_lossy().into_owned(),
        ]);
        cmd_operator_keys(&mut p).unwrap();
        let loaded = load_ed448_signing_key(&ed448_out).unwrap();
        let expected = dreggference_node::derive_operator_keys(&seed);
        assert_eq!(loaded.verifying_key(), expected.ed448_verifying_key());
        assert_eq!(
            dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&loaded).pk_hash(),
            expected.mldsa44_pk_hash()
        );
    }

    #[test]
    fn register_model_round_trips_heterogeneous_roster_and_rejects_substitution() {
        use dreggference_wire::pouw::{TileDisputeBundle, TileOpeningKind};
        let fixture = include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
        let bundle = TileDisputeBundle::from_bytes(&fixture[32..]).unwrap();
        let TileOpeningKind::Ptq1(tile) = bundle.opening else { panic!("PTQ1 fixture") };
        let mut raw = tile.blocks.to_vec();
        raw.extend(tile.q.iter().map(|&q| q as u8));
        let dir = tempfile::tempdir().unwrap();
        let files = [dir.path().join("first"), dir.path().join("second")];
        for file in &files {
            std::fs::write(file, raw.repeat(2)).unwrap();
        }
        let build = |extra: &[&str]| {
            let mut args = vec![
                "--matrix".into(), format!("128:256:{}", files[0].display()),
                "--matrix".into(), format!("256:128:{}", files[1].display()),
            ];
            args.extend(extra.iter().map(|s| s.to_string()));
            build_register_model_instruction(
                Address::new_unique(), Address::new_unique(), &mut ArgParser::new(args), &mut None,
            )
        };
        assert!(build(&["--dim-k", "5120"]).is_err());
        assert!(build(&["--dim-n", "128"]).is_err());
        let built = build(&[]).unwrap();
        let args = RegisterStreamModelArgs::decode(&built.ix.data[1..]).unwrap();
        assert_eq!((args.base.dim_k, args.base.dim_n, args.base.num_layers), (128, 256, 2));
        let model = ModelRecord {
            model_id: 1, registrar: [1; 32], ptq1_merkle_root: args.base.ptq1_merkle_root,
            dim_m: 1, dim_k: 128, dim_n: 256, dim_r: 128, num_layers: 2,
            block_admissible_flag: 1, creator_royalty_pubkey: [0; 32], royalty_bps: 0,
            bump: 0, w_mat_root: args.w_mat_root, h_mat_root: [0; 32],
            case_a_len: 0, scale_mode: 0, scale_shift_s: 0,
        };
        let first = Ptq1MatrixWorker::from_mmap(1, 128, 256, &files[0]).unwrap();
        let second = Ptq1MatrixWorker::from_mmap(1, 256, 128, &files[1]).unwrap();
        let mut workers = [first, second];
        let params = SecurityTier::Everyday80.stream_profile().params();
        let verify = |record: &ModelRecord, matrices: &[Ptq1MatrixWorker]| verify_served_matrices(record, matrices, &params, &STREAM_CRS);
        verify(&model, &workers).unwrap();
        assert!(verify(&model, &workers[..1]).is_err());
        let mut bad = model;
        bad.w_mat_root[0] ^= 1;
        assert!(verify(&bad, &workers).is_err());
        let mut other = raw.repeat(2);
        other[0] ^= 1;
        workers[1] = Ptq1MatrixWorker::new_with_k(1, 256, 128).unwrap().with_weight_tiles(other).unwrap();
        assert!(verify(&model, &workers).is_err());
    }

    #[test]
    fn register_model_requires_non_zero_w_mat_root_unless_registry_only() {
        let program_id = Address::new_unique();
        let registrar = Address::new_unique();
        let merkle_hex = hex_of(&[0xAB; 32]);
        let w_root = [0xCD; 32];
        let w_hex = hex_of(&w_root);
        let zero_hex = hex_of(&[0u8; 32]);

        // Missing w_mat_root without --registry-only must fail closed.
        let mut p_missing = ArgParser::new(vec![
            "--model-id".into(),
            "7".into(),
            "--merkle-root-hex".into(),
            merkle_hex.clone(),
        ]);
        let mut kp = None;
        let err = build_register_model_instruction(program_id, registrar, &mut p_missing, &mut kp)
            .err()
            .expect("must refuse missing w_mat_root");
        assert!(err.contains("all-zero w_mat_root"), "{err}");

        // Explicit all-zero w_mat_root must also fail closed.
        let mut p_zero = ArgParser::new(vec![
            "--model-id".into(),
            "7".into(),
            "--merkle-root-hex".into(),
            merkle_hex.clone(),
            "--w-mat-root-hex".into(),
            zero_hex,
        ]);
        let err_zero = build_register_model_instruction(program_id, registrar, &mut p_zero, &mut kp)
            .err()
            .expect("must refuse all-zero w_mat_root");
        assert!(err_zero.contains("all-zero w_mat_root"), "{err_zero}");

        // Non-zero --w-mat-root-hex emits ix_register_stream_model with RegisterStreamModelArgs.
        let mut p_stream = ArgParser::new(vec![
            "--model-id".into(),
            "7".into(),
            "--merkle-root-hex".into(),
            merkle_hex.clone(),
            "--w-mat-root-hex".into(),
            w_hex.clone(),
        ]);
        let built = build_register_model_instruction(program_id, registrar, &mut p_stream, &mut kp)
            .expect("stream registration");
        assert!(!built.registry_only);
        assert_eq!(built.w_mat_root, w_root);
        assert_eq!(built.ix.data.len(), 1 + RegisterStreamModelArgs::BODY_LEN);
        let decoded = RegisterStreamModelArgs::decode(&built.ix.data[1..]).unwrap();
        assert_eq!(decoded.w_mat_root, w_root);
        assert_eq!(decoded.base.model_id, 7);

        // Explicit --registry-only emits legacy RegisterModelArgs (rejected by OPEN_PQ_TAB).
        let mut p_reg = ArgParser::new(vec![
            "--model-id".into(),
            "8".into(),
            "--merkle-root-hex".into(),
            merkle_hex.clone(),
            "--registry-only".into(),
        ]);
        let built_reg = build_register_model_instruction(program_id, registrar, &mut p_reg, &mut kp)
            .expect("registry-only opt-in");
        assert!(built_reg.registry_only);
        assert_eq!(built_reg.w_mat_root, [0u8; 32]);
        assert_eq!(built_reg.ix.data.len(), 1 + RegisterModelArgs::BODY_LEN);

        // Combining --registry-only with --w-mat-root-hex is refused.
        let mut p_both = ArgParser::new(vec![
            "--merkle-root-hex".into(),
            merkle_hex,
            "--w-mat-root-hex".into(),
            w_hex,
            "--registry-only".into(),
        ]);
        assert!(build_register_model_instruction(program_id, registrar, &mut p_both, &mut kp).is_err());
    }

    #[test]
    fn query_releases_ticks_strictly_after_verified_receipt_and_decrypt() {
        use dark_pouw::bonsai_ternary_pouw::IntWeight;
        use dark_pouw::stream_reinspire::{StreamServerLayer, Q_STREAM};
        use dreggference_node::receipt_pq::ReceiptPqKey;
        use dreggference_node::stream_dispute::build_stream_receipt_and_defense;

        let program_id = Address::new_unique();
        let payer_sk = SigningKey::from_bytes(&[0x41; 32]);
        let payer_addr = Address::new_from_array(payer_sk.verifying_key().to_bytes());
        let worker_sk = SigningKey::from_bytes(&[0x52; 32]);
        let worker_addr = Address::new_from_array(worker_sk.verifying_key().to_bytes());
        let worker_pq = ReceiptPqKey::from_ed25519(&worker_sk);
        let worker_pin = worker_pq.pk_hash();

        let params = StreamParams::insecure_test(16);
        let crs = [0x99u8; 32];
        let (k, n) = (32usize, 16usize);
        let w_vals: Vec<i8> = (0..k * n).map(|i| ((i % 3) as i8) - 1).collect();
        let iw = IntWeight::from_integers(k, n, w_vals).unwrap();
        let (server, mask) = StreamServerLayer::setup(&params, &crs, 0, &iw, 1).unwrap();
        let lp = server.public;
        let x: Vec<i8> = (0..k).map(|i| ((i % 5) as i8) - 2).collect();

        let mut payer = PqTabPayer::new(
            program_id,
            &payer_addr,
            worker_addr,
            PqTabTerms {
                nonce: [0x11; 32],
                allowance_id: [0x22; 32],
                max_ticks: 100,
                unit_price: 100,
                expiry_slot: 10_000,
                claim_grace_slots: 150,
                payer_pq_root: [0x33; 32],
                worker_ed448_id: [0x44; 32],
                model_id: 1,
                payment_decimals: 9,
            },
            None,
            [0x55; 32],
        )
        .unwrap();

        let slot = 1_000u64;
        let fee = 100u64;
        let clock = SlotClock::manual(slot);
        let tab_bytes = payer.tab().to_bytes();
        let make_exchange = |tamper_b_star: bool| {
            let client = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
            let (_q_bytes, stream_query, pending) = client.encrypt(&lp, &x).unwrap();
            let (mut resp, scan, _) = server.respond(&iw, &stream_query, client.upload()).unwrap();
            if tamper_b_star {
                resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
            }
            let (unsigned, _) = build_stream_receipt_and_defense(
                tab_bytes,
                1,
                0,
                1,
                slot,
                fee,
                &stream_query,
                client.upload(),
                &resp,
                scan.y(),
                worker_addr.to_bytes(),
            )
            .unwrap();
            let receipt = SignedStreamReceipt::sign_with(unsigned, &worker_sk, &worker_pq);
            let qauth = SignedStreamQueryAuth::sign(
                tab_bytes,
                1,
                &stream_query,
                client.upload(),
                slot,
                fee,
                &payer_sk,
            )
            .unwrap();
            (client, stream_query, pending, resp, receipt, qauth)
        };

        let expected = ReceiptExpectation {
            expected_worker_pk: worker_addr.to_bytes(),
            expected_model_id: 1,
            expected_matrix_idx: 0,
            expected_m_rows: 1,
            non_zero_mldsa44_pin: worker_pin,
            max_slot_skew: RECEIPT_MAX_SLOT_SKEW,
        };

        // 1. Wrong ML-DSA pin -> fails VerifiedReceipt with 0 sk reads and 0 ticks released.
        {
            let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy).unwrap();
            let (client, sq, pending, resp, receipt, qauth) = make_exchange(false);
            let bad_expected = ReceiptExpectation { non_zero_mldsa44_pin: [0xEE; 32], ..expected };
            let err = verify_decrypt_and_pay_direct_reply(
                &mut payer, &client, pending, &sq, &lp, &mask, &sketch, &receipt, &resp,
                bad_expected, &qauth, &clock, slot, fee, None, None, "matrix.0",
            )
            .unwrap_err();
            assert!(err.contains("0 ticks released"), "{err}");
            assert_eq!(client.sk_reads(), 0);
            assert_eq!((payer.released_ticks(), payer.accepted_fee(), payer.next_seq()), (0, 0, 1));
        }

        // 2. Corrupted b* -> fails pre-decrypt sketch check with 0 sk reads and 0 ticks released.
        {
            let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy).unwrap();
            let (client, sq, pending, resp, receipt, qauth) = make_exchange(true);
            let err = verify_decrypt_and_pay_direct_reply(
                &mut payer, &client, pending, &sq, &lp, &mask, &sketch, &receipt, &resp,
                expected, &qauth, &clock, slot, fee, None, None, "matrix.0",
            )
            .unwrap_err();
            assert!(err.contains("0 sk reads, 0 ticks released, sketch retired"), "{err}");
            assert_eq!(client.sk_reads(), 0);
            assert_eq!((payer.released_ticks(), payer.accepted_fee(), payer.next_seq()), (0, 0, 1));
        }

        // 3. Honest reply -> VerifiedReceipt + verify_stream + sketch_verify_direct + into_payment
        //    all succeed, and only then is 1 PayWord tick released.
        {
            let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy).unwrap();
            let (client, sq, pending, resp, receipt, qauth) = make_exchange(false);
            let (clear, ticks) = verify_decrypt_and_pay_direct_reply(
                &mut payer, &client, pending, &sq, &lp, &mask, &sketch, &receipt, &resp,
                expected, &qauth, &clock, slot, fee, None, None, "matrix.0",
            )
            .unwrap();
            assert_eq!(clear.len(), n);
            for col in 0..n {
                let want: i64 = (0..k).map(|r| i64::from(x[r]) * i64::from(iw.w[r * n + col])).sum();
                assert_eq!(clear[col], want);
            }
            assert_eq!(ticks.len(), 1);
            assert_eq!(ticks[0].tick, 1);
            assert_eq!((payer.released_ticks(), payer.accepted_fee(), payer.next_seq()), (1, 100, 2));
        }
    }
}
