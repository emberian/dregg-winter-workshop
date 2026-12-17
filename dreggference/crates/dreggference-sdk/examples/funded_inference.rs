//! Local auction → verified inference workshop. No RPC, external funds or
//! deployment. Run with cargo run --profile test -p dreggference-sdk --example funded_inference.
//! The controller keeps the ledger and the latest Lair checkpoint alive.
//! Disconnect destroys the payer session and terminates the worker process.
#[path = "funded_inference/escrow.rs"]
mod escrow;
#[path = "funded_inference/http.rs"]
mod http;
#[path = "funded_inference/model.rs"]
mod model;
#[path = "../tests/support/observer.rs"]
mod observer;
#[path = "funded_inference/worker.rs"]
mod worker;

use dark_pouw::xof::SeedSource;
use dreggference_node::bonsai_engine::{
    meter::{InferenceCall, InferenceMeter, InferencePolicy},
    BonsaiRunConfig, StapledReplayModel,
};
use dreggference_sdk::dreggfi_router::{AuctionDelivery, ChainShieldedPool};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms as Terms;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost, spined::Mldsa44Keyring, captp_vat::MembraneRegistry,
    lair::Lair,
};
use std::{path::PathBuf, time::Instant};
use worker::Worker;
use zeroize::Zeroizing;

// Public, reproducible fixture values only. Fresh payment and journal keys
// come from the controller's OS entropy on each reservation.
const QUOTE: [u8; 32] = [9; 32];
const TEMP: u32 = 65536;
const BOOK: [u8; 50] = [0x47; 50];

fn config() -> BonsaiRunConfig {
    BonsaiRunConfig {
        chunk_w: 8,
        ..BonsaiRunConfig::default()
    }
}

fn tier() -> SolanaSecurityTier {
    match std::env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Standard128") => SolanaSecurityTier::Standard128,
        Ok("Everyday80") | Err(std::env::VarError::NotPresent) => SolanaSecurityTier::Everyday80,
        _ => panic!("DREGG_AUCTION_TIER must be Everyday80 or Standard128"),
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn err(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

struct PrivateDirectory(PathBuf);
impl PrivateDirectory {
    fn create() -> Result<Self, String> {
        let name = SeedSource::OsEntropy.draw(b"funded-demo/directory");
        let path = std::env::temp_dir().join(format!("funded-demo-{}", hex(&name[..16])));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path).map_err(err)?;
        Ok(Self(path))
    }
}
impl Drop for PrivateDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Receipt {
    token: u32,
    bytes: usize,
    digest: [u8; 32],
    ms: u128,
    setup_ms: u128,
    response_ms: u128,
}

struct Lease<'a> {
    client: Option<InferenceMeter<'a>>,
    worker: Option<Worker>,
    escrow: escrow::Escrow,
    terms: Terms,
    custody: Zeroizing<[u8; 32]>,
    portal: AnchorPortalHost,
    lair: Lair<Mldsa44Keyring, observer::Fixed>,
    registry: MembraneRegistry,
    // Keep the last paid receipt while a different call is outstanding.
    // The worker may exit after its offer or after journaling its proof.
    in_flight: Option<(
        InferenceCall,
        dreggference_node::bonsai_engine::meter::VrfServerCommitment,
    )>,
    last_call: Option<InferenceCall>,
    receipts: Vec<Receipt>,
    pending: bool,
    recovered: Option<u64>,
    dir: PrivateDirectory,
}

impl<'a> Lease<'a> {
    fn fund(
        model: &'a StapledReplayModel<'a>,
        host: ChainShieldedPool,
        delivery: AuctionDelivery,
    ) -> Result<Self, String> {
        let dir = PrivateDirectory::create()?;
        let custody = Zeroizing::new(SeedSource::OsEntropy.draw(b"funded-demo/custody"));
        let client = InferenceMeter::new(
            model,
            &config(),
            model::prompt(),
            TEMP,
            host.pool_scope(),
            5,
            2,
            500,
            WasmPool5Vault::open([43; 32], None)?.owner_root(),
            WasmPool5Vault::open([42; 32], None)?.owner_root(),
            &dir.0.join("client"),
            &custody,
        )
        .map_err(err)?;
        let terms = *client.terms();
        let escrow = escrow::fund(host, delivery, terms)?;
        let lair = observer::observer(400);
        let mut registry = MembraneRegistry::new();
        registry
            .create_membrane(1, lair.lair_id, BOOK)
            .map_err(err)?;
        let portal = AnchorPortalHost::new([0x61; 32], 400, 6, false).map_err(err)?;
        let worker = Worker::start(
            &dir.0.join("worker"),
            escrow.scope,
            escrow.live_leaf(terms)?,
            terms,
            &escrow.secret,
            escrow.salt,
            43,
            None,
        )?;
        Ok(Self {
            client: Some(client),
            worker: Some(worker),
            escrow,
            terms,
            custody,
            portal,
            lair,
            registry,
            in_flight: None,
            last_call: None,
            receipts: vec![],
            pending: false,
            recovered: None,
            dir,
        })
    }

    fn policy(&mut self) -> InferencePolicy<'_, Mldsa44Keyring, observer::Fixed> {
        InferencePolicy {
            publication: None,
            portal: &mut self.portal,
            lair: &mut self.lair,
            registry: &self.registry,
            membrane: 1,
            constraint_book: BOOK,
        }
    }

    fn pin(&mut self) -> Result<(u32, [u8; 32]), String> {
        let Some(call) = self.last_call.take() else {
            return if self.receipts.is_empty() {
                Ok((0, [0; 32]))
            } else {
                Err("Missing payment checkpoint".into())
            };
        };
        let pin = self.policy().checkpoint(&call).map_err(err);
        self.last_call = Some(call);
        pin
    }

    fn disconnect(&mut self) {
        self.client = None;
        self.worker = None;
    }

    fn step(&mut self, lose_payment: bool) -> Result<(), String> {
        let start = Instant::now();
        let client = self.client.as_mut().ok_or("Client disconnected")?;
        let worker = self.worker.as_mut().ok_or("Worker disconnected")?;
        let mut policy = InferencePolicy {
            publication: None,
            portal: &mut self.portal,
            lair: &mut self.lair,
            registry: &self.registry,
            membrane: 1,
            constraint_book: BOOK,
        };
        let mut setup_ms = 0;
        let response = match &self.in_flight {
            None => {
                let offer = worker.offer()?;
                let call = policy.request(client, offer).map_err(err)?;
                let nonce = call.nonce();
                self.in_flight = Some((call, offer));
                setup_ms = start.elapsed().as_millis();
                worker.respond(nonce)?
            }
            Some((call, original)) => match worker.pending_response() {
                Ok(bytes) => bytes,
                Err(_) => {
                    // The child died before persisting the result. It must
                    // reopen its original commitment, never reroll the draw.
                    if worker.offer()? != *original {
                        return Err("Worker lost the outstanding offer".into());
                    }
                    setup_ms = start.elapsed().as_millis();
                    worker.respond(call.nonce())?
                }
            },
        };
        let (call, _) = self.in_flight.as_ref().ok_or("Missing active request")?;
        let response_ms = start.elapsed().as_millis() - setup_ms;
        http::verifying()?;
        let bytes = response.len();
        let (token, frame) = policy.fulfill(client, call, response).map_err(err)?;
        let (tick, digest) = policy.checkpoint(call).map_err(err)?;
        if tick != frame.tick || digest != client.last_response_digest() {
            return Err("Receipt mismatch".into());
        }
        self.receipts.push(Receipt {
            token,
            digest,
            bytes,
            ms: start.elapsed().as_millis(),
            setup_ms,
            response_ms,
        });
        self.last_call = self.in_flight.take().map(|(call, _)| call);
        self.pending = true;
        if lose_payment {
            self.disconnect();
            return Ok(());
        }
        worker.ack(&frame.to_wire_bytes())?;
        self.pending = false;
        Ok(())
    }

    // Opening the child with a pinned paid frontier distinguishes a lost
    // packet from an acknowledgement lost after the worker synced it.
    fn reopen(&mut self) -> Result<Worker, String> {
        let (tick, digest) = self.pin()?;
        let path = self.dir.0.join("worker");
        let leaf = self.escrow.live_leaf(self.terms)?;
        let open = |n| {
            Worker::start(
                &path,
                self.escrow.scope,
                leaf,
                self.terms,
                &self.escrow.secret,
                self.escrow.salt,
                43,
                Some(n),
            )
        };
        let worker = match open(tick) {
            Ok(w) => w,
            Err(_) if self.pending && tick > 0 => {
                let mut w = open(tick - 1)?;
                let bytes = w.pending_response()?;
                if dreggference_wire::receipt::sha256(&[&bytes]) != digest {
                    return Err("Pending proof changed".into());
                }
                let (_, frame) = InferenceMeter::recover_payment(
                    &self.dir.0.join("client"),
                    self.escrow.scope,
                    self.terms,
                    &bytes,
                )
                .map_err(err)?;
                if frame.tick != tick {
                    return Err("Payment cursor mismatch".into());
                }
                w.ack(&frame.to_wire_bytes())?;
                w
            }
            Err(e) => return Err(e),
        };
        self.pending = false;
        Ok(worker)
    }

    fn resume(&mut self, model: &'a StapledReplayModel<'a>) -> Result<(), String> {
        let (tick, digest) = self.pin()?;
        let worker = self.reopen()?;
        let client = InferenceMeter::resume(
            model,
            &config(),
            model::prompt(),
            TEMP,
            self.escrow.scope,
            self.terms,
            &self.dir.0.join("client"),
            &self.custody,
            tick,
            digest,
            self.in_flight.as_ref().map(|(call, _)| call.nonce()),
        )
        .map_err(err)?;
        if !client
            .tokens()
            .iter()
            .copied()
            .eq(self.receipts.iter().map(|r| r.token))
        {
            return Err("Restored history differs from receipts".into());
        }
        self.worker = Some(worker);
        self.client = Some(client);
        if self.in_flight.is_some() {
            if let Err(error) = self.step(false) {
                self.disconnect();
                return Err(error);
            }
        }
        Ok(())
    }

    fn collect(&mut self) -> Result<(), String> {
        let (tick, digest) = self.pin()?;
        let voucher = match self.reopen().and_then(|mut worker| worker.voucher()) {
            Ok(v) => v,
            Err(worker_error) => {
                // The buyer can redeliver the already authorized preimage.
                // Settlement still requires the payee's spend authority.
                let frame = InferenceMeter::recover_confirmed_frame(
                    &self.dir.0.join("client"),
                    self.escrow.scope,
                    self.terms,
                    tick,
                    digest,
                )
                .map_err(|e| format!("{worker_error}. Payment redelivery failed: {e:?}"))?;
                frame.to_wire_bytes()
            }
        };
        let (paid, recovered) = self.escrow.collect(self.terms, &voucher)?;
        if paid != self.receipts.len() as u64 * self.terms.unit_price || paid + recovered != 140 {
            return Err("Ledger and paid history disagree".into());
        }
        self.pending = false;
        self.recovered = Some(recovered);
        Ok(())
    }
}

struct Demo<'a> {
    model: &'a StapledReplayModel<'a>,
    auction: (ChainShieldedPool, AuctionDelivery),
    lease: Option<Lease<'a>>,
}
impl<'a> Demo<'a> {
    fn new(model: &'a StapledReplayModel<'a>) -> Result<Self, String> {
        Ok(Self {
            model,
            auction: escrow::auction()?,
            lease: None,
        })
    }

    fn apply(&mut self, op: &str) -> Result<(), String> {
        if op == "state" {
            return Ok(());
        }
        let Some(lease) = self.lease.as_mut() else {
            if op != "fund" {
                return Err("Fund the lease first".into());
            }
            self.lease = Some(Lease::fund(
                self.model,
                self.auction.0.clone(),
                self.auction.1,
            )?);
            return Ok(());
        };
        if lease.recovered.is_some() {
            if op != "reset" {
                return Err("Lease already closed".into());
            }
            *self = Self::new(self.model)?;
            return Ok(());
        }
        let live = lease.client.is_some();
        match op {
            "disconnect" if live => lease.disconnect(),
            "step" | "drop" if live && lease.receipts.len() < 5 => {
                if let Err(e) = lease.step(op == "drop") {
                    lease.disconnect();
                    return Err(e);
                }
            }
            "resume" if !live => lease.resume(self.model)?,
            "collect" if !live && !lease.receipts.is_empty() => lease.collect()?,
            "refund" if !live && lease.receipts.is_empty() => {
                lease.portal.advance_era(500).map_err(err)?;
                lease.recovered = Some(lease.escrow.refund(lease.terms)?);
            }
            _ => return Err("Action unavailable at this point in the lease".into()),
        }
        Ok(())
    }

    fn snapshot(
        &self,
        weights: &dreggference_node::bonsai_engine::BonsaiGgufModel,
        version: &str,
        error: Option<String>,
    ) -> String {
        let lease = self.lease.as_ref();
        let phase = match lease {
            None => "ready",
            Some(l) if l.recovered.is_some() => "settled",
            Some(l) if l.client.is_some() => "live",
            _ => "offline",
        };
        let tokens = lease.map_or(&[][..], |l| l.receipts.as_slice());
        let decoded = weights
            .decode_tokens_lossy(&tokens.iter().map(|t| t.token).collect::<Vec<_>>())
            .unwrap_or_default();
        let rows = tokens
            .iter()
            .enumerate()
            .map(|(i, t)| {
                format!(
                    r#"{{"token":{},"tick":{},"bytes":{},"sha256":"{}","ms":{},"setupMs":{},"responseMs":{},"verificationMs":{}}}"#,
                    t.token,
                    i + 1,
                    t.bytes,
                    hex(&t.digest),
                    t.ms, t.setup_ms, t.response_ms, t.ms-t.setup_ms-t.response_ms
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let pid = lease
            .and_then(|l| l.worker.as_ref())
            .map_or("null".to_string(), |w| w.pid().to_string());
        let paid = lease.map_or(0, |l| l.terms.unit_price * tokens.len() as u64);
        let recovered = lease.and_then(|l| l.recovered).unwrap_or(0);
        let pending = lease.is_some_and(|l| l.pending);
        let interrupted = lease.is_some_and(|l| l.in_flight.is_some() && l.recovered.is_none());
        let error = error.map_or_else(
            || "null".to_string(),
            |e| {
                let clean: String = e
                    .chars()
                    .filter(|c| c.is_ascii_alphanumeric() || " .:-_".contains(*c))
                    .take(200)
                    .collect();
                format!(r#""{clean}""#)
            },
        );
        format!(
            r#"{{"version":"{version}","modelCommitment":"{}","outputHex":"{}","real2b":{},"projections":{},"phase":"{phase}","tier":"{:?}","pid":{pid},"paid":{paid},"recovered":{recovered},"pending":{pending},"interrupted":{interrupted},"tokens":[{rows}],"error":{error}}}"#,
            hex(&self.model.model_commitment()),
            hex(decoded.as_bytes()),
            model::real(),
            self.model.projection_count(),
            tier()
        )
    }
}

fn main() -> Result<(), String> {
    if std::env::args().nth(1).as_deref() == Some("--worker") {
        return worker::serve();
    }
    let mode = std::env::args().nth(1);
    match (model::real(), mode.as_deref()) {
        (true, Some("--registered")) => eprintln!("Checking registered Ternary Bonsai 2B file and rebuilding local scales."),
        (true, None) => eprintln!(
            "Checking Ternary Bonsai 2B and committing 97 projections. Cold setup can take several minutes."
        ),
        (false, Some("--synthetic")) => eprintln!("Synthetic four-layer test fixture"),
        _ => {
            return Err(format!(
                "Set {} to the 2B GGUF, or unset it and pass --synthetic for the small test fixture",
                model::PATH
            ));
        }
    }
    let _ = tier(); // reject a mistyped profile before costly model setup
    let model = model::load()?;
    let started = Instant::now();
    let committed = if mode.as_deref() == Some("--registered") {
        StapledReplayModel::from_registered_commitment(&model, model::REGISTERED, 97)
    } else {
        StapledReplayModel::commit(&model)
    }
    .map_err(err)?;
    if model::real()
        && (committed.model_commitment() != model::REGISTERED || committed.projection_count() != 97)
    {
        return Err("Model registration mismatch".into());
    }
    eprintln!("Buyer preparation: {:.2}s", started.elapsed().as_secs_f64());
    eprintln!(
        "Bonsai layers={} projections={} commitment={}",
        model.layers.len(),
        committed.projection_count(),
        hex(&committed.model_commitment())
    );
    let mut demo = Demo::new(&committed)?;
    // A lost HTTP response or stale tab must never buy a second token.
    let fresh = || hex(&SeedSource::OsEntropy.draw(b"funded-demo/view")[..16]);
    let mut version = fresh();
    http::run(|op, expected| {
        let error = if op == "state" {
            None
        } else if expected != Some(version.as_str()) {
            Some("This action was stale. The current balances are shown.".into())
        } else {
            version = fresh();
            demo.apply(op).err()
        };
        demo.snapshot(&model, &version, error)
    })
}
