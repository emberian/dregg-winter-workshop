// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile the book and record the child locally. The HTTP node never runs
//! an emitter or accepts paths, a signing key, or executable host code.

use std::{fs, path::PathBuf, process::Command};
use clap::{Args, Subcommand};
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::{evidence::VkDesc, step::{claims::{Claim, vk_of}, wide}};
use panzk_zkvm::{
    sem_vm::SemVmProgram,
    solana_squared::step::{Moves, Root, chain, home_of, tx_of, closing::{ProvenKey, ProvenLeg}, span::recursive::mosaic::{Program, commitment}},
    verifier_machine::Descriptor,
};
use crate::{book::why, bounty::{At, Desk}, config::{NetworkManifest, load_secret_32}, programs::{Call, Deploy, EvmState, Signed, root, show}, wire::{AcrossLeg, AcrossProof}};

#[derive(Debug, Subcommand)]
pub enum Operation {
    /// Derive the verifier key locally and compare with the settled account.
    Verify {
        #[command(flatten)]
        input: Input,
        #[arg(long)]
        account: String,
    },
    /// Register the locally derived descriptor and initialize the account.
    Deploy {
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        author: Author,
        #[arg(long, default_value_t = 0)]
        number: u64,
    },
    /// Prove a transition against a specific account and current nonce.
    Call {
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        author: Author,
        #[arg(long)]
        account: String,
        #[arg(long)]
        nonce: u64,
        /// Fill the 14 context words locally for this registered key and slot.
        #[arg(long, requires_all = ["slot", "asset"])]
        program_key: Option<String>,
        #[arg(long, requires = "program_key")]
        slot: Option<u64>,
        /// Sign the opposite leg with --key-file. Provide the payer's current
        /// address, nonce and commitment, separated by commas.
        #[arg(long, conflicts_with = "payer", requires = "program_key")]
        pay_from: Option<String>,
        /// JSON of a signed AcrossLeg, second in transaction order.
        #[arg(long)]
        payer: Option<PathBuf>,
        #[arg(long, default_value_t = 0)]
        fee: u64,
    },
}

#[derive(Debug, Args)]
pub struct Input {
    #[command(flatten)]
    at: At,
    /// Common file stem of .slbc, .slrn and .mosvk.
    #[arg(long)]
    bundle: PathBuf,
    /// One invocation, whitespace-separated decimal u64 public words.
    /// Deploy uses its pre-state and records its verifier shape.
    #[arg(long)]
    words: PathBuf,
    #[arg(long)]
    state_words: usize,
    /// Use the transaction-bound port ABI, including for native asset 0.
    #[arg(long)]
    asset: Option<u64>,
    /// Binary canonical Terms of a registered nine-word EVM state.
    #[arg(long, requires = "asset")]
    evm_terms: Option<PathBuf>,
    #[arg(long, default_value = "panzk-verifier-emit")]
    emitter: PathBuf,
}

#[derive(Debug, Args)]
pub struct Author {
    /// Local Ed25519 request signer. Account authority stays with the book.
    #[arg(long)]
    key_file: PathBuf,
    /// Save the signed JSON for the web panel instead of sending it.
    #[arg(long)]
    out: Option<PathBuf>,
}

fn read(path: &std::path::Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

struct Context {
    account: Root,
    vk: Root,
    nonce: u64,
    slot: u64,
    inst: Root,
    payer: Option<Root>,
}

impl Context {
    fn fill(&self, words: &mut [u64], n: usize, asset: u64) -> Result<(), String> {
        let first = words.len().checked_sub(2 * n + 16).ok_or("missing bound program context")?;
        let (prefix, state) = words.split_at_mut(first + 16);
        let c = &mut prefix[first..];
        let moves = Moves { lamports: c[14] as i64, asset, amount: c[15] as i64 };
        let salt = crate::below::program_salt(self.account, self.vk, commitment(&state[..n]), commitment(&state[n..]), self.nonce, moves);
        let tx = tx_of(&salt, &[], std::iter::once(self.account).chain(self.payer));
        c[..4].copy_from_slice(&tx);
        c[4] = self.nonce;
        c[5] = self.slot;
        c[6..10].copy_from_slice(&self.account);
        c[10..14].copy_from_slice(&self.inst);
        Ok(())
    }
}

struct Payment { account: Root, nonce: u64, commitment: Root }

impl Payment {
    fn parse(value: &str) -> Result<Self, String> {
        let mut fields = value.split(',');
        let error = "expected --pay-from ACCOUNT_HEX,NONCE,COMMITMENT_HEX";
        let account = root("payer", fields.next().ok_or(error)?)?;
        let nonce = fields.next().ok_or(error)?.parse().map_err(|_| error)?;
        let commitment = root("payer commitment", fields.next().ok_or(error)?)?;
        if fields.next().is_some() { return Err(error.into()); }
        Ok(Self { account, nonce, commitment })
    }

    fn sign(&self, ctx: &Context, salt: Root, gains: Moves, fee: u64, by: SigningKey) -> Result<AcrossLeg, String> {
        let public = by.verifying_key().to_bytes();
        let tx = tx_of(&salt, &[], [ctx.account, self.account].into_iter());
        let lamports = i64::try_from(-i128::from(gains.lamports) - i128::from(fee)).map_err(why)?;
        let amount = gains.amount.checked_neg().ok_or("asset amount out of range")?;
        let moves = Moves { lamports, asset: gains.asset, amount };
        let claim = Claim::Leg { tx, key: self.account, commitment: self.commitment, before: self.commitment,
            moves, nonce: self.nonce, slot: ctx.slot, vk: vk_of(&VkDesc::Signer(public)) };
        let signature = by.sign(&wide(&claim.digest(&ctx.inst).ok_or("invalid payment")?));
        let shown = AcrossProof::Signed { signer_pubkey_hex: hex::encode(public), signature_hex: hex::encode(signature.to_bytes()) };
        Ok(AcrossLeg { account: self.account, commitment: self.commitment, lamports, asset: gains.asset, amount, shown })
    }
}

impl Input {
    fn emit(&self, c: &mut Command) -> Result<(), String> {
        let r = c.output().map_err(|e| format!("{}: {e}", self.emitter.display()))?;
        if r.status.success() { Ok(()) } else { Err(format!("book emission failed: {}", String::from_utf8_lossy(&r.stderr))) }
    }

    fn compile(&self, context: Option<&Context>) -> Result<(Deploy, ProvenLeg, Vec<u64>), String> {
        let n = self.state_words;
        let dir = tempfile::tempdir().map_err(why)?;
        let book = dir.path().join("call.semstate");
        let slbc = read(&self.bundle.with_extension("slbc"))?;
        let slrn = read(&self.bundle.with_extension("slrn"))?;
        let mosvk = read(&self.bundle.with_extension("mosvk"))?;
        let mut words: Vec<u64> = std::str::from_utf8(&read(&self.words)?).map_err(why)?.split_whitespace()
            .map(|w| w.parse::<u64>().map_err(|_| format!("invalid public word {w}"))).collect::<Result<_, _>>()?;
        if n == 0 || n > words.len().saturating_sub(if self.asset.is_some() { 16 } else { 0 }) / 2 {
            return Err("expected arguments, optional context and gains, then pre and post states".into());
        }
        let source = dir.path().join("call.slbc");
        fs::write(&source, &slbc).map_err(why)?;
        let mut c = Command::new(&self.emitter);
        c.arg(if self.asset.is_some() { "--mosaic-payment-leg" } else { "--mosaic-leg" }).arg(&source).arg(n.to_string());
        if let Some(a) = self.asset { c.arg(a.to_string()); }
        self.emit(c.arg(&book))?;
        // One book per CLI process. LastWireProof borrows it for its lifetime.
        let vm = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&read(&book)?).map_err(why)?));
        let program = match self.asset {
            None => Program::new(&slbc, &mosvk, n, vm),
            Some(a) => Program::with_ports(&slbc, &mosvk, n, a, vm),
        }.map_err(why)?;
        // Record the verifier descriptor using a sample opening (empty shape list),
        // then prove the live transaction with the derived descriptor's shape digest.
        let seed = crate::cli::fresh_secret()?;
        let sample_proof = match self.asset {
            None => program.prove(&slrn, &words, seed),
            Some(asset) => {
                let mut sample_words = words.clone();
                let start = sample_words.len() - 2 * n - 16;
                let c = &sample_words[start..start + 14];
                let sample_vk = ProvenKey { shapes: vec![], terms: program.terms(), asset }.bound_vk();
                let sample_ctx = Context {
                    vk: sample_vk, nonce: c[4], slot: c[5], account: c[6..10].try_into().unwrap(),
                    inst: c[10..14].try_into().unwrap(), payer: None,
                };
                sample_ctx.fill(&mut sample_words, n, asset)?;
                program.prove_payment(&slrn, &sample_words, seed, chain(&[]), None)
            }
        }.map_err(why)?;
        for (name, text) in sample_proof.files().map_err(why)? {
            fs::write(dir.path().join(name), text).map_err(why)?;
        }
        self.emit(Command::new(&self.emitter).arg("--descriptor").arg(dir.path()))?;
        let shape = Descriptor::from_bytes(&read(&dir.path().join("verifier.desc"))?).map_err(why)?;
        let registered = program.register(shape.clone());
        let leg = match context {
            None => ProvenLeg { key: registered.key().clone(), proof: sample_proof, shape },
            Some(ctx) => {
                let asset = self.asset.ok_or("context requires a port book")?;
                if ctx.vk != registered.vk() {
                    return Err("another verifier than the account's".into());
                }
                ctx.fill(&mut words, n, asset)?;
                registered.payment_leg(ctx.payer, &slrn, &words, crate::cli::fresh_secret()?)
                    .map_err(why)?
            }
        };
        let state = words[words.len()-2*n..words.len()-n].to_vec();
        let evm = if let Some(path) = &self.evm_terms {
            if n != 9 { return Err("EVM state requires nine words".into()); }
            Some(EvmState { terms_hex: hex::encode(read(path)?), seq: state[4], root_hex: show(&state[5..].try_into().unwrap()) })
        } else { None };
        let d = Deploy {
            descriptor_hex: show(&leg.shape.digest()), mosvk_hex: hex::encode(mosvk), slbc_hex: hex::encode(slbc),
            vk_hex: show(&registered.vk()), commitment_hex: show(&commitment(&state)), account_hex: String::new(),
            ports: self.asset.is_some(), asset: self.asset.unwrap_or(0), number: 0, state, evm,
        };
        Ok((d, leg, words))
    }

    fn submit(&self, author: &Author, vault: [u8; 32], path: &str, payload: &impl serde::Serialize) -> Result<(), String> {
        let by = SigningKey::from_bytes(&load_secret_32(&author.key_file)?);
        let signed = Signed::new(vault, path, serde_json::to_string(payload).map_err(why)?, &by);
        signed.action(vault, path)?;
        let body = serde_json::to_value(&signed).map_err(why)?;
        if serde_json::to_vec(&body).map_err(why)?.len() > crate::net::MAX_BODY {
            return Err("signed request exceeds the node's body limit".into());
        }
        if let Some(out) = &author.out {
            use std::io::Write;
            fs::File::create_new(out).map_err(why)?.write_all(body.to_string().as_bytes()).map_err(why)?;
            println!("Signed {path} for submission from {}", out.display());
        } else {
            println!("{}", Desk::new(&self.at)?.ask(path, Some(&body))?);
        }
        Ok(())
    }
}

impl Operation {
    pub fn run(self) -> Result<(), String> {
        let input = match &self { Self::Verify { input, .. } | Self::Deploy { input, .. } | Self::Call { input, .. } => input };
        let m = NetworkManifest::load(&input.at.network)?;
        if !m.execution.takes_roots() || m.execution.tree()?.is_none() {
            return Err("programs require an L1 proof network with recursive roots".into());
        }
        let vault = m.vault_address()?;
        match &self {
            Self::Verify { account, .. } => {
                let address = show(&root("account", account)?);
                let (d, _, _) = input.compile(None)?;
                let response = Desk::new(&input.at)?.ask(&format!("/programs/{address}"), None)?;
                if response["address"] != address || response["proofMode"] != "l1_proof" || response["vk_hex"] != d.vk_hex {
                    return Err("no settled account under the locally compiled key".into());
                }
                println!("Program key {} matches account {} at settled batch {}", d.vk_hex, address, crate::bounty::num(&response, "batch")?);
                Ok(())
            }
            Self::Deploy { number, author, .. } => {
                let (mut d, leg, _) = input.compile(None)?;
                let vk = root("registered key", &d.vk_hex)?;
                d.number = *number;
                d.account_hex = show(&home_of(&vk, None, &leg.proof.statement.pre_root, *number));
                println!("Account {}\nKey {}\nInitial commitment {}", d.account_hex, d.vk_hex, d.commitment_hex);
                input.submit(author, vault, if d.evm.is_some() { "/evm/create" } else { "/programs/deploy" }, &d)
            }
            Self::Call { account, nonce, payer, pay_from, program_key, slot, fee, author, .. } => {
                let key = root("account", account)?;
                let mut payer: Option<AcrossLeg> = payer.as_ref().map(|p| serde_json::from_slice(&read(p)?).map_err(why)).transpose()?;
                let payment = pay_from.as_deref().map(Payment::parse).transpose()?;
                let context = match (program_key, slot) {
                    (Some(vk), Some(slot)) => Some(Context {
                        account: key, vk: root("registered key", vk)?, nonce: *nonce, slot: *slot, inst: m.step_chain()?.instance(),
                        payer: payer.as_ref().map(|p| p.account).or_else(|| payment.as_ref().map(|p| p.account)),
                    }),
                    (None, None) if payment.is_none() && input.asset.is_none() => None,
                    _ => return Err("provide both --program-key and --slot for a port payment".into()),
                };
                let (d, leg, words) = input.compile(context.as_ref())?;
                let vk = root("registered key", &d.vk_hex)?;
                if context.as_ref().is_some_and(|c| c.vk != vk) {
                    return Err("another verifier than the account's".into());
                }
                let statement = &leg.proof.statement;
                let o = &statement.outs;
                let moves = Moves { lamports: o[1] as i64, asset: d.asset, amount: o[2] as i64 };
                let salt = crate::below::program_salt(key, vk, statement.pre_root, statement.settled_root, *nonce, moves);
                if let (Some(pay), Some(ctx)) = (payment, context.as_ref()) {
                    payer = Some(pay.sign(ctx, salt, moves, *fee, SigningKey::from_bytes(&load_secret_32(&author.key_file)?))?);
                }
                let tx = tx_of(&salt, &[], std::iter::once(key).chain(payer.iter().map(|p| p.account)));
                if d.ports {
                    if o.len() != 17 || o[3..7] != tx || o[7] != *nonce || Some(o[8]) != *slot || o[9..13] != key || o[13..17] != m.step_chain()?.instance() {
                        return Err(format!("port proof names another transaction, nonce, account or network. Expected tx {}", show(&tx)));
                    }
                }
                let previous_root_hex = d.evm.as_ref().map(|e| e.root_hex.clone());
                let mut evm = d.evm;
                if let Some(e) = &mut evm {
                    let post = &words[words.len()-9..];
                    if d.state[..4] != post[..4] || e.seq != *nonce || e.seq.checked_add(1) != Some(post[4]) {
                        return Err("EVM terms changed or sequence did not advance once".into());
                    }
                    e.seq = post[4];
                    e.root_hex = show(&Root::try_from(&post[5..]).unwrap());
                }
                let call = Call {
                    account_hex: show(&key), salt_hex: show(&salt), tx_hex: show(&tx), nonce: *nonce, vk_hex: d.vk_hex, before_hex: d.commitment_hex,
                    commitment_hex: show(&statement.settled_root), proof_hex: hex::encode(leg.node_bytes().map_err(why)?),
                    asset: d.asset, lamports: moves.lamports, amount: moves.amount, fee: *fee, payer, pool_spend: None, evm, previous_root_hex,
                };
                println!("Account {}\nProposed commitment {}", account, call.commitment_hex);
                input.submit(author, vault, if call.evm.is_some() { "/evm/step" } else { "/programs/call" }, &call)
            }
        }
    }
}

/// Create a fresh user circuit in a temporary directory, record its descriptor
/// with a sample invocation and prove it again with the live transaction.
#[cfg(test)]
pub(crate) fn authored_call(dir: &std::path::Path, inst: Root, slot: u64, vault: [u8; 32], payer: Root, owner: &panzk_zkvm::solana_squared::step::Keys)
    -> (Root, crate::wire::MempoolAction, crate::wire::MempoolAction) {
    use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};
    use panzk_zkvm::solana_squared::step::closing::ProgramCall;
    let bundle = dir.join("switch");
    let bytes = crate::programs::tests::circuit(18);
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
    let mosvk = MosaicVkArtifact::from_circuit(&circuit).to_mosvk_bytes();
    let mut run = b"SLRN".to_vec();
    for n in [1u32, 17].into_iter().chain((0..17).flat_map(|i| [i, i])).chain([1, 0, 17, 0]) {
        run.extend(n.to_le_bytes());
    }
    for (name, b) in [("slbc", bytes), ("slrn", run), ("mosvk", mosvk)] {
        fs::write(bundle.with_extension(name), b).unwrap();
    }
    let words = dir.join("switch.words");
    fs::write(&words, format!("{}{} 8 2 3", "0 ".repeat(14), (-12i64) as u64)).unwrap();
    let emitter = std::env::var_os("SSQ_PROGRAM_EMITTER").map(PathBuf::from).unwrap_or_else(||
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/panzk-verifier-emit"));
    let input = Input { at: At { network: dir.join("network.toml"), node: None }, bundle, words, state_words: 1,
        asset: Some(17), evm_terms: None, emitter };
    let (mut d, _, _) = input.compile(None).unwrap();
    let vk = root("key", &d.vk_hex).unwrap();
    let account = home_of(&vk, None, &commitment(&[2]), 0);
    d.account_hex = show(&account);
    let author = SigningKey::from_bytes(&[73; 32]);
    let sign = |path: &str, payload| {
        let wire = serde_json::to_vec(&Signed::new(vault, path, payload, &author)).unwrap();
        assert!(wire.len() <= crate::net::MAX_BODY);
        serde_json::from_slice::<Signed>(&wire).unwrap().action(vault, path)
    };
    let deploy = sign("/programs/deploy", serde_json::to_string(&d).unwrap()).unwrap();
    d.mosvk_hex.push_str("00");
    assert!(sign("/programs/deploy", serde_json::to_string(&d).unwrap()).is_err());
    let ctx = Context { inst, account, vk, slot, nonce: 0, payer: Some(payer) };
    let (_, leg, public) = input.compile(Some(&ctx)).unwrap();
    let book = leg.proof.program;
    let program = Program::with_ports(&read(&input.bundle.with_extension("slbc")).unwrap(),
        &read(&input.bundle.with_extension("mosvk")).unwrap(), 1, 17, book).unwrap();
    let order = read(&input.bundle.with_extension("slrn")).unwrap();
    let names = chain(&leg.key.shapes);
    assert!(program.prove_payment(&order, &public, [9; 32], names, Some([96; 4])).is_err());
    assert!(program.prove_payment(&order, &public, [9; 32], [0; 4], Some(payer)).is_err());
    // A second circuit with different SSQMOSVK1 terms (even satisfying the same
    // state pair and payment) cannot open a transaction signed for `vk`, because
    // checkPayment derives `vk = boundKey(names, terms, asset)` inside the VM.
    let mut other_slbc = crate::programs::tests::circuit(18);
    // Append a redundant identity row `(wire 14 & all-ones = wire 14)` so the
    // transition relation is identical while SSQMOSVK1 changes.
    other_slbc[16..20].copy_from_slice(&4u32.to_le_bytes());
    for (c, w) in [(0u64, Some(14u32)), (u64::MAX, None), (0, Some(14))] {
        other_slbc.extend(c.to_le_bytes());
        other_slbc.extend(u32::from(w.is_some()).to_le_bytes());
        if let Some(i) = w { other_slbc.extend(i.to_le_bytes()); other_slbc.extend([0, 0]); }
    }
    let other_circuit = LoadedSlabCircuit::from_slbc_bytes(&other_slbc).unwrap();
    let other_mosvk = MosaicVkArtifact::from_circuit(&other_circuit).to_mosvk_bytes();
    let other_src = dir.join("other.slbc");
    let other_book_path = dir.join("other.semstate");
    fs::write(&other_src, &other_slbc).unwrap();
    input.emit(Command::new(&input.emitter).arg("--mosaic-payment-leg").arg(&other_src).arg("1").arg("17").arg(&other_book_path)).unwrap();
    let other_vm = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&read(&other_book_path).unwrap()).unwrap()));
    let other_program = Program::with_ports(&other_slbc, &other_mosvk, 1, 17, other_vm).unwrap();
    assert_ne!(other_program.terms(), program.terms());
    assert!(other_program.prove_payment(&order, &public, [11; 32], names, Some(payer)).is_err());
    assert!(other_program.prove_payment(&order, &public, [11; 32], vk, Some(payer)).is_err());
    // A second pair of states satisfies exactly the same SLBC, with the
    // same payment. Its witness must fail under the first transaction.
    let mut stale = public.clone();
    stale[16..].copy_from_slice(&[4, 5]);
    let w = circuit.run(&order, &stale[..17]).unwrap();
    circuit.check_witness(&stale, &w).unwrap();
    assert!(program.prove_payment(&order, &stale, [10; 32], names, Some(payer)).is_err());
    assert_eq!(leg.key.bound_vk(), vk);
    let (before, post) = (commitment(&[2]), commitment(&[3]));
    let gains = Moves { lamports: -12, amount: 8, asset: 17 };
    let salt = crate::below::program_salt(account, vk, before, post, 0, gains);
    let tx = tx_of(&salt, &[], [account, payer].into_iter());
    let bytes = leg.node_bytes().unwrap();
    let claim = Claim::Leg { tx, key: account, commitment: post, moves: gains, before, vk, nonce: 0, slot };
    let block = ProgramCall::from_node_bytes(&bytes).unwrap();
    block.check_node(&inst, &claim).unwrap();
    let mut changed = claim.clone();
    let Claim::Leg { moves, .. } = &mut changed else { unreachable!() };
    moves.amount += 1;
    assert!(block.check_node(&inst, &changed).is_err());
    let mut other_tx = claim.clone();
    let Claim::Leg { tx: name, .. } = &mut other_tx else { unreachable!() };
    *name = tx_of(&salt, &[], [account, [96; 4]].into_iter());
    assert!(block.check_node(&inst, &other_tx).is_err());
    let mut another = inst;
    another[2] ^= 1;
    assert!(block.check_node(&another, &claim).is_err());
    let plain = [1, 0, 0, 0];
    let pay = Claim::Leg { tx, key: payer, commitment: plain, moves: Moves { lamports: 12, asset: 17, amount: -8 },
        before: plain, vk: owner.vk(), nonce: 0, slot };
    let shown = AcrossProof::OneTime(hex::encode(owner.sign(0, &pay.digest(&inst).unwrap()).unwrap().to_bytes()));
    let other = AcrossLeg { account: payer, commitment: plain, lamports: 12, asset: 17, amount: -8, shown };
    let call = Call {
        account_hex: show(&account), vk_hex: show(&vk), before_hex: show(&before), commitment_hex: show(&post),
        nonce: 0, fee: 0, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: hex::encode(bytes), asset: 17, lamports: -12, amount: 8,
        payer: Some(other), pool_spend: None, evm: None, previous_root_hex: None,
    };
    let action = sign("/programs/call", serde_json::to_string(&call).unwrap()).unwrap();
    (account, deploy, action)
}

#[test]
#[ignore = "uses the local panzk-verifier-emit executable"]
fn signed_bundle_yields_a_verified_bound_program_call() {
    use panzk_zkvm::solana_squared::step::Keys;
    let dir = tempfile::tempdir().unwrap();
    let owner = Keys::new([22; 32]);
    let (account, _, action) = authored_call(dir.path(), [5; 4], 9, [7; 32], [6; 4], &owner);
    let crate::wire::MempoolAction::AcrossInstances { legs, .. } = action else { unreachable!() };
    assert_eq!(legs.len(), 2);
    assert_eq!(legs[0].account, account);
    assert_eq!(legs[0].commitment, commitment(&[3]));
    assert_eq!((legs[0].lamports, legs[0].asset, legs[0].amount), (-12, 17, 8));
    assert_eq!((legs[1].lamports, legs[1].asset, legs[1].amount), (12, 17, -8));
}

/// A deliberately narrow EVM program. Its one permitted transition is
/// calculated with the actual WETH9 trie interpreter. The circuit fixes
/// that pair of roots, sequence and payment and carries the terms through.
/// It makes no claim about unregistered transfers or other EVM bytecode.
#[test]
#[ignore = "uses the local panzk-verifier-emit executable"]
fn weth9_registered_transition_checks_the_port_and_both_roots() {
    use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};
    use panzk_zkvm::solana_squared::{evm_vk_account::{Terms, Transfer, Vault}, step::closing::ProgramCall};
    let reserve = [8; 20];
    let mut terms = Terms::weth9(1, [4; 20], reserve, 0, 1);
    let mut supply = [0; 32];
    supply[31] = 50;
    let bank = Vault::new(terms, supply).unwrap();
    let mut amount = [0; 32];
    amount[31] = 12;
    let transfer = Transfer { from: reserve, to: [6; 20], amount };
    let ran = bank.step(vec![transfer.clone()]).run(&terms).unwrap();
    assert_eq!(ran.moved, 12);
    assert_eq!(bank.follow(&[transfer]).unwrap().root(), ran.root);
    let before = dsig_solana_wire::claim_run::dg(&bank.root());
    let after = dsig_solana_wire::claim_run::dg(&ran.root);
    // SLBC v1: each row constrains wire[dst] = source & all-ones.
    let mut circuit = b"SLBC".to_vec();
    for n in [1u32, 34, 34, 16, 0, 0, 0].into_iter().chain(0..34) {
        circuit.extend(n.to_le_bytes());
    }
    let mut row = |dst: u32, src: Option<u32>, value: u64| {
        for (c, w) in [(value, src), (u64::MAX, None), (0, Some(dst))] {
            circuit.extend(c.to_le_bytes());
            circuit.extend(u32::from(w.is_some()).to_le_bytes());
            if let Some(i) = w { circuit.extend(i.to_le_bytes()); circuit.extend([0, 0]); }
        }
    };
    for i in 0..4 { row(25 + i, Some(16 + i), 0); }
    for (i, v) in [1].into_iter().chain(after).enumerate() { row(29 + i as u32, None, v); }
    for (i, v) in [0].into_iter().chain(before).enumerate() { row(20 + i as u32, None, v); }
    row(14, None, 12);
    row(15, None, 0);
    let mut run = b"SLRN".to_vec();
    for n in [1u32, 25].into_iter().chain((0..25).flat_map(|i| [i, i])).chain([9]).chain((0..9).flat_map(|i| [0, 25+i, i])) {
        run.extend(n.to_le_bytes());
    }
    let c = LoadedSlabCircuit::from_slbc_bytes(&circuit).unwrap();
    terms.circuit = Some(*c.digest50());
    let terms_hex = hex::encode(terms.to_bytes());
    let start = EvmState { terms_hex: terms_hex.clone(), seq: 0, root_hex: show(&before) };
    let end = EvmState { terms_hex, seq: 1, root_hex: show(&after) };
    let pre = start.state(0, c.digest50()).unwrap();
    let post = end.state(0, c.digest50()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let bundle = dir.path().join("transfer");
    let words = bundle.with_extension("words");
    let public = [vec![0; 14], vec![12, 0], pre.clone(), post.clone()].concat();
    fs::write(&words, public.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")).unwrap();
    for (ext, data) in [("slbc", circuit), ("slrn", run), ("mosvk", MosaicVkArtifact::from_circuit(&c).to_mosvk_bytes()), ("terms", terms.to_bytes())] {
        fs::write(bundle.with_extension(ext), data).unwrap();
    }
    let input = Input {
        at: At { network: dir.path().join("network.toml"), node: None }, words, state_words: 9, asset: Some(0),
        evm_terms: Some(bundle.with_extension("terms")), bundle,
        emitter: std::env::var_os("SSQ_PROGRAM_EMITTER").map(PathBuf::from).unwrap_or_else(||
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/panzk-verifier-emit")),
    };
    let (mut d, _, _) = input.compile(None).unwrap();
    let vk = root("key", &d.vk_hex).unwrap();
    let account = home_of(&vk, None, &commitment(&pre), 0);
    d.account_hex = show(&account);
    let author = SigningKey::from_bytes(&[91; 32]);
    let vault = [82; 32];
    let sign = |path: &str, payload| Signed::new(vault, path, payload, &author).action(vault, path);
    sign("/evm/create", serde_json::to_string(&d).unwrap()).unwrap();
    let payer = Payment { account: [88; 4], nonce: 0, commitment: [1; 4] };
    let ctx = Context { inst: [87; 4], account, nonce: 0, slot: 3, vk, payer: Some(payer.account) };
    let (_, leg, _) = input.compile(Some(&ctx)).unwrap();
    let moves = Moves::lamports(12);
    let salt = crate::below::program_salt(account, vk, commitment(&pre), commitment(&post), 0, moves);
    let tx = tx_of(&salt, &[], [account, payer.account].into_iter());
    let proof = leg.node_bytes().unwrap();
    let claim = Claim::Leg { tx, key: account, before: commitment(&pre), commitment: commitment(&post), vk, nonce: 0, slot: ctx.slot, moves };
    ProgramCall::from_node_bytes(&proof).unwrap().check_node(&ctx.inst, &claim).unwrap();
    let mut call = Call {
        account_hex: d.account_hex, vk_hex: d.vk_hex, before_hex: d.commitment_hex, commitment_hex: show(&commitment(&post)),
        nonce: 0, fee: 0, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: hex::encode(proof), asset: 0, lamports: 12, amount: 0,
        payer: Some(payer.sign(&ctx, salt, moves, 0, SigningKey::from_bytes(&[89; 32])).unwrap()),
        pool_spend: None, evm: Some(end), previous_root_hex: Some(start.root_hex),
    };
    sign("/evm/step", serde_json::to_string(&call).unwrap()).unwrap();
    call.previous_root_hex = Some(show(&after));
    assert!(sign("/evm/step", serde_json::to_string(&call).unwrap()).is_err());
}

#[cfg(test)]
pub(crate) mod escrow_port;
