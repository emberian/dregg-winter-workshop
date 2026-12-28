// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana programs that anybody deploys on this ledger ([`panzk_zkvm::solana_squared::deployed`]), as a node keeps them.
//!
//! The ledger has a program's name and the node has its file. The file comes in the action that deploys it, goes out in the batch's published data, and is in every state. Whoever makes a batch,
//! checks one or takes a state reads the file as Solana's loader does and compares its name with the ledger's, so no batch is certified whose programs somebody does not have.
//!
//! A program runs from the batch after its own: the proof of a run finds it in the state that the batch began with.

use panzk_zkvm::solana_squared::deployed::{self, Checked};

use super::*;

/// What the programs that one batch deploys may have in bytes, all together.
pub const MOST_IN_A_BATCH: usize = 2 << 20;

/// Compute units of the messages of one batch, all together: what Solana lets one transaction have at most. A call pays by its signatures and not by what it runs, so without a limit a program that spins to
/// the end of its units in every message would have the prover work for a day.
pub const MOST_UNITS: u64 = 1_400_000;

/// Said where the ledger has no configuration for programs: an older vault whose manifest names none.
pub const NO_PROGRAMS: &str = "nobody deploys programs on this network: its vault is of the older kind, and its manifest names none";

/// A program that somebody deployed here.
#[derive(Clone, Debug)]
pub struct Deployed {
    pub elf: Vec<u8>,
    pub checked: Checked,
}

/// All of them, by address.
pub type Deployments = Arc<BTreeMap<[u8; 32], Arc<Deployed>>>;

/// An address that was made before the program was built for it: an account under a one-time key. Two of its signatures give it the program and then take its key away.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReservedAddress {
    pub account: Root,
    /// Of the leg that makes the program's name the account's commitment, in the transaction that pays.
    pub auth_hex: String,
    /// Of the change of its key to [`deployed::vk`].
    pub key_auth_hex: String,
}

/// What is signed for a deployment: who asks for it sends the file first and has this back.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Quote {
    /// Where the program will be.
    pub address_hex: String,
    pub account: Root,
    pub name: Root,
    pub name_hex: String,
    /// The SHA-256 of the file.
    pub file_hex: String,
    pub bytes: usize,
    /// Lamports for the ledger, which are not given back.
    pub price: String,
    pub salt: Root,
    /// `solana_sbpf`'s number for the instruction set.
    pub version: u64,
    /// Syscalls that Solana answers and this ledger does not. A run that comes to one fails.
    pub lacks: Vec<String>,
}

/// Look at a file for a deployment under `number`, or at the address `at` that was made before.
pub fn quote(elf: &[u8], number: u64, at: Option<Root>) -> Result<(Checked, Quote), String> {
    let c = deployed::check(elf)?;
    let account = at.unwrap_or_else(|| deployed::home(&c.name, number));
    let q = Quote {
        address_hex: hex::encode(address_of(&account)),
        account,
        name: c.name,
        name_hex: hex::encode(address_of(&c.name)),
        file_hex: hex::encode(c.file),
        bytes: elf.len(),
        price: deployed::price(elf.len()).to_string(),
        salt: deployed::salt(&account, &c.name, &c.file),
        version: c.program.version().as_u64(),
        lacks: c.lacks.iter().map(|s| s.to_string()).collect(),
    };
    Ok((c, q))
}

/// `POST /solana/programs/check`: what a file would be here.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Question {
    pub elf_hex: String,
    #[serde(default)]
    pub number: u64,
    /// The account that was made for it.
    #[serde(default)]
    pub at: Option<Root>,
}

impl Question {
    pub fn answer(&self) -> Result<Value, String> {
        let (_, q) = quote(&unhex("elf_hex", &self.elf_hex)?, self.number, self.at)?;
        serde_json::to_value(q).map_err(why)
    }
}

/// Whether `vk` is the key of deployed programs, which an account gets from a deployment and nothing else.
pub(super) fn is_not_given(vk: &Root) -> Result<(), String> {
    if *vk == deployed::vk() { Err("that is the key of a deployed program: send the program's file".into()) } else { Ok(()) }
}

fn with_programs(genesis: &Chain, all: &Deployments) -> Chain {
    genesis.with_deployed(all.iter().map(|(k, p)| (*k, p.checked.program.clone())))
}

impl Env {
    /// Posted claims are replayed by the ledger through World::chains. Use that same selection for execution and its evidence.
    pub(super) fn posted_chain(&self) -> Option<&Chain> {
        self.world.chains.get(self.of.solana.as_ref()?)
    }

    /// A wallet asks against the current state, even if our last draft began before its deployment.
    pub(crate) fn posted_at(&self, all: &Deployments) -> Option<std::borrow::Cow<'_, Chain>> {
        use std::borrow::Cow;
        if !self.posted_deployments || Arc::ptr_eq(&self.deployed, all) {
            return self.posted_chain().map(Cow::Borrowed);
        }
        Some(Cow::Owned(with_programs(self.solana.as_ref()?, all)))
    }

    /// Run the programs that a state has, in the batch that begins with it.
    pub(super) fn runs(&mut self, all: &Deployments) {
        if Arc::ptr_eq(&self.deployed, all) {
            return;
        }
        if let Some(c) = &self.solana {
            let c = with_programs(c, all);
            // This vault closes Posted claims inside the proof. Keep the genesis configuration for
            // the stateless job and for networks where L1 must reproduce a call or its refusal.
            if self.posted_deployments {
                self.world.chains.insert(c.digest(), c.clone());
            }
            self.world.deployed.insert(c.digest(), c.clone());
            self.solana_now = Some(c);
        }
        self.deployed = all.clone();
    }
}

impl DeskState {
    /// The ledger's deployed programs are those whose files are here, and no others.
    pub(super) fn has_programs(&self) -> Result<(), String> {
        let vk = wide(&deployed::vk());
        let mut n = 0;
        for (k, v) in self.ledger.accounts().filter_map(|(k, a)| Some((k, a.as_vk().filter(|v| v.vk == vk)?))) {
            if self.programs.get(&address_of(k)).is_none_or(|p| wide(&p.checked.name) != v.commitment) {
                return Err(format!("the ledger has a program at {} whose file is not here", hex::encode(address_of(k))));
            }
            n += 1;
        }
        if n == self.programs.len() { Ok(()) } else { Err("the file of a program that the ledger does not have".into()) }
    }

    pub(super) fn write_programs(&self, w: &mut BinWriter) {
        w.u32(self.programs.len() as u32);
        for (k, p) in self.programs.iter() {
            w.fixed(k);
            w.bytes(&p.elf);
        }
    }

    /// Describe the two ways to send a call separately. A missing or stale
    /// view of another vault cannot advertise this network's queue.
    pub(crate) fn programs_at_vault(&self, env: &Env, execution: &[u8; 32], head: Option<&crate::l1::L1VaultSnapshot>) -> Value {
        let mut view = self.programs_view(env);
        let open = head.is_some_and(|v| v.allow_forced_public_tx && !v.frozen && crate::l1::is_opened_for(execution, v).is_ok());
        view["queuedCalls"] = Value::Bool(env.posted_deployments && open);
        view
    }

    /// The deployed programs, what one costs, and what a message for this ledger has before its number in place of a recent blockhash.
    pub fn programs_view(&self, env: &Env) -> Value {
        json!({ "runs": env.takes_programs(), "calls": env.takes_calls(), "lifetime_hex": env.solana.as_ref().map(|c| hex::encode(&c.lifetime(0)[..24])), "perByte": dec(deployed::PER_BYTE), "overhead": dec(deployed::OVERHEAD), "mostBytes": deployed::MOST_ELF,
            "programs": self.programs.iter().map(|(k, p)| p.view(k, &self.ledger)).collect::<Vec<_>>() })
    }

    /// The program at `k`, with its file.
    pub fn program_view(&self, k: &[u8; 32]) -> Value {
        self.programs.get(k).map_or(Value::Null, |p| {
            let mut v = p.view(k, &self.ledger);
            v["elf_hex"] = Value::String(hex::encode(&p.elf));
            v
        })
    }
}

impl Deployed {
    pub(super) fn view(&self, k: &[u8; 32], ledger: &Ledger) -> Value {
        json!({
            "address_hex": hex::encode(k), "name_hex": hex::encode(address_of(&self.checked.name)), "bytes": self.elf.len(), "version": self.checked.program.version().as_u64(),
            "lacks": self.checked.lacks, "lamports": dec(ledger.get(&key_of(k)).map_or(0, |a| net(&a.holds(), NATIVE) as u64)),
        })
    }
}

pub(super) fn read_programs(r: &mut BinReader<'_>) -> Option<Deployments> {
    let one = |r: &mut BinReader<'_>| {
        let (k, elf) = (r.fixed()?, r.vec(deployed::MOST_ELF)?);
        let checked = deployed::check(&elf).ok()?;
        Some((k, Arc::new(Deployed { elf, checked })))
    };
    let n = r.u32()? as usize;
    let all = (0..n).map(|_| one(r)).collect::<Option<BTreeMap<_, _>>>()?;
    (all.len() == n).then(|| Arc::new(all))
}

/// A deployment as [`MempoolAction::DeployProgram`] has it.
pub(super) struct Asked<'a> {
    pub elf_hex: &'a str,
    pub number: u64,
    pub fee: u64,
    pub payer: Root,
    pub payer_new_commitment: Root,
    pub auth_hex: &'a str,
    pub signer_pubkey_hex: Option<&'a str>,
    pub at: Option<&'a ReservedAddress>,
}

impl Work {
    pub(super) fn deploy(&mut self, env: &Env, a: &Asked<'_>) -> Result<Value, String> {
        let chain = env.solana.as_ref().ok_or(NO_PROGRAMS)?;
        let elf = unhex("elf_hex", a.elf_hex)?;
        let (checked, q) = quote(&elf, a.number, a.at.map(|r| r.account))?;
        let price = deployed::price(elf.len());
        if a.fee < price {
            return Err(format!("a program of {} bytes costs {price} lamports, and this pays {}", elf.len(), a.fee));
        }
        let address = address_of(&q.account);
        if deployed::is_reserved(&address) || chain.programs.deployed.iter().any(|p| p.0 == address) {
            return Err("that address is another program's".into());
        }
        if self.state.programs.contains_key(&address) {
            return Err(format!("this program is deployed already, at {}: call it there, or give another number for a second one", q.address_hex));
        }
        let new: usize = self.state.programs.iter().filter(|(k, _)| !env.deployed.contains_key(*k)).map(|(_, p)| p.elf.len()).sum();
        if new + elf.len() > MOST_IN_A_BATCH {
            return Err("the programs of this batch are as many as it takes: send this one again for the next".into());
        }
        let (auth, shown) = authority(a.auth_hex, a.signer_pubkey_hex)?;
        let mut legs = vec![leg(a.payer, a.payer_new_commitment, -signed(a.fee)?, (NATIVE, 0), auth)];
        let vk = deployed::vk();
        match a.at {
            None => {
                self.register(vk);
                let made = self.batch.create(vk, None, checked.name, a.number).map_err(why)?;
                if made != q.account {
                    return Err("another address than the program's".into());
                }
            }
            Some(r) => {
                if r.account == a.payer {
                    return Err("the address of a program does not pay for it: whatever it has stays there".into());
                }
                if vk_account(self.batch.ledger(), &r.account)?.floor.is_some() {
                    return Err("an account with a floor changes its key by what its floor asks".into());
                }
                legs.push(leg(r.account, checked.name, 0, (NATIVE, 0), authority(&r.auth_hex, None)?.0));
            }
        }
        self.run(&Transaction { salt: q.salt, legs, fee: a.fee, ..Transaction::default() }, shown.into_iter().collect())?;
        if let Some(r) = a.at {
            let by = Signature::from_bytes(&unhex("a signature", &r.key_auth_hex)?).ok_or("not a one-time signature")?;
            if !self.batch.may_change(&r.account, &vk, by.nonce) {
                return Err(TAKEN.into());
            }
            self.batch.change_key(r.account, vk, by).map_err(why)?;
        }
        Arc::make_mut(&mut self.state.programs).insert(address, Arc::new(Deployed { elf, checked }));
        serde_json::to_value(q).map_err(why)
    }
}
