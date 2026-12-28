// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury replaces its own verifier key in three proof-settled Step batches. The committee verifies the hiding proofs.
//! The L1 vault checks transparent proofs of the same transitions, admissions, owner signatures and payment circuits.
//!
//! The treasury is made under a floor ([`vault`](super::vault)): no update releases more than 20,000 lamports, and none of its
//! keys may be unable to pay. Its first circuit releases exactly 3,000 lamports. Its owner then gives it a circuit of four
//! payments of any amounts up to 5,000 each, on a `.zolean` proof of the Lean statement `VaultAdmits` about that circuit
//! (`PanZk.ZkLean.VaultFloor.Proofs.split_admitted`) and a signature under the present key; and the new key pays four people in
//! one update, which the old one cannot. Address, floor, balance and count stay.
//!
//! [`Candidates`] are the statements and their proofs: the two circuits, and two that must not get in, each with a genuine
//! proof of something weaker. [`Operator`] makes batches, good and bad: a batch's own proof says that an upgrade left a consent
//! and a floor to be shown, not that they hold, so a batch with a bad upgrade can be proved and is refused by whoever checks its
//! claims ([`Settled::verify`]). [`run`] is all of it against L1.

use dsig_solana_wire::ledger_run::Crossing;
use std::path::Path;
use std::time::{Duration, Instant};

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer as _, SigningKey};

use super::evidence::{Address, Exit, Proof, StepChain, VkDesc, World};
use super::step::claims::{ClaimBundle, consent_digest, key_of, vk_of};
use super::step::l1_claims::Wires;
use super::step::settle::Settled;
use super::step::{Auth, Batch, BatchZk, Ledger, Moves, Root, StepLeg, Transaction, home_of, short, tx_of, wide};
use super::vault::{self, FloorInterface, FloorRegistry, FloorSpec, VaultProof};
use super::{Deposit, Digest, VkAccount, solana_key};
use crate::floor_checker::FLOOR_PROFILE;
use crate::vk_refine::{CircuitDesc, Gate, VkError, Wire, Witness};
use crate::zklean::parse_zlpub;

/// A circuit, the statement about it and the statement's hiding proof.
#[derive(Clone)]
pub struct Candidate {
    pub floor: FloorSpec,
    pub circuit: CircuitDesc,
    /// The statement's public words.
    pub statement: Vec<u64>,
    pub cert: Vec<u8>,
    /// How long the proof took, when it was made here.
    pub proving: Option<Duration>,
}

pub struct Candidates {
    pub v1: Candidate,
    pub v2: Candidate,
    /// Goes one lamport over the treasury's floor. Admitted for the next larger one.
    pub over: Candidate,
    /// Accepts nothing. The statement proved is the one without liveness.
    pub dead: Candidate,
}

pub(super) fn read(dir: &Path, name: &str) -> Result<String, String> {
    let path = dir.join(name);
    std::fs::read_to_string(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/zklean-vaultfloor)", path.display()))
}

/// The interface of `VaultAdmits`, from the artifacts of `scripts/emit-all panzk/zklean-vaultfloor` in `dir`.
pub fn interface(dir: &Path) -> Result<FloorInterface, String> {
    FloorInterface::new(&read(dir, "zklean_vaultfloor.zlface")?, &read(dir, "zklean_vaultfloor.zlnames")?).map_err(|e| format!("{e:?}"))
}

/// The certificate of the statement `stem`, whose private Lean proof is in `dir`, kept in `kept` once made ([`crate::zolean::kept`]).
pub(super) fn certificate(dir: &Path, kept: Option<&Path>, env: &crate::zolean::HolographicEnv, stem: &str) -> Result<(Vec<u8>, Option<Duration>), String> {
    let seed = crate::fresh_zk_seed(b"solana-squared/self-upgrade/v1", [0; 32]).map_err(|e| format!("{e}"))?;
    crate::zolean::kept::certificate(kept, stem, &read(dir, &format!("{stem}.zlwit"))?, env, FLOOR_PROFILE, true, seed)
}

impl Candidates {
    /// Read the statements in `dir` and prove those with no certificate in `kept`.
    pub fn load(dir: &Path, kept: Option<&Path>) -> Result<Self, String> {
        let face = interface(dir)?;
        let of = |stem: &str| -> Result<Candidate, String> {
            let statement = parse_zlpub(&read(dir, &format!("{stem}.zlpub"))?).map_err(|e| format!("{e:?}"))?;
            let (floor, circuit) = face.claim_of_statement(&statement).map_err(|e| format!("{stem}: {e:?}"))?;
            let (cert, proving) = certificate(dir, kept, face.env(), stem)?;
            Ok(Candidate { floor, circuit, statement, cert, proving })
        };
        let (v1, v2, over) = (of("zklean_vaultfloor_fixed")?, of("zklean_vaultfloor_split")?, of("zklean_vaultfloor_over")?);
        let dead = {
            let stem = "zklean_vaultfloor_dead_weak";
            let weak = crate::floor_checker::ZkLeanFace::parse(&read(dir, "zklean_vaultfloor_weak.zlface")?).map_err(|e| format!("{e:?}"))?;
            let env = weak.holographic_env(&Default::default()).map_err(|e| format!("{e:?}"))?;
            let (cert, proving) = certificate(dir, kept, &env, stem)?;
            let statement = parse_zlpub(&read(dir, &format!("{stem}.zlpub"))?).map_err(|e| format!("{e:?}"))?;
            // `1 + 0 = 0`.
            let circuit = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] };
            Candidate { floor: v1.floor, circuit, statement, cert, proving }
        };
        Ok(Candidates { v1, v2, over, dead })
    }
}

/// The assignment of a circuit of payments: row `j` pays `payouts[j]`, a row with none pays nothing.
fn payments(circuit: &CircuitDesc, before: u64, payouts: &[u64]) -> Result<Witness, VkError> {
    let Some(Gate::Mul(Wire::Lit(u), Wire::Lit(s), _)) = circuit.gates.first() else { return Err(VkError::WitnessShape) };
    let most = u * s;
    if payouts.len() as u64 > circuit.rows || payouts.iter().any(|p| *p > most) {
        return Err(VkError::WitnessShape);
    }
    let pay = |j: u64| payouts.get(j as usize).copied().unwrap_or(0);
    let pins = std::iter::once(before).chain((0..circuit.rows).scan(before, |at, j| {
        *at += pay(j);
        Some(*at)
    }));
    circuit.assign(pins.collect(), |j, i| [most, pay(j), most - pay(j)][i as usize])
}

/// A treasury as its owner holds it.
pub struct Treasury {
    pub address: Address,
    pub floor: Digest,
    pub owner: SigningKey,
    pub circuit: CircuitDesc,
    pub released: u64,
}

impl Treasury {
    pub fn desc_of(&self, circuit: &CircuitDesc) -> VkDesc {
        VkDesc::Vault { floor: self.floor, circuit: circuit.digest(), owner: self.owner.verifying_key().to_bytes() }
    }

    pub fn desc(&self) -> VkDesc {
        self.desc_of(&self.circuit)
    }

    /// The address of a treasury that `owner` makes with `circuit` for `floor`.
    pub fn home(floor: &Digest, circuit: &CircuitDesc, owner: &SigningKey) -> Address {
        let desc = VkDesc::Vault { floor: *floor, circuit: circuit.digest(), owner: owner.verifying_key().to_bytes() };
        wide(&home_of(&vk_of(&desc), Some(&short(floor)), &short(&vault::commitment(0)), 0))[..32].try_into().expect("32 bytes")
    }

    /// The wires of an update that pays `payouts`. An error when the circuit has none.
    pub fn witness(&self, payouts: &[u64]) -> Result<Witness, VkError> {
        let after = self.released + payouts.iter().sum::<u64>();
        if self.circuit.rows == 1 { self.circuit.solve(self.released, after) } else { payments(&self.circuit, self.released, payouts) }
    }
}

/// A batch being made, the proof of each claim it leaves beside it.
pub struct Draft {
    batch: Batch,
    pre: Ledger,
    inst: Root,
    proofs: Vec<Proof>,
    /// The wires of the treasury's updates, for L1 to evaluate the circuit on.
    wires: Wires,
    deposits: Vec<Deposit>,
    exits: Vec<Exit>,
}

impl Draft {
    pub fn tick(&mut self) {
        self.batch.tick();
    }

    /// Take in the deposits L1 has recorded.
    pub fn deposits(&mut self, queue: Vec<Deposit>) -> Result<(), String> {
        for d in queue {
            self.batch.deposit(short(&d.to), d.amount).map_err(|e| format!("{e:?}"))?;
            self.deposits.push(d);
        }
        Ok(())
    }

    /// Make the treasury's account, under its first key `c`.
    pub fn create(&mut self, t: &Treasury, c: &Candidate) -> Result<(), String> {
        let vk = vk_of(&t.desc());
        self.batch.register(vk).map_err(|e| format!("{e:?}"))?;
        self.batch.create(vk, Some(short(&t.floor)), short(&vault::commitment(0)), 0).map_err(|e| format!("{e:?}"))?;
        self.proofs.push(Proof::Floor { desc: t.desc(), admission: Some((c.statement.clone(), c.cert.clone())) });
        Ok(())
    }

    /// Pay `to` out of the treasury to addresses on L1, in one update of it. `Err` when its circuit has no such update.
    pub fn pay(&mut self, t: &mut Treasury, to: &[(Address, u64)]) -> Result<(), String> {
        let amounts: Vec<u64> = to.iter().map(|p| p.1).collect();
        let w = t.witness(&amounts).map_err(|e| format!("the key's circuit has no such update: {e:?}"))?;
        let (total, key) = (amounts.iter().sum::<u64>(), key_of(&t.address));
        let (after, moves) = (t.released + total, Moves::lamports(-(total as i64)));
        // The account's nonce tells apart two equal payments.
        let salt = [self.account(t).ok_or("no treasury")?.nonce, 0, 0, 0];
        let exits: Vec<Crossing> = to.iter().map(|(k, n)| Crossing::value(key_of(k), *n)).collect();
        let commitment = short(&vault::commitment(after));
        // The transaction's digest names the exits, so the owner's signature is on who is paid what.
        let usage = self.batch.leg_digest(&tx_of(&salt, &exits, std::iter::once(key)), &key, &commitment, &moves).ok_or("no treasury")?;
        let seed = crate::fresh_zk_seed(b"solana-squared/self-upgrade/v1", [0; 32]).map_err(|e| format!("{e}"))?;
        let proof = VaultProof::prove(&t.floor, &t.circuit, &t.owner, t.released, after, &w, &wide(&usage), seed).map_err(|e| format!("{e:?}"))?;
        let legs = vec![StepLeg { key, commitment, moves, auth: Auth::Claimed }];
        self.batch.transaction(&Transaction { salt, legs, exits, ..Transaction::default() }).map_err(|e| format!("{e:?}"))?;
        self.wires.insert(self.proofs.len(), w);
        self.proofs.push(proof);
        self.exits.extend(to.iter().map(|(k, n)| Exit::pay(*k, *n)));
        t.released = after;
        Ok(())
    }

    /// Give the treasury the key `next`: `consent` is by `signer`, and `admission` what is shown for the floor.
    pub fn upgrade(&mut self, t: &Treasury, next: &VkDesc, signer: &SigningKey, admission: Option<(Vec<u64>, Vec<u8>)>) -> Result<(), String> {
        let (key, vk) = (key_of(&t.address), vk_of(next));
        let nonce = self.account(t).ok_or("no treasury")?.nonce;
        self.batch.register(vk).map_err(|e| format!("{e:?}"))?;
        self.batch.upgrade(key, vk, Auth::Claimed).map_err(|e| format!("{e:?}"))?;
        let signature = signer.sign(&consent_digest(&self.inst, &key, &vk, nonce)).to_bytes();
        self.proofs.push(Proof::Signed { desc: t.desc(), signature });
        self.proofs.push(Proof::Floor { desc: next.clone(), admission });
        Ok(())
    }

    pub fn account(&self, t: &Treasury) -> Option<VkAccount> {
        self.batch.ledger().get(&key_of(&t.address))?.as_vk().cloned()
    }

    /// The batch itself, for whoever proves it for L1, and what shows its claims.
    pub fn for_l1(self) -> (Batch, Vec<Proof>, Wires, Vec<Exit>) {
        (self.batch, self.proofs, self.wires, self.exits)
    }

    /// Prove the batch.
    pub fn prove(self, profile: BinZkProfile) -> Result<Proved, String> {
        let data = self.batch.published();
        let seed = crate::fresh_zk_seed(b"solana-squared/self-upgrade/v1", [0; 32]).map_err(|e| format!("{e}"))?;
        let t = Instant::now();
        let (batch, after) = self.batch.prove(profile, seed).map_err(|e| format!("{e:?}"))?;
        Ok(Proved { batch, pre: self.pre, after, proofs: self.proofs, deposits: self.deposits, exits: self.exits, data, took: t.elapsed() })
    }
}

/// A batch with its proof, before there is a header for it.
#[derive(Clone)]
pub struct Proved {
    pub batch: BatchZk,
    pub pre: Ledger,
    pub after: Ledger,
    pub proofs: Vec<Proof>,
    pub deposits: Vec<Deposit>,
    pub exits: Vec<Exit>,
    pub data: Vec<u8>,
    pub took: Duration,
}

impl Proved {
    /// The batch as the committee and L1 take it, for the vault at `at`.
    pub fn settled(&self, at: &super::batch::Place) -> Result<Settled, String> {
        let claims = ClaimBundle { proofs: self.proofs.clone(), pq: None };
        Settled::new(at, self.pre.inbox, &self.pre.commitment(), self.batch.clone(), claims, self.deposits.clone(), self.exits.clone(), self.data.clone()).map_err(|e| format!("{e:?}"))
    }
}

/// The operator of a vault's step ledger.
pub struct Operator {
    pub of: StepChain,
    pub ledger: Ledger,
}

impl Operator {
    pub fn new(vault: &Address, profile: BinZkProfile) -> Self {
        Operator { of: StepChain { id: solana_key(vault), profile, solana: None, floors: None }, ledger: Ledger::default() }
    }

    pub fn draft(&self) -> Draft {
        let inst = self.of.instance();
        let batch = Batch::new(inst, &self.ledger);
        Draft { batch, pre: self.ledger.clone(), inst, proofs: Vec::new(), wires: Wires::new(), deposits: Vec::new(), exits: Vec::new() }
    }
}

/// What a receiver of this ledger's batches holds: the interface of the floor's statement, and nothing admitted yet.
pub fn receiver(dir: &Path) -> Result<World, String> {
    let floors = Some(std::cell::RefCell::new(FloorRegistry::new(interface(dir)?)));
    Ok(World { floors, ..World::default() })
}

#[cfg(feature = "devnet")]
pub use live::*;

#[cfg(feature = "devnet")]
mod live {
    use super::super::Account;
    use super::super::devnet::{Devnet, prove_step};
    use super::super::step::{l1::{L1Proof, Opening1, Programs}, l1_claims::{self, Show}, l1_floor};
    use crate::sem_vm::SemVmBinPcsProof;
    use crate::zklean::ZkLeanTables;
    use crate::zolean::{ZoleanWitness, kept, zklean_semvm_program};
    use super::super::step::settle::{LightProof, light_verify};
    use super::*;

    /// What the treasury is given on L1.
    pub const FUNDED: u64 = 1_000_000;

    /// One thing that was tried and refused: what, by whom, and why.
    #[derive(Clone, Debug)]
    pub struct Refusal {
        pub what: &'static str,
        pub by: &'static str,
        pub why: String,
    }

    /// What happened to one batch.
    #[derive(Clone, Debug)]
    pub struct Step {
        pub what: &'static str,
        pub actions: u64,
        pub claims: usize,
        pub proof_bytes: usize,
        pub proved: Duration,
        /// One committee member's whole check.
        pub checked: Duration,
        /// L1 batch verifier, flows, individual claims and final check, excluding uploads and admissions.
        pub check_units: u64,
        pub settle_units: u64,
        /// The treasury after it.
        pub treasury: VkAccount,
        pub released: u64,
        /// What each payment left its recipient with on L1, above what it had.
        pub paid: Vec<(Address, u64)>,
    }

    /// The whole run, for a caller to print or to check.
    #[derive(Clone, Debug)]
    pub struct Report {
        pub floor: FloorSpec,
        pub floor_digest: Digest,
        /// The keys, first and second.
        pub keys: [Digest; 2],
        pub steps: Vec<Step>,
        pub refusals: Vec<Refusal>,
        /// The light client's check, and the bytes of its samples and its opening.
        pub light: (Duration, usize, usize),
        /// The state L1 holds at the end, and the operator's.
        pub l1_state: Digest,
        pub l2_state: Digest,
    }

    // Reuse only a proof of the current execution, checked under the current book.
    fn admit(dir: &Path, cache: Option<&Path>, iface: &FloorInterface, stem: &str) -> Result<L1Proof, String> {
        let tables = ZkLeanTables::parse(&read(dir, &format!("{stem}.zlwit"))?).map_err(|e| format!("{e:?}"))?;
        let env = iface.env();
        let wit = ZoleanWitness::from_zlwit_in_env(&tables, env, &Default::default()).map_err(|e| format!("{e:?}"))?;
        let (exec, _) = wit.execute(env).map_err(|e| format!("{e:?}"))?;
        let statement = exec.statement;
        let program = zklean_semvm_program();
        let decode = |bytes: &[u8]| {
            let proof = L1Proof {
                program, statement: statement.clone(), opening: Opening1::COMMON,
                proof: SemVmBinPcsProof::decode(bytes)?,
            };
            proof.verify().ok().map(|()| proof)
        };
        let of = [&statement.settled_root.map(u64::to_le_bytes).concat()[..], &statement.fuel_out.to_le_bytes(), program.book_digest()];
        kept::kept(cache, (stem, "l1"), &of, decode, || {
            let seed = crate::fresh_zk_seed(b"solana-squared/self-upgrade/floor", [0; 32]).map_err(|e| e.to_string())?;
            Ok(l1_floor::prove(env, &wit, Opening1::COMMON, seed)?.proof.to_bytes())
        }).map(|(p, _)| p)
    }

    struct Prepared {
        local: Proved,
        proof: L1Proof,
        programs: Programs,
        wires: Wires,
    }

    /// Both the committee and the vault check the same draft.
    fn prepare(dir: &Path, profile: BinZkProfile, draft: Draft) -> Result<Prepared, String> {
        let (proof, programs, after) = prove_step(dir, "claims", draft.batch.clone())?;
        let wires = draft.wires.clone();
        let local = draft.prove(profile)?;
        if after.commitment() != local.after.commitment() {
            return Err("committee and vault derived different ledgers".into());
        }
        Ok(Prepared { local, proof, programs, wires })
    }

    struct Live<'a> {
        l1: Devnet,
        op: Operator,
        /// The committee's own receiver, which starts with no circuit admitted.
        committee: World,
        batch_key: [u8; 32],
        // Only these two public admissions have been checked on this vault.
        admissions: [((Digest, Digest), Address); 2],
        say: &'a mut dyn FnMut(&str),
        steps: Vec<Step>,
        refusals: Vec<Refusal>,
        last: Option<(Settled, super::super::operator::Certificate)>,
    }

    impl Live<'_> {
        fn say(&mut self, s: String) {
            (self.say)(&s);
        }

        /// The committee checks the batch, three of four sign, L1 settles it and everybody it pays is paid.
        fn settle(&mut self, what: &'static str, t: &Treasury, prepared: Prepared) -> Result<(), String> {
            let Prepared { local: p, proof, programs, wires } = prepared;
            let at = self.l1.place();
            let s = p.settled(&at)?;
            let clock = Instant::now();
            s.verify(&self.committee, &self.op.of, &at, self.l1.inbox(), &self.l1.state())?;
            let checked = clock.elapsed();
            let cert = self.l1.certificate(&s.header, &[0, 1, 2]);
            let script = l1_claims::script(&self.committee, &self.op.of, &s.batch.claims, &p.proofs, &wires)?;
            let opening = l1_claims::opening(&self.committee, &self.op.of, &script)?;
            let deposits = super::super::step::settle::crossings(&p.deposits).map_err(|e| format!("{e:?}"))?;
            let exits: Vec<_> = p.exits.iter().map(Exit::crossing).collect();
            let (check, spent) = self.l1.check_proof(&proof, &programs)?;
            let mut units = spent.units + self.l1.flows(&check, &deposits, &exits)?;
            let before = self.l1.frontier();
            let absent = dsig_solana_wire::semvm::machine::Refused::Claims as u32;
            match self.l1.settle_check(&check, &[self.batch_key], None) {
                Err(e) if e == format!("InstructionError(0, Custom({absent}))") => {}
                other => return Err(format!("expected missing-claims refusal, got {other:?}")),
            }
            let claims = self.l1.open_claims(&opening, &script)?;
            for item in &script.shows {
                let admission = match item {
                    Show::Admitted { floor, circuit, .. } => {
                        let at = self.admissions.iter().position(|(pair, _)| pair == &(*floor, *circuit))
                            .ok_or("missing checked floor admission")?;
                        // A real certificate under the same key for the other circuit.
                        let wrong = self.l1.open_claims(&opening, &script)?;
                        let denied = dsig_solana_wire::claim_run::Refused::Floor as u32;
                        match self.l1.show(&wrong, item, Some(self.admissions[1 - at].1)) {
                            Err(e) if e.ends_with(&format!(", Custom({denied}))")) => {}
                            _ => return Err("expected wrong-circuit refusal on L1".into()),
                        }
                        Some(self.admissions[at].1)
                    }
                    Show::Call { .. } => None,
                    _ => return Err("unexpected treasury claim".into()),
                };
                units += self.l1.show(&claims, item, admission)?.units;
            }
            units += self.l1.settle_check(&check, &[self.batch_key], Some(claims))?;
            // The proof is complete here. Change only the quorum.
            let one = self.l1.certificate(&s.header, &[3]);
            match self.l1.settle(&s.header, &one, true, Some(check)) {
                Err(e) if e == "InstructionError(1, MissingRequiredSignature)" => {}
                other => return Err(format!("expected quorum refusal, got {other:?}")),
            }
            if self.l1.frontier() != before {
                return Err("the vault moved on a refused batch".into());
            }
            let settle_units = self.l1.settle(&s.header, &cert, true, Some(check))?;
            if self.l1.frontier() != (before.0 + 1, p.after.inbox, p.after.commitment()) {
                return Err("L1 did not install the checked state".into());
            }
            self.op.ledger = p.after.clone();
            let mut paid = Vec::new();
            for (i, e) in s.exits.iter().enumerate() {
                let (received, _) = self.l1.claim_payment(&s.header, &s.exits, i)?;
                paid.push((e.recipient, received));
            }
            let treasury = p.after.get(&key_of(&t.address)).and_then(Account::as_vk).ok_or("no treasury")?.clone();
            let step = Step {
                what,
                actions: s.batch.acts,
                claims: s.batch.claims.len(),
                proof_bytes: s.batch.proof.byte_len(),
                proved: p.took,
                checked,
                check_units: units,
                settle_units,
                treasury,
                released: t.released,
                paid,
            };
            self.say(format!(
                "  {} actions, {} B committee proof ({:.2?}), {} claims, member check {:.2?}, L1 checks {} CU, settlement {} CU",
                step.actions, step.proof_bytes, step.proved, step.claims, step.checked, step.check_units, step.settle_units
            ));
            for (k, n) in &step.paid {
                self.say(format!("  L1 paid {n} lamports to {}", hex(&k[..4])));
            }
            self.steps.push(step);
            self.last = Some((s, cert));
            Ok(())
        }

        fn refused(&mut self, what: &'static str, by: &'static str, r: Result<(), String>) -> Result<(), String> {
            let why = r.err().ok_or_else(|| format!("accepted: {what}"))?;
            self.say(format!("  refused by {by}: {what}\n      {why}"));
            self.refusals.push(Refusal { what, by, why });
            Ok(())
        }

        /// Even a proved batch needs valid evidence of the claims it leaves.
        fn attack(&mut self, what: &'static str, p: &Proved) -> Result<(), String> {
            let at = self.l1.place();
            let s = p.settled(&at)?;
            let r = s.verify(&self.committee, &self.op.of, &at, self.l1.inbox(), &self.l1.state());
            self.refused(what, "the committee", r)?;
            // Even unanimity cannot substitute for the missing proof account.
            let cert = self.l1.certificate(&s.header, &[0, 1, 2, 3]);
            let before = self.l1.frontier();
            match self.l1.settle(&s.header, &cert, true, None) {
                Err(e) if e == "InstructionError(1, InvalidInstructionData)" => {}
                other => return Err(format!("expected a missing proof account for {what}, got {other:?}")),
            }
            if self.l1.frontier() != before {
                return Err(format!("a certificate alone changed L1 for {what}"));
            }
            Ok(())
        }
    }

    pub fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    /// Run the demonstration against the L1 program `so`, with the artifacts in `dir`. `say` gets each line as it happens.
    pub fn run(so: &[u8], dir: &Path, c: &Candidates, say: &mut dyn FnMut(&str)) -> Result<Report, String> {
        run_kept(so, dir, c, None, say)
    }

    /// Keep validated L1 admission proofs alongside the committee certificates.
    pub fn run_kept(so: &[u8], dir: &Path, c: &Candidates, cache: Option<&Path>, say: &mut dyn FnMut(&str)) -> Result<Report, String> {
        let profile = BinZkProfile::Standard128;
        let iface = interface(dir)?;
        let floor = iface.floor_digest(&c.v1.floor);
        let programs = Programs::read(&dir.join("sem_vm/solana_squared_l1"), l1_floor::ROOM)?;
        let fixed = admit(dir, cache, &iface, "zklean_vaultfloor_fixed")?;
        let split = admit(dir, cache, &iface, "zklean_vaultfloor_split")?;
        let key = fixed.key(&programs).map_err(|e| format!("{e:?}"))?;
        if split.key(&programs).map_err(|e| format!("{e:?}"))? != key {
            return Err("the admission proofs have different verifier keys".into());
        }
        let checker = Devnet::key_digest(&key);
        let mut committee = receiver(dir)?;
        let mut op = Operator::new(&Devnet::vault_address(), profile);
        op.of.floors = Some(committee.add_checker(iface.checker(&checker)));
        let owner = SigningKey::from_bytes(&[0x0A; 32]);
        let thief = SigningKey::from_bytes(&[0x7F; 32]);
        let mut t = Treasury { address: Treasury::home(&floor, &c.v1.circuit, &owner), floor, owner, circuit: c.v1.circuit.clone(), released: 0 };
        let people: [Address; 5] = [0xA1, 0xA2, 0xA3, 0xA4, 0xA5].map(|n| [n; 32]);
        let mut d = op.draft();
        d.create(&t, &c.v1)?;
        d.deposits(vec![Deposit::value(FUNDED, solana_key(&t.address))])?;
        let mixed = [(people[1], 5_000), (people[2], 1_234), (people[3], 4_321), (people[4], 2_500)];
        let mix = d.pay(&mut t, &mixed);
        let other = d.pay(&mut t, &[(people[0], 3_001)]);
        d.pay(&mut t, &[(people[0], 3_000)])?;
        let first = prepare(dir, profile, d)?;
        let key = first.proof.key(&first.programs).map_err(|e| format!("{e:?}"))?;
        let batch_key = Devnet::key_digest(&key);
        let mut l1 = Devnet::open_step(so, &op.of, &op.ledger, &key)?;
        for k in &people {
            l1.airdrop(k, 1_000_000)?;
        }
        l1.deposit(FUNDED, &t.address)?;
        if l1.queue() != first.local.deposits {
            return Err("funding differs from the deposit proved for the first batch".into());
        }
        let admissions = [
            ((floor, c.v1.circuit.digest()), l1.check_proof(&fixed, &programs)?.0),
            ((floor, c.v2.circuit.digest()), l1.check_proof(&split, &programs)?.0),
        ];
        let mut live = Live { l1, op, committee, batch_key, admissions, say, steps: Vec::new(), refusals: Vec::new(), last: None };
        live.say(format!("floor {} permits at most {} lamports per update", hex(&floor[..8]), c.v1.floor.cap()));
        live.refused("four payments of different amounts under v1", "v1's circuit", mix)?;
        live.refused("3,001 lamports under v1", "v1's circuit", other)?;
        live.settle("create, fund, pay under v1", &t, first)?;
        let v1 = t.desc();

        live.say("the upgrades that must not happen".into());
        let shown = |c: &Candidate| Some((c.statement.clone(), c.cert.clone()));
        let next = |circuit: &CircuitDesc| t.desc_of(circuit);
        let bad = |live: &Live<'_>, vk: &VkDesc, by: &SigningKey, admission| {
            let mut d = live.op.draft();
            d.upgrade(&t, vk, by, admission)?;
            d.prove(profile)
        };
        // One lamport over, with the best proof there is for it: a genuine one, of the next larger floor.
        let lax = VkDesc::Vault { floor: iface.floor_digest(&c.over.floor), circuit: c.over.circuit.digest(), owner: t.owner.verifying_key().to_bytes() };
        let p = bad(&live, &lax, &t.owner, shown(&c.over))?;
        live.attack("a circuit that pays one lamport over the floor, with a genuine proof for a larger floor", &p)?;
        let p = bad(&live, &next(&c.over.circuit), &t.owner, shown(&c.v2))?;
        live.attack("the same circuit named for this floor, with v2's proof", &p)?;
        // A circuit that never pays, with a genuine proof that it is safe.
        let p = bad(&live, &next(&c.dead.circuit), &t.owner, shown(&c.dead))?;
        live.attack("a circuit that accepts nothing, with a genuine proof that it is safe", &p)?;
        // The good circuit: a changed bit of its proof, no proof, and a thief's consent. One batch, whose own proof is good.
        let good = bad(&live, &next(&c.v2.circuit), &t.owner, shown(&c.v2))?;
        let with = |i: usize, f: Proof| {
            let mut p = good.clone();
            p.proofs[i] = f;
            p
        };
        let mut bent = c.v2.cert.clone();
        let mid = bent.len() / 2;
        bent[mid] ^= 1;
        let floor_proof = |cert| Proof::Floor { desc: next(&c.v2.circuit), admission: Some((c.v2.statement.clone(), cert)) };
        live.committee = receiver(dir)?;
        live.committee.add_checker(iface.checker(&checker));
        live.attack("v2 with one bit of its proof changed", &with(1, floor_proof(bent)))?;
        live.attack("v2 with no proof", &with(1, Proof::Floor { desc: next(&c.v2.circuit), admission: None }))?;
        let vk = vk_of(&next(&c.v2.circuit));
        let forged = thief.sign(&consent_digest(&live.op.of.instance(), &key_of(&t.address), &vk, good.pre.get(&key_of(&t.address)).and_then(Account::as_vk).ok_or("no treasury")?.nonce));
        live.attack("v2 with its genuine proof and a thief's consent", &with(0, Proof::Signed { desc: t.desc(), signature: forged.to_bytes() }))?;

        live.say("batch 2: the owner consents, the proof is shown, and the key is replaced".into());
        let mut d = live.op.draft();
        d.upgrade(&t, &next(&c.v2.circuit), &t.owner, shown(&c.v2))?;
        live.settle("upgrade to v2", &t, prepare(dir, profile, d)?)?;
        t.circuit = c.v2.circuit.clone();

        live.say("batch 3: v2 pays four people in one update".into());
        // The old key is no key any more.
        let mut d = live.op.draft();
        let mut old = Treasury { address: t.address, floor, owner: t.owner.clone(), circuit: c.v1.circuit.clone(), released: t.released };
        d.pay(&mut old, &[(people[0], 3_000)])?;
        let p = d.prove(profile)?;
        live.attack("a payment under v1 after the upgrade", &p)?;
        let mut d = live.op.draft();
        d.pay(&mut t, &mixed)?;
        live.settle("four payments under v2", &t, prepare(dir, profile, d)?)?;

        // A light client that trusts the first committee.
        let (s, cert) = live.last.take().ok_or("no batch")?;
        let key = key_of(&t.address);
        let account = live.op.ledger.get(&key).ok_or("no treasury")?.clone();
        let proof = LightProof { walk: Vec::new(), header: s.header, cert, availability: s.availability.clone(), opening: live.op.ledger.open(&key) };
        let mut took = Duration::MAX;
        for _ in 0..5 {
            let clock = Instant::now();
            light_verify(live.l1.roster(), &proof, &key, &account).map_err(|e| format!("{e:?}"))?;
            took = took.min(clock.elapsed());
        }
        let mut lie = account.as_vk().ok_or("no treasury")?.clone();
        lie.vk = v1.digest();
        let r = light_verify(live.l1.roster(), &proof, &key, &Account::Vk(lie)).map_err(|e| format!("{e:?}"));
        live.refused("the treasury shown under its old key", "a light client", r)?;
        let light = (took, proof.availability.sample.byte_len(), proof.opening.byte_len());
        live.say(format!("light client: {:.2?}, a 144 B commitment, {} B of samples, {} B of path", light.0, light.1, light.2));
        Ok(Report {
            floor: c.v1.floor,
            floor_digest: floor,
            keys: [wide(&vk_of(&v1)), wide(&vk_of(&t.desc()))],
            steps: live.steps,
            refusals: live.refusals,
            light,
            l1_state: live.l1.state(),
            l2_state: live.op.ledger.commitment(),
        })
    }
}
