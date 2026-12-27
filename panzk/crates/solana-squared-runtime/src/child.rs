// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ledgers that settle in this one, as this one settles on Solana: an account goes down into one, lives there under the same programs, and comes back
//! (Lean `PanZk.Zkvm.AccountHomes`).
//!
//! A child is an account here, under the key of its configuration ([`Child`]). Its commitment is the child's state, and its lamports are what the child holds.
//! A batch of it settles by one transaction here ([`crate::wire::MempoolAction::SettleChild`]): a Solana message for this ledger that says what goes down and what comes up, the
//! child's own messages, and one proof of the batch.
//!
//! **Nobody operates a child.** The transaction has the proof, and whether it settles is asked of the proof alone. So whoever has the child's state can make its next batch. Every node
//! here has it ([`Kept`]): it does the child's messages itself, and what it comes to has to be the state that the proof is of. When whoever collected a child's messages is gone, the holder
//! of an account there signs the way home, and anybody makes the batch of it from the state a node here gives (`GET /child/<number>`).
//!
//! **While an account is below** its place here is a shell of [`BELOW`](dsig_solana_wire::crossing::BELOW), with the number of its departure from Solana: no program moves it, and nothing else is made there.

use std::collections::BTreeMap;

use dsig_solana_wire::crossing::marked;
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing, VALUE};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::SYSTEM_PROGRAM_ID;
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, Proof, StepChain, VkDesc, bridged_with, ledger_accounts, message_accounts};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, key_of, solana_run, vk_of};
use panzk_zkvm::solana_squared::step::{Batch, BatchZk, Ledger, Root, home_of, narrow, wide};
use panzk_zkvm::solana_squared::{Account, Digest, NATIVE, net};
use serde_json::{Value, json};

use crate::book::{Env, Held, address_of, dec, unhex, why};
use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter, SignedMessage, write_batch_zk};

/// Children of one ledger, at most.
pub const MOST: u32 = 4;

type Address = [u8; 32];

/// The child whose account here is number `n` of its key. The key names the code, which is the programs of this ledger, and the account says which child of that code it is.
#[derive(Clone, Debug)]
pub struct Child {
    /// What a holder signs for the child names it and no other.
    pub chain: Chain,
    pub of: StepChain,
    pub code: Digest,
    pub vk: Root,
    /// Its account above.
    pub key: Root,
}

impl Env {
    fn child_key(&self, n: u32) -> Result<(Digest, Root, Root), String> {
        let above = self.solana.as_ref().ok_or("a ledger that runs no Solana programs has no children")?;
        if n >= MOST {
            return Err(format!("a ledger has {MOST} children at most"));
        }
        let code = StepChain { id: self.of.id, profile: above.profile, solana: Some(above.digest()), floors: None }.code(&self.world).ok_or("programs that this node does not know")?;
        let vk = vk_of(&VkDesc::Step(code));
        Ok((code, vk, home_of(&vk, None, &Kept::new().ledger.root(), u64::from(n))))
    }

    /// The child `n` of this ledger.
    pub fn child(&self, n: u32) -> Result<Child, String> {
        let ((code, vk, key), above) = (self.child_key(n)?, self.solana.as_ref().ok_or("no programs")?);
        let id = self.of.child_id(&wide(&key));
        let chain = Chain { id, ..above.clone() };
        let of = StepChain { id, profile: chain.profile, solana: Some(chain.digest()), floors: None };
        Ok(Child { chain, of, code, vk, key })
    }

    /// Know the child whose account is `key`, if it is one of this ledger's.
    pub(crate) fn know_child(&mut self, key: &Root) {
        if let Some(c) = (0..MOST).find(|n| self.child_key(*n).is_ok_and(|k| k.2 == *key)).and_then(|n| self.child(n).ok())
            && !self.world.steps.contains_key(&c.of.digest())
        {
            self.world.add(c.chain);
            self.world.add_step(c.of);
        }
    }
}

/// All that a child is after its last batch.
#[derive(Clone, Debug)]
pub struct Kept {
    pub batches: u64,
    pub ledger: Ledger,
    /// The accounts that came down and are there.
    pub svm: BTreeMap<Address, Held>,
}

/// An account that goes down: its program and its data, which the message above has a digest of.
pub type Brought = (Address, Vec<u8>);

/// A child's batch before its proof.
pub struct Next {
    pub batch: Batch,
    /// What shows its messages, to whoever does them again.
    pub proofs: Vec<Proof>,
    pub after: Kept,
    /// The accounts that go up.
    pub gone: BTreeMap<Address, Brought>,
    /// Lamports that the child has more of, or less.
    pub gained: i128,
}

impl Default for Kept {
    fn default() -> Self {
        Self::new()
    }
}

impl Kept {
    pub fn new() -> Self {
        Kept { batches: 0, ledger: Ledger::genesis(vec![], &[]).expect("a ledger of nothing"), svm: BTreeMap::new() }
    }

    /// The account at `k`, `None` where nothing is.
    pub fn image(&self, ledger: &Ledger, k: &Address) -> Result<Option<AccountInfoSnapshot>, String> {
        let of = |lamports, owner, data| Some(AccountInfoSnapshot { pubkey: *k, lamports, owner, executable: false, data });
        match ledger.get(&key_of(k)) {
            None => Ok(None),
            Some(Account::Svm { lamports, token: None, .. }) => {
                Ok(self.svm.get(k).map_or_else(|| of(*lamports, SYSTEM_PROGRAM_ID, vec![]), |h| of(*lamports, h.owner, h.data.clone())))
            }
            Some(_) => Err("an account that no message moves in a child".into()),
        }
    }

    /// Do the messages `calls` of `c`, in the state that `batch` is in.
    fn run(&mut self, c: &Child, batch: &mut Batch, call: &SignedMessage) -> Result<(Proof, BTreeMap<Address, Brought>), String> {
        let (message, signatures) = call.read()?;
        // Whoever checks the batch asks this again. A collector that did not would put into it what never settles.
        if !c.chain.names(&message) {
            return Err("a message for another ledger".into());
        }
        let signers = message_accounts(&message)?;
        if signatures.len() != usize::from(message[0]) || !signers.iter().zip(&signatures).all(|(k, s)| signed_by(k, &message, s)) {
            return Err("a signature of the message".into());
        }
        let (mut before, mut aside) = (Vec::new(), Aside::default());
        for k in ledger_accounts(&c.chain, &message, &[])? {
            before.extend(self.image(batch.ledger(), &k)?);
            aside.marks.extend(self.svm.get(&k).map(|h| (k, h.mark)));
        }
        let (t, proof, did) = solana_run(&c.chain, message, signatures, before, &aside, vec![])?;
        batch.transaction(&t).map_err(why)?;
        for a in did.after {
            match did.marks.get(&a.pubkey) {
                Some(mark) => drop(self.svm.insert(a.pubkey, Held { owner: a.owner, data: a.data, mark: *mark })),
                None if a.owner == SYSTEM_PROGRAM_ID && a.data.is_empty() => drop(self.svm.remove(&a.pubkey)),
                None => return Err("an account with data that did not come down".into()),
            }
        }
        Ok((proof, did.gone.into_iter().map(|(_, a)| (a.pubkey, (a.owner, a.data))).collect()))
    }

    /// The batch of `c` that settles by the message `above`: what that sends down arrives, then `calls` run, and what leaves is what that takes up. `arrivals` are the accounts
    /// among the first, in their order, and `mark` says under what number each came down from Solana.
    pub fn next(&self, c: &Child, above: &[u8], arrivals: &[Brought], calls: &[SignedMessage], mark: impl Fn(&Address) -> Option<u64>) -> Result<Next, String> {
        let (deposits, paid) = bridged_with(above, &address_of(&c.key))?;
        let (mut batch, mut after, mut arrivals) = (Batch::new(c.of.instance(), &self.ledger), self.clone(), arrivals.iter());
        let mut gained = 0i128;
        for d in &deposits {
            let (to, back) = (narrow(&d.to).ok_or("a deposit to no key")?, key_of(&d.back));
            gained += i128::from(d.amount);
            match d.kind {
                VALUE => batch.deposit_back(to, d.amount, back).map_err(why)?,
                ACCOUNT => {
                    let (k, (owner, data)) = (address_of(&to), arrivals.next().ok_or("an account that goes down without its data")?);
                    let mark = mark(&k).ok_or("an account that never came down from Solana")?;
                    if marked(mark, owner, data) != d.what {
                        return Err("other data than the account's that goes down".into());
                    }
                    // Where something is, nothing arrives: the message is refused above, and the account stays there.
                    batch.arrive(to, d.amount, back, d.what).map_err(|e| format!("its place below is taken: {e:?}"))?;
                    after.svm.insert(k, Held { owner: *owner, data: data.clone(), mark });
                }
                _ => return Err("a call by the queue of a child, which takes messages by itself".into()),
            }
        }
        if arrivals.next().is_some() {
            return Err("the data of an account that does not go down".into());
        }
        let (mut proofs, mut gone) = (Vec::new(), BTreeMap::new());
        for (i, call) in calls.iter().enumerate() {
            let (p, left) = after.run(c, &mut batch, call).map_err(|e| format!("message {i} below: {e}"))?;
            proofs.push(p);
            gone.extend(left);
        }
        let up: Vec<Crossing> = paid.iter().map(|x| x.crossing()).collect();
        if batch.exits() != up {
            return Err("what leaves the child is not what the message above takes up".into());
        }
        gained -= paid.iter().map(|x| i128::from(x.amount)).sum::<i128>();
        (after.ledger, after.batches) = (batch.ledger().clone(), self.batches + 1);
        Ok(Next { batch, proofs, after, gone, gained })
    }

    /// Whether the account of `c` in `above` is of this state, and the data are the ledger's.
    pub fn holds(&self, c: &Child, above: &Ledger) -> Result<(), String> {
        let at = above.get(&c.key).and_then(Account::as_vk).ok_or("a child without its account")?;
        if at.commitment != wide(&self.ledger.root()) {
            return Err("another state of a child than its account has".into());
        }
        let with_data: BTreeMap<Address, _> = self.ledger.accounts().filter_map(|(k, a)| match a {
            Account::Svm { data, .. } if *data != wide(&dsig_solana_wire::ledger_run::EMPTY_DATA) => Some((address_of(k), *data)),
            _ => None,
        }).collect();
        if with_data != self.svm.iter().map(|(k, h)| (*k, wide(&h.digest()))).collect() {
            return Err("the data of a child's account is not its ledger's".into());
        }
        Ok(())
    }

    pub fn write(&self, w: &mut BinWriter) {
        w.u64(self.batches);
        w.bytes(&self.ledger.to_snapshot_bytes());
        w.u32(self.svm.len() as u32);
        for (k, h) in &self.svm {
            w.fixed(k);
            h.write(w);
        }
    }

    pub fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let (batches, ledger) = (r.u64()?, Ledger::from_snapshot_bytes(r.slice(u32::MAX as usize)?)?);
        let svm = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(r)?))).collect::<Option<_>>()?;
        Some(Kept { batches, ledger, svm })
    }

    /// What `GET /child/<n>` answers: all that somebody needs to go on with the child, and its accounts to look at. `lamports` are its account's above.
    pub fn told(&self, c: &Child, lamports: u64) -> Value {
        let mut w = BinWriter::new();
        self.write(&mut w);
        let accounts = self.ledger.accounts().filter(|(k, a)| net(&a.holds(), NATIVE) != 0 || self.svm.contains_key(&address_of(k))).map(|(k, a)| {
            let at = address_of(k);
            let h = self.svm.get(&at);
            json!({
                "address": hex::encode(at),
                "lamports": dec(net(&a.holds(), NATIVE) as u64),
                "owner_hex": h.map(|h| hex::encode(h.owner)),
                "data_hex": h.map(|h| hex::encode(&h.data)),
                "number": h.map(|h| dec(h.mark)),
            })
        });
        json!({
            "address": hex::encode(address_of(&c.key)),
            "batches": dec(self.batches),
            "commitment": hex::encode(wide(&self.ledger.root())),
            "lamports": dec(lamports),
            "accounts": accounts.collect::<Vec<_>>(),
            "state_hex": hex::encode(w.finish()),
        })
    }

    /// Read the state out of [`Self::told`], and check that it is the one the child's account has as `commitment`.
    pub fn of_told(v: &Value) -> Result<Self, String> {
        let b = unhex("a child's state", v["state_hex"].as_str().ok_or("no such child yet")?)?;
        let mut r = BinReader::new(&b);
        let k = Self::read(&mut r).filter(|_| r.is_empty()).ok_or("not a child's state")?;
        let com: [u8; 50] = decode_hex_exact("a commitment", v["commitment"].as_str().unwrap_or(""))?;
        if wide(&k.ledger.root()) == com { Ok(k) } else { Err("another state than the child's account has".into()) }
    }
}

/// Prove `n`, for [`crate::wire::MempoolAction::SettleChild`].
pub fn prove(c: &Child, n: Next, seed: [u8; 32]) -> Result<(BatchZk, Kept), String> {
    let (z, _) = n.batch.prove(c.of.profile, seed).map_err(why)?;
    Ok((z, n.after))
}

pub fn batch_hex(z: &BatchZk) -> String {
    let mut w = BinWriter::new();
    write_batch_zk(&mut w, z);
    hex::encode(w.finish())
}

/// The claims' evidence, as the proof above holds it.
pub fn bundle(proofs: Vec<Proof>) -> ClaimBundle {
    ClaimBundle { proofs, pq: None }
}
