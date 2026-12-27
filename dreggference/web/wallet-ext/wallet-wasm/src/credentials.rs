// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials: what an issuer says of the wallet's holder, shown at a venue without showing the credential.
//!
//! **What is shown is what is proved.** A site names what the venue asks and what is done there. [`Present::read`] says of each attribute
//! whether the venue gets it, gets a bound of it, or gets nothing, and makes the scope and the subject itself from the fields it
//! shows. [`crate::keys::Keys::authorize`] reads the same again and hands the job to the prover on this device. The attributes, the
//! blinding factor and the credential's place in the issuer's list are in that job and in nothing that leaves.
//!
//! **What a credential cannot show is refused before anything is proved.** The issuer's whole list comes from the node, so
//! asking for it says nothing of who asks, and the wallet finds its own path in it. The list counts when the issuer signed its root.

use dsig_field::keccak::digest50_framed as digest50;
use zeroize::Zeroizing;

use crate::engine::Digest;
use crate::engine::credentials::{
    self as engine, CredentialPolicy, Presenting, SetLists, TAG_CRED_CLAIM, TAG_CRED_VOTE,
    UNLINKABLE_TRADE_SCOPE, claim_subject, scope_id, vote_subject,
};
use crate::engine::step::chain;
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num, hex};
use crate::solana::{base58, plain};
use crate::spend::Profile;
use crate::tab::{PqSignature, PqVerifierKey};
use crate::uniform_blind_vc::{IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, vc_hold};

/// The demonstration issuer's schema, whose attributes have names.
const DEMO: u64 = 0x5351_4944_0000_0001;
const NAMES: [&str; UNIFORM_VC_ATTRS] = ["Age", "Region", "Person", "Accredited", "Day of issue", "Serial number"];

record! {
    /// A credential as the wallet keeps it.
    #[derive(Clone, Debug)]
    pub struct Credential {
        /// The issuer's ML-DSA-44 key.
        issuer: Bytes,
        schema: Num,
        attrs: [Num; UNIFORM_VC_ATTRS],
        /// Three 64-bit words, the low byte first.
        blind: Hex<24>,
        slot: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub told struct Attestation {
        issuer_epoch: Num,
        cred_root: Hex<32>,
        signature: Bytes,
    }
}

record! {
    /// An issuer's list in an era: the leaf of every slot up to the last that is taken, zeros where nobody is.
    #[derive(Clone, Debug)]
    pub told struct Tree {
        era: Num,
        leaves: Vec<Hex<32>>,
        attestation: Attestation,
    }
}

record! {
    /// What a venue asks (`CredentialPolicy`).
    #[derive(Clone, Debug)]
    pub struct Policy {
        venue: Hex<32>,
        issuer: Bytes,
        schema: Num,
        must_show: Num,
        shown: [Num; UNIFORM_VC_ATTRS],
        range: [Num; 2],
        association: Option<usize>,
        profile: Profile,
    }
}

record! {
    /// A venue's association sets in full, in the order their publisher made them.
    #[derive(Clone, Debug)]
    pub told struct Sets {
        depth: usize,
        clean: Vec<(Num, Hex<32>)>,
        bad: Vec<Num>,
    }
}

choice! {
    /// What a credential does once.
    #[derive(Clone, Debug)]
    pub enum Act {
        /// Have the faucet pay `to` on the Unix day `day`.
        Faucet { day: Num, to: Hex<32> },
        /// Vote for the option with the number `choice`, from zero. What the poll asks and the option's words are the site's.
        Vote { poll: Num, choice: Num, question: String, option: String },
        /// Something else, in the window `window` of `kind`. The wallet cannot say what the subject is of.
        Once { kind: String, window: Num, subject: Hex<32> },
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Present {
        policy: Policy,
        act: Act,
        credential: Credential,
        tree: Tree,
        /// Dedicated L1-proved credential door account address (`SolanaSquaredCredentialLeg`).
        bound_account: Option<Hex<32>>,
    }
}

record! {
    /// What a venue asks beside a spend of a shielded note.
    #[derive(Clone, Debug)]
    pub struct Gate {
        policy: Policy,
        credential: Credential,
        tree: Tree,
        sets: Option<Sets>,
    }
}

record! {
    /// How a credential stands with its issuer.
    #[derive(Clone, Debug)]
    pub struct Standing {
        era: Num,
        /// How many credentials are in the issuer's list.
        among: usize,
    }
}

record! {
    /// What the page gets beside the proof.
    #[derive(Clone, Debug)]
    pub struct Told {
        /// The credential's tag in the scope.
        tag: Hex<32>,
        scope: Hex<32>,
        subject: Hex<32>,
    }
}

/// What a site calls something: a line of it, for people to read.
fn called(text: &str) -> Result<&str, String> {
    let line = text.len() <= 200 && plain(text.as_bytes()).is_some_and(|t| !t.contains(['\n', '\t']));
    line.then_some(text).ok_or_else(|| "a name that is not a line of plain text".into())
}

fn words(blind: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(blind[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

impl Tree {
    fn build(&self) -> Result<(QuadMerkleTree, usize), String> {
        let mut made = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        let mut among = 0;
        for (i, leaf) in self.leaves.iter().enumerate().filter(|l| l.1.0 != [0; 32]) {
            made.set_leaf(i, leaf.0).map_err(|_| "a list with more credentials than an issuer has")?;
            among += 1;
        }
        if self.era != self.attestation.issuer_epoch || made.root() != self.attestation.cred_root.0 {
            return Err(UNSIGNED.into());
        }
        Ok((made, among))
    }

    /// One public list. Check its signature once per distinct issuer, and the path
    /// and leaf separately for each credential, including repeated slots.
    pub fn standings(&self, credentials: &[Credential]) -> Vec<Option<Standing>> {
        let Ok((made, among)) = self.build() else { return vec![None; credentials.len()] };
        let mut issuers = std::collections::HashMap::new();
        credentials.iter().map(|c| {
            let attestation = issuers.entry(&c.issuer.0).or_insert_with(|| c.attested(self).ok());
            c.listed(self, &made, attestation.as_ref()?.clone()).ok()?;
            Some(Standing { era: self.era, among })
        }).collect()
    }
}

const UNSIGNED: &str = "the node's list of credentials is not one that the issuer signed";

impl Credential {
    fn key(&self) -> Result<PqVerifierKey, String> {
        PqVerifierKey::mldsa44(self.issuer.0.clone()).map_err(|_| "the issuer's key is not one of ML-DSA-44".into())
    }

    /// The credential with its path in the issuer's list, and how many are in that list.
    fn at(&self, tree: &Tree) -> Result<(engine::Credential, usize), String> {
        let (made, among) = tree.build()?;
        Ok((self.listed(tree, &made, self.attested(tree)?)?, among))
    }

    fn attested(&self, tree: &Tree) -> Result<IssuerRootAttestation, String> {
        let (issuer_vk, a) = (self.key()?, &tree.attestation);
        let attestation = IssuerRootAttestation {
            issuer_vk: issuer_vk.clone(), issuer_epoch: a.issuer_epoch.0, cred_root: a.cred_root.0, signature: PqSignature::MlDsa44(a.signature.0.clone()),
        };
        attestation.verify(&issuer_vk).map_err(|_| UNSIGNED)?;
        Ok(attestation)
    }

    fn listed(&self, tree: &Tree, made: &QuadMerkleTree, attestation: IssuerRootAttestation) -> Result<engine::Credential, String> {
        let c = engine::Credential {
            schema_id: self.schema.0,
            attrs: self.attrs.map(|n| n.0),
            blind: words(&self.blind.0),
            slot: self.slot.0,
            path: usize::try_from(self.slot.0).ok().and_then(|i| made.path(i).ok()).ok_or("a place that no list has")?,
            attestation,
        };
        if tree.leaves.get(self.slot.0 as usize).is_none_or(|l| l.0 != c.leaf()) {
            return Err(format!("the issuer's list of era {} does not have this credential: it was revoked, or its era is over", tree.era.0));
        }
        Ok(c)
    }

    /// What an issuer is given of the blinding factor `blind`.
    pub fn hold(blind: &[u8; 24]) -> [u8; 32] {
        vc_hold(&words(blind))
    }

    pub fn standing(&self, tree: &Tree) -> Result<Standing, String> {
        self.at(tree).map(|(_, among)| Standing { era: tree.era, among })
    }
}

impl Policy {
    fn of(&self) -> Result<CredentialPolicy, String> {
        if self.must_show.0 >> UNIFORM_VC_ATTRS != 0 || self.range[0].0 > self.range[1].0 {
            return Err("a venue that asks for what no credential has".into());
        }
        Ok(CredentialPolicy {
            venue: self.venue.0,
            issuer: PqVerifierKey::mldsa44(self.issuer.0.clone()).map_err(|_| "the venue's issuer has no key of ML-DSA-44")?,
            schema_id: self.schema.0,
            must_show: self.must_show.0,
            shown: self.shown.map(|n| n.0),
            range: (self.range[0].0, self.range[1].0),
            association: self.association,
            profile: self.profile.of(),
        })
    }

    fn name(&self, i: usize) -> String {
        if self.schema.0 == DEMO { NAMES[i].into() } else { format!("Attribute {}", i + 1) }
    }

    fn says(&self, i: usize, n: u64) -> String {
        match (self.schema.0 == DEMO, i, n) {
            (true, 1, _) => format!("{n} (ISO 3166-1)"),
            (true, 2 | 3, 0) => "no".into(),
            (true, 2 | 3, 1) => "yes".into(),
            _ => n.to_string(),
        }
    }

    fn asks(&self, i: usize) -> bool {
        self.must_show.0 >> i & 1 == 1
    }

    /// Whether the first attribute is bounded at all.
    fn bounds(&self) -> bool {
        self.range != [Num(0), Num(u64::MAX)]
    }

    /// Whether `c` has what the venue asks, and what it lacks.
    fn fits(&self, c: &Credential) -> Result<(), String> {
        if self.issuer != c.issuer || self.schema != c.schema {
            return Err("the venue asks for a credential of another issuer or of another kind than this one".into());
        }
        let first = c.attrs[0].0;
        if first < self.range[0].0 || first > self.range[1].0 {
            return Err(format!("the venue asks for {} from {} to {}, and this credential has another", self.name(0).to_ascii_lowercase(), self.range[0].0, self.range[1].0));
        }
        match (0..UNIFORM_VC_ATTRS).find(|&i| self.asks(i) && self.shown[i] != c.attrs[i]) {
            Some(i) => Err(format!("the venue asks for {} {}, and this credential has another", self.name(i).to_ascii_lowercase(), self.says(i, self.shown[i].0))),
            None => Ok(()),
        }
    }

    /// What the venue gets of each attribute, and what it knows a credential by: `tag`, for what is done `once`.
    fn effects(&self, c: &Credential, tag: &[u8; 32], once: &str, (era, among): (u64, usize)) -> Vec<Effect> {
        let one = |i: usize| {
            let name = self.name(i);
            if self.asks(i) {
                return warn(&name, format!("shown as it is: {}", self.says(i, c.attrs[i].0)));
            }
            info(&name, if i == 0 && self.bounds() { format!("proved to be from {} to {}, and not shown", self.range[0].0, self.range[1].0) } else { "stays on this device".into() })
        };
        let mut effects: Vec<Effect> = (0..UNIFORM_VC_ATTRS).map(one).collect();
        effects.extend([
            if *tag == UNLINKABLE_TRADE_SCOPE { info("Credential tag", "No credential-specific tag is shared for this trade") } else { warn("The venue knows you by", format!("{}…, a tag of this credential for {once}. It is the same each time this credential is used for that, from whatever address, and unrelated to its tag for anything else", hex(&tag[..8]))) },
            info("Which credential", format!("is not shown: one of the {among} in the issuer's list of era {era}")),
            info("The issuer", "enrolled this credential, and cannot tell that a tag is of it"),
        ]);
        effects
    }
}

impl Act {
    /// The scope's kind and window, what the proof is for, and the words for both.
    fn terms(&self) -> Result<(&[u8], u64, [u8; 32], String, Effect), String> {
        Ok(match self {
            Act::Faucet { day, to } => {
                (&b"faucet"[..], day.0, claim_subject(b"faucet", day.0, &to.0), format!("the faucet's day {}", day.0), info("Asks the faucet to pay", base58(&to.0)))
            }
            Act::Vote { poll, choice, question, option } => {
                let text = format!("option {} of poll {}. The site calls it “{}”, of “{}”", u128::from(choice.0) + 1, poll.0, called(option)?, called(question)?);
                (&b"poll"[..], poll.0, vote_subject(poll.0, choice.0), format!("poll {}", poll.0), info("Votes for", text))
            }
            Act::Once { kind, window, subject } => {
                let text = format!("{}. The wallet cannot say what that is", hex(&subject.0));
                let once = if kind == "door" { format!("this venue in era {}", window.0) } else { format!("“{kind}” {}", window.0) };
                (called(kind)?.as_bytes(), window.0, subject.0, once, warn("Is for", text))
            }
        })
    }
}

/// A presentation read, before it is approved.
pub struct Showing {
    pub effects: Vec<Effect>,
    presenting: Presenting,
}

fn hash_words(b: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

fn words_hash(w: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, x) in w.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
    out
}

impl Present {
    pub fn read(&self, pins: &Pins) -> Result<Showing, String> {
        let policy = self.policy.of()?;
        if policy.association.is_some() {
            return Err("the venue asks for a note too, which only a spend has".into());
        }
        self.policy.fits(&self.credential)?;
        let (credential, among) = self.credential.at(&self.tree)?;
        let (kind, window, subject, once, does) = self.act.terms()?;
        let scope = scope_id(&policy.venue, kind, window);
        let bound_binding = match self.bound_account {
            Some(acct) => {
                let inst = pinned(pins.instance, "instance")?.0;
                let scope_w = hash_words(&scope);
                let action_bind = match &self.act {
                    Act::Vote { poll, choice, .. } => chain(&[[TAG_CRED_VOTE, poll.0, choice.0, 0], scope_w]),
                    Act::Faucet { day, to } => chain(&[[TAG_CRED_CLAIM, day.0, 0, 0], hash_words(&to.0), scope_w]),
                    Act::Once { .. } => return Err("bound credential proof only covers votes and faucet claims".into()),
                };
                Some(words_hash(&chain(&[hash_words(&inst), hash_words(&acct.0), action_bind])))
            }
            None => None,
        };
        let mut effects = vec![info("Venue", hex(&policy.venue)), does];
        effects.extend(self.policy.effects(&self.credential, &credential.tag(&scope), &once, (self.tree.era.0, among)));
        effects.push(self.policy.profile.effect());
        Ok(Showing { effects, presenting: Presenting { policy, credential, scope, subject, entropy: [0; 32], bound_binding } })
    }
}

impl Showing {
    /// The digest of the statement to be proved, and of the credential it is proved with.
    pub fn shown(&self) -> Digest {
        let p = &self.presenting;
        match &p.bound_binding {
            Some(bound) => digest50(b"solana2-wallet.present/v1", &[&p.policy.digest(), &p.scope, &p.subject, &p.credential.leaf(), &p.credential.attestation.cred_root, bound]),
            None => digest50(b"solana2-wallet.present/v1", &[&p.policy.digest(), &p.scope, &p.subject, &p.credential.leaf(), &p.credential.attestation.cred_root]),
        }
    }

    pub fn job(mut self, entropy: [u8; 32]) -> (Zeroizing<Vec<u8>>, Told) {
        self.presenting.entropy = entropy;
        let p = &self.presenting;
        (p.to_bytes(), Told { tag: Hex(p.credential.tag(&p.scope)), scope: Hex(p.scope), subject: Hex(p.subject) })
    }
}

impl Sets {
    pub fn lists(&self) -> SetLists {
        SetLists { depth: self.depth, clean: self.clean.iter().map(|(at, cm)| (at.0, cm.0)).collect(), bad: self.bad.iter().map(|n| n.0).collect() }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    /// Whether the note at `at` can be shown to be clean and not bad.
    pub fn takes(&self, at: u32, commitment: &[u8; 32]) -> bool {
        self.clean.iter().any(|(n, cm)| n.0 == u64::from(at) && cm.0 == *commitment) && !self.bad.iter().any(|n| n.0 == u64::from(at))
    }
}

/// What a gated venue gets beside a spend, read.
pub struct Gated {
    pub policy: CredentialPolicy,
    pub credential: engine::Credential,
    pub sets: Option<SetLists>,
    pub effects: Vec<Effect>,
}

impl Gate {
    /// The sets that the venue holds a note against.
    pub fn sets(&self) -> Result<Option<&Sets>, String> {
        match (self.policy.association, &self.sets) {
            (None, _) => Ok(None),
            (Some(d), Some(s)) if s.depth == d => Ok(Some(s)),
            _ => Err("the venue asks that the note is clean, and the node shows no sets of that depth".into()),
        }
    }

    pub fn read(&self) -> Result<Gated, String> {
        let policy = self.policy.of()?;
        self.policy.fits(&self.credential)?;
        let (credential, among) = self.credential.at(&self.tree)?;
        let sets = self.sets()?;
        let mut effects = vec![info("The venue asks for a credential", hex(&policy.venue))];
        effects.extend(self.policy.effects(&self.credential, &credential.tag(&UNLINKABLE_TRADE_SCOPE), "this trade", (self.tree.era.0, among)));
        if sets.is_some() {
            effects.push(info("The note", "is shown to be in the venue's clean set and outside its bad set, and to be yours. Which note it is, is not shown"));
        }
        Ok(Gated { policy, credential, sets: sets.map(Sets::lists), effects })
    }
}
