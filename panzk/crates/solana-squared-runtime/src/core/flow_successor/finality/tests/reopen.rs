// SPDX-License-Identifier: AGPL-3.0-or-later
//! One local verification at the paid fixture's register. No role, grant,
//! pending queue, signing context or installation is created on the node.
//! One local record guards the paid fixture against parent reuse after
//! reopening. It can refuse another use, never authorize one.

use super::*;
use super::super::super::{Holding, Window, anchored_at, eligible};
use panzk_zkvm::solana_squared::blind_seq::Weights;

// Keep the freshly assembled prefix together with the actual bridge read.
// The historical path has no operator input and returns only a DeskState.
pub(super) struct Register<'a> {
    c: &'a Common,
    l1: &'a InMemoryLiteSvmL1,
    files: &'a Archive<'a>,
    execution: &'a SettledExecution<'a>,
    pinned: &'a Installation,
    replay: Reopened,
}

impl<'a> Register<'a> {
    pub(super) fn read(
        c: &'a Common, l1: &'a InMemoryLiteSvmL1, files: &'a Archive<'a>,
        execution: &'a SettledExecution<'a>, pinned: &'a Installation,
    ) -> Result<Self, String> {
        for h in execution.history {
            if files.header(h.seq)? != *h { return Err("different archived Flow header".into()); }
        }
        let prefix = execution.history.get(..3).ok_or("no settled Flow anchor")?;
        let replay = reopen_votes(c, files.root, prefix, pinned)?;
        Ok(Self { c, l1, files, execution, pinned, replay })
    }

    pub(super) fn parent(&self) -> Result<History, String> {
        let m = &self.c.manifest;
        let raw = fs::read(self.files.root.join("first/0/flow.public")).map_err(why)?;
        let parent = Public::from_bytes(self.files.parent.public, &raw).map_err(why)?;
        let policy = Policy::of(m, &PoolEnv::of(m)?.ok_or("missing original Flow pool")?)?;
        let history = History::genesis(m, policy, self.files.parent, &parent)?;
        let env = &self.c.env;
        let installed = env.pool.as_ref().ok_or("no installed Flow pool")?;
        let old = &history.current.pool;
        if installed.flow_key != old.flow_key || installed.flow_checks != old.flow_checks
            || installed.flow_seating != old.flow_seating || env.members != history.policy.owners
            || env.stakes != history.policy.stakes || env.inst != history.policy.step
            || env.instance != history.policy.roster.instance || env.roster != history.policy.roster
            || env.execution_digest != history.policy.execution || env.custody.is_some() || env.seated.is_some()
            || !env.proved || !env.venues || !env.stakers || env.custody_room
        {
            return Err("different installed Flow parent".into());
        }
        Ok(history)
    }

    // A retained receipt cannot keep the old tip current. Re-read the same
    // single-bank fixture and require the local chain and certificates too.
    fn current(&self, head: &DeskState) -> Result<Weights, String> {
        let last = self.execution.through();
        let p = &self.execution.candidate().claim().policy;
        let c = self.c;
        let v = self.l1.observe_vault()?;
        let w = c.weighed_then(head.seq).ok_or("missing current Flow weights")?;
        let epoch = certified_with(&last);
        if head.seq != last.number || !Cut::at(head).settled(&v) || v.tip_hex != hex::encode(head.tip.to_bytes())
            || !p.vault(&v) || !p.permits(&w) || !p.voters(&v, epoch, &w)
            || !v.certified.as_ref().is_some_and(|t| t.statement() == Some(last) && t.table_epoch == epoch)
            || c.finals.as_ref().map(|f| f.last_certified()) != Some(last)
            || c.chain.as_ref().map(|k| k.next_seq()) != Some(head.seq)
            || c.roster != p.owners || c.com.roster != p.roster || c.execution != p.execution
            || c.env.shares.epoch_of(head.seq) != p.roster.epoch
            || v.settled.iter().copied().ne(self.execution.history.iter().map(|h| h.digest(&HostKeccak256)))
        {
            return Err("different current Flow head".into());
        }
        Ok(w)
    }

    fn window(&self, parent: &History, first: u64) -> Result<(Window, Public), String> {
        let g = self.execution.candidate().claim();
        let at = g.boundary.next;
        let h = self.execution.header(at).ok_or("missing anchor header")?;
        let raw = fs::read(self.files.root.join(format!("script-{at}"))).map_err(why)?;
        let script = Script::from_bytes(&raw).ok_or("missing Flow anchor script")?;
        let head = &self.replay.head;
        if parent.current.pin != g.parent || !parent.previous.is_empty() || parent.start != g.start
            || parent.policy != g.policy || self.files.successor != g.successor
            || at.checked_add(1) != Some(first) || head.seq != first || head.tip != h.tip
            || g.boundary.through(&g.policy.roster, &[*h])?.last() != Some(&Cut::at(head))
            || script.to_bytes() != raw || script.public != self.replay.published || !script.opened.is_empty()
            || script.follows(&g.made, h, None) != head.made
        {
            return Err("different Flow parent or anchor replay".into());
        }
        let public = staged(self.files.next, g)?;
        let window = Window::checked(&g.policy, g.successor, &public, parent.current.pool.clone())?;
        Ok((window, public))
    }

    fn enrollment(&self) -> Result<Hash, String> {
        let g = self.execution.candidate().claim();
        consumption::enrolled(&g.policy, &g.parent, self.pinned)
    }

    // The candidate binds the ordered inputs through the last old header.
    // Include the signed anchor itself and the checked state reached there.
    fn receipt(&self, first: u64) -> Result<Hash, String> {
        let x = self.execution;
        let anchor = x.header(x.candidate().claim().boundary.next).ok_or("missing Flow anchor")?;
        let mut h = blake3::Hasher::new_derive_key("solana-squared/local-flow-use/v1");
        h.update(&x.candidate().commitment()).update(&anchor.to_bytes())
            .update(&self.replay.head.made).update(&first.to_le_bytes());
        Ok(h.finalize().into())
    }

    pub(super) fn check_record(&self) -> Result<(), String> {
        let r = &self.replay;
        let first = anchored_at(self.execution, self.pinned, &r.votes, &r.published).ok_or("missing Flow anchor")?;
        consumption::recorded(self.files.root, self.enrollment()?, self.receipt(first)?)
    }

    pub(super) fn refuses_used(&self, made: &GeneratedCluster, dir: &Path) -> Result<(), String> {
        let mut fresh = self.parent()?;
        let err = fresh.reopen_local(self, made, dir).err().ok_or("reused Flow parent")?;
        assert_eq!(err, consumption::CONSUMED);
        assert!(fresh.previous.is_empty() && fresh.current.pin == self.files.parent);
        Ok(())
    }

    pub(super) fn into_replay(self) -> Reopened { self.replay }

    pub(super) fn recover(&self) -> Result<DeskState, String> {
        let x = self.execution;
        let r = &self.replay;
        let first = anchored_at(x, self.pinned, &r.votes, &r.published).ok_or("no historical Flow register")?;
        let end = x.candidate().claim().successor.end;
        if x.through().number != end || first.checked_add(1) != Some(end) {
            return Err("expected the one settled post-anchor payment".into());
        }
        let (window, _) = self.window(&self.parent()?, first)?;
        let header = x.header(first).ok_or("missing paid Flow header")?;
        let block = self.c.chain.as_ref().and_then(|k| k.block(first)).ok_or("missing paid block")?;
        let raw = fs::read(self.files.root.join(format!("script-{first}"))).map_err(why)?;
        let script = Script::from_bytes(&raw).ok_or("invalid paid script")?;
        if script.to_bytes() != raw || PublicPart::locked(&script.public)? != block.public {
            return Err("different paid publication".into());
        }
        let scratch = tempfile::tempdir_in(self.files.root).map_err(why)?;
        let mut env = window.verifier(&self.c.manifest, scratch.path())?;
        let public = PublicPart::from_bytes(&script.public)?;
        let b = panzk_zkvm::checked::here(|| assemble(&mut env, &r.head, &public, &script.opened, false))?;
        if b.header != *header || b.script.to_bytes() != raw {
            return Err("different paid execution".into());
        }
        let after = crate::book::again(&mut env, &r.head, &script, header)?;
        if after.to_bytes() != b.after.to_bytes() { return Err("different paid replay".into()); }
        self.current(&after)?;
        Ok(after)
    }
}

impl Window {
    // Keep all non-Flow fields from the manifest. Never take a running
    // Common, a caller-supplied PoolEnv, or a path to a saved verifier.
    fn verifier(&self, m: &NetworkManifest, dir: &Path) -> Result<Env, String> {
        let mut env = Env::new(m, None, dir)?;
        let pool = env.pool.as_mut().ok_or("missing verifier pool")?;
        pool.flow_key.clone_from(&self.pool.flow_key);
        pool.flow_checks.clone_from(&self.pool.flow_checks);
        pool.flow_seating.clone_from(&self.pool.flow_seating);
        Ok(env)
    }
}

struct Local {
    public: Public,
    holdings: [Holding; 3],
    member: Env,
    producer: Env,
    verifier: Env,
}

impl History {
    fn reopen_local(&mut self, read: &Register<'_>, made: &GeneratedCluster, dir: &Path) -> Result<Local, String> {
        let r = &read.replay;
        let x = read.execution;
        let first = eligible(x, read.pinned, &r.votes, &r.published).ok_or("no eligible Flow successor")?;
        let (window, public) = read.window(self, first)?;
        let weights = read.current(&r.head)?;
        let m = &read.c.manifest;
        let deal = crate::core::flow::Deal::of(&window.pool)?;
        if !crate::core::flow::compatible(deal.seating, &weights, false)
            || !crate::inputs::pool_opens_sums_at(&window.pool, first)
            || crate::inputs::pool_opens_sums_at(&window.pool, window.pin.end)
        {
            return Err("wrong local Flow schedule".into());
        }
        let unused = consumption::Unused::open(read.files.root, read.enrollment()?)?;
        let out = read.files.next.parent().ok_or("missing staged operators")?;
        let operator = |i: usize| -> Result<Holding, String> {
            let role = RoleConfig::load(made.committee.get(i).ok_or("missing local Flow role")?)?;
            let path = out.join(i.to_string());
            if role.member_index != Some(i as u32) || staged(&path, x.candidate().claim())?.to_bytes() != public.to_bytes() {
                return Err("another staged Flow operator".into());
            }
            window.local(&self.policy, &role, &path.join(format!("keys/committee-{i}.flow.key")))
        };
        let local = Local {
            holdings: [operator(0)?, operator(1)?, operator(2)?],
            member: window.verifier(m, &dir.join("member"))?,
            producer: window.verifier(m, &dir.join("producer"))?,
            verifier: window.verifier(m, &dir.join("verifier"))?,
            public,
        };
        for holding in &local.holdings { holding.check(&deal)?; }
        // No local state change and no bundle handed to the caller until
        // every check and the durable replacement have succeeded.
        unused.commit(read.receipt(first)?)?;
        self.previous.push(std::mem::replace(&mut self.current, window));
        self.start = x.candidate().claim().boundary;
        Ok(local)
    }
}

impl Register<'_> {
    pub(super) fn pay(mut self, made: &GeneratedCluster, dir: &Path)
        -> Result<(Reopened, PublicPart, Assembled, Env), String>
    {
        let mut history = self.parent()?;
        let attempt = |h: &mut History, at: &Self| h.reopen_local(at, made, dir);
        self.replay.head.made[0] ^= 1;
        assert_eq!(attempt(&mut history, &self).err().unwrap(), "different Flow parent or anchor replay");
        self.replay.head.made[0] ^= 1;
        self.replay.head.trail[0] ^= 1;
        assert!(attempt(&mut history, &self).is_err());
        self.replay.head.trail[0] ^= 1;
        let seat = self.files.next.join("keys/committee-0.flow.key");
        let saved = dir.join("saved-seat");
        fs::rename(&seat, &saved).map_err(why)?;
        assert!(attempt(&mut history, &self).is_err());
        let prior = self.files.root.join("first/0/keys/committee-0.flow.key");
        fs::copy(prior, &seat).map_err(why)?;
        assert!(attempt(&mut history, &self).is_err());
        fs::rename(saved, seat).map_err(why)?;
        assert!(history.previous.is_empty() && history.current.pin == self.files.parent);
        let Local { public, holdings, member, producer, verifier } = attempt(&mut history, &self)?;
        assert!(attempt(&mut history, &self).is_err());
        assert!(history.previous.len() == 1 && history.previous[0].pin == self.files.parent);
        assert!(history.current.pin == self.files.successor);
        let r = &self.replay;
        let weights = self.current(&r.head)?;
        let deal = history.live(r.head.seq, &weights)?;
        for h in &holdings { h.check(&deal)?; }
        assert!(history.live(r.head.seq + 1, &weights).is_err());
        // Hand the existing test the exact checked seats once. No synthetic
        // lock digest for Seat::open_locked, no new share release on replay.
        let mut owners = holdings.into_iter();
        let seats = |owner| {
            let h = owners.next().unwrap();
            assert_eq!(h.member, owner);
            h.seats.into_iter().map(|s| s.secret).collect()
        };
        let (part, paid) = Env::paid_pair(
            &self.c.manifest, made, seats, (member, producer), &r.head, &public, &r.funded,
        )?;
        assert!(owners.next().is_none());
        Ok((self.replay, part, paid, verifier))
    }

    pub(super) fn refuses_fresh(&self, made: &GeneratedCluster, dir: &Path) -> Result<(), String> {
        let mut h = self.parent()?;
        assert!(h.reopen_local(self, made, dir).is_err());
        assert!(h.previous.is_empty() && h.current.pin == self.files.parent);
        Ok(())
    }
}
