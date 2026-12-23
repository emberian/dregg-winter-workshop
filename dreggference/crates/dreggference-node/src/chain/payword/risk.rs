//! One private file, one sponsor. The signature-fee envelope is shared
//! across jobs and proof generations. A charged failure and an unknown
//! expired attempt both retain the full fee. Rent is a separate exposure.
//! This assumes trusted local storage, a non-rollback filesystem and one
//! configured book per payer. No claim of cross-device synchronization.
use super::*;
use dreggference_sdk::pool_tab::risk::{Attempt, RiskAccount};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, BufWriter};

/// One signature and no priority field in the v1 driver. Applies to the
/// local fee schedule. A different cluster needs its own verified bound.
pub const SIGNATURE_FEE: u64 = 5_000;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SponsorBook {
    version: u8,
    payer: [u8; 32],
    budget: u64,
    next: u64,
    // Deployment + scope + channel nullifier -> proof/writer digest.
    obligations: BTreeMap<String, BTreeMap<String, State>>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Charge {
    pub kind: Kind,
    pub serial: u64,
    pub signature: String,
    /// No successful or failed execution found before expiry. A missing
    /// status is never a reason to return this ticket's reserved fee.
    pub unknown: bool,
}

/// The advisory lock on a sponsor book. It is let go by name: a child process forked while it is held has
/// a copy of the descriptor until it execs, and closing ours alone would leave the book locked that long.
struct BookLock(File);

impl Drop for BookLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

fn lock(path: &Path) -> Result<BookLock, ChainError> {
    let mut name = path.as_os_str().to_owned();
    name.push(".lock");
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(name)?;
    file.try_lock()
        .map_err(|_| bad("sponsor book already active"))?;
    Ok(BookLock(file))
}

impl SponsorBook {
    /// Explicit creation only. Refuse to replace the journal, including
    /// where state was written in an older format. One signature fee permits
    /// cleanup only. Settlement needs at least two fees for its first packet
    /// and the cleanup reserve. Use raise_limit to approve more later.
    pub fn create(path: &Path, payer: Address, budget: u64) -> Result<(), ChainError> {
        let _guard = lock(path)?;
        if budget < SIGNATURE_FEE {
            return Err(bad("insufficient sponsor fee budget"));
        }
        let book = Self {
            version: 1,
            payer: payer.to_bytes(),
            budget,
            next: 0,
            obligations: BTreeMap::new(),
        };
        book.save(path, true)
    }

    /// Explicit, absolute limit. Retrying a lost command cannot double the increase.
    pub fn raise_limit(path: &Path, payer: Address, budget: u64) -> Result<(), ChainError> {
        let _guard = lock(path)?;
        let mut book = Self::read(path)?;
        if book.payer() != payer || budget < book.budget {
            return Err(bad("expected same payer and nondecreasing sponsor limit"));
        }
        book.budget = budget;
        book.save(path, false)
    }

    fn save(&self, path: &Path, create: bool) -> Result<(), ChainError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        // Avoid one syscall per JSON fragment as the ticket history grows.
        // Flush explicitly so an I/O error cannot be lost in BufWriter::drop.
        {
            let mut writer = BufWriter::new(tmp.as_file_mut());
            serde_json::to_writer(&mut writer, self).map_err(|_| bad("journal encode"))?;
            writer.flush()?;
        }
        tmp.as_file().sync_all()?;
        if create {
            tmp.persist_noclobber(path).map_err(|e| e.error)?;
        } else {
            tmp.persist(path).map_err(|e| e.error)?;
        }
        File::open(dir)?.sync_all()?;
        Ok(())
    }

    pub(super) fn states(&self) -> impl Iterator<Item = &State> {
        self.obligations
            .values()
            .flat_map(|attempts| attempts.values())
    }

    pub fn read(path: &Path) -> Result<Self, ChainError> {
        let reader = BufReader::new(File::open(path)?);
        let book: Self =
            serde_json::from_reader(reader).map_err(|_| bad("invalid sponsor book"))?;
        let mut serials = BTreeSet::new();
        let mut signatures = BTreeSet::new();
        for s in book.states() {
            for (i, sig) in s
                .charges
                .iter()
                .map(|c| (c.serial, &c.signature))
                .chain(s.pending.iter().map(|p| (p.serial, &p.signature)))
            {
                if i >= book.next || !serials.insert(i) || !signatures.insert(sig) {
                    return Err(bad("inconsistent sponsor ticket"));
                }
            }
        }
        if book.version != 1
            || book.next != serials.len() as u64
            || book
                .next
                .checked_add(book.close_count())
                .is_none_or(|n| n > book.budget / SIGNATURE_FEE)
        {
            return Err(bad("invalid sponsor fee ledger"));
        }
        Ok(book)
    }

    pub fn payer(&self) -> Address {
        self.payer.into()
    }
    pub fn budget(&self) -> u64 {
        self.budget
    }
    pub fn committed(&self) -> u64 {
        self.next * SIGNATURE_FEE
    }
    fn close_count(&self) -> u64 {
        self.states().filter(|s| s.reserve_close).count() as u64
    }
    /// One future cleanup packet per active stage, separate from issued tickets.
    /// A failed close consumes it. A retry may need an explicit increase.
    pub fn cleanup_reserve(&self) -> u64 {
        self.close_count() * SIGNATURE_FEE
    }
    pub fn unresolved(&self) -> usize {
        self.states()
            .map(|s| {
                usize::from(s.pending.is_some()) + s.charges.iter().filter(|c| c.unknown).count()
            })
            .sum()
    }
    pub fn obligations(&self) -> usize {
        self.obligations.len()
    }
    /// Operator approval packets (`117`) of the ledger arms whose outcome this book recorded.
    pub fn approvals(&self) -> usize {
        self.states()
            .flat_map(|s| &s.charges)
            .filter(|c| c.kind == Kind::Approve && !c.unknown)
            .count()
    }
}

pub(super) struct Journal<'a> {
    _guard: BookLock,
    path: &'a Path,
    book: SponsorBook,
    key: String,
    attempt: String,
}

impl<'a> Journal<'a> {
    pub fn open(
        path: &'a Path,
        payer: Address,
        job: &Job,
        attempt: String,
        close: bool,
    ) -> Result<Self, ChainError> {
        let guard = lock(path)?;
        let mut book = SponsorBook::read(path)?;
        if book.payer() != payer {
            return Err(bad("different sponsor signer"));
        }
        let key = job.obligation()?;
        let attempts = book.obligations.entry(key.clone()).or_default();
        // Recovery may close an existing stage. A request carrying a
        // different proof must not install a second active attempt that
        // blocks the original holder from reconciling its signed packet.
        if (!close || !attempts.contains_key(&attempt))
            && attempts.iter().any(|(id, s)| id != &attempt && !s.closed)
        {
            return Err(bad(
                "another attempt for this obligation must be reconciled or closed",
            ));
        }
        let state = attempts.entry(attempt.clone()).or_default();
        if close && !state.cancelling && !state.closed && state.settled.is_none() {
            // Linearize cancellation under the same lock as ticket issuance.
            // Never wait for a possibly lost RPC reply before recording it.
            state.cancelling = true;
            book.save(path, false)?;
            #[cfg(test)]
            super::tests::disruption::cut("cancelled");
        }
        Ok(Self {
            _guard: guard,
            path,
            book,
            key,
            attempt,
        })
    }

    pub fn state(&self) -> &State {
        &self.book.obligations[&self.key][&self.attempt]
    }
    pub fn state_mut(&mut self) -> &mut State {
        self.book
            .obligations
            .get_mut(&self.key)
            .unwrap()
            .get_mut(&self.attempt)
            .unwrap()
    }

    /// Once the aggregate worst-case debit is subtracted, independently
    /// price this new packet against the remaining credit. Other tasks
    /// may have pending signatures, all already counted in committed().
    pub fn ticket(&self, kind: Kind) -> Result<u64, ChainError> {
        if self.state().pending.is_some() {
            return Err(bad("reconcile pending sponsor ticket first"));
        }
        if self.state().cancelling && kind != Kind::Close {
            return Err(bad("stage cancellation in progress; resume close"));
        }
        // The current attempt may draw its own cleanup reserve only for
        // closing. All other attempts retain theirs even across a crash.
        let others = self.book.close_count() - u64::from(self.state().reserve_close);
        let mut risk =
            RiskAccount::new(self.book.budget - self.book.committed() - others * SIGNATURE_FEE);
        let terms = Attempt {
            fee: SIGNATURE_FEE,
            on_success: 0,
            on_failure: 0,
            margin: if kind == Kind::Close {
                0
            } else {
                SIGNATURE_FEE
            },
        };
        if !risk.issue(0, terms, 0) {
            return Err(bad("sponsor signature-fee budget exhausted"));
        }
        Ok(self.book.next)
    }

    pub fn save(&self) -> Result<(), ChainError> {
        self.book.save(self.path, false)
    }
    pub fn prepare(&mut self, packet: Packet) -> Result<(), ChainError> {
        if self.state().pending.is_some() || packet.serial != self.ticket(packet.kind)? {
            return Err(bad("pending sponsor ticket or wrong serial"));
        }
        if self.book.states().any(|s| {
            s.charges.iter().any(|c| c.signature == packet.signature)
                || s.pending
                    .as_ref()
                    .is_some_and(|p| p.signature == packet.signature)
        }) {
            return Err(bad("duplicate sponsor signature"));
        }
        self.book.next += 1;
        self.state_mut().reserve_close = packet.kind != Kind::Close;
        self.state_mut().pending = Some(packet);
        self.save()
    }

    pub fn record(&mut self, unknown: bool) -> Result<Packet, ChainError> {
        let s = self.state_mut();
        let p = s
            .pending
            .take()
            .ok_or_else(|| bad("missing pending sponsor ticket"))?;
        s.charges.push(Charge {
            kind: p.kind,
            serial: p.serial,
            signature: p.signature.clone(),
            unknown,
        });
        Ok(p)
    }
}

impl Job {
    /// A channel-derived nullifier is the common on-chain spend identity
    /// of a worker collection, a regenerated proof, and a payer timeout. A
    /// ticket release is identified by its first input's nullifier.
    pub fn obligation(&self) -> Result<String, ChainError> {
        let nullifier = self.staged()?.nullifiers[0];
        let mut h = blake3::Hasher::new_derive_key("dreggference Pool5 PayWord obligation v1");
        for field in [
            &self.route.program,
            &self.route.pool_id,
            &self.scope,
            &nullifier,
        ] {
            h.update(field);
        }
        Ok(bs58::encode(h.finalize().as_bytes()).into_string())
    }
}

impl Job {
    /// Local read-only recovery. Does not need the payer key, send a packet
    /// or release any budget. Keep the book private even for observation:
    /// it contains previously signed bytes for all of this payer's jobs.
    pub fn observe(
        &self,
        rpc: &mut RpcChainClient,
        path: &Path,
    ) -> Result<Option<Progress>, ChainError> {
        let book = SponsorBook::read(path)?;
        let id = bs58::encode(Session::salt(self, book.payer())?).into_string();
        let state = book
            .obligations
            .get(&self.obligation()?)
            .and_then(|attempts| attempts.get(&id))
            .ok_or_else(|| bad("no matching attempt for this proof and payer"))?;
        Session::verify_cluster(self, rpc)?;
        self.observe_attempt(rpc, state)
    }

    pub(super) fn observe_attempt(
        &self,
        rpc: &RpcChainClient,
        state: &State,
    ) -> Result<Option<Progress>, ChainError> {
        let pending = state
            .pending
            .iter()
            .filter(|p| p.kind == Kind::Consume)
            .map(|p| &p.signature);
        let expired = state
            .charges
            .iter()
            .rev()
            .filter(|c| c.kind == Kind::Consume && c.unknown)
            .map(|c| &c.signature);
        for signature in state.settled.iter().chain(pending).chain(expired) {
            let result = rpc.rpc_call(
                "getSignatureStatuses",
                json!([[signature],{"searchTransactionHistory":true}]),
            )?;
            let status = result
                .pointer("/value/0")
                .ok_or_else(|| bad("missing signature status"))?;
            let slot = status["slot"].as_u64().filter(|_| {
                matches!(
                    status["confirmationStatus"].as_str(),
                    Some("confirmed" | "finalized")
                ) && status.get("err") == Some(&Value::Null)
            });
            if state.settled.is_some() && slot != Some(state.slot) {
                return Err(bad("saved settlement no longer confirmed"));
            }
            if let Some(slot) = slot {
                if state
                    .pending
                    .as_ref()
                    .is_some_and(|p| &p.signature == signature)
                    && slot < state.slot
                {
                    return Err(bad("invalid confirmation slot"));
                }
                self.check_marker(rpc, slot)?;
                return Ok(Some(Progress::Confirmed {
                    signature: signature.clone(),
                    slot,
                }));
            }
        }
        Ok(None)
    }
}
