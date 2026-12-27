//! Two decisions. Reserve the exact outbound latch message before signing,
//! then publish the signatures. A crash between them can only resume the
//! chosen message. The bank already decided the economic outcome.
use super::*;

struct Guard<'a> {
    dir: &'a Path,
    portal: &'a AnchorPortalHost,
    slot: Id,
    prefix: Vec<u8>,
    signer: &'a dyn WormholeSigner,
}

impl WormholeSigner for Guard<'_> {
    fn public_key(&self) -> Key {
        self.signer.public_key()
    }
    fn sign(&self, msg: &[u8], ctx: &[u8]) -> std::result::Result<Signature, CapTpError> {
        if ctx == BELT_LATCH_MLDSA_CTX {
            let bytes = [self.prefix.as_slice(), &hash(ctx, &[msg])].concat();
            archive::commit(self.portal, self.dir, self.slot, &bytes)
                .map_err(|_| CapTpError::SigningFailed)?;
        }
        self.signer.sign(msg, ctx)
    }
}

impl Policy {
    // EquivocationProof compares (public key, Lair ID, sequence), even
    // across different vk_kernel deployments. Do not scope this by intent.
    pub(super) fn latch_domain(&self) -> Result<(AnchorPortalHost, Id)> {
        let guard = AnchorPortalHost::new(keccak256(b"LSOLEVM1/latch"), 1, 6, false)
            .map_err(WireError::nested)?;
        let slot = hash(
            BELT_LATCH_MLDSA_CTX,
            &[
                &self.executor,
                &self.lair_id.to_le_bytes(),
                &0u64.to_le_bytes(),
            ],
        );
        Ok((guard, slot))
    }

    pub(super) fn draft(&self, dir: &Path, pin: Pin) -> Result<Option<(Id, Confirmed, u64, Id)>> {
        let (guard, key) = self.latch_domain()?;
        let Some(id) = archive::head(&guard, dir, key)? else {
            return Ok(None);
        };
        let bytes = archive::read(dir, id)?;
        let mut r = WireReader::new(&bytes)?;
        require(
            r.arr::<32>()? == pin.admission,
            "latch assigned to another admission",
        )?;
        let era = r.u64()?;
        let proof = Confirmed::decode(r.blob(56000)?)?;
        let message = r.arr()?;
        r.end()?;
        Ok(Some((id, proof, era, message)))
    }

    /// For the trusted completion service. Return the original authorization
    /// and exact immutable draft. Only a digest challenge goes to the holder.
    pub fn finish_binding(&self, dir: &Path, pin: Pin) -> Result<(Vec<u8>, Id)> {
        let (_, approved) = self.original(dir)?;
        let (draft, _, _, _) = self.draft(dir, pin)?.ok_or(WireError::Invalid("no prepared latch"))?;
        Ok((approved, draft))
    }

    /// Complete an interrupted signature with only the original pin and
    /// executor. A different clock cannot change an already chosen callback.
    pub fn resume<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
        executor: &dyn WormholeSigner,
    ) -> Result<Id> {
        let (_, proof, era, _) = self
            .draft(dir, pin)?
            .ok_or(WireError::Invalid("no prepared latch"))?;
        self.settle(dir, pin, home, era, &proof, executor)
    }

    pub fn settle<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
        era: u64,
        proof: &Confirmed,
        executor: &dyn WormholeSigner,
    ) -> Result<Id> {
        let mut s = self.load(dir, pin, home)?;
        let encoded = proof.encode()?;
        let _signing_lock = archive::signing_lock(dir, pin.admission)?;
        let era = if let Some((_, prepared, original, _)) = self.draft(dir, pin)? {
            require(
                prepared.encode()? == encoded,
                "different terminal observation",
            )?;
            if let Some(id) = archive::head(&s.portal, dir, pin.admission)? {
                self.replay(dir, pin, s, id)?;
                return Ok(id);
            }
            original
        } else {
            require(
                archive::head(&s.portal, dir, pin.admission)?.is_none(),
                "missing latch decision",
            )?;
            era
        };
        let (guard, key) = self.latch_domain()?;
        let mut w = WireWriter::new();
        w.raw(&pin.admission);
        w.u64(era);
        w.blob(&encoded);
        let signer = Guard {
            dir,
            portal: &guard,
            slot: key,
            prefix: w.finish(),
            signer: executor,
        };
        let (_, frame, latch) = s.apply(self, pin, era, proof, &signer)?;
        let draft =
            archive::head(&guard, dir, key)?.ok_or(WireError::Invalid("lost latch decision"))?;
        archive::commit(
            &s.portal,
            dir,
            pin.admission,
            &[draft.as_slice(), &frame, &latch].concat(),
        )
    }

    fn replay<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        mut s: Session<A, F>,
        id: Id,
    ) -> Result<Outcome> {
        let bytes = archive::read(dir, id)?;
        let mut r = WireReader::new(&bytes)?;
        let (draft, proof, era, message) = self
            .draft(dir, pin)?
            .ok_or(WireError::Invalid("missing latch decision"))?;
        require(r.arr::<32>()? == draft, "changed latch decision")?;
        let signer = Saved {
            key: &self.executor,
            frame: r.arr()?,
            latch: r.arr()?,
        };
        r.end()?;
        let (out, _, _) = s.apply(self, pin, era, &proof, &signer)?;
        let entry = s
            .home
            .latch
            .history()
            .first()
            .ok_or(WireError::Invalid("missing latch"))?;
        require(
            hash(BELT_LATCH_MLDSA_CTX, &[&entry.sign_message()]) == message,
            "changed latch message",
        )?;
        Ok(out)
    }

    /// Read a terminal receipt without signing authority. Any known
    /// independent terminal ID must agree with the directory.
    pub fn recover_at<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
        latest: Option<Id>,
    ) -> Result<Outcome> {
        let s = self.load(dir, pin, home)?;
        let id = archive::head(&s.portal, dir, pin.admission)?
            .ok_or(WireError::Invalid("terminal unavailable"))?;
        require(
            latest.is_none_or(|known| known == id),
            "terminal guard mismatch",
        )?;
        self.replay(dir, pin, s, id)
    }

    pub fn recover<A: CallAuthenticator, F: FloorChecker>(
        &self,
        dir: &Path,
        pin: Pin,
        home: Lair<A, F>,
    ) -> Result<Outcome> {
        self.recover_at(dir, pin, home, None)
    }
}
