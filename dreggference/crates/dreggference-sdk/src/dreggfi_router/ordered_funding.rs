//! Recover a selected Lair award under the existing exclusive market lock.
//! The portal link is the decision. A prepared snapshot alone has no authority.
//! The caller must verify the grant and transition before offering the award.
use super::{head_bytes, io_error, publish, read, sha256, ChainShieldedPool, LocalMarket, Pin};
use panzk_zkvm::anchor_powercall::{AnchorPortalHost, Publication};

const RECORD: &str = "market-funding-intent";
const TAG: &[u8] = b"DREGGFI/LOCAL-MARKET/FUNDING/v1";
const SIZE: usize = 6 * 32;

#[cfg(feature = "test-funding-interruption")]
pub(super) fn interrupt(phase: &str) {
    if std::env::var("DREGG_TEST_FUNDING_CUT").as_deref() == Ok(phase) {
        std::process::exit(77);
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FundingAward {
    kernel: Pin,
    predecessor: Pin,
    signed_award: Pin,
}

impl FundingAward {
    pub fn new(portal: &AnchorPortalHost, predecessor: Pin, signed_award: Pin) -> Self {
        Self {
            kernel: portal.vk_kernel(),
            predecessor,
            signed_award,
        }
    }

    /// Bind the exact accepted checkpoint, including its refund and delivery.
    pub fn successor(self, funded: Pin) -> Pin {
        sha256(&[
            b"DREGGFI/LOCAL-MARKET/AWARD/v1",
            &self.signed_award,
            &funded,
        ])
    }

    // Publication lookup uses only the kernel and predecessor. Never use this
    // fresh instance to infer a Lair state or sign another authorization.
    fn publication(self) -> Result<AnchorPortalHost, String> {
        AnchorPortalHost::new(self.kernel, 20, 6, true)
            .map_err(|e| format!("funding portal: {e:?}"))
    }

    fn record(self, history: &[Pin], funded: Pin) -> Vec<u8> {
        let base = sha256(&[&head_bytes(history)]);
        let mut bytes = [
            self.kernel,
            self.predecessor,
            self.signed_award,
            base,
            funded,
        ]
        .concat();
        bytes.extend(sha256(&[TAG, &bytes]));
        bytes
    }
}

impl LocalMarket {
    /// Commit an already verified, nonempty funding transition. As for
    /// commit(), a storage error requires reopening before another action.
    pub fn commit_funding(
        &mut self,
        pool: ChainShieldedPool,
        award: FundingAward,
        expected: Pin,
    ) -> Result<Pin, String> {
        self.preserve_tickets(&pool)?;
        self.commit_inner(pool, Some(award), Some(expected))
    }

    fn stage_funding(&self, award: FundingAward, funded: Pin) -> Result<(), String> {
        publish(
            &self.directory,
            &self.root.join(RECORD),
            &award.record(&self.history, funded),
            false,
        )
    }

    pub(super) fn select_funding(&self, award: FundingAward, funded: Pin) -> Result<(), String> {
        let portal = award.publication()?;
        if portal
            .published_successor(&self.root, award.predecessor)
            .map_err(|e| e.to_string())?
            .is_some()
        {
            return Err("buyer grant already consumed".into());
        }
        self.stage_funding(award, funded)?;
        #[cfg(feature = "test-funding-interruption")]
        interrupt("prepared");
        let decision = portal
            .publish_successor(&self.root, award.predecessor, award.successor(funded))
            .map_err(|e| e.to_string())?;
        if decision != Publication::Published {
            return Err("buyer award already published, reopen market".into());
        }
        #[cfg(feature = "test-funding-interruption")]
        interrupt("selected");
        Ok(())
    }

    pub(super) fn clear_funding_record(&self) -> Result<(), String> {
        std::fs::remove_file(self.root.join(RECORD)).map_err(io_error)?;
        self.directory.sync_all().map_err(io_error)
    }

    /// A fresh writer resolves any interrupted publication before seeing
    /// this head. Recovery can never select a new grant or sign on its behalf.
    pub(super) fn finish_interrupted_funding(&mut self) -> Result<(), String> {
        let path = self.root.join(RECORD);
        if !path.try_exists().map_err(io_error)? {
            return Ok(());
        }
        let bytes = read(&path, SIZE)?;
        if bytes.len() != SIZE || sha256(&[TAG, &bytes[..SIZE - 32]]) != bytes[SIZE - 32..] {
            return Err("invalid funding recovery record".into());
        }
        let word = |i: usize| -> Pin { bytes[i..i + 32].try_into().unwrap() };
        let award = FundingAward {
            kernel: word(0),
            predecessor: word(32),
            signed_award: word(64),
        };
        let funded = word(128);
        let advanced = self.pin() == Some(funded);
        let base = if advanced {
            &self.history[..self.history.len() - 1]
        } else {
            &self.history
        };
        if sha256(&[&head_bytes(base)]) != word(96) || base.contains(&funded) {
            return Err("funding recovery differs from ordered history".into());
        }
        let choice = award
            .publication()?
            .published_successor(&self.root, award.predecessor)
            .map_err(|e| e.to_string())?;
        match choice {
            None if !advanced => (), // A never-selected preparation cannot move funds.
            Some(selected) if selected == award.successor(funded) => {
                if !advanced {
                    let candidate = self.read_snapshot(funded)?;
                    self.preserve_tickets(&candidate)?;
                    self.commit_inner(candidate, None, Some(funded))?;
                }
            }
            _ => return Err("funding record conflicts with portal selection".into()),
        }
        self.clear_funding_record()
    }
}
