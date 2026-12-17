//! Bind the checked debit and consumed Bushel capability to one ordered
//! award. The trusted market directory orders decisions across fresh Lairs.
//! The Anchorcall itself moves no money. Pool5 still checks the funding action.
use super::super::{ReceiptPqKey, Result};
use super::{debit, grant::Home};
use dreggference_wire::{
    mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    receipt::sha256,
};
use dsig_field::keccak::digest50_framed as digest50;
use panzk_zkvm::{
    anchor_powercall::{
        AnchorPortalHost, AnchorcallEmitCommits, AnchorcallFrame, AnchorcallHostIo,
        AnchorcallNullifierBurn, Publication,
    },
    bushel_host::CapTable,
    captp_vat::{CapTpError, WormholeSigner},
    layerless_spine::NullifierClass,
};
use std::path::Path;

struct Executor<'a>(&'a ReceiptPqKey);
impl WormholeSigner for Executor<'_> {
    fn public_key(&self) -> [u8; MLDSA44_PK_LEN] {
        *self.0.pk()
    }

    fn sign(
        &self,
        msg: &[u8],
        ctx: &[u8],
    ) -> std::result::Result<[u8; MLDSA44_SIG_LEN], CapTpError> {
        self.0
            .sign_message(msg, ctx)
            .ok_or(CapTpError::SigningFailed)
    }
}

/// Called only after replaying the signed grant turns and verifying the
/// SemVM debit for this winner. Neither the proof nor an operator supplies
/// an Anchorcall frame. Recovery reconstructs the private signed latch and
/// portal but may never create a missing decision or authorize new funding.
pub(super) fn publish(
    home: &mut Home,
    agent: &ReceiptPqKey,
    predecessor: [u8; 32],
    winner: [u8; 32],
    dir: &Path,
    recovering: bool,
) -> Result<(AnchorPortalHost, [u8; 50])> {
    if home.vat.principal != 7
        || home.vat.mldsa44_pk != *agent.pk()
        || home.vat.vat_id != home.lair_id
        || home.latch.lair_id() != home.lair_id
        || home.latch.next_seq() != 0
        || home.bushel.cap_turn_seq(7) != 1
        || home.bushel.caps().table_root() != CapTable::new().table_root()
        || !home.bushel.verify_log()
    {
        return Err("expected a fresh buyer Lair with authenticated grant turns".into());
    }
    // The publication path is a function of (kernel, predecessor). Neither
    // the offer, agent nor selected proof may create a second namespace.
    let kernel = sha256(&[b"dreggference/market/buyer-reservation/v1"]);
    let mut portal = AnchorPortalHost::new(kernel, 20, 6, true)
        .map_err(|e| format!("buyer anchor setup: {e:?}"))?;
    let prior = portal.published_successor(dir, predecessor)?;
    if recovering != prior.is_some() {
        return Err(if recovering {
            "missing original buyer decision"
        } else {
            "buyer grant already consumed"
        }
        .into());
    }

    let log = home.bushel.log_head();
    let award = sha256(&[
        b"dreggference/market/award/v1",
        &debit::book_id()?,
        &predecessor,
        &winner,
        home.bushel.host_id(),
        &log,
        &agent.pk_hash(),
    ]);
    let frame = AnchorcallFrame {
        vk_kernel: kernel,
        read_roots: portal.current_read_roots(),
        burn_nullifiers: vec![AnchorcallNullifierBurn {
            class: NullifierClass::Eternal,
            nullifier: digest50(b"market.reserve.consume.v1", &[&kernel, &predecessor]),
        }],
        emit_commits: AnchorcallEmitCommits {
            commitments: vec![digest50(b"market.reserve.award.v1", &[&kernel, &award])],
            da_payload_root: award,
        },
        host_io: AnchorcallHostIo::default(),
    };
    let authorized = frame.statement_digest();
    let (eternal, mortal) = portal
        .prepare_burn_witnesses(&frame.burn_nullifiers)
        .map_err(|e| format!("buyer anchor witnesses: {e:?}"))?;
    let previous = home.latch.clone();
    let (_, entry) = home
        .dispatch_anchorcall(
            &mut portal,
            &frame,
            eternal.as_ref(),
            &mortal,
            |vk, stmt| *vk == kernel && *stmt == authorized,
            &Executor(agent),
        )
        .map_err(|e| format!("buyer anchor dispatch: {e:?}"))?;

    // Keep a staging signature private until the exclusive publication
    // succeeds. A competing writer can win between preflight and link.
    let accept = || -> Result<_> {
        if !entry.verify(agent.pk()) {
            return Err("buyer latch signature failed".into());
        }
        let choice = sha256(&[
            b"dreggference/market/signed-award/v1",
            &award,
            &entry.next_head,
            &entry.signature,
        ]);
        if let Some(expected) = prior {
            if expected != choice {
                return Err("buyer recovery differs from the ordered award".into());
            }
        } else if portal.publish_successor(dir, predecessor, choice)? != Publication::Published {
            return Err("concurrent buyer grant consumption".into());
        }
        Ok(digest50(
            b"market.registered-replay.authority.v1",
            &[&choice, &log, &entry.next_head],
        ))
    };
    match accept() {
        Ok(book) => Ok((portal, book)),
        Err(e) => {
            home.latch = previous;
            Err(e)
        }
    }
}

#[test]
fn retained_award_reconstructs_the_same_signed_portal_only() -> Result<()> {
    use super::grant;
    let ledger = tempfile::tempdir()?;
    let root = ledger.path();
    let predecessor = [31; 32];
    let award = [32; 32];
    let owner = ReceiptPqKey::from_xi(&[33; 32]);
    let agent = ReceiptPqKey::from_xi(&[34; 32]);
    let turns = grant::issue(predecessor, &owner, &agent, 11)?;
    let owner_pk = *owner.pk();
    drop(owner);
    let open = || grant::open(predecessor, &owner_pk, &agent, 11, &turns);
    let mut first = open()?;
    assert!(publish(&mut first, &agent, predecessor, award, root, false).is_err());
    let approval = grant::consume(&mut first, &agent, 9, award, None)?;
    assert!(publish(&mut first, &agent, predecessor, award, root, true).is_err());
    assert_eq!(root.read_dir()?.count(), 0);
    let (issued, book) = publish(&mut first, &agent, predecessor, award, root, false)?;
    assert_eq!(first.latch.next_seq(), 1);
    let original = issued.published_successor(root, predecessor)?.unwrap();

    let mut cold = open()?;
    grant::consume(&mut cold, &agent, 9, award, Some(&approval))?;
    assert!(publish(&mut cold, &agent, predecessor, award, root, false).is_err());
    assert!(publish(&mut cold, &agent, predecessor, [35; 32], root, true).is_err());
    assert_eq!(cold.latch.next_seq(), 0);
    let (restored, recovered_book) = publish(&mut cold, &agent, predecessor, award, root, true)?;
    assert_eq!(restored.current_read_roots(), issued.current_read_roots());
    assert_eq!(first.latch.head(), cold.latch.head());
    assert_eq!(book, recovered_book);
    assert_eq!(
        restored.published_successor(root, predecessor)?,
        Some(original)
    );
    assert_eq!(root.read_dir()?.count(), 1);
    Ok(())
}
