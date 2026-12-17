//! Bind the checked debit and consumed Bushel capability to one ordered
//! award. The trusted market directory orders decisions across fresh Lairs.
//! The Anchorcall itself moves no money. Pool5 still checks the funding action.
use super::super::{ReceiptPqKey, Result};
use super::{debit, grant::Home};
use dreggference_sdk::dreggfi_router::local_market::FundingAward;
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

pub(super) enum Mode {
    /// No shared market. The local fixture has no independent ordered head.
    Isolated,
    /// Prepare an award for the exclusive LocalMarket writer to publish.
    Prepare,
    /// Check an existing decision without creating a new one.
    Recover([u8; 32]),
}

/// Called only after replaying the signed grant turns and verifying the
/// SemVM debit for this winner. Neither the proof nor an operator supplies
/// an Anchorcall frame. Recovery reconstructs the private signed latch and
/// portal but may never create a missing decision or authorize new funding.
/// `start` is the network slot at which the buyer wrote the tender. The
/// portal's era is the buyer's slot from then on: the purchase advances it
/// with the network clock, and recovery rebuilds it at the same `start`.
pub(super) fn dispatch(
    home: &mut Home,
    agent: &ReceiptPqKey,
    predecessor: [u8; 32],
    winner: [u8; 32],
    dir: &Path,
    mode: Mode,
    start: u64,
) -> Result<(AnchorPortalHost, [u8; 50], FundingAward)> {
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
    let mut portal = AnchorPortalHost::new(kernel, start, 6, true)
        .map_err(|e| format!("buyer anchor setup: {e:?}"))?;
    let prior = portal.published_successor(dir, predecessor)?;
    let recovering = matches!(mode, Mode::Recover(_));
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
        let funding = FundingAward::new(&portal, predecessor, choice);
        if let Mode::Recover(pin) = mode {
            // Pre-upgrade receipts used the bare choice. Their buyer head
            // independently pins the ledger. Every new market award commits
            // to the funded ledger as well as the signed choice.
            if prior != Some(funding.successor(pin)) && prior != Some(choice) {
                return Err("buyer recovery differs from the ordered award".into());
            }
        } else if matches!(mode, Mode::Isolated)
            && portal.publish_successor(dir, predecessor, choice)? != Publication::Published
        {
            return Err("concurrent buyer grant consumption".into());
        }
        Ok((
            digest50(
                b"market.registered-replay.authority.v1",
                &[&choice, &log, &entry.next_head],
            ),
            funding,
        ))
    };
    match accept() {
        Ok((book, funding)) => Ok((portal, book, funding)),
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
    assert!(dispatch(&mut first, &agent, predecessor, award, root, Mode::Isolated, 20).is_err());
    let approval = grant::consume(&mut first, &agent, 9, award, None)?;
    assert!(dispatch(
        &mut first,
        &agent,
        predecessor,
        award,
        root,
        Mode::Recover([0; 32]),
        20,
    )
    .is_err());
    assert_eq!(root.read_dir()?.count(), 0);
    let (issued, book, _) = dispatch(&mut first, &agent, predecessor, award, root, Mode::Isolated, 20)?;
    assert_eq!(first.latch.next_seq(), 1);
    let original = issued.published_successor(root, predecessor)?.unwrap();

    let mut cold = open()?;
    grant::consume(&mut cold, &agent, 9, award, Some(&approval))?;
    assert!(dispatch(&mut cold, &agent, predecessor, award, root, Mode::Isolated, 20).is_err());
    assert!(dispatch(
        &mut cold,
        &agent,
        predecessor,
        [35; 32],
        root,
        Mode::Recover([0; 32]),
        20,
    )
    .is_err());
    assert_eq!(cold.latch.next_seq(), 0);
    let (restored, recovered_book, _) = dispatch(
        &mut cold,
        &agent,
        predecessor,
        award,
        root,
        Mode::Recover([0; 32]),
        20,
    )?;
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

#[test]
fn one_signed_award_selects_one_exact_funded_snapshot() -> Result<()> {
    use super::grant;
    use dreggference_sdk::dreggfi_router::{
        local_market::LocalMarket, ChainDomain, ChainShieldedPool,
    };
    use dreggference_wire::pool5::DrgPool5Note;

    let ledger = tempfile::tempdir()?;
    let root = ledger.path();
    let predecessor = [81; 32];
    let award = [82; 32];
    let owner = ReceiptPqKey::from_xi(&[83; 32]);
    let agent = ReceiptPqKey::from_xi(&[84; 32]);
    let turns = grant::issue(predecessor, &owner, &agent, 11)?;
    let owner_pk = *owner.pk();
    drop(owner);
    let open = || grant::open(predecessor, &owner_pk, &agent, 11, &turns);
    let mut first = open()?;
    let approval = grant::consume(&mut first, &agent, 9, award, None)?;
    let (portal, book, proposed) =
        dispatch(&mut first, &agent, predecessor, award, root, Mode::Prepare, 20)?;
    assert_eq!(portal.published_successor(root, predecessor)?, None);

    // Two claims about the same authorized debit with different placements.
    // This is a storage test. The paid rehearsal also verifies the D12 funding.
    let mut candidate = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: [3; 32],
        },
        12,
    )
    .unwrap();
    let note = |tag| DrgPool5Note::standard([9; 32], 9, [43; 32], [tag; 24]);
    candidate.deposit_note(note(1)).unwrap();
    let expected = candidate.export_ledger()?.1;
    assert!(LocalMarket::open(root)?
        .commit_funding(candidate.clone(), proposed, [0; 32])
        .is_err());
    assert_eq!(portal.published_successor(root, predecessor)?, None);
    let funded = LocalMarket::open(root)?.commit_funding(candidate.clone(), proposed, expected)?;
    assert_eq!(
        portal.published_successor(root, predecessor)?,
        Some(proposed.successor(funded))
    );
    candidate.deposit_note(note(2)).unwrap();
    assert!(LocalMarket::open(root)?
        .commit_funding(candidate.clone(), proposed, candidate.export_ledger()?.1)
        .is_err());
    let mut host = LocalMarket::open(root)?;
    assert_eq!(host.pin(), Some(funded));
    let later = host.commit(candidate)?;
    assert_ne!(later, funded);
    let mut cold = open()?;
    grant::consume(&mut cold, &agent, 9, award, Some(&approval))?;
    assert!(dispatch(
        &mut cold,
        &agent,
        predecessor,
        award,
        root,
        Mode::Recover(later),
        20,
    )
    .is_err());
    assert_eq!(cold.latch.next_seq(), 0);
    let (_, restored, _) = dispatch(
        &mut cold,
        &agent,
        predecessor,
        award,
        root,
        Mode::Recover(funded),
        20,
    )?;
    assert_eq!(book, restored);
    assert_eq!(first.latch.head(), cold.latch.head());
    assert_eq!(host.pin(), Some(later));
    Ok(())
}
