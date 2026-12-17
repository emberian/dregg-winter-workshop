//! Operator-local compact D12 receipt recovery and spend proving.
//! Paths authenticate inclusion only. The caller retains channel/amount authority
//! and authenticates the ordered root; this module does not establish finality.
//! Both registered and encrypted workshop payouts can use this verifier.
//! The caller first checks the exact lease, tick, nullifier and host pin.
pub mod tree;
pub mod circulate;
use dreggference_wire::pool5_payword::Pool5PayWordSettlePublic;
use dsig_solana_wire::{pcs::SolanaSecurityTier, prover::ProvedSlab};
const QUOTE: [u8; 32] = [9; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Public settlement fields plus the worker's independently held authority.
/// Uses the workshop's D12 domain and fixed payout destination.
pub struct Delivery<'a> {
    pub stmt: &'a Pool5PayWordSettlePublic,
    pub proof: &'a ProvedSlab,
    pub envelopes: &'a [Vec<u8>],
    pub vault: &'a WasmPool5Vault,
    pub tier: SolanaSecurityTier,
    /// Independently checked funded amount, in quote base units.
    pub reserved: u64,
    /// Channel expiry from the worker's own retained reservation.
    pub expiry: u64,
}

use dreggference_sdk::dreggfi_router::{draw_os_bytes, ChainDomain};
use dreggference_wire::{
    pool5::{pool5_spend_binding, DrgPool5Note, Pool5SpendPublic},
    pool5_discovery::{v3_envelope, TREE_POOL5_L1},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{pool5_payword_binding, pool5_payword_d12_vk, PAYWORD_SETTLE_MODE_TICKS},
    pool_spend::QuadStep,
};
use panzk_passkey_wasm::pool5::{
    verify_pool5_proof, Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};
use std::io::Read;

fn entropy<const N: usize>() -> Result<[u8; N]> {
    Ok(draw_os_bytes().map_err(|e| format!("wallet entropy: {e:?}"))?)
}
fn word(input: &mut &[u8]) -> Result<[u8; 32]> {
    let mut out = [0; 32];
    input.read_exact(&mut out)?;
    Ok(out)
}
fn destination() -> [u8; 32] {
    pool5_spend_binding(&[1; 32], &[3; 32], &[81; 32], &[82; 32], 0, &[0; 32])
}

/// Check the claim proof and open exactly the authorized proceeds. No
/// spend authorization is produced here, even for a full-value receipt.
fn check_claim(
    claim: &Delivery<'_>,
    due: u64,
    first: u32,
    paths: &[Vec<QuadStep>],
    settled_root: [u8; 32],
) -> Result<Pool5VaultInput> {
    let s = claim.stmt;
    let scope = ChainDomain::Solana {
        cluster_genesis: [2; 32],
        program_id: [1; 32],
        pool_id: [3; 32],
    }
    .pool_scope();
    let count = 1 + usize::from(s.payer_refund_cm != [0; 32]);
    tree::check_room(first, count == 2)?;
    if due > claim.reserved
        || (due < claim.reserved) != (count == 2)
        || due == 0
        || s.pool_scope != scope
        || s.expiry_slot != claim.expiry
        || s.settle_mode != PAYWORD_SETTLE_MODE_TICKS
        || s.payee_proceeds_cm == [0; 32]
        || paths.len() != count
        || claim.envelopes.len() != count
    {
        return Err("unexpected compact payout terms".into());
    }
    // A positive claim is admissible at any slot before the channel expiry.
    // The ledger that ordered this one applied that gate at its own slot.
    s.check_onchain_invariants(claim.expiry.saturating_sub(1))
        .map_err(|e| format!("claim invariants: {e:?}"))?;
    let cms = [s.payee_proceeds_cm, s.payer_refund_cm];
    for (i, path) in paths.iter().enumerate() {
        let index = first
            .checked_add(i as u32)
            .ok_or("receipt index overflow")?;
        tree::check_path(cms[i], index, settled_root, path)?;
    }
    let frames: Vec<_> = claim.envelopes.iter().map(Vec::as_slice).collect();
    let memo = pool5_joinsplit_memo_hash(&frames);
    if count == 2
        && (v3_envelope(frames[0], TREE_POOL5_L1, 0).is_none()
            || v3_envelope(frames[1], TREE_POOL5_L1, 1).is_none())
    {
        return Err("invalid paired payout framing".into());
    }
    let binding = pool5_payword_binding(
        &[1; 32],
        &[3; 32],
        &scope,
        claim.expiry,
        PAYWORD_SETTLE_MODE_TICKS,
        &[79; 32],
        &[80; 32],
        &memo,
    );
    let (vk, digest) = pool5_payword_d12_vk();
    if s.binding != binding
        || claim.proof.vk_digest != *digest
        || claim.proof.batch_count != 1
        || claim.proof.statements_root != s.statements_root()
    {
        return Err("claim proof or memo binding differs".into());
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, claim.proof, claim.tier)
        .map_err(|e| format!("claim proof refused: {e:?}"))?;
    open_proceeds(
        claim.vault,
        scope,
        due,
        first,
        paths,
        settled_root,
        cms,
        &frames,
    )
}

#[allow(clippy::too_many_arguments)]
fn open_proceeds(
    vault: &WasmPool5Vault,
    scope: [u8; 32],
    due: u64,
    first: u32,
    paths: &[Vec<QuadStep>],
    settled_root: [u8; 32],
    cms: [[u8; 32]; 2],
    frames: &[&[u8]],
) -> Result<Pool5VaultInput> {
    if frames.len() != paths.len() || !(1..=2).contains(&frames.len()) {
        return Err("wrong delivery shape".into());
    }
    let memo = pool5_joinsplit_memo_hash(frames);
    let notes = if frames.len() == 2 {
        vault.scan_pool5_joinsplit_memos(
            &scope,
            TREE_POOL5_L1,
            &settled_root,
            first.into(),
            &cms,
            [&paths[0], &paths[1]],
            &memo,
            [frames[0], frames[1]],
        )?
    } else {
        let mut notes = vault.scan_pool5_discovery_memos(&scope, &[frames[0]]);
        if let [note] = notes.as_mut_slice() {
            note.leaf_idx = first.into();
            note.nullifier = vault.compute_nullifier(&note.commitment, note.leaf_idx, &scope);
        }
        notes
    };
    let [note] = notes.as_slice() else {
        return Err("expected exactly one operator receipt".into());
    };
    if note.leaf_idx != u64::from(first)
        || note.note.owner_root != vault.owner_root()
        || !note.note.is_standard()
        || note.note.asset_id != QUOTE
        || note.note.amount != due
        || note.commitment != cms[0]
        || note.note.commitment() != cms[0]
        || note.nullifier != vault.compute_nullifier(&cms[0], first.into(), &scope)
    {
        return Err("opened receipt differs from authorized payout".into());
    }
    Ok(Pool5VaultInput {
        note: note.note.clone(),
        is_dummy: false,
        leaf_idx: first.into(),
        path: paths[0].clone(),
    })
}

/// Return nf0, nf1, three output commitments, then the raw D12 spend proof.
/// Cached responses are reverified against this exact opened receipt and root.
pub fn spend(
    claim: &Delivery<'_>,
    due: u64,
    first: u32,
    paths: &[Vec<QuadStep>],
    settled_root: [u8; 32],
    cached: Option<&[u8]>,
) -> Result<Vec<u8>> {
    let input = check_claim(claim, due, first, paths, settled_root)?;
    let scope = claim.stmt.pool_scope;
    let vault = claim.vault;
    Ok(prove_opened(input, vault, scope, settled_root, claim.tier, cached)?.1)
}

/// Re-verify the refreshed position before proving an independent full exit.
/// The caller authenticates the receipt and signs the separate spend intent.
pub fn prove_opened(
    input: Pool5VaultInput,
    vault: &WasmPool5Vault,
    scope: [u8; 32],
    settled_root: [u8; 32],
    tier: SolanaSecurityTier,
    cached: Option<&[u8]>,
) -> Result<(Pool5SpendPublic, Vec<u8>)> {
    if input.is_dummy
        || !input.note.is_standard()
        || input.note.asset_id != QUOTE
        || input.note.owner_root != vault.owner_root()
        || input.note.amount == 0
    {
        return Err("expected standard positive operator receipt".into());
    }
    tree::check_path(
        input.note.commitment(),
        input.leaf_idx.try_into()?,
        settled_root,
        &input.path,
    )?;
    let due = input.note.amount;
    let expected_nf = vault.compute_nullifier(&input.note.commitment(), input.leaf_idx, &scope);
    let response = if let Some(bytes) = cached {
        if bytes.len() <= 160 || bytes.len() > 16 << 20 {
            return Err("invalid cached spend length".into());
        }
        bytes.to_vec()
    } else {
        let owner = vault.owner_root();
        let zero = || -> Result<_> { Ok(DrgPool5Note::standard(QUOTE, 0, owner, entropy()?)) };
        let request = Pool5SpendRequest {
            mode: Pool5DepthMode::ProductionD12,
            tier: tier,
            pool_scope: scope,
            pool_root: settled_root,
            tx_asset_id: QUOTE,
            inputs: [input, Pool5VaultInput::dummy(12, owner, entropy()?)],
            outputs: [zero()?, zero()?, zero()?],
            pub_out: due,
            reveal_pub_asset_when_zero: false,
            binding: destination(),
        };
        let proved = vault.prove_spend(&request, &entropy()?)?;
        if proved.statement.nf0 != expected_nf
            || proved.statement.cm_out != request.outputs.map(|n| n.commitment())
        {
            return Err("generated spend differs from opened receipt".into());
        }
        let mut bytes = Vec::new();
        for field in [proved.statement.nf0, proved.statement.nf1]
            .into_iter()
            .chain(proved.statement.cm_out)
        {
            bytes.extend(field);
        }
        bytes.extend(proved.proof_bytes);
        bytes
    };
    let mut proof = response.as_slice();
    let statement = Pool5SpendPublic {
        pool_root: settled_root,
        pool_scope: scope,
        nf0: word(&mut proof)?,
        nf1: word(&mut proof)?,
        cm_out: [word(&mut proof)?, word(&mut proof)?, word(&mut proof)?],
        pub_asset: QUOTE,
        pub_out: due,
        binding: destination(),
    };
    if statement.nf0 != expected_nf
        || statement.nf0 == [0; 32]
        || statement.nf1 == [0; 32]
        || statement.nf0 == statement.nf1
        || statement.cm_out.contains(&[0; 32])
    {
        return Err("spend differs from receipt or has invalid markers".into());
    }
    verify_pool5_proof(Pool5DepthMode::ProductionD12, &statement, tier, tier, proof)?;
    Ok((statement, response))
}

/// Joint opening of the retained funding note and the current append edge.
/// Authenticate the host, count, root, and unspent status before use.
pub struct FundingWitness<'a> {
    pub bytes: &'a [u8],
    pub leaf: [u8; 32],
    pub index: u32,
    pub first: u32,
    pub root: [u8; 32],
}
impl FundingWitness<'_> {
    /// Use this refreshed channel path to prove a settlement.
    pub fn path(&self) -> Result<Vec<QuadStep>> {
        Ok(tree::verify(
            self.bytes,
            self.leaf,
            self.index,
            self.first,
            self.root,
            &[],
        )?
        .0)
    }
    /// Verify a claim and the private receipt against the current unspent
    /// funding witness. Return the post-claim root without authorizing a debit.
    pub fn retain(&self, delivery: &Delivery<'_>, nf: [u8; 32], due: u64) -> Result<[u8; 32]> {
        let s = delivery.stmt;
        if s.pool_root != self.root || s.nf != nf {
            return Err("wrong claim root or channel".into());
        }
        let outputs = [s.payee_proceeds_cm, s.payer_refund_cm];
        let n = 1 + usize::from(outputs[1] != [0; 32]);
        let (_, paths, settled) = tree::verify(
            self.bytes,
            self.leaf,
            self.index,
            self.first,
            self.root,
            &outputs[..n],
        )?;
        check_claim(delivery, due, self.first, &paths, settled)?;
        Ok(settled)
    }

    /// Verify a claim on this root, open the worker receipt and prove its
    /// spend. Return the withdrawal packet and expected final note-tree root.
    /// Neither is a receipt of host acceptance.
    pub fn withdraw(
        &self,
        delivery: &Delivery<'_>,
        nf: [u8; 32],
        due: u64,
        cached: Option<&[u8]>,
    ) -> Result<(Vec<u8>, [u8; 32])> {
        let s = delivery.stmt;
        if s.pool_root != self.root || s.nf != nf {
            return Err("wrong claim root or channel".into());
        }
        let verify = |out: &[[u8; 32]]| {
            tree::verify(
                self.bytes, self.leaf, self.index, self.first, self.root, out,
            )
        };
        let mut output = vec![s.payee_proceeds_cm];
        if s.payer_refund_cm != [0; 32] {
            output.push(s.payer_refund_cm);
        }
        tree::check_room(self.first, output.len() == 2)?;
        let (_, paths, settled) = verify(&output)?;
        let packet = spend(delivery, due, self.first, &paths, settled, cached)?;
        for cm in packet.get(64..160).ok_or("short spend")?.chunks_exact(32) {
            output.push(cm.try_into()?);
        }
        let (_, _, final_root) = verify(&output)?;
        Ok((packet, final_root))
    }
}

/// Reopen an already authorized payment. Caller authenticates the signed
/// predecessor and ordered effect. Only ciphertexts and public path data
/// need to survive a restart. Check freshness separately before a new spend.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct RetainedNote {
    pub first: u32,
    pub prior_root: [u8; 32],
    pub witness: Vec<u8>,
    pub commitments: [[u8; 32]; 2],
    pub envelopes: Vec<Vec<u8>>,
}

impl RetainedNote {
    pub fn open(
        &self,
        vault: &WasmPool5Vault,
        terms: dreggference_sdk::dreggfi_router::local_market::RetainTerms,
        expected_effect: [u8; 32],
    ) -> Result<(Pool5VaultInput, [u8; 32])> {
        use dreggference_sdk::dreggfi_router::local_market::retain_effect;
        let scope = ChainDomain::Solana {
            cluster_genesis: [2; 32],
            program_id: [1; 32],
            pool_id: [3; 32],
        }
        .pool_scope();
        let count = 1 + usize::from(terms.due < terms.reserved);
        if terms.asset != QUOTE
            || self.envelopes.len() != count
            || (self.commitments[1] == [0; 32]) != (count == 1)
        {
            return Err("wrong retained receipt".into());
        }
        let outputs = &self.commitments[..count];
        let (_, paths, root) = tree::verify(
            &self.witness,
            terms.funding,
            terms.index,
            self.first,
            self.prior_root,
            outputs,
        )?;
        if retain_effect(terms, scope, self.first, root, outputs, &self.envelopes)?
            != expected_effect
        {
            return Err("retained proceeds differ from signed approval".into());
        }
        let frames: Vec<_> = self.envelopes.iter().map(Vec::as_slice).collect();
        let input = open_proceeds(
            vault,
            scope,
            terms.due,
            self.first,
            &paths,
            root,
            self.commitments,
            &frames,
        )?;
        Ok((input, root))
    }
}
