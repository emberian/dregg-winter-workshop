// SPDX-License-Identifier: AGPL-3.0-or-later
//! A relayer can sponsor the inbox rent for any settled return call.
//! The caller and the venue accounts come from the exit, not the relayer.

use crate::l1::{L1Rpc, VaultClient};
use dsig_solana_wire::{bridge_vault as v, claim_run::TOKEN, ledger_run::bytes};
use panzk_zkvm::solana_squared::batch::ExitTreeV3;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;

type Key = [u8; 32];

fn record(program: &Address, vault: &Key, seed: &[u8], index: u64) -> Address {
    Address::find_program_address(&[seed, vault, &index.to_le_bytes()], program).0
}

/// Rebuild this instruction if another deposit advanced the inbox. The vault
/// checks both record PDAs, the exit path and the live bitmap during the CPI.
pub fn instruction(
    program: Address, trampoline: Address, sponsor: Address, opener: Address, first: u64,
    tree: &ExitTreeV3<'_>, index: usize, from: &Key, call: &[u8],
) -> Result<Instruction, String> {
    let parsed = v::Call::read_trampoline(call).ok_or("invalid return call")?;
    let terms = parsed.sweep.ok_or("missing return terms")?;
    let vault = tree.vault();
    let x = tree.exits().get(index).ok_or("missing exit")?;
    let caller = Address::find_program_address(&[v::CALLER_SEED, vault, from], &trampoline).0;
    let guard = Address::find_program_address(&[v::TRAMPOLINE_SEED, vault], &trampoline).0;
    let target = Address::new_from_array(*parsed.program);
    let forbidden = [program, trampoline, guard, Address::new_from_array(*vault)];
    if x.mint != [0; 32] || x.decimals != 0 || x.amount == 0 || x.call_hash != bytes(&v::call_digest(from, call))
        || x.recipient != caller.to_bytes() || parsed.accounts().next() != Some((caller.as_array(), true))
        || caller == sponsor || caller == opener || forbidden.contains(&target)
        || parsed.accounts().any(|(k, _)| forbidden.contains(&Address::new_from_array(*k)))
    {
        return Err("the return call does not match this native exit or its caller".into());
    }
    let path = tree.path(index).ok_or("missing exit path")?;
    let claim = v::encode_claim_exit_v3(tree.batch_seq(), index as u64, x, &path);
    let outbox = record(&program, vault, v::OUTBOX_V3_SEED, tree.batch_seq());
    let reserve = Address::find_program_address(&[v::RESERVE_V3_SEED, vault, &terms.out_mint], &program).0;
    let inbox = |seq| record(&program, vault, v::INBOX_V3_SEED, seq);
    let next = first.checked_add(1).ok_or("inbox exhausted")?;
    let ro = |a| AccountMeta::new_readonly(a, false);
    let rw = |a| AccountMeta::new(a, false);
    let mut accounts = vec![rw((*vault).into()), rw(outbox), rw(caller), rw(opener), ro(guard), ro(program), ro(target)];
    accounts.extend(parsed.accounts().map(|(k, w)| if w { rw((*k).into()) } else { ro((*k).into()) }));
    accounts.extend([ro(terms.out_mint.into()), rw(reserve), ro(TOKEN.into()), ro([0; 32].into()),
        rw(inbox(first)), rw(inbox(next)), AccountMeta::new(sponsor, true)]);
    Ok(Instruction { program_id: trampoline, accounts, data: v::encode_trampoline_v3(&claim, from, call) })
}

impl<R: L1Rpc> VaultClient<R> {
    pub fn invoke_swept_exit(&self, tree: &ExitTreeV3<'_>, index: usize, from: &Key, call: &[u8], sponsor: &Keypair) -> Result<u64, String> {
        if tree.vault() != &self.vault_address || index >= tree.exits().len() { return Err("wrong vault or exit".into()); }
        let program = Address::new_from_array(self.program_id);
        let trampoline = self.trampoline_program_id.ok_or("missing trampoline")?;
        let outbox = record(&program, tree.vault(), v::OUTBOX_V3_SEED, tree.batch_seq());
        let a = self.account(&outbox)?.filter(|a| a.owner == self.program_id).ok_or("missing vault outbox")?;
        let r = v::BatchOutboxV3::from_bytes(&a.data).ok_or("invalid outbox")?;
        if r.exits_count != tree.exits().len() as u64 || r.exits_merkle_root != tree.root() || r.is_claimed(index) {
            return Err("no matching unclaimed exit".into());
        }
        let ix = instruction(program, trampoline.into(), sponsor.pubkey(), r.opener.into(), self.head()?.total, tree, index, from, call)?;
        self.send(&[ix], &[sponsor], 1_400_000)
    }
}

#[test]
fn sponsor_can_only_fund_the_committed_sweep() {
    let program = Address::new_from_array([1; 32]);
    let trampoline = Address::new_from_array([2; 32]);
    let (vault, from) = ([3; 32], [4; 32]);
    let payer = Address::new_from_array([5; 32]);
    let caller = Address::find_program_address(&[v::CALLER_SEED, &vault, &from], &trampoline).0;
    let venue = [&[6u8; 32][..], &[0, 2], caller.as_ref(), &[1], &[7; 32], &[1], &[0xf2, 60]].concat();
    let terms = v::ReturnSweep { out_mint: [8; 32], min_out: 42, stealth_out_recipient: [9; 32], stealth_refund_recipient: [10; 32], recovery: [11; 32] };
    let mut call = terms.bind(&venue).unwrap();
    let exits = [v::ExitV3 { mint: [0; 32], amount: 100, decimals: 0, recipient: caller.to_bytes(), call_hash: bytes(&v::call_digest(&from, &call)) }];
    let tree = ExitTreeV3::new(&vault, 3, &exits).unwrap();
    let build = |call: &[u8], first| instruction(program, trampoline, payer, payer, first, &tree, 0, &from, call);
    let ix = build(&call, 8).unwrap();
    assert_eq!(ix.accounts.len(), 16);
    assert_eq!(ix.accounts[7].pubkey, caller);
    assert_eq!(ix.accounts[13].pubkey, record(&program, &vault, v::INBOX_V3_SEED, 8));
    assert_eq!(ix.accounts[14].pubkey, record(&program, &vault, v::INBOX_V3_SEED, 9));
    assert_eq!(ix.accounts.iter().filter(|m| m.is_signer).map(|m| m.pubkey).collect::<Vec<_>>(), [payer]);
    assert!(build(&call, u64::MAX).is_err());
    *call.last_mut().unwrap() ^= 1;
    assert!(build(&call, 8).is_err());
}
