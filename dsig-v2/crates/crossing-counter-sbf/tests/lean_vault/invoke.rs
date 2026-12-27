// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clean-slate call-exit execution (`SolanaLift.Vault.Trampoline` -> `vault_node.so` `OP_CLAIM_EXIT (4)`
//! -> external target CPI):
//! `vault_node.so` has zero self-CPI and zero arbitrary external CPI. Stateless `trampoline.so` checks the
//! 424-byte `Vault` v3 layout (`trampoline_program` at offset `104`), verifies the `solana-squared.call/v1`
//! framed preimage against `call_hash`, CPIs `vault_node.so`'s 5-account `OP_CLAIM_EXIT (4)` (`481` bytes)
//! signed by `[SSQTRAMP, vault]` to set the exit bitmap FIRST and transfer attached native SOL, and then
//! CPIs the external target program signed only for `[SSQCALLR, vault, from]`.

use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::ledger_run::bytes as dg_bytes;

const TRAMPOLINE: Address = node::TRAMPOLINE_PROGRAM;
const FROM: [u8; 32] = [0x33; 32];
const PAID: u64 = 4_000_000;
const HAD: u64 = 2_000_000;

fn caller(vault: &Address) -> Address {
    Address::find_program_address(&[CALLER_SEED, vault.as_ref(), &FROM], &TRAMPOLINE).0
}
fn home() -> Address {
    life::who(0x44)
}

fn setup() -> Both {
    let mut b = node::both();
    b.clock(100, 1_000);
    let tramp_so = std::env::var("LEAN_TRAMPOLINE_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/trampoline.so", env!("CARGO_MANIFEST_DIR")));
    let tramp_bytes = std::fs::read(tramp_so).unwrap();
    for svm in [&mut b.lean, &mut b.older[1]] {
        svm.add_program(TRAMPOLINE, &tramp_bytes).unwrap();
    }
    let (vault, _, _) = node::init_clean_vault(&mut b, [0x77; 32], [0x55; 32], [0x11; 32], 50, 100, 300);
    let me = b.payer.pubkey();
    let inbox_0 = at(&[INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    let enq = encode_enqueue_v3(&[0; 32], 20_000_000, me.as_array(), &FROM, INBOX_KIND_DEPOSIT, 0, b"");
    node::send_lean(
        &mut b,
        PROGRAM,
        &[],
        node::metas(&enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_0.as_array(), *SYSTEM.as_array())),
        enq,
        &[],
    )
    .unwrap();
    b
}

fn call(program: Address, told: bool, accounts: &[(Address, bool)], data: &[u8]) -> Vec<u8> {
    let mut c = [program.as_ref(), &[told as u8, accounts.len() as u8]].concat();
    accounts.iter().for_each(|(k, w)| c.extend([k.as_ref(), &[*w as u8]].concat()));
    [c, data.to_vec()].concat()
}
fn moves(n: u64) -> Vec<u8> {
    [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat()
}

/// Settle a clean v3 batch containing the call exit at `index` (plus an optional dummy filler exit when `extra_sol > 0`
/// in addition to any preceding empty exits) and return `(accounts, data)`.
fn exit(b: &mut Both, to: Address, asked: &[u8], n: u64, index: usize, extra_sol: u64) -> (Vec<AccountMeta>, Vec<u8>) {
    let vault = b.vault;
    let me = b.payer.pubkey();
    let v_state = VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    let batch_seq = v_state.batch_seq;
    let call_hash = dg_bytes(&call_digest(&FROM, asked));

    let count = if extra_sol > 0 { (index + 2).max(2) } else { index + 1 };
    let mut exits = vec![
        ExitV3 {
            mint: [0; 32],
            amount: 0,
            decimals: 0,
            recipient: *me.as_array(),
            call_hash: [0; 32],
        };
        count
    ];
    exits[index] = ExitV3 {
        mint: [0; 32],
        amount: n,
        decimals: 0,
        recipient: *to.as_array(),
        call_hash,
    };
    if extra_sol > 0 {
        let other = if index == 0 { 1 } else { 0 };
        exits[other].amount = extra_sol;
    }

    let (exits_root, sibs) = exit_v3_proof(&H, vault.as_array(), &exits, index);
    let mut post_root = v_state.state_root;
    post_root[0] = post_root[0].wrapping_add(1);
    let consumed_chain = if v_state.consumed_seq == v_state.inbox_seq { [0; 32] } else { v_state.inbox_chain };
    let stmt = SettleStatementV3 {
        instance_id: *vault.as_array(),
        pre_root: v_state.state_root,
        post_root,
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: exits_root,
        exits_count: count as u32,
        exits_sol_total: n + extra_sol,
        proved_committee_root: v_state.committee_root,
        consumed_inbox_chain: consumed_chain,
        consumed_to: v_state.inbox_seq,
        l1_ref_slot: 100,
    };
    let rcpt = Address::new_from_array([0x69; 32]);
    let outbox = at(&[OUTBOX_V3_SEED, vault.as_ref(), &batch_seq.to_le_bytes()]);
    let key_id = [0xC1u8; 32];
    b.put(rcpt, node::DECIDER_PROGRAM, 10_000_000, stmt.to_verified_receipt(&key_id, &[1; 32], &[2; 32], me.as_array()).to_vec());
    node::send_lean(
        b,
        PROGRAM,
        &[],
        node::metas(&settle_v3_accounts(
            *me.as_array(),
            *vault.as_array(),
            *rcpt.as_array(),
            *outbox.as_array(),
            *SYSTEM.as_array(),
            *vault.as_array(),
            *vault.as_array(),
        )),
        vec![OP_SETTLE],
        &[],
    )
    .unwrap();

    let claim_ix = encode_claim_exit_v3(batch_seq, index as u64, &exits[index], &sibs);
    let tramp_pda = Address::find_program_address(&[TRAMPOLINE_SEED, vault.as_ref()], &TRAMPOLINE).0;
    let target_prog = Address::new_from_array(asked[..32].try_into().unwrap());
    let mut accounts = vec![rw(vault), rw(outbox), rw(to), rw(me), ro(tramp_pda), ro(PROGRAM), ro(target_prog)];
    if let Some(c) = Call::read_trampoline(asked) {
        accounts.extend(c.accounts().map(|(k, w)| AccountMeta {
            pubkey: Address::new_from_array(*k),
            is_signer: false,
            is_writable: w,
        }));
    }
    let data = encode_trampoline_v3(&claim_ix, &FROM, asked);
    (accounts, data)
}

fn giving(told: bool, n: u64) -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let mut b = setup();
    let from = caller(&b.vault);
    b.put(from, SYSTEM, HAD, vec![]);
    let asked = call(SYSTEM, told, &[(from, true), (home(), true)], &moves(n));
    let (accounts, data) = exit(&mut b, from, &asked, PAID, 1, 5);
    (b, accounts, data)
}

#[test]
fn a_call_is_made_once_with_what_the_exit_paid() {
    for told in [false, true] {
        let (mut b, accounts, data) = giving(told, HAD + 1_000_000);
        let vault_pre = b.get(&b.vault).lamports;
        let units = node::send_lean(&mut b, TRAMPOLINE, &[], accounts.clone(), data.clone(), &[]).unwrap();
        assert_eq!((b.get(&caller(&b.vault)).lamports, b.get(&home()).lamports), (PAID - 1_000_000, HAD + 1_000_000));
        assert_eq!(vault_pre - b.get(&b.vault).lamports, PAID);
        assert!(BatchOutboxV3::from_bytes(&b.get(&accounts[1].pubkey).data).unwrap().is_claimed(1));
        assert!(node::send_lean(&mut b, TRAMPOLINE, &[], accounts, data, &[]).is_err(), "replay must fail");
        println!("a call with two accounts via trampoline.so v3, told {told}: {units} units");
    }
}

#[test]
fn a_program_that_refuses_leaves_the_exit() {
    let (mut b, accounts, data) = giving(false, HAD + PAID + 1);
    let was = [b.vault, accounts[1].pubkey, caller(&b.vault)].map(|k| (k, b.get(&k)));
    assert!(node::send_lean(&mut b, TRAMPOLINE, &[], accounts, data, &[]).is_err());
    was.iter().for_each(|(k, a)| assert!(b.get(k) == *a));
}

#[test]
fn nobody_else_makes_it_and_reentrancy_is_refused() {
    let (mut b, accounts, data) = giving(false, 1_000_000);
    // Direct opcode 81 on `vault_node.so` is rejected at dispatch (check 8).
    assert_eq!(node::send_lean(&mut b, PROGRAM, &[], accounts.clone(), data.clone(), &[]), Err(Some(8)));
    // Plain 4-account or unsigned 5-account `OP_CLAIM_EXIT (4)` on `vault_node.so` cannot claim a call exit!
    let mut claim = data[..CLAIM_EXIT_V3_IX_LEN].to_vec();
    claim[0] = OP_CLAIM_EXIT;
    for n in [4, 5] {
        assert!(node::send_lean(&mut b, PROGRAM, &[], accounts[..n].to_vec(), claim.clone(), &[]).is_err());
    }
    // Reentrancy attempt targeting `vault_node.so` (`PROGRAM`) or `trampoline.so` (`TRAMPOLINE`) is refused.
    for target in [PROGRAM, TRAMPOLINE] {
        let mut b_re = setup();
        let asked = call(target, false, &[], &[0]);
        let (re_accts, re_data) = exit(&mut b_re, home(), &asked, PAID, 3, 0);
        assert!(node::send_lean(&mut b_re, TRAMPOLINE, &[], re_accts, re_data, &[]).is_err());
    }
    // Tampered `from` preimage is refused.
    let mut other = data.clone();
    other[CLAIM_EXIT_V3_IX_LEN] ^= 1;
    assert!(node::send_lean(&mut b, TRAMPOLINE, &[], accounts.clone(), other, &[]).is_err());
    node::send_lean(&mut b, TRAMPOLINE, &[], accounts, data, &[]).unwrap();
}

#[test]
fn calls_of_every_size() {
    for (n, len, ok) in [(0usize, 0usize, true), (0, 512, true), (0, 513, false), (16, 12, true), (17, 12, false)] {
        let mut b = setup();
        let from = caller(&b.vault);
        b.put(from, SYSTEM, HAD, vec![]);
        let call_accts: Vec<(Address, bool)> = (0..n)
            .map(|i| match i {
                0 => (from, true),
                1 => (home(), true),
                _ => (life::who(i as u8 + 0x50), i % 3 == 0),
            })
            .collect();
        let asked = if n == 0 { call(COMPUTE_BUDGET, true, &[], &vec![2; len]) } else { call(SYSTEM, true, &call_accts, &moves(1_000_000)) };
        let to = life::who(0x45);
        // Earlier leaves have not been claimed, even when they pay zero.
        let (accounts, data) = exit(&mut b, to, &asked, PAID, 511, 0);
        let outbox = accounts[1].pubkey;
        assert_eq!(node::send_lean(&mut b, TRAMPOLINE, &[], accounts, data, &[]).is_ok(), ok, "{n} accounts, {len} bytes");
        if ok {
            assert_eq!(b.get(&to).lamports, PAID);
            let ob = BatchOutboxV3::from_bytes(&b.get(&outbox).data).unwrap();
            assert_eq!((ob.exits_count, ob.claimed_count), (512, 1));
            assert!(ob.is_claimed(511) && !ob.is_claimed(510));
        }
    }
}

mod each {
    use super::*;

    fn check_mutants(told: bool, rounds: usize) {
        let (mut b, base_accounts, base_data) = giving(told, 1_000_000);
        b.quiet = true;
        let saved: Vec<(Address, Account)> = base_accounts
            .iter()
            .map(|a| a.pubkey)
            .chain([b.vault, caller(&b.vault), home()])
            .filter(|k| ![PROGRAM, TRAMPOLINE, SYSTEM, COMPUTE_BUDGET].contains(k))
            .map(|k| (k, b.get(&k)))
            .collect();
        let mut seed = 0x51a7_72a4_0000_0001u64 ^ (told as u64);
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize
        };
        for i in 0..rounds {
            for (k, a) in &saved {
                b.put(*k, a.owner, a.lamports, a.data.clone());
            }
            let (mut accts, mut data) = (base_accounts.clone(), base_data.clone());
            if i != 0 {
                match next() % 4 {
                    0 => {
                        let k = next() % data.len();
                        data[k] ^= 1 << (next() % 8);
                    }
                    1 => data.truncate(1 + (next() % data.len())),
                    2 => {
                        let x = next() % accts.len();
                        let y = next() % accts.len();
                        accts.swap(x, y);
                    }
                    _ => {
                        let idx = next() % saved.len();
                        let (k, mut a) = saved[idx].clone();
                        if !a.data.is_empty() {
                            let off = next() % a.data.len();
                            a.data[off] ^= 1 << (next() % 8);
                            b.put(k, a.owner, a.lamports, a.data);
                        }
                    }
                }
            }
            let res = node::send_lean(&mut b, TRAMPOLINE, &[], accts, data, &[]);
            assert!(i != 0 || res.is_ok(), "baseline told={told}: {res:?}");
        }
    }

    #[test]
    fn a_call_with_a_change() {
        check_mutants(false, 250);
    }

    #[test]
    fn a_call_that_is_told_with_a_change() {
        check_mutants(true, 250);
    }
}

/// The external venue uses System and SPL CPIs. The preexisting balances
/// of both the caller and the token account must survive each trade.
#[test]
fn swept_call_fills_or_rolls_back() {
    let venue = life::who(0xa1);
    assert_ne!(venue, PROGRAM);
    let till = Address::find_program_address(&[b"till"], &venue).0;
    let stock = life::who(0xa2);
    assert_ne!(stock, TRAMPOLINE);
    let mint = life::who(0xa3);
    let output = life::who(0xa4);
    let token = Address::new_from_array(dsig_solana_wire::claim_run::TOKEN);
    let code = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/crossing_counter.so")).unwrap();
    for (paid, floor) in [(100u8, 42), (60, 42), (60, 43)] {
        let mut b = setup();
        for svm in [&mut b.lean, &mut b.older[1]] {
            svm.add_program(venue, &code).unwrap();
        }
        let vault = b.vault;
        let user = caller(&vault);
        let reserve = at(&[RESERVE_V3_SEED, vault.as_ref(), mint.as_ref()]);
        let inbox = |i: u64| at(&[INBOX_V3_SEED, vault.as_ref(), &i.to_le_bytes()]);
        b.put(user, SYSTEM, HAD, vec![]);
        b.put(till, SYSTEM, HAD, vec![]);
        b.put(mint, token, HAD, node::make_mint_bytes(&[99; 32], 1_000, 6));
        for (k, owner, amount) in [(stock, till, 990), (output, user, 7), (reserve, vault, 3)] {
            b.put(k, token, 10_000_000, node::make_token_bytes(&mint, &owner, amount));
        }
        let terms = ReturnSweep {
            out_mint: mint.to_bytes(), min_out: floor, stealth_out_recipient: [0x71; 32],
            stealth_refund_recipient: [0x72; 32], recovery: [0x73; 32],
        };
        let asked = terms.bind(&call(venue, false, &[
            (user, true), (output, true), (stock, true), (till, true), (token, false), (SYSTEM, false),
        ], &[0xf2, paid])).unwrap();
        assert!(Call::read(&asked).is_none());
        let parsed = Call::read_trampoline(&asked).unwrap();
        assert_eq!(parsed.sweep, Some(terms));
        assert_eq!(parsed.data, &[0xf2, paid]);
        let (mut accounts, data) = exit(&mut b, user, &asked, 100, 1, 0);
        let ob = accounts[1].pubkey;
        accounts.extend([ro(mint), rw(reserve), ro(token), ro(SYSTEM), rw(inbox(1)), rw(inbox(2)), AccountMeta::new(b.payer.pubkey(), true)]);
        let snapshot = |b: &Both| [vault, user, ob, till, stock, reserve, output, inbox(1), inbox(2)].map(|k| b.get(&k));
        let old = snapshot(&b);
        let send = |b: &mut Both, data| node::send_lean(b, TRAMPOLINE, &[], accounts.clone(), data, &[]);
        for i in [0, 32, 40, 72, 104] {
            let mut bad = data.clone();
            bad[data.len() - ReturnSweep::LEN + i] ^= 1;
            assert_eq!(send(&mut b, bad), Err(Some(if i == 0 { 886 } else { 879 })));
            assert_eq!(old, snapshot(&b));
        }
        if paid == 60 && floor == 42 {
            // Force a refusal on the second enqueue, after the first
            // transfer and record creation. The original exit must still run.
            let mut wrong = accounts.clone();
            let index = wrong.len() - 2;
            wrong[index] = rw(inbox(3));
            let trace = |logs: &[String]| {
                let mut rows = logs.iter();
                // Ensure the error was late, after the venue and the SPL
                // deposit, and occurred in the third call into the vault.
                for prefix in [
                    format!("Program {PROGRAM} invoke [2]"), format!("Program {PROGRAM} success"),
                    format!("Program {venue} invoke [2]"), format!("Program {venue} success"),
                    format!("Program {PROGRAM} invoke [2]"), format!("Program {token} invoke [3]"),
                    format!("Program {token} success"), format!("Program {PROGRAM} success"),
                    format!("Program {PROGRAM} invoke [2]"), format!("Program {PROGRAM} failed:"),
                ] {
                    assert!(rows.any(|line| line.starts_with(&prefix)), "missing {prefix} in {logs:#?}");
                }
            };
            assert!(node::send_lean_traced(&mut b, TRAMPOLINE, &[], wrong, data.clone(), &[], trace).is_err());
            assert!(!BatchOutboxV3::from_bytes(&b.get(&ob).data).unwrap().is_claimed(1));
            assert_eq!(old, snapshot(&b));
            assert!(b.get(&inbox(3)).data.is_empty());
        }
        let result = send(&mut b, data.clone());
        if floor > 42 {
            assert_eq!(result, Err(Some(891)));
            assert_eq!(old, snapshot(&b));
            continue;
        }
        result.unwrap();
        assert_eq!(b.get(&user).lamports, HAD);
        assert_eq!(b.get(&till).lamports, HAD + u64::from(paid));
        assert_eq!(b.get(&vault).lamports, old[0].lamports - u64::from(paid));
        assert_eq!([stock, output, reserve].map(|k| u64::from_le_bytes(b.get(&k).data[64..72].try_into().unwrap())), [948, 7, 45]);
        let before = VaultV3::from_bytes(&old[0].data).unwrap();
        let after = VaultV3::from_bytes(&b.get(&vault).data).unwrap();
        // Settlement already deducted 100 from the reserve. Only the change returns.
        assert_eq!(after.sol_reserve, before.sol_reserve + 100 - u64::from(paid));
        let mut chain = before.inbox_chain;
        let mut check = |seq, mint, amount, decimals, to| {
            let a = b.get(&inbox(seq));
            let (r, payload) = InboxRecordV3::from_account_bytes(&a.data).unwrap();
            assert_eq!(a.owner, PROGRAM);
            assert!(payload.is_empty());
            assert_eq!(r.payload_hash, inbox_payload_hash_v3(&H, &[]));
            chain = inbox_chain_link_v3(&H, &chain, seq, r.posted_slot, &r.mint, r.amount,
                &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash);
            assert_eq!(r.chain, chain);
            assert_eq!((r.seq, r.kind, r.mint, r.amount, r.decimals, r.l2_recipient, r.refund_to),
                (seq, INBOX_KIND_DEPOSIT, mint, amount, decimals, to, terms.recovery));
        };
        check(1, terms.out_mint, 42, 6, terms.stealth_out_recipient);
        if paid == 60 { check(2, [0; 32], 40, 0, terms.stealth_refund_recipient); }
        else { assert!(b.get(&inbox(2)).data.is_empty()); }
        assert_eq!(after.inbox_chain, chain);
        assert_eq!(after.inbox_seq, if paid == 60 { 3 } else { 2 });
        assert!(BatchOutboxV3::from_bytes(&b.get(&ob).data).unwrap().is_claimed(1));
        let done = snapshot(&b);
        // Replay with a fresh sponsor and valid, unused record PDAs. It
        // must be the spent bit that refuses, before the venue runs again.
        let other = Keypair::new_from_array([0x54; 32]);
        b.put(other.pubkey(), SYSTEM, 100_000_000, vec![]);
        let mut replay = accounts.clone();
        let i = replay.len() - 3;
        replay[i] = rw(inbox(after.inbox_seq));
        replay[i + 1] = rw(inbox(after.inbox_seq + 1));
        replay[i + 2] = AccountMeta::new(other.pubkey(), true);
        let claimed = |logs: &[String]| {
            let bit = format!("Program {PROGRAM} failed: custom program error: 0x{:x}", 412 + 1);
            assert!(logs.iter().any(|l| l == &bit), "{logs:#?}");
            assert!(!logs.iter().any(|l| l.starts_with(&format!("Program {venue} invoke"))));
        };
        assert!(node::send_lean_traced(&mut b, TRAMPOLINE, &[], replay, data, &[&other], claimed).is_err());
        assert_eq!(done, snapshot(&b));
        assert_eq!(b.get(&other.pubkey()).lamports, 100_000_000);
        for seq in [after.inbox_seq, after.inbox_seq + 1] {
            assert!(b.get(&inbox(seq)).data.is_empty());
        }
    }
}
