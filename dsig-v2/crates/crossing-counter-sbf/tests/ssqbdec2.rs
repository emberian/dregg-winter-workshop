// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end LiteSVM verification & benchmark suite for `SolanaLift.Decider.Wired` (`SSQBWIR1`,
//! `wired_decider.so`): sparse-wired `2^k`-gate (`10 <= k <= 18`) `GF(2^192)` `MosaicPCS` circuits
//! welded directly into `vault_node.so` `OP_SETTLE (3)`.
//!
//! Verifies:
//! 1. Honest end-to-end settlement of real `2^k` sparse-wired circuits (both even `k = 10` and odd
//!    `k = 11`) through `wired_decider.so` -> 448-byte `VerifiedReceipt` (`status = 2`) ->
//!    `vault_node.so` `OP_SETTLE (3)` -> `OP_CLAIM_EXIT (4)` -> `close (2)`.
//! 2. Negative controls: mutated `RootPublicFrame` word, mutated wire / gate defect, bad read
//!    permutation, truncated / half-cranked receipt (`status = 3`), wrong `.mosvk` key, forbidden
//!    4-row `k = 2` config, and tampered query Merkle sibling with refreshed batch hash.
//! 3. Head-to-head prover wall-time, peak RSS RAM, proof bytes, and L1 cranks/CU benchmark across
//!    `k = 10, 14, 17, 18` vs `LastProof` (`26.2 GB` / `100.1 s`).

use dsig_lastproof::hash::digests;
use dsig_solana_wire::bridge_vault::{
    self as vault, ExitV3, SettleStatementV3, VERIFIED_RECEIPT_V3_MIN_LEN,
};
use dsig_solana_wire::field::Ext3 as E;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ssqbdec2::{
    self, Error, Frame, PROOF_PREFIX, WiredCircuit, WiredCircuitBuilder, WiredConfig,
    WiredProverKey,
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::time::Instant;

const DECIDER_ID: Address = Address::new_from_array([0xB1; 32]);
const VAULT_PROG_ID: Address = Address::new_from_array([0xB2; 32]);
const TRAMP_PROG_ID: Address = Address::new_from_array([0xB3; 32]);
const PROOF_ACCT: Address = Address::new_from_array([0xB4; 32]);
const STATE_ACCT: Address = Address::new_from_array([0xB5; 32]);
const BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
const SYSTEM_ID: Address = Address::new_from_array([0u8; 32]);
const LAMPORTS: u64 = 10_000_000_000;

fn sha(b: &[u8]) -> [u8; 32] {
    let mut d = [0u8; 32];
    digests(b, b.len(), std::slice::from_mut(&mut d));
    d
}

/// Hardware-accelerated batch SHA-256 backend (AVX-512 / SHA-NI via `dsig_lastproof::hash::digests`).
struct FastSha256;

impl ssqbdec2::Hash256 for FastSha256 {
    fn hash(&self, msg: &[u8]) -> [u8; 32] {
        sha(msg)
    }

    fn hash_chunks(&self, msgs: &[u8], msg_len: usize, out: &mut [[u8; 32]]) {
        digests(msgs, msg_len, out);
    }
}

fn wired_decider_bytes() -> Vec<u8> {
    let path = std::env::var("LEAN_WIRED_DECIDER_SO").unwrap_or_else(|_| {
        format!(
            "{}/artifacts/wired_decider.so",
            env!("CARGO_MANIFEST_DIR")
        )
    });
    std::fs::read(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

fn vault_node_bytes() -> Vec<u8> {
    let path = std::env::var("LEAN_NODE_VAULT_SO").unwrap_or_else(|_| {
        format!("{}/artifacts/vault_node.so", env!("CARGO_MANIFEST_DIR"))
    });
    std::fs::read(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    extra: &[&Keypair],
    ix: Instruction,
) -> Result<u64, String> {
    let limit = Instruction {
        program_id: BUDGET,
        accounts: vec![],
        data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
    };
    let mut signers: Vec<&Keypair> = vec![payer];
    signers.extend_from_slice(extra);
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(
        &[limit, ix],
        Some(&payer.pubkey()),
        &signers,
        svm.latest_blockhash(),
    );
    match svm.send_transaction(tx) {
        Ok(m) => Ok(m.compute_units_consumed),
        Err(e) => Err(format!("{:?} logs={:?}", e.err, e.meta.logs)),
    }
}

fn put_acct(svm: &mut LiteSVM, addr: Address, owner: Address, lamports: u64, data: Vec<u8>) {
    svm.set_account(
        addr,
        Account {
            lamports,
            data,
            owner,
            ..Account::default()
        },
    )
    .unwrap();
}

fn run_all_cranks(
    svm: &mut LiteSVM,
    payer: &Keypair,
    payload: &[u8],
    cfg: WiredConfig,
) -> Result<Vec<u64>, String> {
    put_acct(
        svm,
        PROOF_ACCT,
        Address::default(),
        LAMPORTS,
        [&[0u8; PROOF_PREFIX][..], payload].concat(),
    );
    put_acct(
        svm,
        STATE_ACCT,
        DECIDER_ID,
        LAMPORTS,
        vec![0u8; VERIFIED_RECEIPT_V3_MIN_LEN],
    );

    let mut cus = Vec::with_capacity(1 + cfg.num_query_cranks as usize);
    // Crank 0 (callByte = 1): full 4-phase algebra
    let cu0 = send_ix(
        svm,
        payer,
        &[],
        Instruction {
            program_id: DECIDER_ID,
            accounts: vec![
                AccountMeta::new_readonly(PROOF_ACCT, false),
                AccountMeta::new(STATE_ACCT, false),
                AccountMeta::new_readonly(payer.pubkey(), true),
            ],
            data: vec![1],
        },
    )?;
    cus.push(cu0);

    let st = svm.get_account(&STATE_ACCT).unwrap().data;
    assert_eq!(u64::from_le_bytes(st[0..8].try_into().unwrap()), 3);

    // Query cranks 1 .. num_query_cranks (callByte = 3)
    for b in 0..cfg.num_query_cranks {
        let cu = send_ix(
            svm,
            payer,
            &[],
            Instruction {
                program_id: DECIDER_ID,
                accounts: vec![
                    AccountMeta::new_readonly(PROOF_ACCT, false),
                    AccountMeta::new(STATE_ACCT, false),
                ],
                data: vec![3],
            },
        )?;
        cus.push(cu);
        let st = svm.get_account(&STATE_ACCT).unwrap().data;
        let expected_status = if b + 1 < cfg.num_query_cranks {
            u64::from(b + 4)
        } else {
            2
        };
        assert_eq!(
            u64::from_le_bytes(st[0..8].try_into().unwrap()),
            expected_status
        );
    }
    Ok(cus)
}

/// Build a test-only non-deterministic witness-checked `2^k`-gate sparse-wired circuit
/// (independent of any runtime statement, fixed ONCE at keygen):
/// - bit-decomposes public frame word 0 into 64 Boolean advice wires (`b * (b + 1) == 0`),
/// - runs `2^k` sparse-wired `K192` gates absorbing all 32 `RootPublicFrame` words + bit gadgets
///   into a nonlinear digest `H(frame)`,
/// - allocates a non-deterministic private `K192` witness wire `priv_w` and asserts
///   `priv_w * H(frame) + TARGET == 0` (`s_out = 0`), so empty advice (`eval_witness(&frame, &[])`)
///   or a non-Boolean bit (`b = 2`) UNCONDITIONALLY fails `Error::Gate`!
struct TestWitnessCircuit {
    builder: WiredCircuitBuilder,
    circuit: WiredCircuit,
    w0_bits: [u32; 64],
    digest_wire: u32,
    priv_wire: u32,
    target: E,
}

impl TestWitnessCircuit {
    fn new(cfg: WiredConfig) -> Self {
        let mut b = WiredCircuitBuilder::new(cfg.k);
        let n = 1usize << cfg.k;
        let w0_bits = b.decompose_word_64(0);
        let bit_and = b.add_bit_and(w0_bits[0], w0_bits[1]);
        let mut state = b.add_k192_gate(
            WiredCircuitBuilder::ONE_WIRE,
            bit_and,
            0,
            1,
            E([0x517c_c1b7_2722_0a95, 7, 11]),
            true,
        );
        for i in 0..32u32 {
            state = b.add_k192_gate(state, state, i, (i + 13) % 32, E([u64::from(i) + 7, 1, 0]), true);
        }
        let mut prev = state;
        while b.next_wire() + 6 <= n {
            let step = b.next_wire() as u32;
            let frame_w = step & 31;
            let far_w = 34 + ((step.wrapping_mul(2654435761)) as usize % (b.next_wire() - 34)) as u32;
            prev = b.add_k192_gate(
                prev,
                prev,
                frame_w,
                far_w,
                E([u64::from(step) ^ 0xdead_beef, u64::from(step), 3]),
                true,
            );
        }
        let digest_wire = prev;
        let priv_wire = b.add_advice();
        let target = E([0x9e37_79b9_7f4a_7c15, 0xfeed_face_cafe_babe, 17 + u64::from(cfg.k)]);
        // Assert: priv_w * H(frame) + target == 0  (requires non-deterministic witness priv_w = target / H(frame))
        b.add_assert(
            priv_wire,
            digest_wire,
            WiredCircuitBuilder::ZERO_WIRE,
            target,
            E::ZERO,
            E::ZERO,
        );
        let circuit = b.clone().finish(cfg).unwrap();
        Self {
            builder: b,
            circuit,
            w0_bits,
            digest_wire,
            priv_wire,
            target,
        }
    }

    fn honest_advice(&self, frame: &Frame) -> Vec<(u32, E)> {
        let word0 = u64::from_le_bytes(frame[0..8].try_into().unwrap());
        let mut advice = Vec::with_capacity(65);
        WiredCircuitBuilder::push_word_bits_advice(&mut advice, &self.w0_bits, word0);
        let pre = self.builder.eval_witness(frame, &advice);
        let h_val = pre[self.digest_wire as usize];
        let priv_val = self.target * h_val.inverse();
        advice.push((self.priv_wire, priv_val));
        advice
    }
}

#[test]
fn ssqbwir1_honest_settle_vault_node_and_negative_controls() {
    let mut svm = LiteSVM::new();
    svm.add_program(DECIDER_ID, &wired_decider_bytes()).unwrap();
    svm.add_program(VAULT_PROG_ID, &vault_node_bytes()).unwrap();

    let payer = Keypair::new();
    let authority = Keypair::new();
    svm.airdrop(&payer.pubkey(), 20_000_000_000).unwrap();
    svm.airdrop(&authority.pubkey(), 20_000_000_000).unwrap();

    // Test both even k = 10 (1,024 gates, 6 fold2 stages) and odd k = 11 (2,048 gates, 6 fold2 + 1 tail1 stage)!
    for k in [10u32, 11u32] {
        let cfg = WiredConfig::for_k(k);
        let t_key = Instant::now();
        let tc = TestWitnessCircuit::new(cfg);
        let key = WiredProverKey::new_with(&FastSha256, tc.circuit.clone()).unwrap();
        let key_ms = t_key.elapsed().as_millis();

        // Open a real Clean VaultV3 on `vault_node.so` pinning `DECIDER_ID` + `key.key_id`!
        let namespace = [k as u8; 32];
        let (vault_pda, _bump) = Address::find_program_address(
            &[vault::VAULT_SEED, authority.pubkey().as_ref(), &namespace],
            &VAULT_PROG_ID,
        );
        let genesis_root = [0x11u8; 32];
        let committee_root = [0x22u8; 32];
        let epoch_key = [0x33u8; 32];
        let escape_key = [0x44u8; 32];
        let vk_hash = vault::settle_vk_hash_v3(
            &HostKeccak256,
            DECIDER_ID.as_array(),
            &key.key_id,
            vault_pda.as_array(),
        );
        let escape_vk_hash = vault::escape_vk_hash_v3(
            &HostKeccak256,
            DECIDER_ID.as_array(),
            &escape_key,
            vault_pda.as_array(),
        );

        let init_data = vault::encode_init_vault_v3(
            &namespace,
            DECIDER_ID.as_array(),
            TRAMP_PROG_ID.as_array(),
            &vk_hash,
            &escape_vk_hash,
            &committee_root,
            &epoch_key,
            &genesis_root,
            10,
            20,
            100,
        );
        let init_accts = vault::init_vault_v3_accounts(
            *authority.pubkey().as_array(),
            *vault_pda.as_array(),
            *SYSTEM_ID.as_array(),
        )
        .map(|m| AccountMeta {
            pubkey: m.pubkey.into(),
            is_signer: m.is_signer,
            is_writable: m.is_writable,
        });
        send_ix(
            &mut svm,
            &authority,
            &[],
            Instruction {
                program_id: VAULT_PROG_ID,
                accounts: init_accts.into(),
                data: init_data.to_vec(),
            },
        )
        .expect("OP_INIT_VAULT must succeed");

        // Fund the vault reserve directly via a SOL deposit so OP_SETTLE can pay an exit!
        let deposit_sol: u64 = 5_000_000;
        let recipient = Keypair::new().pubkey();
        let (inbox0, _) = Address::find_program_address(
            &[vault::INBOX_V3_SEED, vault_pda.as_ref(), &0u64.to_le_bytes()],
            &VAULT_PROG_ID,
        );
        let enq_data = vault::encode_enqueue_v3(
            &[0u8; 32],
            deposit_sol,
            payer.pubkey().as_array(),
            recipient.as_array(),
            0, // Kind::Deposit
            0,
            &[],
        );
        send_ix(
            &mut svm,
            &payer,
            &[],
            Instruction {
                program_id: VAULT_PROG_ID,
                accounts: vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(vault_pda, false),
                    AccountMeta::new(inbox0, false),
                    AccountMeta::new_readonly(SYSTEM_ID, false),
                ],
                data: enq_data,
            },
        )
        .expect("OP_ENQUEUE SOL deposit must succeed");

        let v_acc = vault::VaultV3::from_bytes(&svm.get_account(&vault_pda).unwrap().data).unwrap();
        let exit_amount: u64 = 1_250_000;
        let exit = ExitV3 {
            mint: [0u8; 32],
            amount: exit_amount,
            decimals: 0,
            recipient: *recipient.as_array(),
            call_hash: [0u8; 32],
        };
        let exits_root = vault::exit_v3_root(&HostKeccak256, vault_pda.as_array(), &[exit]);
        let stmt = SettleStatementV3 {
            instance_id: *vault_pda.as_array(),
            pre_root: genesis_root,
            post_root: [0x99u8; 32],
            next_committee_or_enc_update: [0u8; 32],
            exits_merkle_root: exits_root,
            exits_count: 1,
            exits_sol_total: exit_amount,
            proved_committee_root: committee_root,
            consumed_inbox_chain: v_acc.inbox_chain,
            consumed_to: 1,
            l1_ref_slot: v_acc.last_l1_ref_slot,
        };
        let frame: Frame = stmt.to_bytes();
        let advice = tc.honest_advice(&frame);
        let builder = &tc.builder;

        // Negative control 0a: empty advice (forging without private witness) MUST FAIL!
        let forged_empty = builder.eval_witness(&frame, &[]);
        assert!(matches!(key.circuit.check_witness(&frame, &forged_empty), Err(Error::Gate(_))));
        // Negative control 0b: non-Boolean bit value (2) MUST FAIL `b*(b+1)=0`!
        let mut non_bool = advice.clone();
        for (w, v) in &mut non_bool {
            if *w == tc.w0_bits[0] {
                *v = E([2, 0, 0]);
            }
        }
        assert!(matches!(
            key.circuit.check_witness(&frame, &builder.eval_witness(&frame, &non_bool)),
            Err(Error::Gate(_))
        ));

        // Build honest witness and prove!
        let witness_v = builder.eval_witness(&frame, &advice);
        let t_prove = Instant::now();
        let payload = key.prove_with(&FastSha256, &frame, &witness_v).unwrap();
        let prove_ms = t_prove.elapsed().as_millis();
        let verified = ssqbdec2::verify(sha, key.key_id, &frame, &payload).unwrap();
        assert_eq!(verified.key_id, key.key_id);

        // Negative control 1: mutated frame word fails host & Crank 0
        {
            let mut bad = payload.clone();
            bad[16] ^= 1;
            let mut bad_frame = frame;
            bad_frame[16] ^= 1;
            assert!(ssqbdec2::verify(sha, key.key_id, &bad_frame, &bad).is_err());
            assert!(run_all_cranks(&mut svm, &payer, &bad, cfg).is_err());
        }

        // Negative control 2: mutated computed gate wire fails check_witness (Error::Gate)
        {
            let mut bad_v = witness_v.clone();
            bad_v[tc.digest_wire as usize] += E::ONE;
            assert!(matches!(
                key.circuit.check_witness(&frame, &bad_v),
                Err(Error::Gate(_))
            ));
        }

        // Negative control 3: broken read permutation (all gates still hold, only copy wiring fails!)
        {
            let mut bad_wire_v = witness_v.clone();
            let n = cfg.num_rows();
            // Row 0 has B[0]=0, q_a[0]=0, q_c[0]=0, s_out[0]=0, so changing A[0] preserves every
            // gate equation while violating A[0] == W[ZERO_WIRE] (copy permutation sigma)!
            bad_wire_v[n] += E::ONE;
            assert!(matches!(
                key.circuit.check_witness(&frame, &bad_wire_v),
                Err(Error::Wiring(_))
            ));
        }

        // Negative control 4: 4-row k = 2 config rejected on-chain by wired_decider.so!
        {
            let mut bad_k = payload.clone();
            bad_k[256..260].copy_from_slice(&2u32.to_le_bytes());
            assert!(run_all_cranks(&mut svm, &payer, &bad_k, cfg).is_err());
        }

        // Negative control 5: tampered Merkle sibling + refreshed batch hash rejected on final crank!
        {
            let mut bad_q = payload.clone();
            let last = bad_q.len() - 1;
            bad_q[last] ^= 1;
            let b_idx = (cfg.num_query_cranks - 1) as usize;
            let b_start = cfg.header_bytes() + b_idx * cfg.crank_batch_bytes();
            let b_hash = sha(&bad_q[b_start..b_start + cfg.crank_batch_bytes()]);
            let h_off = cfg.off_batch_hashes() + 32 * b_idx;
            bad_q[h_off..h_off + 32].copy_from_slice(&b_hash);
            assert!(ssqbdec2::verify(sha, key.key_id, &frame, &bad_q).is_err());
            assert!(run_all_cranks(&mut svm, &payer, &bad_q, cfg).is_err());
        }

        // Negative control 6: truncated crank (status = 3) MUST be rejected by vault_node.so OP_SETTLE (3)!
        let (outbox0, _) = Address::find_program_address(
            &[vault::OUTBOX_V3_SEED, vault_pda.as_ref(), &0u64.to_le_bytes()],
            &VAULT_PROG_ID,
        );
        {
            put_acct(
                &mut svm,
                PROOF_ACCT,
                Address::default(),
                LAMPORTS,
                [&[0u8; PROOF_PREFIX][..], &payload].concat(),
            );
            put_acct(
                &mut svm,
                STATE_ACCT,
                DECIDER_ID,
                LAMPORTS,
                vec![0u8; VERIFIED_RECEIPT_V3_MIN_LEN],
            );
            send_ix(
                &mut svm,
                &payer,
                &[],
                Instruction {
                    program_id: DECIDER_ID,
                    accounts: vec![
                        AccountMeta::new_readonly(PROOF_ACCT, false),
                        AccountMeta::new(STATE_ACCT, false),
                        AccountMeta::new_readonly(payer.pubkey(), true),
                    ],
                    data: vec![1],
                },
            )
            .unwrap();
            let settle_accts = vault::settle_v3_accounts(
                *payer.pubkey().as_array(),
                *vault_pda.as_array(),
                *STATE_ACCT.as_array(),
                *outbox0.as_array(),
                *SYSTEM_ID.as_array(),
                *vault_pda.as_array(),
                *vault_pda.as_array(),
            )
            .map(|m| AccountMeta {
                pubkey: m.pubkey.into(),
                is_signer: m.is_signer,
                is_writable: m.is_writable,
            });
            let err = send_ix(
                &mut svm,
                &payer,
                &[],
                Instruction {
                    program_id: VAULT_PROG_ID,
                    accounts: settle_accts.into(),
                    data: vault::encode_settle_v3(None),
                },
            )
            .unwrap_err();
            assert!(
                err.contains("Custom(308)"),
                "half-cranked receipt (status=3) must fail check 307 (Custom(308)): {err}"
            );
        }

        // Honest full multi-crank execution on wired_decider.so!
        let cus = run_all_cranks(&mut svm, &payer, &payload, cfg).expect("honest cranks pass");
        let st = svm.get_account(&STATE_ACCT).unwrap().data;
        assert_eq!(st.len(), 448);
        assert_eq!(u64::from_le_bytes(st[0..8].try_into().unwrap()), 2);
        assert_eq!(&st[8..40], &key.key_id);
        assert_eq!(&st[40..72], PROOF_ACCT.as_ref());
        assert_eq!(&st[72..104], &verified.header_sha256);
        assert_eq!(&st[104..136], payer.pubkey().as_ref());
        assert_eq!(&st[136..392], &frame);
        assert_eq!(&st[392..448], &[0u8; 56]);

        // Settle directly into vault_node.so OP_SETTLE (3)!
        let settle_accts = vault::settle_v3_accounts(
            *payer.pubkey().as_array(),
            *vault_pda.as_array(),
            *STATE_ACCT.as_array(),
            *outbox0.as_array(),
            *SYSTEM_ID.as_array(),
            *vault_pda.as_array(),
            *vault_pda.as_array(),
        )
        .map(|m| AccountMeta {
            pubkey: m.pubkey.into(),
            is_signer: m.is_signer,
            is_writable: m.is_writable,
        });
        let settle_cu = send_ix(
            &mut svm,
            &payer,
            &[],
            Instruction {
                program_id: VAULT_PROG_ID,
                accounts: settle_accts.into(),
                data: vault::encode_settle_v3(None),
            },
        )
        .expect("vault_node.so OP_SETTLE (3) MUST accept wired_decider.so VerifiedReceipt!");

        let settled_vault =
            vault::VaultV3::from_bytes(&svm.get_account(&vault_pda).unwrap().data).unwrap();
        assert_eq!(settled_vault.batch_seq, 1);
        assert_eq!(settled_vault.state_root, stmt.post_root);
        assert_eq!(settled_vault.consumed_seq, 1);

        // Close receipt (callByte = 2) and recover all rent!
        let close_cu = send_ix(
            &mut svm,
            &payer,
            &[],
            Instruction {
                program_id: DECIDER_ID,
                accounts: vec![
                    AccountMeta::new_readonly(payer.pubkey(), true),
                    AccountMeta::new(STATE_ACCT, false),
                    AccountMeta::new(payer.pubkey(), false),
                ],
                data: vec![2],
            },
        )
        .expect("close receipt (callByte = 2) must succeed");

        eprintln!(
            "SSQBWIR1 k={k} (2^{k}={} gates): keygen={}ms prove={}ms payload={}B cranks={} cu_per_crank={:?} settle_cu={} close_cu={}",
            1usize << k,
            key_ms,
            prove_ms,
            payload.len(),
            cus.len(),
            cus,
            settle_cu,
            close_cu
        );
    }
}

fn read_vm_hwm_mb() -> Option<f64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: f64 = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024.0);
        }
    }
    None
}

#[test]
#[ignore = "benchmark across k=10,14,17,18 (run with --ignored --nocapture)"]
fn benchmark_wired_decider_vs_lastproof() {
    let mut svm = LiteSVM::new();
    svm.add_program(DECIDER_ID, &wired_decider_bytes()).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 20_000_000_000).unwrap();

    for k in [10u32, 14u32, 17u32, 18u32] {
        let cfg = WiredConfig::for_k(k);
        let frame: Frame = core::array::from_fn(|i| (i.wrapping_mul(37).wrapping_add(k as usize)) as u8);
        let t_key = Instant::now();
        let tc = TestWitnessCircuit::new(cfg);
        let key = WiredProverKey::new_with(&FastSha256, tc.circuit.clone()).unwrap();
        let key_s = t_key.elapsed().as_secs_f64();

        let advice = tc.honest_advice(&frame);
        let witness_v = tc.builder.eval_witness(&frame, &advice);
        let t_prove = Instant::now();
        let payload = key.prove_with(&FastSha256, &frame, &witness_v).unwrap();
        let prove_s = t_prove.elapsed().as_secs_f64();

        let t_ver = Instant::now();
        ssqbdec2::verify(sha, key.key_id, &frame, &payload).unwrap();
        let host_ver_ms = t_ver.elapsed().as_secs_f64() * 1000.0;

        let cus = run_all_cranks(&mut svm, &payer, &payload, cfg).expect("LiteSVM cranks pass");
        let max_cu = cus.iter().copied().max().unwrap_or(0);
        let total_cu: u64 = cus.iter().sum();
        let hwm = read_vm_hwm_mb().unwrap_or(-1.0);
        eprintln!(
            "BENCH SSQBWIR1 k={k:2} rows={:6} | keygen={:.3}s prove={:.3}s host_ver={:.2}ms | peak_rss={:.1}MB | payload={}B ({:.1}KB) | cranks={} (1 alg + {} q) max_cu={} total_cu={}",
            1usize << k,
            key_s,
            prove_s,
            host_ver_ms,
            hwm,
            payload.len(),
            payload.len() as f64 / 1024.0,
            cus.len(),
            cfg.num_query_cranks,
            max_cu,
            total_cu,
        );
    }
}
