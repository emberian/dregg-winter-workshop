//! End-to-end LiteSVM execution of the `Dispute58` court `.so` at worst-case Merkle depths.
//!
//! Build the program first (`cargo-build-sbf -- --locked`), or point `DISPUTE58_SO` at a build.
//! Every round runs as a real transaction under the default `200,000` CU budget, so a stack-frame
//! fault or a CU blow-up in any handler fails the test instead of only a host-side unit test.
use hfhss_wire::col_dispute::dispute58::host::*;
use hfhss_wire::col_dispute::dispute58::*;
use hfhss_wire::col_dispute::{ptq1_0_encode, PTQ1_BLOCK_BYTES, TILE};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::path::PathBuf;

const COURT: Address = Address::new_from_array([0xD5; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const SYSVAR_INSTRUCTIONS: Address = Address::new_from_array([
    6, 167, 213, 23, 24, 123, 209, 102, 53, 218, 212, 4, 85, 253, 194, 192, 193, 36, 198, 143, 33,
    86, 117, 165, 219, 186, 203, 95, 8, 0, 0, 0,
]);
const ED25519_PROG: Address = Address::new_from_array(ED25519_PROGRAM_ID);
/// Upper bound we hold every single `Dispute58` round to (well under the `200,000` default).
const ROUND_CU_CEILING: u64 = 50_000;

/// Parse instruction `ix_idx`'s raw data slice from a serialized Solana `Instructions` sysvar.
fn sysvar_ix_data(sysvar: &[u8], ix_idx: usize) -> Option<&[u8]> {
    let n = u16::from_le_bytes(sysvar.get(0..2)?.try_into().ok()?) as usize;
    if ix_idx >= n {
        return None;
    }
    let off = u16::from_le_bytes(sysvar.get(2 + ix_idx * 2..4 + ix_idx * 2)?.try_into().ok()?)
        as usize;
    let num_accts = u16::from_le_bytes(sysvar.get(off..off + 2)?.try_into().ok()?) as usize;
    let p = off
        .checked_add(2)?
        .checked_add(num_accts.checked_mul(33)?)?
        .checked_add(32)?;
    let dlen = u16::from_le_bytes(sysvar.get(p..p + 2)?.try_into().ok()?) as usize;
    sysvar.get(p + 2..p + 2 + dlen)
}

fn verify_ed25519_precompile(data: &[u8], sysvar: Option<&[u8]>) -> Result<(), ()> {
    if data.len() < 2 {
        return Err(());
    }
    let num_sigs = data[0] as usize;
    if num_sigs == 0 || data[1] != 0 {
        return Err(());
    }
    let header_end = 2usize
        .checked_add(num_sigs.checked_mul(14).ok_or(())?)
        .ok_or(())?;
    if data.len() < header_end {
        return Err(());
    }
    let slice_from = |ix: u16, off: usize, len: usize| -> Result<&[u8], ()> {
        let src = if ix == u16::MAX {
            data
        } else {
            let sv = sysvar.ok_or(())?;
            sysvar_ix_data(sv, usize::from(ix)).ok_or(())?
        };
        src.get(off..off.checked_add(len).ok_or(())?).ok_or(())
    };
    for i in 0..num_sigs {
        let base = 2 + i * 14;
        let sig_off = u16::from_le_bytes(data[base..base + 2].try_into().unwrap()) as usize;
        let sig_ix = u16::from_le_bytes(data[base + 2..base + 4].try_into().unwrap());
        let pk_off = u16::from_le_bytes(data[base + 4..base + 6].try_into().unwrap()) as usize;
        let pk_ix = u16::from_le_bytes(data[base + 6..base + 8].try_into().unwrap());
        let msg_off = u16::from_le_bytes(data[base + 8..base + 10].try_into().unwrap()) as usize;
        let msg_len = u16::from_le_bytes(data[base + 10..base + 12].try_into().unwrap()) as usize;
        let msg_ix = u16::from_le_bytes(data[base + 12..base + 14].try_into().unwrap());
        let sig_bytes: [u8; 64] = slice_from(sig_ix, sig_off, 64)?.try_into().map_err(|_| ())?;
        let pk_bytes: [u8; 32] = slice_from(pk_ix, pk_off, 32)?.try_into().map_err(|_| ())?;
        let msg = slice_from(msg_ix, msg_off, msg_len)?;
        let vk = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes).map_err(|_| ())?;
        let sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
        vk.verify_strict(msg, &sig).map_err(|_| ())?;
    }
    Ok(())
}

solana_program_runtime::declare_process_instruction!(
    Ed25519SigVerifyPrecompile,
    2_280,
    |invoke_context| {
        let ix_ctx = invoke_context
            .transaction_context
            .get_current_instruction_context()?;
        let data = ix_ctx.get_instruction_data().to_vec();
        use solana_account::ReadableAccount;
        let sysvar_bytes = invoke_context
            .transaction_context
            .find_index_of_account(&SYSVAR_INSTRUCTIONS)
            .and_then(|idx| {
                invoke_context
                    .transaction_context
                    .accounts()
                    .try_borrow(idx)
                    .ok()
                    .map(|acc| acc.data().to_vec())
            });
        verify_ed25519_precompile(&data, sysvar_bytes.as_deref())
            .map_err(|_| solana_program_runtime::__private::InstructionError::Custom(1))
    }
);

fn install_ed25519_precompile(svm: &mut LiteSVM) {
    use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
    svm.add_builtin(ED25519_PROG, Ed25519SigVerifyPrecompile::register);
}

struct Court {
    svm: LiteSVM,
    challenger: Keypair,
    worker: Keypair,
    pda: Address,
    cu: Vec<(&'static str, u64, usize)>,
}

impl Court {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        install_ed25519_precompile(&mut svm);
        let path = std::env::var_os("DISPUTE58_SO")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("target/deploy/dreggference_col_dispute.so")
            });
        svm.add_program_from_file(COURT, &path)
            .unwrap_or_else(|e| panic!("load {}: {e}", path.display()));
        let challenger = Keypair::new_from_array([0x22; 32]);
        let worker = Keypair::new_from_array([0x11; 32]);
        svm.airdrop(&challenger.pubkey(), 5_000_000_000).unwrap();
        svm.airdrop(&worker.pubkey(), 5_000_000_000).unwrap();
        Self {
            svm,
            challenger,
            worker,
            pda: Address::new_from_array([0u8; 32]),
            cu: Vec::new(),
        }
    }

    fn set_pda_for_open(&mut self, open_data: &[u8]) -> Address {
        let body: &[u8; OPEN_STMT_BODY_LEN] = open_data[2..276].try_into().unwrap();
        let seed = standalone_open_seed_digest(sha256v, body);
        let pda = Address::find_program_address(
            &[SEED_DISPUTE58, self.worker.pubkey().as_ref(), &seed],
            &COURT,
        )
        .0;
        self.pda = pda;
        pda
    }

    fn tx_ixs(&mut self, by_worker: bool, ixs: &[Instruction]) -> Transaction {
        let signer = if by_worker {
            &self.worker
        } else {
            &self.challenger
        };
        self.svm.expire_blockhash();
        Transaction::new_signed_with_payer(
            ixs,
            Some(&signer.pubkey()),
            &[signer],
            self.svm.latest_blockhash(),
        )
    }

    fn send_ixs(&mut self, name: &'static str, by_worker: bool, ixs: &[Instruction]) {
        let tx = self.tx_ixs(by_worker, ixs);
        let packet = bincode_len(&tx);
        match self.svm.send_transaction(tx) {
            Ok(meta) => {
                assert!(
                    meta.compute_units_consumed <= ROUND_CU_CEILING,
                    "{name}: {} CU > {ROUND_CU_CEILING}",
                    meta.compute_units_consumed
                );
                assert!(
                    packet <= 1232,
                    "{name}: {packet} B tx exceeds the 1,232 B packet MTU"
                );
                self.cu.push((name, meta.compute_units_consumed, packet));
            }
            Err(e) => panic!("{name} failed: {:?}\n{}", e.err, e.meta.logs.join("\n")),
        }
    }

    fn send(
        &mut self,
        name: &'static str,
        by_worker: bool,
        accounts: Vec<AccountMeta>,
        data: Vec<u8>,
    ) {
        let ix = Instruction {
            program_id: COURT,
            accounts,
            data,
        };
        self.send_ixs(name, by_worker, &[ix]);
    }

    fn role(&self, by_worker: bool) -> Vec<AccountMeta> {
        let who = if by_worker {
            self.worker.pubkey()
        } else {
            self.challenger.pubkey()
        };
        vec![
            AccountMeta::new(self.pda, false),
            AccountMeta::new(who, true),
        ]
    }

    fn state(&self) -> Vec<u8> {
        self.svm.get_account(&self.pda).unwrap().data
    }

    fn report(&self, title: &str) {
        println!("{title}");
        for (name, cu, packet) in &self.cu {
            println!("  {name:<22} {cu:>7} CU  {packet:>5} B tx");
        }
    }
}

fn bincode_len(tx: &Transaction) -> usize {
    // Legacy wire size: compact-u16 sig count + 64 B per signature + message.
    1 + 64 * tx.signatures.len() + tx.message_data().len()
}

#[allow(clippy::too_many_arguments)]
fn open_args(
    scale_mode: ScaleMode,
    receipt_digest: [u8; 32],
    worker: [u8; 32],
    roots: [[u8; 32]; 6],
    dims: [u32; 4],
    cell: (u32, u32, u64),
    b_star_path: &[u8],
) -> Vec<u8> {
    let mut a = vec![op::OPEN_DISPUTE, 1, scale_mode as u8, 0];
    a.extend_from_slice(&receipt_digest);
    a.extend_from_slice(&worker);
    for r in roots {
        a.extend_from_slice(&r);
    }
    for d in dims {
        a.extend_from_slice(&d.to_le_bytes());
    }
    a.extend_from_slice(&cell.0.to_le_bytes());
    a.extend_from_slice(&cell.1.to_le_bytes());
    a.extend_from_slice(&cell.2.to_le_bytes());
    a.extend_from_slice(b_star_path);
    a
}

fn sign_open_ix_compact_for_court(
    court: &Address,
    signer: &Keypair,
    open_data: &[u8],
    open_ix_index: u16,
) -> Instruction {
    let body: &[u8; OPEN_STMT_BODY_LEN] = open_data[2..276].try_into().unwrap();
    let msg = open_statement_message(sha256v, court.as_array(), body);
    let sig: [u8; 64] = signer.sign_message(&msg).into();
    Instruction {
        program_id: ED25519_PROG,
        accounts: Vec::new(),
        data: encode_open_ed25519_compact_ix(&sig, &msg, open_ix_index).to_vec(),
    }
}

fn sign_open_ix_compact(signer: &Keypair, open_data: &[u8], open_ix_index: u16) -> Instruction {
    sign_open_ix_compact_for_court(&COURT, signer, open_data, open_ix_index)
}

fn sign_open_ix_inline(signer: &Keypair, open_data: &[u8]) -> Instruction {
    let body: &[u8; OPEN_STMT_BODY_LEN] = open_data[2..276].try_into().unwrap();
    let msg = open_statement_message(sha256v, COURT.as_array(), body);
    let sig: [u8; 64] = signer.sign_message(&msg).into();
    Instruction {
        program_id: ED25519_PROG,
        accounts: Vec::new(),
        data: encode_open_ed25519_inline_ix(&signer.pubkey().to_bytes(), &sig, &msg).to_vec(),
    }
}

/// Pre-fund the not-yet-created PDA (the classic `CreateAccount` liveness grief), then open.
fn open_prefunded(c: &mut Court, args: Vec<u8>) {
    // A malformed open (zero `y_root`, even when validly worker-signed) is refused before
    // `CreateAccount` / bond transfer run.
    let mut bad = args.clone();
    bad[196..228].fill(0);
    let bad_pda = c.set_pda_for_open(&bad);
    let bad_accts = vec![
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(bad_pda, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(SYSVAR_INSTRUCTIONS, false),
    ];
    let bad_ed = sign_open_ix_compact(&c.worker, &bad, 1);
    let bad_open = Instruction {
        program_id: COURT,
        accounts: bad_accts,
        data: bad,
    };
    let tx = c.tx_ixs(false, &[bad_ed, bad_open]);
    let err = c.svm.send_transaction(tx).unwrap_err();
    assert!(
        !err.meta
            .logs
            .iter()
            .any(|l| l.starts_with("Program 11111111111111111111111111111111 invoke")),
        "malformed open reached a System CPI:\n{}",
        err.meta.logs.join("\n")
    );

    c.set_pda_for_open(&args);
    // A griefer can only park a rent-exempt balance on a fresh address (sub-rent dust is rejected).
    let grief = c.svm.minimum_balance_for_rent_exemption(0);
    c.svm.airdrop(&c.pda, grief).unwrap();
    let accts = vec![
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(c.pda, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(SYSVAR_INSTRUCTIONS, false),
    ];
    let ed_ix = sign_open_ix_compact(&c.worker, &args, 1);
    let open_ix = Instruction {
        program_id: COURT,
        accounts: accts,
        data: args,
    };
    c.send_ixs("OPEN_DISPUTE", false, &[ed_ix, open_ix]);
    assert_eq!(c.state().len(), DISPUTE58_STATE_LEN);
}

fn run_coarse_fine(
    c: &mut Court,
    fake_prefix: &[u64],
    fake_coarse: &[u64],
    honest_coarse: &[u64],
    steps: usize,
) -> usize {
    let mut a = vec![op::WORKER_POST_COARSE];
    a.extend(encode_u64_le_vec(fake_coarse));
    c.send("WORKER_POST_COARSE", true, c.role(true), a);
    let c_star = find_first_bad_coarse_chunk(
        &read_onchain_coarse_sums(&c.state()).unwrap(),
        honest_coarse,
    )
    .unwrap();
    let mut a = vec![op::CHALLENGER_PICK_CHUNK];
    a.extend((c_star as u32).to_le_bytes());
    c.send("CHALLENGER_PICK_CHUNK", false, c.role(false), a);
    let mut a = vec![op::WORKER_POST_FINE];
    a.extend(encode_u64_le_vec(&extract_fine_slice_q58(
        fake_prefix,
        steps,
        c_star,
    )));
    c.send("WORKER_POST_FINE", true, c.role(true), a);
    c_star
}

fn close_slashed(c: &mut Court) {
    let chal_before = c.svm.get_balance(&c.challenger.pubkey()).unwrap();
    let pda_before = c.svm.get_balance(&c.pda).unwrap();
    let accts = vec![
        AccountMeta::new(c.pda, false),
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(c.worker.pubkey(), false),
    ];
    c.send("CLOSE_DISPUTE", false, accts, vec![op::CLOSE_DISPUTE]);
    let st = c.state();
    assert_eq!(st.len(), DISPUTE58_TOMBSTONE_LEN);
    assert_eq!(&st[..8], &DISPUTE58_CLOSED_MAGIC);
    let pda_after = c.svm.get_balance(&c.pda).unwrap();
    let chal_after = c.svm.get_balance(&c.challenger.pubkey()).unwrap();
    // Challenger recovers the whole excess (bond + freed rent) minus the 5,000-lamport fee.
    assert_eq!(chal_after + 5_000, chal_before + (pda_before - pda_after));
    assert!(pda_before - pda_after > CHALLENGER_BOND_LAMPORTS);
}

/// Case A at the protocol ceiling: `case_a_len = 32,768` (`2,048` steps, `d_hk = 11`).
#[test]
fn case_a_standard128_worst_depth_slashes_on_sbf_under_cu_ceiling() {
    let (m_rows, dim_k, dim_n, case_a_len) = (4usize, 128usize, 128usize, 32_768usize);
    let steps = case_a_len / SUB_CHUNK;
    assert_eq!(tree_depth(steps), 11);
    let mut seed = 0x5EED_A001u64;
    let mut rnd = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 6) % Q_STREAM
    };
    let h_cols: Vec<Vec<u64>> = (0..dim_n)
        .map(|_| (0..case_a_len).map(|_| rnd()).collect())
        .collect();
    let ksk_rows: Vec<Vec<u64>> = (0..m_rows)
        .map(|_| (0..case_a_len).map(|_| rnd()).collect())
        .collect();
    let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h_cols).unwrap();
    let (ksk_top, ksk_row_trees, ksk_row_chunks) = build_ksk58_tree(&ksk_rows).unwrap();
    let (t, j) = (3usize, 77usize);
    let cell = t * dim_n + j;
    let y: Vec<u64> = (0..m_rows * dim_n)
        .map(|i| (i as u64 * 7919) % Q_STREAM)
        .collect();
    let honest_dots: Vec<u64> = (0..steps)
        .map(|s| {
            let h: [u64; SUB_CHUNK] = h_cols[j][s * SUB_CHUNK..(s + 1) * SUB_CHUNK]
                .try_into()
                .unwrap();
            let k: [u64; SUB_CHUNK] = ksk_rows[t][s * SUB_CHUNK..(s + 1) * SUB_CHUNK]
                .try_into()
                .unwrap();
            eval_case_a_sub16(&h, &k)
        })
        .collect();
    let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&honest_dots);
    let mut b_star: Vec<u64> = y.clone();
    // Worker's published b* at (t, j) is off by one from Y + <h_j, ksk_t>.
    b_star[cell] = addq58(addq58(y[cell], *honest_prefix.last().unwrap()), 1);
    let y_tree = build_y58_tree(&y).unwrap();
    let b_tree = build_b58_tree(&b_star).unwrap();
    let mut fake_dots = honest_dots.clone();
    let bad_step = 2_000usize;
    fake_dots[bad_step] = addq58(fake_dots[bad_step], 1);
    let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake_dots);
    let _ = honest_prefix;

    let receipt = [0xA5; 32];
    let mut c = Court::new();
    // Case A never opens W or the query, but the receipt still commits to non-zero roots for both.
    let roots = [
        [0x57; 32],
        h_mat_tree.root(),
        [0x51; 32],
        ksk_top.root(),
        y_tree.root(),
        b_tree.root(),
    ];
    let args = open_args(
        ScaleMode::ColMaxNorm7Int,
        receipt,
        c.worker.pubkey().to_bytes(),
        roots,
        [m_rows as u32, dim_k as u32, dim_n as u32, case_a_len as u32],
        (t as u32, j as u32, b_star[cell]),
        &b_tree.prove_bytes(cell),
    );
    open_prefunded(&mut c, args);

    let mut a = vec![op::WORKER_OPEN_Y];
    a.extend(y[cell].to_le_bytes());
    a.extend(y_tree.prove_bytes(cell));
    c.send("WORKER_OPEN_Y", true, c.role(true), a);

    let mut a = vec![op::SELECT_CASE, CaseKind::CaseAPacking as u8];
    a.extend(h_col_trees[j].root());
    a.extend(ksk_row_trees[t].root());
    a.extend(h_mat_tree.prove_bytes(j));
    a.extend(ksk_top.prove_bytes(t));
    c.send("SELECT_CASE(A)", false, c.role(false), a);

    let c_star = run_coarse_fine(&mut c, &fake_prefix, &fake_coarse, &honest_coarse, steps);
    let honest_fine =
        extract_fine_slice_q58(&build_prefix_coarse_q58(&honest_dots).0, steps, c_star);
    let s_local =
        find_first_bad_fine_step(&read_onchain_fine_sums(&c.state()).unwrap(), &honest_fine)
            .unwrap();
    let s = c_star * FINE_STEPS + s_local;
    assert_eq!(s, bad_step);

    let mut a = vec![op::RESOLVE_CASE_A_STEP, s_local as u8];
    a.extend(h_col_chunks[j][s]);
    a.extend(ksk_row_chunks[t][s]);
    a.extend(h_col_trees[j].prove_bytes(s));
    a.extend(ksk_row_trees[t].prove_bytes(s));
    c.send("RESOLVE_CASE_A_STEP", false, c.role(false), a);
    assert_eq!(c.state()[off::STATUS], Dispute58Status::SlashWorker as u8);
    assert_eq!(c.state()[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
    close_slashed(&mut c);
    c.report("Dispute58 Case A (case_a_len = 32,768, d_hk = 11, d_y = d_b = 9):");
}

/// Case B at the protocol ceiling: `K = 32,640` (`d_w = 8`), `m_rows = 256` (`d_q = 19`).
#[test]
fn case_b_max_k_max_rows_worst_depth_slashes_on_sbf_under_cu_ceiling() {
    let (m_rows, dim_k, dim_n) = (256usize, 32_640usize, 128usize);
    let steps = dim_k / SUB_CHUNK;
    let groups = dim_k / TILE;
    assert_eq!((tree_depth(groups), tree_depth(m_rows * steps)), (8, 19));
    let mut seed = 0x5EED_B001u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed >> 11
    };
    let w_cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..dim_n)
        .map(|_| {
            (0..groups)
                .map(|_| {
                    let mut trits = [0i8; TILE];
                    for x in &mut trits {
                        *x = (next() % 3) as i8 - 1;
                    }
                    ptq1_0_encode(&trits, (next() % 127) as u16 + 1)
                })
                .collect()
        })
        .collect();
    let (w_mat_tree, w_col_trees) = build_w_mat_tree(&w_cols).unwrap();
    let centered_b: Vec<i64> = (0..m_rows * dim_k)
        .map(|_| center_q58(next() % Q_STREAM))
        .collect();
    let (q_tree, q_chunks) = build_q58_tree(&centered_b, m_rows, dim_k).unwrap();
    let (t, j) = (201usize, 99usize);
    let dots: Vec<u64> = (0..steps)
        .map(|s| {
            let mut b = [0u64; SUB_CHUNK];
            for (i, v) in b.iter_mut().enumerate() {
                *v = reduce_q58_i128(centered_b[t * dim_k + s * SUB_CHUNK + i] as i128);
            }
            let sub = s % (TILE / SUB_CHUNK);
            eval_case_b_sub16(
                &b,
                &w_cols[j][s / (TILE / SUB_CHUNK)],
                sub,
                ScaleMode::ColMaxNorm7Int,
                0,
            )
            .unwrap()
        })
        .collect();
    let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&dots);
    let bad_step = 1_999usize;
    let mut fake = dots.clone();
    fake[bad_step] = addq58(fake[bad_step], 5);
    let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake);
    let cell = t * dim_n + j;
    let mut y: Vec<u64> = (0..m_rows * dim_n)
        .map(|i| (i as u64 * 104_729) % Q_STREAM)
        .collect();
    y[cell] = *fake_prefix.last().unwrap();
    let b_star = y.clone();
    let y_tree = build_y58_tree(&y).unwrap();
    let b_tree = build_b58_tree(&b_star).unwrap();

    let receipt = [0xB5; 32];
    let mut c = Court::new();
    let roots = [
        w_mat_tree.root(),
        [0u8; 32],
        q_tree.root(),
        [0u8; 32],
        y_tree.root(),
        b_tree.root(),
    ];
    let args = open_args(
        ScaleMode::ColMaxNorm7Int,
        receipt,
        c.worker.pubkey().to_bytes(),
        roots,
        [m_rows as u32, dim_k as u32, dim_n as u32, 0],
        (t as u32, j as u32, b_star[cell]),
        &b_tree.prove_bytes(cell),
    );
    open_prefunded(&mut c, args);

    let mut a = vec![op::WORKER_OPEN_Y];
    a.extend(y[cell].to_le_bytes());
    a.extend(y_tree.prove_bytes(cell));
    c.send("WORKER_OPEN_Y", true, c.role(true), a);

    let mut a = vec![op::SELECT_CASE, CaseKind::CaseBMatmul as u8];
    a.extend(w_col_trees[j].root());
    a.extend(w_mat_tree.prove_bytes(j));
    c.send("SELECT_CASE(B)", false, c.role(false), a);

    let c_star = run_coarse_fine(&mut c, &fake_prefix, &fake_coarse, &honest_coarse, steps);
    let honest_fine = extract_fine_slice_q58(&honest_prefix, steps, c_star);
    let s_local =
        find_first_bad_fine_step(&read_onchain_fine_sums(&c.state()).unwrap(), &honest_fine)
            .unwrap();
    let s = c_star * FINE_STEPS + s_local;
    assert_eq!(s, bad_step);
    let g = s / (TILE / SUB_CHUNK);
    let q_idx = t * steps + s;
    let mut a = vec![op::RESOLVE_CASE_B_STEP, s_local as u8];
    a.extend(q_chunks[q_idx]);
    a.extend(w_cols[j][g]);
    a.extend(w_col_trees[j].prove_bytes(g));
    a.extend(q_tree.prove_bytes(q_idx));
    c.send("RESOLVE_CASE_B_STEP", false, c.role(false), a);
    assert_eq!(c.state()[off::STATUS], Dispute58Status::SlashWorker as u8);
    assert_eq!(c.state()[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
    close_slashed(&mut c);
    c.report("Dispute58 Case B (K = 32,640, m = 256, d_w = 8, d_q = 19, d_y = d_b = 15):");
}

/// Negative LiteSVM test: standalone `OP_OPEN_DISPUTE` MUST verify the worker's Ed25519 signature
/// binding `y_root`, `scale_mode`, `scale_shift_s`, and all statement roots/dims BEFORE creating
/// the PDA or escrowing bond.
#[test]
fn standalone_open_dispute_rejects_missing_or_tampered_worker_signature() {
    let (m_rows, dim_k, dim_n) = (2usize, 128usize, 128usize);
    let y: Vec<u64> = (0..m_rows * dim_n).map(|i| (i as u64 * 17 + 1) % Q_STREAM).collect();
    let mut b_star = y.clone();
    b_star[0] = addq58(b_star[0], 3);
    let y_tree = build_y58_tree(&y).unwrap();
    let b_tree = build_b58_tree(&b_star).unwrap();

    let receipt = [0xC7; 32];
    let mut c = Court::new();
    let roots = [
        [0x51; 32],
        [0u8; 32],
        [0x52; 32],
        [0u8; 32],
        y_tree.root(),
        b_tree.root(),
    ];
    let honest_args = open_args(
        ScaleMode::ColMaxNorm7Int,
        receipt,
        c.worker.pubkey().to_bytes(),
        roots,
        [m_rows as u32, dim_k as u32, dim_n as u32, 0],
        (0, 0, b_star[0]),
        &b_tree.prove_bytes(0),
    );
    c.set_pda_for_open(&honest_args);
    let accts = vec![
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(c.pda, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(SYSVAR_INSTRUCTIONS, false),
    ];
    let honest_ed = sign_open_ix_compact(&c.worker, &honest_args, 1);

    let assert_rejected_no_cpi = |c: &mut Court, ixs: &[Instruction], label: &str| {
        let tx = c.tx_ixs(false, ixs);
        let err = c
            .svm
            .send_transaction(tx)
            .expect_err(&format!("{label} must be rejected"));
        assert!(
            !err.meta
                .logs
                .iter()
                .any(|l| l.starts_with("Program 11111111111111111111111111111111 invoke")),
            "{label} unexpectedly reached System CPI:\n{}",
            err.meta.logs.join("\n")
        );
        assert!(c.svm.get_account(&c.pda).is_none(), "{label} created PDA");
    };

    // 1. Bare OP_OPEN_DISPUTE with NO Ed25519SigVerify precompile -> rejected.
    let open_honest_ix = Instruction {
        program_id: COURT,
        accounts: accts.clone(),
        data: honest_args.clone(),
    };
    assert_rejected_no_cpi(&mut c, &[open_honest_ix], "unsigned standalone open");

    // 2. Tampering `y_root` against the worker's honest signature -> rejected at open time!
    let mut forged_y = honest_args.clone();
    forged_y[196] ^= 1;
    assert_rejected_no_cpi(
        &mut c,
        &[
            honest_ed.clone(),
            Instruction {
                program_id: COURT,
                accounts: accts.clone(),
                data: forged_y,
            },
        ],
        "tampered y_root",
    );

    // 3. Tampering `scale_mode` (`ColMaxNorm7Int` -> `F16Scaled`) against honest sig -> rejected!
    let mut forged_scale = honest_args.clone();
    forged_scale[2] = ScaleMode::F16Scaled as u8;
    assert_rejected_no_cpi(
        &mut c,
        &[
            honest_ed.clone(),
            Instruction {
                program_id: COURT,
                accounts: accts.clone(),
                data: forged_scale,
            },
        ],
        "tampered scale_mode",
    );

    // 4. Tampering `scale_shift_s` -> rejected!
    let mut forged_shift = honest_args.clone();
    forged_shift[3] = 2;
    assert_rejected_no_cpi(
        &mut c,
        &[
            honest_ed.clone(),
            Instruction {
                program_id: COURT,
                accounts: accts.clone(),
                data: forged_shift,
            },
        ],
        "tampered scale_shift_s",
    );

    // 5. Wrong signer (challenger signs with inline pubkey instead of worker) -> rejected!
    let wrong_signer_ed = sign_open_ix_inline(&c.challenger, &honest_args);
    assert_rejected_no_cpi(
        &mut c,
        &[
            wrong_signer_ed,
            Instruction {
                program_id: COURT,
                accounts: accts.clone(),
                data: honest_args.clone(),
            },
        ],
        "wrong signer (challenger instead of worker)",
    );

    // 5b. L2: Signature signed for a DIFFERENT court program ID MUST be rejected (no cross-deployment replay)!
    let other_court = Address::new_from_array([0xD6; 32]);
    let other_court_ed = sign_open_ix_compact_for_court(&other_court, &c.worker, &honest_args, 1);
    assert_rejected_no_cpi(
        &mut c,
        &[
            other_court_ed,
            Instruction {
                program_id: COURT,
                accounts: accts.clone(),
                data: honest_args.clone(),
            },
        ],
        "cross-deployment court_program_id replay",
    );

    // 5c. L2: Worker squatting the victim's `receipt_digest` with a dummy self-exonerating body
    //     occupies `(worker, sha256(dummy_body))` and CANNOT block the victim's real body PDA!
    let dummy_roots = [
        [0x99; 32], // fabricated w_matrix_root (different from victim's statement)
        [0u8; 32],
        [0x9A; 32],
        [0u8; 32],
        [0x9B; 32], // distinct dummy y_root != b_star_root
        b_tree.root(),
    ];
    let dummy_args = open_args(
        ScaleMode::ColMaxNorm7Int,
        receipt, // SAME receipt_digest as victim!
        c.worker.pubkey().to_bytes(),
        dummy_roots,
        [m_rows as u32, dim_k as u32, dim_n as u32, 0],
        (0, 0, b_star[0]),
        &b_tree.prove_bytes(0),
    );
    let dummy_body: &[u8; OPEN_STMT_BODY_LEN] = dummy_args[2..276].try_into().unwrap();
    let dummy_seed = standalone_open_seed_digest(sha256v, dummy_body);
    let dummy_pda = Address::find_program_address(
        &[SEED_DISPUTE58, c.worker.pubkey().as_ref(), &dummy_seed],
        &COURT,
    )
    .0;
    assert_ne!(
        dummy_pda, c.pda,
        "dummy body sharing receipt_digest must not collide with real statement PDA"
    );
    let dummy_ed = sign_open_ix_compact(&c.worker, &dummy_args, 1);
    let dummy_accts = vec![
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(dummy_pda, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(SYSVAR_INSTRUCTIONS, false),
    ];
    c.send_ixs(
        "OPEN_DISPUTE(dummy_squat)",
        false,
        &[
            dummy_ed,
            Instruction {
                program_id: COURT,
                accounts: dummy_accts,
                data: dummy_args,
            },
        ],
    );

    // 6. Victim's valid inline worker-signed standalone open STILL succeeds cleanly on its own PDA!
    let valid_inline_ed = sign_open_ix_inline(&c.worker, &honest_args);
    c.send_ixs(
        "OPEN_DISPUTE(inline)",
        false,
        &[
            valid_inline_ed,
            Instruction {
                program_id: COURT,
                accounts: accts,
                data: honest_args,
            },
        ],
    );
    assert_eq!(c.state().len(), DISPUTE58_STATE_LEN);
}

/// Regression test (`F1.2a`) executing the compiled SBPFv3 `dreggference_col_dispute.so` on LiteSVM:
/// verifies that BSGS `CaseASubringShift` metadata packed into `m_rows` is stored in `DISPUTE58_STATE`
/// and honored by SBF `op::RESOLVE_CASE_A_STEP`:
/// 1. An HONEST BSGS worker at `slice_offset > 0` (`Everyday80 n=2048, d_feat=32, slice_offset=17,
///    row_t=2 -> t_abs=19`, hitting both non-wrapping and negacyclic wraparound chunks!) has EVERY
///    SBF `OP_RESOLVE_CASE_A_STEP` rejected with `StepMatchesHonest` (`Custom(113)`) and reaches
///    `Dispute58Status::ExonerateWorker` — never falsely slashed!
/// 2. A CHEATING BSGS worker at the same non-zero `slice_offset = 17` (`t_abs = 19`) is convicted
///    by SBF `OP_RESOLVE_CASE_A_STEP` (`SlashWorker`, `CaseAStepFault`) under `50,000 CU` and `1,232 B` MTU.
#[test]
fn svm_bsgs_shifted_case_a_exonerates_honest_and_slashes_cheater() {
    let ring_n = 2048usize;
    let d_feat = 32usize;
    let ell = 8usize;
    let case_a_len = ell * ring_n; // 16,384 (Everyday80)
    let steps = case_a_len / SUB_CHUNK; // 1,024 steps
    let chunks_per_poly = ring_n / SUB_CHUNK; // 128
    let chunks_per_step = d_feat / SUB_CHUNK; // 2
    let active_rows = 4usize;
    let slice_offset = 17usize; // slots 17..21 (non-zero!)
    let dim_k = 128usize;
    let dim_n = 128usize;

    let shift = CaseASubringShift {
        ring_n,
        d_feat,
        slice_offset,
    };
    let packed_m_rows = encode_packed_m_rows(active_rows as u32, Some(shift))
        .expect("Everyday80 BSGS shift packs cleanly into m_rows");
    assert_eq!(decode_packed_m_rows(packed_m_rows), Ok((active_rows as u32, Some(shift))));

    let mut seed = 0xB565_5BF1u64;
    let mut rnd = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 6) % Q_STREAM
    };
    let h0_cols: Vec<Vec<u64>> = (0..dim_n)
        .map(|_| (0..case_a_len).map(|_| rnd()).collect())
        .collect();
    // Single shared KSK upload (row 0 serves all slice rows via 16-chunk shift remap).
    let ksk_row0: Vec<u64> = (0..case_a_len).map(|_| rnd()).collect();
    let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h0_cols).unwrap();
    let (ksk_top, ksk_row_trees, ksk_row_chunks) =
        build_ksk58_tree(std::slice::from_ref(&ksk_row0)).unwrap();

    let (row_t, col_j) = (2usize, 37usize);
    let t_abs = slice_offset + row_t; // 19
    let cell = row_t * dim_n + col_j;
    let y: Vec<u64> = (0..active_rows * dim_n)
        .map(|i| (i as u64 * 4999 + 11) % Q_STREAM)
        .collect();
    let honest_dots: Vec<u64> = (0..steps)
        .map(|s| {
            let (s_ksk, negated) =
                remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs).unwrap();
            let h: [u64; SUB_CHUNK] = h0_cols[col_j][s * SUB_CHUNK..(s + 1) * SUB_CHUNK]
                .try_into()
                .unwrap();
            let k: [u64; SUB_CHUNK] = ksk_row0[s_ksk * SUB_CHUNK..(s_ksk + 1) * SUB_CHUNK]
                .try_into()
                .unwrap();
            eval_case_a_sub16_signed(&h, &k, negated)
        })
        .collect();
    let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&honest_dots);
    let honest_pack = *honest_prefix.last().unwrap();

    // --- Part 1: HONEST BSGS worker at slice_offset = 17, row_t = 2 (t_abs = 19) -> EXONERATED! ---
    let mut b_star_honest = y.clone();
    b_star_honest[cell] = addq58(y[cell], honest_pack);
    let y_tree = build_y58_tree(&y).unwrap();
    let b_tree_h = build_b58_tree(&b_star_honest).unwrap();

    let mut c_honest = Court::new();
    let roots_h = [
        [0x57; 32],
        h_mat_tree.root(),
        [0x51; 32],
        ksk_top.root(),
        y_tree.root(),
        b_tree_h.root(),
    ];
    let args_h = open_args(
        ScaleMode::ColMaxNorm7Int,
        [0xB1; 32],
        c_honest.worker.pubkey().to_bytes(),
        roots_h,
        [packed_m_rows, dim_k as u32, dim_n as u32, case_a_len as u32],
        (row_t as u32, col_j as u32, b_star_honest[cell]),
        &b_tree_h.prove_bytes(cell),
    );
    open_prefunded(&mut c_honest, args_h);
    assert_eq!(read_case_a_shift(&c_honest.state()), Ok(Some(shift)));

    let mut a = vec![op::WORKER_OPEN_Y];
    a.extend(y[cell].to_le_bytes());
    a.extend(y_tree.prove_bytes(cell));
    c_honest.send("WORKER_OPEN_Y", true, c_honest.role(true), a);

    // Shared 1-row ksk_root => ksk_row_path is empty (`d_k = 0`).
    let mut a = vec![op::SELECT_CASE, CaseKind::CaseAPacking as u8];
    a.extend(h_col_trees[col_j].root());
    a.extend(ksk_row_trees[0].root());
    a.extend(h_mat_tree.prove_bytes(col_j));
    c_honest.send("SELECT_CASE(A-BSGS)", false, c_honest.role(false), a);

    // Worker posts honest coarse sums; challenger picks chunk 3 (steps 96..128, which spans the
    // negacyclic wrap boundary `q_blk + 38 >= 128` -> `q_blk >= 90`!).
    let mut coarse_ix = vec![op::WORKER_POST_COARSE];
    for &v in &honest_coarse {
        coarse_ix.extend(v.to_le_bytes());
    }
    c_honest.send("WORKER_POST_COARSE", true, c_honest.role(true), coarse_ix);

    let c_star_h = 3usize; // steps 96..128 (ALL wrap around negacyclically for t_abs=19, shift=38!)
    let mut pick_ix = vec![op::CHALLENGER_PICK_CHUNK];
    pick_ix.extend((c_star_h as u32).to_le_bytes());
    c_honest.send("CHALLENGER_PICK_CHUNK", false, c_honest.role(false), pick_ix);

    let fine_h = extract_fine_slice_q58(&honest_prefix, steps, c_star_h);
    let mut fine_ix = vec![op::WORKER_POST_FINE];
    for &v in &fine_h {
        fine_ix.extend(v.to_le_bytes());
    }
    c_honest.send("WORKER_POST_FINE", true, c_honest.role(true), fine_ix);

    // Challenger tries to slash honest worker on BOTH a wrapping step (`s = 96`, negated=true)
    // and another step (`s = 127`, negated=true) -> SBF court MUST reject with StepMatchesHonest!
    for s_local in [0usize, 15, 31] {
        let s = c_star_h * FINE_STEPS + s_local;
        let (s_ksk, negated) =
            remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs).unwrap();
        assert!(negated, "chunk 3 at t_abs=19 exercises negacyclic wraparound");
        let mut res_ix = vec![op::RESOLVE_CASE_A_STEP, s_local as u8];
        res_ix.extend(h_col_chunks[col_j][s]);
        res_ix.extend(ksk_row_chunks[0][s_ksk]);
        res_ix.extend(h_col_trees[col_j].prove_bytes(s));
        res_ix.extend(ksk_row_trees[0].prove_bytes(s_ksk));
        let tx = c_honest.tx_ixs(
            false,
            &[Instruction {
                program_id: COURT,
                accounts: c_honest.role(false),
                data: res_ix,
            }],
        );
        let err = c_honest
            .svm
            .send_transaction(tx)
            .expect_err("honest BSGS shifted Case A worker MUST NOT be slashed on SBF");
        assert!(
            format!("{:?}", err.err).contains("Custom(113)"),
            "expected StepMatchesHonest (Custom(113)), got {:?}",
            err.err
        );
    }

    // Advance clock past challenger's step deadline -> CLAIM_TIMEOUT exonerates honest worker!
    let deadline = u64::from_le_bytes(
        c_honest.state()[off::DEADLINE_SLOT..off::DEADLINE_SLOT + 8]
            .try_into()
            .unwrap(),
    );
    c_honest.svm.warp_to_slot(deadline + 1);
    c_honest.send("CLAIM_TIMEOUT(Exon)", true, c_honest.role(true), vec![op::CLAIM_TIMEOUT]);
    assert_eq!(
        c_honest.state()[off::STATUS],
        Dispute58Status::ExonerateWorker as u8,
        "honest BSGS worker at slice_offset=17 must be EXONERATED on SBF"
    );

    // --- Part 2: CHEATING BSGS worker at slice_offset = 17, row_t = 2 (t_abs = 19) -> SLASHED! ---
    let mut b_star_bad = b_star_honest.clone();
    b_star_bad[cell] = addq58(b_star_bad[cell], 1);
    let b_tree_bad = build_b58_tree(&b_star_bad).unwrap();
    let bad_step = 105usize; // inside chunk 3 (wrapping step, negated = true!)
    let mut fake_dots = honest_dots.clone();
    fake_dots[bad_step] = addq58(fake_dots[bad_step], 1);
    let (fake_prefix, fake_coarse) = build_prefix_coarse_q58(&fake_dots);

    let mut c_bad = Court::new();
    let roots_bad = [
        [0x57; 32],
        h_mat_tree.root(),
        [0x51; 32],
        ksk_top.root(),
        y_tree.root(),
        b_tree_bad.root(),
    ];
    let args_bad = open_args(
        ScaleMode::ColMaxNorm7Int,
        [0xB2; 32],
        c_bad.worker.pubkey().to_bytes(),
        roots_bad,
        [packed_m_rows, dim_k as u32, dim_n as u32, case_a_len as u32],
        (row_t as u32, col_j as u32, b_star_bad[cell]),
        &b_tree_bad.prove_bytes(cell),
    );
    open_prefunded(&mut c_bad, args_bad);

    let mut a = vec![op::WORKER_OPEN_Y];
    a.extend(y[cell].to_le_bytes());
    a.extend(y_tree.prove_bytes(cell));
    c_bad.send("WORKER_OPEN_Y", true, c_bad.role(true), a);

    let mut a = vec![op::SELECT_CASE, CaseKind::CaseAPacking as u8];
    a.extend(h_col_trees[col_j].root());
    a.extend(ksk_row_trees[0].root());
    a.extend(h_mat_tree.prove_bytes(col_j));
    c_bad.send("SELECT_CASE(A-BSGS)", false, c_bad.role(false), a);

    let c_star = run_coarse_fine(&mut c_bad, &fake_prefix, &fake_coarse, &honest_coarse, steps);
    let honest_fine = extract_fine_slice_q58(&honest_prefix, steps, c_star);
    let s_local =
        find_first_bad_fine_step(&read_onchain_fine_sums(&c_bad.state()).unwrap(), &honest_fine)
            .unwrap();
    let s = c_star * FINE_STEPS + s_local;
    assert_eq!(s, bad_step);
    let (s_ksk, negated) =
        remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs).unwrap();
    assert!(negated);

    let mut res_ix = vec![op::RESOLVE_CASE_A_STEP, s_local as u8];
    res_ix.extend(h_col_chunks[col_j][s]);
    res_ix.extend(ksk_row_chunks[0][s_ksk]);
    res_ix.extend(h_col_trees[col_j].prove_bytes(s));
    res_ix.extend(ksk_row_trees[0].prove_bytes(s_ksk));
    c_bad.send("RESOLVE_CASE_A_STEP(BSGS)", false, c_bad.role(false), res_ix);
    assert_eq!(c_bad.state()[off::STATUS], Dispute58Status::SlashWorker as u8);
    assert_eq!(c_bad.state()[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
    close_slashed(&mut c_bad);
    c_bad.report("Dispute58 BSGS Shifted Case A (Everyday80 n=2048, slice_offset=17, t_abs=19):");
}
