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
/// Upper bound we hold every single `Dispute58` round to (well under the `200,000` default).
const ROUND_CU_CEILING: u64 = 50_000;

struct Court {
    svm: LiteSVM,
    challenger: Keypair,
    worker: Keypair,
    pda: Address,
    cu: Vec<(&'static str, u64, usize)>,
}

impl Court {
    fn new(receipt_digest: [u8; 32]) -> Self {
        let mut svm = LiteSVM::new();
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
        let pda = Address::find_program_address(
            &[SEED_DISPUTE58, worker.pubkey().as_ref(), &receipt_digest],
            &COURT,
        )
        .0;
        Self {
            svm,
            challenger,
            worker,
            pda,
            cu: Vec::new(),
        }
    }

    fn tx(&mut self, by_worker: bool, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Transaction {
        let signer = if by_worker {
            &self.worker
        } else {
            &self.challenger
        };
        let ix = Instruction {
            program_id: COURT,
            accounts,
            data,
        };
        self.svm.expire_blockhash();
        Transaction::new_signed_with_payer(
            &[ix],
            Some(&signer.pubkey()),
            &[signer],
            self.svm.latest_blockhash(),
        )
    }

    fn send(
        &mut self,
        name: &'static str,
        by_worker: bool,
        accounts: Vec<AccountMeta>,
        data: Vec<u8>,
    ) {
        let tx = self.tx(by_worker, accounts, data);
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

/// Pre-fund the not-yet-created PDA (the classic `CreateAccount` liveness grief), then open.
fn open_prefunded(c: &mut Court, args: Vec<u8>) {
    // A griefer can only park a rent-exempt balance on a fresh address (sub-rent dust is rejected).
    let grief = c.svm.minimum_balance_for_rent_exemption(0);
    c.svm.airdrop(&c.pda, grief).unwrap();
    let accts = vec![
        AccountMeta::new(c.challenger.pubkey(), true),
        AccountMeta::new(c.pda, false),
        AccountMeta::new_readonly(SYSTEM, false),
    ];

    // A malformed open (zero `y_root`) is refused before `CreateAccount` / bond transfer run.
    let mut bad = args.clone();
    bad[196..228].fill(0);
    let tx = c.tx(false, accts.clone(), bad);
    let err = c.svm.send_transaction(tx).unwrap_err();
    assert!(
        !err.meta
            .logs
            .iter()
            .any(|l| l.starts_with("Program 11111111111111111111111111111111 invoke")),
        "malformed open reached a System CPI:\n{}",
        err.meta.logs.join("\n")
    );

    c.send("OPEN_DISPUTE", false, accts, args);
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
    let mut c = Court::new(receipt);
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
    let mut c = Court::new(receipt);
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
