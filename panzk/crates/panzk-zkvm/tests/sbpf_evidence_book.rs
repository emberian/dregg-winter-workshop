// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    claim_run::{TOKEN, dg},
    crossing::marked,
};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    sbpf_zk_exec::{self, SbpfVersion, cpi::{Program, Programs, RENT, Reserved}, insn},
    sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, INSTRUCTION_UNITS, Instruction},
        step::{
            Batch, Ledger,
            claims::Claim,
            closed::Opening,
            closing, fold,
            last_wire::{LastOpening, LastWireProof},
            sbpf_evidence_book::{
                self, PostedRun, ProgramEntry, Stretch, room, sbpf_evidence_book,
            },
        },
    },
    verifier_machine::Descriptor,
};
use std::{fs, path::{Path, PathBuf}};
#[path = "solana_squared_l1/elf.rs"]
mod elf;

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const SRC: [u8; 32] = [0x55; 32];
const DST: [u8; 32] = [0x66; 32];
const MINT: [u8; 32] = [0x11; 32];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("workspace root")
}

fn chain() -> Chain {
    let root = repo_root();
    let counter = Program::from_elf(
        &fs::read(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"))
            .expect("crossing_counter.so"),
    )
    .unwrap();
    let spl = elf::load_elf(&root.join("solana-lift/programs/spl_token.so"));
    Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(PROGRAM, counter), (TOKEN, spl)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
}

fn image(pubkey: [u8; 32], owner: [u8; 32], data: Vec<u8>) -> Image {
    Image {
        pubkey,
        owner,
        data,
        lamports: 5_000_000,
        executable: false,
    }
}

fn counter_and_token_runs(chain: &Chain) -> ([PostedRun; 2], Vec<Claim>, [u64; 4]) {
    let h = SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let old = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let payer = image(h, [0; 32], vec![]);
    let counter_imgs = [payer.clone(), old.clone()];
    let aside = Aside::from([(COUNTER, 1)].into_iter().collect::<evidence::Marks>());
    let add = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (h, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(chain, 101, &h, &[add]);
    let a = PostedRun::replay(chain, &msg, &counter_imgs, &aside, 0).unwrap();
    assert_eq!(a.after()[1].data[32..], 47u64.to_le_bytes());

    let token_img = |key, amount: u64| {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(&h);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        image(key, TOKEN, data)
    };
    let mut mint_data = vec![0; 82];
    mint_data[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint_data[44..46].copy_from_slice(&[6, 1]);
    let spl = [
        payer,
        token_img(SRC, 1000),
        token_img(DST, 0),
        image(MINT, TOKEN, mint_data),
    ];
    let transfer = Instruction {
        program: TOKEN,
        accounts: vec![
            (SRC, false, true),
            (MINT, false, false),
            (DST, false, true),
            (h, true, false),
        ],
        data: [&[12][..], &42u64.to_le_bytes(), &[6]].concat(),
    };
    let token_msg = evidence::message(chain, 102, &h, &[transfer]);
    let b = PostedRun::replay(chain, &token_msg, &spl, &Aside::default(), 0).unwrap();
    assert_eq!(b.after()[1].data[64..72], 958u64.to_le_bytes());
    assert_eq!(b.after()[2].data[64..72], 42u64.to_le_bytes());

    let initial = spl[1..]
        .iter()
        .cloned()
        .map(|mut x| {
            x.lamports = 0;
            (dg(&x.pubkey), evidence::step_account(&x).unwrap())
        })
        .collect();
    let ledger = Ledger::genesis_with(initial, &[], &[dg(&MINT)]).unwrap();
    let inst = Opening {
        id: chain.id,
        chain: chain.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    for x in &spl[1..] {
        batch.deposit(dg(&x.pubkey), x.lamports).unwrap();
    }
    batch
        .arrive(
            dg(&COUNTER),
            old.lamports,
            dg(&h),
            marked(1, &PROGRAM, &old.data),
        )
        .unwrap();
    batch
        .call(dg(&h), 5_000_000, dg(&h), a.transaction())
        .unwrap();
    batch.call(dg(&h), 5000, dg(&h), b.transaction()).unwrap();
    let claims = batch.claims().to_vec();
    assert_eq!(claims.len(), 2);
    ([a, b], claims, inst)
}

#[test]
fn roots_and_ordered_runs() {
    let v1 = chain();
    let chain = v1.clone().with_sparse_programs();
    assert_ne!(chain.digest(), v1.digest());
    assert_eq!(
        chain.digest(),
        chain.clone().with_sparse_programs().digest()
    );
    let entry = ProgramEntry::of(&chain.programs.deployed[0].1);
    let spl_entry = ProgramEntry::of(&chain.programs.deployed[1].1);
    assert_eq!(entry.text_vaddr, 0x1_0000_0000);
    assert_eq!(spl_entry.text_vaddr, 0x1_0000_0120);
    let changed = |mutator: fn(&mut ProgramEntry)| {
        let mut x = entry.clone();
        mutator(&mut x);
        assert_ne!(entry.digest(&PROGRAM), x.digest(&PROGRAM));
    };
    changed(|e| e.entry ^= 1);
    changed(|e| e.slots ^= 1);
    changed(|e| e.ro_len ^= 1);
    changed(|e| e.code_root[2] ^= 1);
    changed(|e| e.ro_root[1] ^= 1);
    changed(|e| e.stack_len ^= 4096);
    changed(|e| e.text_vaddr ^= 8);
    {
        let mut x = spl_entry.clone();
        x.text_vaddr = 0x1_0000_0000;
        assert_ne!(spl_entry.digest(&TOKEN), x.digest(&TOKEN));
    }

    let h = SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let old = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let payer = image(h, [0; 32], vec![]);
    let counter_imgs = [payer, old];
    let aside = Aside::from([(COUNTER, 1)].into_iter().collect::<evidence::Marks>());
    let add = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (h, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(&chain, 101, &h, &[add]);
    let replay = |c: &Chain, m: &[u8], f| PostedRun::replay(c, m, &counter_imgs, &aside, f);
    for b in [1, 2, 4, 7, 8, 16, 32, u32::MAX] {
        assert!(replay(&chain, &msg, b).is_err());
    }
    let mut bad = msg.clone();
    bad[4] ^= 1;
    assert!(replay(&chain, &bad, 0).is_err());
    let mut other = chain.clone();
    other.id[1] ^= 1;
    assert!(replay(&other, &msg, 0).is_err());
    other = chain.clone();
    other.programs.deployed[0].1 = other.programs.deployed[1].1.clone();
    assert!(replay(&other, &msg, 0).is_err());
    assert!(replay(&v1, &msg, 0).is_err());

    let ([a, b], claims, inst) = counter_and_token_runs(&chain);
    let cu = a.io().cu_used;
    assert!(a.check_capture(cu + 1, 0, a.after()).is_err());
    assert!(a.check_capture(cu, 1, a.after()).is_err());
    let mut wrong_after = a.after().to_vec();
    wrong_after[1].data[32] = 48;
    assert!(a.check_capture(cu, 0, &wrong_after).is_err());

    let runs = [a, b];
    let before = [7; 4];
    assert!(Stretch::new(&chain, before, &[], &[]).is_err());
    assert!(
        Stretch::new(
            &chain,
            before,
            &runs,
            &[claims[1].clone(), claims[0].clone()]
        )
        .is_err()
    );
    let mut forged = claims.clone();
    if let Claim::Evidence { items, .. } = &mut forged[0] {
        items.remove(0);
    }
    assert!(Stretch::new(&chain, before, &runs, &forged).is_err());

    let vm = sbpf_evidence_book();
    let run = |r: &[PostedRun], c: &[Claim]| {
        Stretch::new(&chain, before, r, c)
            .unwrap()
            .execute(vm)
            .unwrap()
    };
    let counter = run(&runs[..1], &claims[..1]);
    let adv = &counter.arena_words;
    let p = 2 * adv[1] as usize;
    let base = 2 * adv[p] as usize;
    let dense = p + 10;
    let rejected = |label: &str, heap: Vec<u64>, instance: [u64; 4]| {
        if let Ok(x) = vm.execute_with_args(24, 0, 0, &instance, 1 << 29, before, heap) {
            assert!(
                x.statement.outcome != SemOutcome::Ok
                    || x.statement.settled_root != counter.statement.settled_root
                    || x.statement.outs != [1],
                "negative control {label} was unexpectedly accepted!"
            );
        }
    };
    let mut wrong_inst = inst;
    wrong_inst[0] ^= 1;
    rejected("wrong_inst", adv.clone(), wrong_inst);
    for index in [
        0,
        2,
        30,
        34,
        38,
        39,
        56,
        57,
        59,
        60,
        61,
        p + 3,
        p + 4,
        base + 8,
        base + 9,
        base + 17,
        base + 25,
        base + 36,
        base + 38,
        base + 39,
        dense + 2 * 18,
        dense + 2 * 16 + 1,
    ] {
        let mut heap = adv.clone();
        heap[index] ^= 1;
        rejected(&format!("index={index}"), heap, inst);
    }
    for bad_stk in [0u64, 4096, 4097, 8192, 131_072, 262_144 + 4096] {
        let mut heap = adv.clone();
        heap[base + 39] = bad_stk;
        rejected(&format!("bad_stk={bad_stk}"), heap, inst);
    }
    // Real adversarial sparse-run stack controls: execute the program validly under a wrong
    // stack_len (so the sparse proof & executionRoot themselves succeed) and splice that trace
    // against the manifest that commits the program's true legacy_stack_len.
    let assert_wrong_stack_refused = |c: &Chain,
                                      m: &[u8],
                                      imgs: &[Image],
                                      as_: &Aside,
                                      good_exec: &SemExecution,
                                      inst_arg: [u64; 4],
                                      wrong_stk: u64| {
        let (_, prog) = &c.programs.deployed[0];
        let mut forged_sparse = None;
        evidence::walk(c, m, imgs, as_, &Default::default(), &mut |i, t, ix| {
            assert_eq!(i, 0);
            let (mut input, sr) = prog.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).unwrap();
            input.layout.gaps = false;
            input.layout.stack_len = wrong_stk;
            let (trace, io, exec) = sbpf_zk_exec::execute_sparse_run(&input, prog.sparse_image()).unwrap();
            assert_eq!(io.exit_code, 0);
            let i0 = trace
                .slots
                .iter()
                .position(|r| r.addr == 0x400000000u64 + 8 * 16)
                .unwrap() as u64;
            forged_sparse = Some((io.cu_used, i0, exec.arena_words));
            let after = sbpf_zk_exec::cpi::input_after(&sr, &trace.post_ram);
            let mut next = t.clone();
            sbpf_zk_exec::cpi::deserialize(&mut next, ix, &sr, &after).unwrap();
            Ok(next)
        })
        .unwrap();
        let (bad_cu, bad_i0, bad_sparse) = forged_sparse.unwrap();
        let good = &good_exec.arena_words;
        let rp = 2 * good[1] as usize;
        let rbase = 2 * good[rp] as usize;
        let tabs = &good[good.len() - 1024..];
        let mut heap = good[..rbase].to_vec();
        heap[rp + 4] = bad_cu;
        heap[rp + 8] = bad_i0;
        heap.extend_from_slice(&bad_sparse);
        heap.resize(heap.len().next_multiple_of(4), 0);
        let new_tab_v0 = (heap.len() / 2) as u64;
        heap.extend_from_slice(&tabs[..512]);
        let new_tab_v3 = (heap.len() / 2) as u64;
        heap.extend_from_slice(&tabs[512..]);
        heap[60] = new_tab_v0;
        heap[61] = new_tab_v3;
        heap[rbase + 25] = new_tab_v3 - (rbase / 2) as u64;
        let x = vm.execute_with_args(24, 0, 0, &inst_arg, 1 << 29, before, heap);
        assert!(
            !x.is_ok_and(|x| x.statement.outcome == SemOutcome::Ok),
            "book accepted valid sparse run with wrong stack_len={wrong_stk}"
        );
    };
    // Control 1 & 2: crossing_counter.so (v3 with internal calls -> stack_len = 65,536) refuses
    // genuine sparse runs executed with stk = 8,192 and with stk = 131,072.
    assert_eq!(ProgramEntry::of(&chain.programs.deployed[0].1).stack_len, 65_536);
    assert_wrong_stack_refused(&chain, &msg, &counter_imgs, &aside, &counter, inst, 8192);
    assert_wrong_stack_refused(&chain, &msg, &counter_imgs, &aside, &counter, inst, 131_072);
    // Control 3: leaf v3 counter without internal calls (stack_len = 4,096) passes at 4,096 and
    // refuses a genuine stk = 8,192 run.
    {
        let leaf_prog = Program::new(
            SbpfVersion::V3,
            vec![
                insn::ldxdw(SbpfVersion::V3, 2, 1, 128),
                insn::add64_imm(2, 7),
                insn::stxdw(SbpfVersion::V3, 1, 2, 128),
                insn::mov64_imm(0, 0),
                insn::exit(),
            ],
            0,
            vec![],
        );
        assert_eq!(ProgramEntry::of(&leaf_prog).stack_len, 4096);
        let mut leaf_chain = chain.clone();
        leaf_chain.programs.deployed[0].1 = leaf_prog;
        leaf_chain = leaf_chain.with_sparse_programs();
        let leaf_msg = evidence::message(
            &leaf_chain,
            101,
            &h,
            &[Instruction {
                program: PROGRAM,
                accounts: vec![(COUNTER, false, true), (h, true, false)],
                data: vec![7],
            }],
        );
        let leaf_run = PostedRun::replay(&leaf_chain, &leaf_msg, &counter_imgs, &aside, 0).unwrap();
        assert_eq!(leaf_run.after()[1].data[32..], 47u64.to_le_bytes());
        let leaf_inst = Opening {
            id: leaf_chain.id,
            chain: leaf_chain.digest(),
        }
        .instance();
        let leaf_ledger = Ledger::genesis_with(Default::default(), &[], &[]).unwrap();
        let mut leaf_batch = Batch::new(leaf_inst, &leaf_ledger);
        leaf_batch
            .arrive(
                dg(&COUNTER),
                counter_imgs[1].lamports,
                dg(&h),
                marked(1, &PROGRAM, &counter_imgs[1].data),
            )
            .unwrap();
        leaf_batch
            .call(dg(&h), 5_000_000, dg(&h), leaf_run.transaction())
            .unwrap();
        let leaf_claims = leaf_batch.claims().to_vec();
        let leaf_exec = Stretch::new(&leaf_chain, before, &[leaf_run], &leaf_claims)
            .unwrap()
            .execute(vm)
            .unwrap();
        assert_wrong_stack_refused(
            &leaf_chain,
            &leaf_msg,
            &counter_imgs,
            &aside,
            &leaf_exec,
            leaf_inst,
            8192,
        );
    }
    {
        let mut heap = adv.clone();
        heap[p + 4] = 200_001;
        rejected("cu=200001", heap, inst);
    }
    {
        let mut heap = adv.clone();
        heap[0] = 65;
        rejected("count=65", heap, inst);
    }
    // Forge both the projected counter value and the terminal RMW word (recomputing words_digest);
    // the VM still rejects because the executed program did not perform that store.
    let mut forged_heap = adv.clone();
    let rec = base + 2 * adv[base + 19] as usize;
    let row = rec + 4 * adv[p + 8] as usize;
    let last = rec + 4 * adv[row + 2] as usize;
    assert_eq!(adv[last + 1], 47);
    forged_heap[last + 1] = 48;
    forged_heap[dense + 2 * 16 + 1] = 48;
    let x = vm.execute_with_args(24, 0, 0, &inst, 1 << 29, before, forged_heap);
    assert!(!x.is_ok_and(|x| x.statement.outcome == SemOutcome::Ok));

    // SPL Token TransferChecked (v0, gaps=true, text_vaddr=0x1_0000_0120) + negative controls
    // flipping gaps (1 -> 0) and splicing valid sparse runs executed with wrong text_vaddr.
    let token = run(&runs[1..], &claims[1..]);
    {
        let mut heap = token.arena_words.clone();
        let tp = 2 * heap[1] as usize;
        let tbase = 2 * heap[tp] as usize;
        assert_eq!(heap[tbase + 36], 0x1_0000_0120);
        assert_eq!(heap[tbase + 38], 1);
        heap[tbase + 38] = 0;
        let x = vm.execute_with_args(24, 0, 0, &inst, 1 << 29, before, heap);
        assert!(!x.is_ok_and(|x| x.statement.outcome == SemOutcome::Ok));
    }
    // Real adversarial sparse-run text_vaddr controls: execute validly under a wrong text_vaddr
    // (so the sparse proof & executionRoot succeed) and splice into the stretch arena against
    // the honest manifest (and also with manifest word 17 forged to match).
    let assert_wrong_text_vaddr_refused = |is_spl: bool,
                                           m: &[u8],
                                           imgs: &[Image],
                                           as_: &Aside,
                                           good_exec: &SemExecution,
                                           wrong_text: u64| {
        let (_, prog) = &chain.programs.deployed[usize::from(is_spl)];
        let mut forged_sparse = None;
        evidence::walk(&chain, m, imgs, as_, &Default::default(), &mut |i, t, ix| {
            assert_eq!(i, 0);
            let (mut input, sr) = prog.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).unwrap();
            input.layout.gaps = is_spl;
            input.layout.stack_len = sbpf_evidence_book::legacy_stack_len(prog);
            input.layout.text_vaddr = wrong_text;
            let (trace, io, exec) =
                sbpf_zk_exec::execute_sparse_run(&input, prog.sparse_image()).unwrap();
            assert_eq!(io.exit_code, 0);
            let touched = |word: u64| {
                trace
                    .slots
                    .iter()
                    .position(|r| r.addr == 0x400000000u64 + 8 * word)
                    .unwrap() as u64
            };
            let (i0, i1) = if is_spl {
                (touched(20), touched(76 + 2 * 1280))
            } else {
                (touched(16), 0)
            };
            forged_sparse = Some((io.cu_used, i0, i1, exec.arena_words));
            let after = sbpf_zk_exec::cpi::input_after(&sr, &trace.post_ram);
            let mut next = t.clone();
            sbpf_zk_exec::cpi::deserialize(&mut next, ix, &sr, &after).unwrap();
            Ok(next)
        })
        .unwrap();
        let (bad_cu, bad_i0, bad_i1, bad_sparse) = forged_sparse.unwrap();
        let good = &good_exec.arena_words;
        let rp = 2 * good[1] as usize;
        let rbase = 2 * good[rp] as usize;
        let tabs = &good[good.len() - 1024..];
        let mut heap = good[..rbase].to_vec();
        heap[rp + 4] = bad_cu;
        heap[rp + 8] = bad_i0;
        heap[rp + 9] = bad_i1;
        heap.extend_from_slice(&bad_sparse);
        heap.resize(heap.len().next_multiple_of(4), 0);
        let new_tab_v0 = (heap.len() / 2) as u64;
        heap.extend_from_slice(&tabs[..512]);
        let new_tab_v3 = (heap.len() / 2) as u64;
        heap.extend_from_slice(&tabs[512..]);
        heap[60] = new_tab_v0;
        heap[61] = new_tab_v3;
        let tab_abs = if is_spl { new_tab_v0 } else { new_tab_v3 };
        heap[rbase + 25] = tab_abs - (rbase / 2) as u64;
        // 1) Honest manifest refuses the wrong-text_vaddr sparse trace.
        let x = vm.execute_with_args(24, 0, 0, &inst, 1 << 29, before, heap.clone());
        assert!(
            !x.is_ok_and(|x| x.statement.outcome == SemOutcome::Ok),
            "book accepted valid sparse run (is_spl={is_spl}) with wrong text_vaddr={wrong_text:#x}"
        );
        // 2) Forging manifest word 17 to match wrong_text still fails the instance commitment.
        let manifest_word17 = if is_spl { 2 * 20 + 17 } else { 2 * 11 + 17 };
        heap[manifest_word17] = wrong_text;
        let y = vm.execute_with_args(24, 0, 0, &inst, 1 << 29, before, heap);
        assert!(
            !y.is_ok_and(|y| y.statement.outcome == SemOutcome::Ok),
            "book accepted forged manifest word 17 (is_spl={is_spl}) with wrong text_vaddr={wrong_text:#x}"
        );
    };
    // Counter (v3, text_vaddr=0x1_0000_0000) refuses valid sparse run at 0x1_0000_0120.
    assert_wrong_text_vaddr_refused(false, &msg, &counter_imgs, &aside, &counter, 0x1_0000_0120);
    // SPL Token (v0, text_vaddr=0x1_0000_0120) refuses valid sparse run at hardcoded 0x1_0000_0000.
    {
        let token_img = |key, amount: u64| {
            let mut data = vec![0; 165];
            data[..32].copy_from_slice(&MINT);
            data[32..64].copy_from_slice(&h);
            data[64..72].copy_from_slice(&amount.to_le_bytes());
            data[108] = 1;
            image(key, TOKEN, data)
        };
        let mut mint_data = vec![0; 82];
        mint_data[36..44].copy_from_slice(&1000u64.to_le_bytes());
        mint_data[44..46].copy_from_slice(&[6, 1]);
        let spl_imgs = [
            image(h, [0; 32], vec![]),
            token_img(SRC, 1000),
            token_img(DST, 0),
            image(MINT, TOKEN, mint_data),
        ];
        let transfer = Instruction {
            program: TOKEN,
            accounts: vec![
                (SRC, false, true),
                (MINT, false, false),
                (DST, false, true),
                (h, true, false),
            ],
            data: [&[12][..], &42u64.to_le_bytes(), &[6]].concat(),
        };
        let token_msg = evidence::message(&chain, 102, &h, &[transfer]);
        assert_wrong_text_vaddr_refused(
            true,
            &token_msg,
            &spl_imgs,
            &Aside::default(),
            &token,
            0x1_0000_0000,
        );
    }

    // Mixed 2-run stretch [counter (v3), token (v0)] and swapped-order refusal.
    let both = run(&runs, &claims);
    assert_eq!(both.statement.outs, [2]);
    let swapped = Stretch::new(
        &chain,
        before,
        &[runs[1].clone(), runs[0].clone()],
        &[claims[1].clone(), claims[0].clone()],
    )
    .unwrap()
    .execute(vm)
    .unwrap();
    assert_ne!(swapped.statement.settled_root, both.statement.settled_root);

    // Every case must fit inside the universal room().
    let cap = room();
    for (label, exec) in [("counter", &counter), ("token", &token), ("both", &both)] {
        let c = SemTileCounts::of(exec);
        assert!(
            c.activations
                .iter()
                .zip(&cap.activations)
                .all(|(x, y)| x <= y)
                && c.arena_words <= cap.arena_words
                && c.hash_ops <= cap.hash_ops,
            "{label} exceeded universal room(): {c:?} vs {cap:?}"
        );
    }
}

#[test]
#[ignore = "proves three LastWireProofs and checks closing::room() fit (~2m)"]
fn proves_universal_room_and_fits_closing() {
    let chain = chain().with_sparse_programs();
    let (runs, claims, _) = counter_and_token_runs(&chain);
    let before = [7; 4];
    let vm = sbpf_evidence_book();
    let cap = room();
    let base_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier");
    let desc_dir = base_dir.join(sbpf_evidence_book::SHAPE);

    let cases: [(&str, SemExecution); 3] = [
        (
            "counter",
            Stretch::new(&chain, before, &runs[..1], &claims[..1])
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
        (
            "token",
            Stretch::new(&chain, before, &runs[1..], &claims[1..])
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
        (
            "both",
            Stretch::new(&chain, before, &runs, &claims)
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
    ];

    let mut joined_v = None;
    for (i, (label, exec)) in cases.into_iter().enumerate() {
        let proof =
            LastWireProof::of(vm, exec, LastOpening::ROOM, &cap, [i as u8; 32]).unwrap();
        proof.verify().unwrap();
        let cost = observe(&base_dir, &desc_dir, &proof);
        println!(
            "{label}: proof_bytes={} verifier={cost:?}",
            proof.proof.to_bytes().len()
        );
        joined_v = Some(cost);
    }
    let joined_v = joined_v.unwrap();

    let first = fold::room("open").unwrap().full().unwrap();
    let (one, _) = first.prove_child("open", [4; 32]).unwrap();
    let step_v = observe(&base_dir, &base_dir.join("open"), &one.proof);
    assert!(pair("sbpf-evidence+open", &joined_v, &step_v));

    let keys = fold::Keys::read(&base_dir).unwrap();
    let small_b = fold::room("small").unwrap().full().unwrap();
    let s_inst = *small_b.instance();
    let (s1, s_after) = small_b.prove_child("small", [5; 32]).unwrap();
    let (s2, _) = Batch::new(s_inst, &s_after)
        .prove_child("small", [6; 32])
        .unwrap();
    let folded = fold::fold_book()
        .prove_child(&s_inst, &keys, &[&s1, &s2], [7; 32])
        .unwrap();
    let fold_v = observe(&base_dir, &base_dir.join("fold"), &folded.proof);
    assert!(pair("sbpf-evidence+fold", &joined_v, &fold_v));
}

fn observe(verifier_dir: &Path, desc_dir: &Path, p: &LastWireProof) -> SemTileCounts {
    let desc = Descriptor::from_bytes(&fs::read(desc_dir.join("verifier.desc")).unwrap()).unwrap();
    let heap = desc.main_block(&p.streams().unwrap()).unwrap();
    let vm = SemVmProgram::from_lean_book_bytes(
        &fs::read(verifier_dir.join("verifier.sembook")).unwrap(),
    )
    .unwrap();
    let exec = vm.execute(0, 0, 0, 1 << 40, [0; 4], heap).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    SemTileCounts::of(&exec)
}

fn pair(label: &str, a: &SemTileCounts, b: &SemTileCounts) -> bool {
    let cap = closing::room();
    let sums: Vec<_> = a
        .activations
        .iter()
        .zip(&b.activations)
        .map(|(x, y)| x + y)
        .collect();
    let arena = a.arena_words + b.arena_words;
    let fits = sums
        .iter()
        .zip(&cap.activations)
        .all(|(x, y)| x <= y)
        && arena <= cap.arena_words;
    println!(
        "{label}: pair_acts={sums:?} cap_acts={:?} arena={arena}/{} fits={fits}",
        &cap.activations[..sums.len()],
        cap.arena_words
    );
    fits
}

/// Build a valid deployable sBPF v0 ELF whose `.text` begins at `sh_addr = sh_offset = 0x120`
/// (matching `spl_token.so`, so `text_vaddr = 0x1_0000_0120`) and executes an indirect `callx`
/// (`0x8d`) to `0x1_0000_0120 + 8 * 8` (slot 8). Slot 8 performs the token balance update and
/// returns `0`, while slot `8 + 36 = 44` (where the old hardcoded `text_vaddr = 0x1_0000_0000`
/// lands, since `0x120 / 8 = 36`) is a decoy returning error `42`.
fn build_v0_callx_offset_elf() -> Vec<u8> {
    let v = SbpfVersion::V0;
    let [lddw_lo, lddw_hi] = insn::lddw(4, 0x1_0000_0120 + 8 * 8);
    let mut slots: Vec<u64> = vec![
        insn::mov64_reg(2, 1),          // 0: r2 = input
        insn::add64_imm(2, 41785),      // 1: r2 = &ix_data[1] (amount low byte)
        insn::ldxb(v, 3, 2, 0),         // 2: r3 = amount (42)
        lddw_lo,                        // 3: r4 = 0x1_0000_0160 (slot 8 under text_vaddr=0x1_0000_0120)
        lddw_hi,                        // 4
        insn::callx(v, 4),              // 5: callx r4 -> slot 8 (or slot 44 under buggy 0x1_0000_0000)
        insn::exit(),                   // 6: return helper's r0
        insn::mov64_imm(0, 99),         // 7: unreachable filler
        // Slot 8..17: honest target at 0x1_0000_0120 + 8 * 8 = 0x1_0000_0160
        insn::ldxdw(v, 5, 1, 160),      // 8: r5 = SRC.amount
        insn::sub64_reg(5, 3),          // 9: r5 -= amount
        insn::stxdw(v, 1, 5, 160),      // 10: SRC.amount = r5
        insn::mov64_reg(2, 1),          // 11: r2 = input
        insn::add64_imm(2, 21088),      // 12: r2 = &DST.amount
        insn::ldxdw(v, 5, 2, 0),        // 13: r5 = DST.amount
        insn::add64_reg(5, 3),          // 14: r5 += amount
        insn::stxdw(v, 2, 5, 0),        // 15: DST.amount = r5
        insn::mov64_imm(0, 0),          // 16: r0 = 0
        insn::exit(),                   // 17: return to slot 6
    ];
    while slots.len() < 44 {
        slots.push(insn::mov64_imm(0, 99));
    }
    // Slot 44..45: decoy at pc = 8 + 0x120 / 8 = 44 (reached if text_vaddr were 0x1_0000_0000).
    slots.push(insn::mov64_imm(0, 42));
    slots.push(insn::exit());
    assert_eq!(slots.len(), 46);

    let text_off: u64 = 0x120;
    let text_len: u64 = (slots.len() * 8) as u64;
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let shstr_off = text_off + text_len;
    let shoff = (shstr_off + shstrtab.len() as u64).next_multiple_of(8);

    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&text_off.to_le_bytes()); // e_entry = 0x120
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags = SBPF v0
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // Program header 0: PT_LOAD (PF_R | PF_X) at 0x120
    elf.extend_from_slice(&1u32.to_le_bytes()); // p_type = PT_LOAD
    elf.extend_from_slice(&5u32.to_le_bytes()); // p_flags = PF_R | PF_X
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_offset
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_vaddr
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_paddr
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_filesz
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_memsz
    elf.extend_from_slice(&4096u64.to_le_bytes()); // p_align
    assert_eq!(elf.len(), 120);
    elf.resize(text_off as usize, 0);
    for w in slots {
        elf.extend_from_slice(&w.to_le_bytes());
    }
    elf.extend_from_slice(shstrtab);
    elf.resize(shoff as usize, 0);

    // Section 0: SHT_NULL
    elf.extend_from_slice(&[0u8; 64]);
    // Section 1: .text (sh_addr = sh_offset = 0x120)
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_type = SHT_PROGBITS
    elf.extend_from_slice(&6u64.to_le_bytes()); // sh_flags = SHF_ALLOC | SHF_EXECINSTR
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&text_len.to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&8u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    // Section 2: .shstrtab
    elf.extend_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    elf.extend_from_slice(&3u32.to_le_bytes()); // sh_type = SHT_STRTAB
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&shstr_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&(shstrtab.len() as u64).to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    elf
}

#[test]
fn v0_callx_with_nonzero_text_offset_matches_solana() {
    use litesvm::LiteSVM;
    use solana_account::Account as SvmAccount;
    use solana_address::Address as Pubkey;
    use solana_instruction::{AccountMeta, Instruction as SvmIx};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction as SvmTx;

    let elf_bytes = build_v0_callx_offset_elf();

    // 1. Real Solana runtime (LiteSVM / Agave solana-sbpf): callx jumps to slot 8 (SRC: 1000->958, DST: 0->42).
    let prog_pk = Pubkey::new_from_array([0xca; 32]);
    let src_pk = Pubkey::new_from_array(SRC);
    let mint_pk = Pubkey::new_from_array(MINT);
    let dst_pk = Pubkey::new_from_array(DST);
    let payer_kp = Keypair::new_from_array([0x61; 32]);
    let h = payer_kp.pubkey().to_bytes();

    let make_token_data = |amount: u64| {
        let mut data = vec![0u8; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(&h);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        data
    };
    let mut mint_data = vec![0u8; 82];
    mint_data[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint_data[44..46].copy_from_slice(&[6, 1]);

    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.add_program(prog_pk, &elf_bytes)
        .expect("Agave LiteSVM loads valid v0 callx ELF");
    svm.airdrop(&payer_kp.pubkey(), 10_000_000_000).unwrap();
    for (pk, data) in [
        (src_pk, make_token_data(1000)),
        (mint_pk, mint_data.clone()),
        (dst_pk, make_token_data(0)),
    ] {
        svm.set_account(
            pk,
            SvmAccount {
                lamports: 5_000_000,
                data,
                owner: prog_pk,
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .unwrap();
    }
    let ix_data = [&[12u8][..], &42u64.to_le_bytes(), &[6u8]].concat();
    let svm_ix = SvmIx {
        program_id: prog_pk,
        accounts: vec![
            AccountMeta::new(src_pk, false),
            AccountMeta::new_readonly(mint_pk, false),
            AccountMeta::new(dst_pk, false),
            AccountMeta::new_readonly(payer_kp.pubkey(), true),
        ],
        data: ix_data.clone(),
    };
    let tx = SvmTx::new_signed_with_payer(
        &[svm_ix],
        Some(&payer_kp.pubkey()),
        &[&payer_kp],
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx)
        .expect("LiteSVM v0 callx execution succeeds at slot 8");
    let svm_src = svm.get_account(&src_pk).unwrap();
    let svm_dst = svm.get_account(&dst_pk).unwrap();
    assert_eq!(&svm_src.data[64..72], &958u64.to_le_bytes());
    assert_eq!(&svm_dst.data[64..72], &42u64.to_le_bytes());

    // 2. panzk-vm loader preserves text_vaddr = 0x1_0000_0120, and sbpfEvidenceBook accepts the exact run.
    let v0_prog = elf::load_elf_bytes(&elf_bytes);
    assert_eq!(v0_prog.text_vaddr(), 0x1_0000_0120);
    assert_eq!(ProgramEntry::of(&v0_prog).text_vaddr, 0x1_0000_0120);
    assert_eq!(ProgramEntry::of(&v0_prog).stack_len, 131_072);

    let mut c = chain();
    c.programs.deployed[1].1 = v0_prog.clone();
    let c = c.with_sparse_programs();
    let spl_imgs = [
        image(h, [0; 32], vec![]),
        image(SRC, TOKEN, make_token_data(1000)),
        image(DST, TOKEN, make_token_data(0)),
        image(MINT, TOKEN, mint_data),
    ];
    let transfer = Instruction {
        program: TOKEN,
        accounts: vec![
            (SRC, false, true),
            (MINT, false, false),
            (DST, false, true),
            (h, true, false),
        ],
        data: ix_data,
    };
    let token_msg = evidence::message(&c, 202, &h, &[transfer]);
    let run = PostedRun::replay(&c, &token_msg, &spl_imgs, &Aside::default(), 0).unwrap();
    assert_eq!(run.after()[1].data[64..72], svm_src.data[64..72]);
    assert_eq!(run.after()[2].data[64..72], svm_dst.data[64..72]);

    let initial = spl_imgs[1..]
        .iter()
        .cloned()
        .map(|mut x| {
            x.lamports = 0;
            (dg(&x.pubkey), evidence::step_account(&x).unwrap())
        })
        .collect();
    let ledger = Ledger::genesis_with(initial, &[], &[dg(&MINT)]).unwrap();
    let inst = Opening {
        id: c.id,
        chain: c.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    for x in &spl_imgs[1..] {
        batch.deposit(dg(&x.pubkey), x.lamports).unwrap();
    }
    batch.call(dg(&h), 5_000_000, dg(&h), run.transaction()).unwrap();
    let claims = batch.claims().to_vec();
    let exec = Stretch::new(&c, [9; 4], &[run], &claims)
        .unwrap()
        .execute(sbpf_evidence_book())
        .unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);

    // 3. Contrast: forcing the old hardcoded text_vaddr = 0x1_0000_0000 jumps 36 slots too far
    //    into the decoy at slot 44 and diverges with exit_code = 42!
    let mut buggy_exit = None;
    let _ = evidence::walk(&c, &token_msg, &spl_imgs, &Aside::default(), &Default::default(), &mut |_, t, ix| {
        let (mut input, _) = v0_prog.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).unwrap();
        assert_eq!(input.layout.text_vaddr, 0x1_0000_0120);
        input.layout.gaps = true;
        input.layout.stack_len = sbpf_evidence_book::legacy_stack_len(&v0_prog);
        input.layout.text_vaddr = 0x1_0000_0000;
        let (_, io, _) = sbpf_zk_exec::execute_sparse_run(&input, v0_prog.sparse_image()).unwrap();
        buggy_exit = Some(io.exit_code);
        Err("expected divergence".into())
    });
    assert_eq!(buggy_exit, Some(42));
}
