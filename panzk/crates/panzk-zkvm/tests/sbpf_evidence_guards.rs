// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mutation-sweep killer tests for the sBPF evidence book, sBPF closing book,
//! CustodyWrap, close_posts, and FoldBook slot 6-7 exclusion (`3775fd8196`).
//!
//! Covers E03 to E08, E10 to E12 and E14 to E22.

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3},
    claim_run::{TOKEN, dg},
    crossing::marked,
    keccak::HostKeccak256,
};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    sbpf_zk_exec::{
        self, SbpfVersion,
        cpi::{Program, Programs, RENT, Reserved},
        insn,
    },
    sem_vm::SemOutcome,
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            self, Batch, Ledger, StepError, ZERO,
            closed::{Opening, custody::custody_book},
            closing::{Shown, closing_book, descriptor},
            fold::{Child, Keys, ROOMS, fold_book},
            h,
            sbpf_closing::{Engine, Executed, custody::CustodyWrap, posted::close_posts},
            sbpf_evidence_book::{
                PostedRun, ProgramEntry, Stretch, legacy_stack_len, room as ev_room,
                sbpf_evidence_book,
            },
        },
    },
};
use std::{
    fs,
    path::{Path, PathBuf},
};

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

fn verifier_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier")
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

/// Minimal 5-insn v3 counter program (`*(u64*)(r1+128) += 7; return 0`).
fn synth_counter_prog(exit_code: i32) -> Program {
    Program::new(
        SbpfVersion::V3,
        vec![
            insn::ldxdw(SbpfVersion::V3, 2, 1, 128),
            insn::add64_imm(2, 7),
            insn::stxdw(SbpfVersion::V3, 1, 2, 128),
            insn::mov64_imm(0, exit_code),
            insn::exit(),
        ],
        0,
        vec![],
    )
}

/// Minimal v0 SPL-shaped program that touches both amount words (word 20 and word 76+2*1280)
/// without modifying data, isolating `decode` checks from SPL Token's internal checks.
fn synth_spl_prog() -> Program {
    Program::new(
        SbpfVersion::V0,
        vec![
            insn::ldxdw(SbpfVersion::V0, 2, 1, 160),
            insn::stxdw(SbpfVersion::V0, 1, 2, 160),
            insn::ldxdw(SbpfVersion::V0, 2, 1, 21_088),
            insn::stxdw(SbpfVersion::V0, 1, 2, 21_088),
            insn::mov64_imm(0, 0),
            insn::exit(),
        ],
        0,
        vec![],
    )
}

fn synth_chain(counter_prog: Program, spl_prog: Program) -> Chain {
    Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(PROGRAM, counter_prog), (TOKEN, spl_prog)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs()
}

fn holder_key() -> [u8; 32] {
    SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes()
}

fn counter_msg(chain: &Chain, nonce: u64, payer: &[u8; 32], delta: u8) -> Vec<u8> {
    evidence::message(
        chain,
        nonce,
        payer,
        &[Instruction {
            program: PROGRAM,
            accounts: vec![(COUNTER, false, true), (*payer, true, false)],
            data: vec![delta],
        }],
    )
}

fn token_images(payer: [u8; 32], mint: [u8; 32]) -> [Image; 4] {
    let tok = |key, amount: u64| {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(&mint);
        data[32..64].copy_from_slice(&payer);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        image(key, TOKEN, data)
    };
    let mut mint_data = vec![0; 82];
    mint_data[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint_data[44..46].copy_from_slice(&[6, 1]);
    [
        image(payer, [0; 32], vec![]),
        tok(SRC, 1000),
        tok(DST, 0),
        image(mint, TOKEN, mint_data),
    ]
}

fn token_msg(chain: &Chain, nonce: u64, payer: &[u8; 32], mint: [u8; 32], op: u8) -> Vec<u8> {
    evidence::message(
        chain,
        nonce,
        payer,
        &[Instruction {
            program: TOKEN,
            accounts: vec![
                (SRC, false, true),
                (mint, false, false),
                (DST, false, true),
                (*payer, true, false),
            ],
            data: [&[op][..], &42u64.to_le_bytes(), &[6]].concat(),
        }],
    )
}

/// Kills E03 (v0 128 KiB legacy_stack_len) and E04 (callx 0x8d detection).
#[test]
fn e03_e04_legacy_stack_len_v0_and_callx() {
    let spl = elf::load_elf(&repo_root().join("solana-lift/programs/spl_token.so"));
    assert_eq!(legacy_stack_len(&spl), 131_072);
    assert_eq!(ProgramEntry::of(&spl).stack_len, 131_072);

    // Program whose ONLY internal call is register-indirect callx (opc = 0x8d).
    let callx_prog = Program::new(
        SbpfVersion::V3,
        vec![0x8du64, insn::mov64_imm(0, 0), insn::exit()],
        0,
        vec![],
    );
    assert_eq!(legacy_stack_len(&callx_prog), 65_536);
}

/// Kills E05 (opening manifest checks), E06 (the message and its accounts),
/// E07 (is_l1_asset), E08 (token accounts),
/// E10 (nonzero exit_code), E11 (cross-instance Stretch::new), E12 (Stretch::execute outcome).
#[test]
fn e05_to_e12_evidence_book_host_guards() {
    let h = holder_key();
    let chain = synth_chain(synth_counter_prog(0), synth_spl_prog());
    let payer = image(h, [0; 32], vec![]);
    let counter_img = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let imgs = [payer.clone(), counter_img.clone()];
    let aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());
    let msg = counter_msg(&chain, 1, &h, 7);

    // Sanity baseline: synthetic counter + synthetic SPL replay cleanly.
    let good_run = PostedRun::replay(&chain, &msg, &imgs, &aside, 0).expect("valid synth counter");
    let spl_imgs = token_images(h, MINT);
    let spl_msg = token_msg(&chain, 2, &h, MINT, 12);
    PostedRun::replay(&chain, &spl_msg, &spl_imgs, &Aside::default(), 0).expect("valid synth spl");

    // E05: opening() rejects wrong rent, non-empty assets/bridged, and reserved program keys.
    {
        let mut c = chain.clone();
        c.programs.rent[0] ^= 1;
        let m = counter_msg(&c, 1, &h, 7);
        assert!(PostedRun::replay(&c, &m, &imgs, &aside, 0).is_err(), "wrong rent");

        let mut c = chain.clone();
        c.assets.insert([0xaa; 32], 1);
        let m = counter_msg(&c, 1, &h, 7);
        assert!(PostedRun::replay(&c, &m, &imgs, &aside, 0).is_err(), "nonempty assets");

        let mut c = chain.clone();
        c.bridged.insert(1);
        let m = counter_msg(&c, 1, &h, 7);
        assert!(PostedRun::replay(&c, &m, &imgs, &aside, 0).is_err(), "nonempty bridged");

        for reserved in [TOKEN, [0; 32], evidence::BRIDGE_PROGRAM] {
            let mut c = chain.clone();
            c.programs.deployed[0].0 = reserved;
            let err = PostedRun::replay(&c, &msg, &imgs, &aside, 0).unwrap_err();
            assert!(
                err.contains("a chain whose programs the book does not read"),
                "reserved key {reserved:?} must fail opening: {err}"
            );
        }
    }

    let taken = |chain: &Chain, run: PostedRun| {
        let claim = run.claim(0);
        Stretch::new(chain, ZERO, &[run], &[claim]).is_ok_and(|s| s.execute(sbpf_evidence_book()).is_ok())
    };

    // E06: the accounts are the message's, in its order, and the payer is a wallet of the System program.
    {
        let swapped = [counter_img.clone(), payer.clone()];
        assert!(PostedRun::replay(&chain, &msg, &swapped, &aside, 0).is_err(), "accounts in another order");
        assert!(PostedRun::replay(&chain, &msg, &imgs[..1], &aside, 0).is_err(), "an account missing");
        let owned = [Image { owner: PROGRAM, ..payer.clone() }, counter_img.clone()];
        assert!(PostedRun::replay(&chain, &msg, &owned, &aside, 0).is_err(), "a payer that a program has");
        let mut code = imgs.clone();
        code[1].executable = true;
        assert!(PostedRun::replay(&chain, &msg, &code, &aside, 0).is_err(), "an executable account");
        // A byte of the header, the count of instructions, and a byte behind the end.
        let ix = 4 + 32 * 3 + 32;
        for (at, to) in [(0, 2), (1, 1), (ix, 2)] {
            let mut bad = msg.clone();
            bad[at] = to;
            assert!(PostedRun::replay(&chain, &bad, &imgs, &aside, 0).is_err(), "byte {at}");
        }
        assert!(PostedRun::replay(&chain, &[&msg[..], &[0]].concat(), &imgs, &aside, 0).is_err(), "a byte behind the end");
    }

    // E07: the book rejects a token account of an L1-class mint (top 16 bits == 0x351D).
    {
        let mut l1_mint = [0u8; 32];
        let found = (0u64..1_000_000).any(|n| {
            l1_mint[..8].copy_from_slice(&n.to_le_bytes());
            step::is_l1_asset(step::asset_of(&dg(&l1_mint)))
        });
        assert!(found, "failed to find L1-class mint within 1,000,000 probes");
        let run = |mint| {
            let msg = token_msg(&chain, 3, &h, mint, 12);
            PostedRun::replay(&chain, &msg, &token_images(h, mint), &Aside::default(), 0)
        };
        assert!(taken(&chain, run(MINT).unwrap()));
        assert!(!run(l1_mint).is_ok_and(|r| taken(&chain, r)), "L1-bridged mint asset class must be refused");
    }

    // E08: what a token account has to be for an instruction is the program's to say, and the book leaves it there; what the ledger cannot read it refuses.
    {
        let judge = |change: &dyn Fn(&mut Image)| {
            let mut imgs = spl_imgs.clone();
            change(&mut imgs[1]);
            PostedRun::replay(&chain, &spl_msg, &imgs, &Aside::default(), 0).is_ok_and(|r| taken(&chain, r))
        };
        assert!(judge(&|a| a.data[32] ^= 1), "another authority");
        assert!(judge(&|a| a.data[108] = 0), "a token account that is not begun");
        assert!(!judge(&|a| a.data.truncate(164)), "neither a token account nor a mint");
    }

    // E10: PostedRun::reexecute rejects nonzero exit_code even when the claimed word was written.
    {
        let fail_chain = synth_chain(synth_counter_prog(1), synth_spl_prog());
        let fail_msg = counter_msg(&fail_chain, 1, &h, 7);
        assert!(
            PostedRun::replay(&fail_chain, &fail_msg, &imgs, &aside, 0).is_err(),
            "nonzero exit_code must be rejected"
        );
    }

    // E11: Stretch::new rejects cross-instance PostedRun even when *c == run.claim(slot).
    {
        let mut other_chain = chain.clone();
        other_chain.id[0] ^= 1;
        let claim = good_run.claim(0);
        assert!(
            Stretch::new(&other_chain, ZERO, &[good_run.clone()], &[claim]).is_err(),
            "cross-instance PostedRun must be rejected by Stretch::new"
        );
    }

    // Amounts of 2^62 and more have no digest as a claim, so a stretch with such a payer is refused before the book is run.
    {
        let with = |lamports| {
            let mut imgs = imgs.clone();
            imgs[0].lamports = lamports;
            let run = PostedRun::replay(&chain, &msg, &imgs, &aside, 0).expect("the host replays it");
            let claim = run.claim(0);
            Stretch::new(&chain, ZERO, &[run], &[claim]).map(|_| ())
        };
        assert!(with(imgs[0].lamports).is_ok());
        assert!(matches!(with((1 << 62) + 5_000), Err(StepError::Shape("invalid evidence"))));

        // E12: from 2^57 on they have one, and the book, which adds up to 127 accounts in a word, refuses the run.
        for (lamports, fine) in [((1 << 57) + 4_999, true), ((1 << 57) + 5_000, false)] {
            let mut imgs = imgs.clone();
            imgs[0].lamports = lamports;
            assert_eq!(taken(&chain, PostedRun::replay(&chain, &msg, &imgs, &aside, 0).unwrap()), fine, "{lamports}");
        }
    }
}

/// Kills E15 (read_execution batched without sparse), E16..E19 (CustodyWrap guards),
/// and E21a/E21b/E21c (FoldBook/Child slot 6-7 exclusion under a 7-key registry).
#[test]
fn e15_e16_e17_e18_e19_e21_custody_and_slot6_guards() {
    let vdir = verifier_dir();
    let keys = Keys::read(&vdir).expect("read 7-key verifier registry");

    // E15: read_execution refuses trjitt-evidence without sbpf-evidence,
    // after positive control proving the exact same synthetic temp directory succeeds WITH sbpf-evidence.
    {
        let tmp = std::env::temp_dir().join(format!("ssq_evguards_e15_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        for name in ["fold", "closing", "orders", "rights", "small", "open"] {
            let d = tmp.join(name);
            fs::create_dir_all(&d).unwrap();
            fs::copy(vdir.join(name).join("verifier.desc"), d.join("verifier.desc")).unwrap();
        }
        let sbpf = tmp.join("sbpf-evidence");
        fs::create_dir_all(&sbpf).unwrap();
        fs::copy(
            vdir.join("sbpf-evidence").join("verifier.desc"),
            sbpf.join("verifier.desc"),
        )
        .unwrap();
        let trj = tmp.join("trjitt-evidence");
        fs::create_dir_all(&trj).unwrap();
        fs::copy(
            vdir.join("sbpf-evidence").join("verifier.desc"),
            trj.join("verifier.desc"),
        )
        .unwrap();
        // Positive control: synthetic registry with BOTH sbpf-evidence and trjitt-evidence loads cleanly.
        assert!(
            Keys::read(&tmp).is_ok(),
            "synthetic temp registry with both sbpf-evidence and trjitt-evidence must load"
        );
        // Remove ONLY sbpf-evidence -> must now fail specifically at E15 guard.
        fs::remove_dir_all(&sbpf).unwrap();
        let res = Keys::read(&tmp);
        let _ = fs::remove_dir_all(&tmp);
        let err = res.unwrap_err();
        assert!(
            err.contains("sbpf-evidence") || err.contains("sparse"),
            "trjitt-evidence without sbpf-evidence must be refused with missing-sparse error, got: {err}"
        );
    }

    // Build one fast small-room deposit Child (~0.5s).
    let vault = [0x45; 32];
    let opening = Opening {
        id: solana_key(&vault),
        chain: [7; 50],
    };
    let inst = opening.instance();
    let rec = InboxRecordV3 {
        seq: 0,
        posted_slot: 1,
        mint: [0; 32],
        amount: 123,
        kind: vault::INBOX_KIND_DEPOSIT,
        refund_to: [11; 32],
        l2_recipient: [3; 32],
        decimals: 0,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[]),
        chain: [0; 32],
    };
    let recipient = dg(&rec.l2_recipient);
    let before = Ledger::genesis(vec![(recipient, step::account(&[7; 4], &ZERO))], &[]).unwrap();
    let mut b = Batch::new(inst, &before);
    b.deposit_back(recipient, rec.amount, dg(&rec.refund_to)).unwrap();
    let tape = b.proving_tape();
    let told = tape.told().unwrap();
    let child = tape.prove_child("small", [0x18; 32]).unwrap();
    let records = [rec];
    let good_wrap = CustodyWrap {
        before: &before,
        opening: opening.clone(),
        vault,
        records: &records,
        previous: [0; 32],
        reference_slot: 2,
        child: &child,
    };
    good_wrap.statement().expect("baseline CustodyWrap::statement must succeed");

    // E16: CustodyWrap::statement rejects wrong vault, wrong pre_root, wrong instance,
    // nonempty claims, or nonzero outs[1..5].
    {
        let mut wrong_vault = vault;
        wrong_vault[0] ^= 1;
        assert!(CustodyWrap { vault: wrong_vault, ..good_wrap }.statement().is_err());

        let mut wrong_opening = opening.clone();
        wrong_opening.chain[0] ^= 1;
        assert!(CustodyWrap { opening: wrong_opening, ..good_wrap }.statement().is_err());

        let other_before = Ledger::genesis(vec![(recipient, step::account(&[8; 4], &ZERO))], &[]).unwrap();
        assert!(CustodyWrap { before: &other_before, ..good_wrap }.statement().is_err());

        let mut with_claim = child.clone();
        with_claim.claims.push([1; 4]);
        assert!(CustodyWrap { child: &with_claim, ..good_wrap }.statement().is_err());

        let mut nonzero_out = child.clone();
        nonzero_out.proof.statement.outs[1] = 1;
        assert!(CustodyWrap { child: &nonzero_out, ..good_wrap }.statement().is_err());
    }

    // E17: CustodyWrap::statement rejects wrong seq, posted_slot > reference_slot, and altered enters(r).
    {
        let mut bad_seq = rec;
        bad_seq.seq = 1;
        let rs = [bad_seq];
        assert!(CustodyWrap { records: &rs, ..good_wrap }.statement().is_err());

        let mut future_slot = rec;
        future_slot.posted_slot = 3;
        let rs = [future_slot];
        assert!(CustodyWrap { records: &rs, ..good_wrap }.statement().is_err());

        let mut bad_amt = rec;
        bad_amt.amount += 1;
        let rs = [bad_amt];
        assert!(CustodyWrap { records: &rs, ..good_wrap }.statement().is_err());
    }

    // E18: CustodyWrap::statement rejects extra unauthorized action under force window.
    {
        let mut extra_act = child.clone();
        extra_act.proof.statement.outs[0] += 1;
        assert!(CustodyWrap { child: &extra_act, ..good_wrap }.statement().is_err());
    }

    // E19: CustodyWrap::arena rejects ORDERS_KEY (2), RIGHTS_KEY (3), and slot 6 & 7 execution keys.
    {
        for bad_key in [2usize, 3, 6, 7] {
            let mut bad_child = child.clone();
            bad_child.key = bad_key;
            let err = CustodyWrap { child: &bad_child, ..good_wrap }
                .run(custody_book(), &keys)
                .unwrap_err();
            assert!(
                matches!(err, StepError::Shape("not a span descriptor")),
                "CustodyWrap::arena must reject key {bad_key} as non-span descriptor, got {err:?}"
            );
        }
    }

    // E21a: Child::read accepts unchanged bytes (positive control), then rejects slots 6 and 7 under 7-key Keys.
    {
        let orig = child.to_bytes();
        assert_eq!(orig[0] as usize, child.key, "byte 0 must encode serialized child.key");
        assert!(
            Child::read(&orig, &keys, &told).is_some(),
            "unchanged Child bytes must round-trip cleanly under 7-key registry"
        );
        for bad_slot in [6u8, 7u8] {
            let mut raw = orig.clone();
            raw[0] = bad_slot;
            assert!(
                Child::read(&raw, &keys, &told).is_none(),
                "Child::read must reject slot-{bad_slot} execution key under 7-key registry"
            );
        }
    }

    // E21b: Child::holds rejects slots 6 and 7 cleanly with "not a span key" (no OOB panic).
    {
        for bad_slot in [6usize, 7usize] {
            let mut bad_child = child.clone();
            bad_child.key = bad_slot;
            assert_eq!(bad_child.holds().unwrap_err(), "not a span key");
        }
    }

    // E21c: FoldBook::arena rejects slots 6 and 7 cleanly with "not a span key".
    {
        for bad_slot in [6usize, 7usize] {
            let mut bad_child = child.clone();
            bad_child.key = bad_slot;
            let err = fold_book()
                .prove_child(&inst, &keys, &[&bad_child, &child], [9; 32])
                .unwrap_err();
            assert!(
                format!("{err:?}").contains("not a span key"),
                "FoldBook::arena must reject slot-{bad_slot} child with 'not a span key', got {err:?}"
            );
        }
    }
}

/// Kills E14 (Executed::new ABI/outcome/args/pre_root/outs with matching settled_root),
/// E20 (close_posts empty/mismatched/missing-sparse guards),
/// and E22 (ClosingBook::arena nonzero consumed offset + multi-claim Executed stride in prove_run).
#[test]
fn e14_e20_e22_executed_close_posts_and_multi_claim_offset() {
    let vdir = verifier_dir();
    let keys = Keys::read(&vdir).expect("read 7-key registry");
    let keys_no_sparse = Keys::new(
        descriptor(&vdir, "fold").unwrap(),
        descriptor(&vdir, "closing").unwrap(),
        descriptor(&vdir, "orders").unwrap(),
        descriptor(&vdir, "rights").unwrap(),
        ROOMS.map(|n| descriptor(&vdir, n).unwrap()),
    );

    let h_key = holder_key();
    let chain = synth_chain(synth_counter_prog(0), synth_spl_prog());
    let inst = Opening {
        id: chain.id,
        chain: chain.digest(),
    }
    .instance();
    let aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());
    let mut payer = image(h_key, [0; 32], vec![]);
    let mut counter = image(COUNTER, PROGRAM, [&h_key[..], &40u64.to_le_bytes()].concat());

    // Build 3 sequential counter runs (40 -> 47 -> 54 -> 61).
    let mut runs = Vec::new();
    let init_payer = payer.clone();
    let init_counter = counter.clone();
    for nonce in 1u64..=3 {
        let msg = counter_msg(&chain, nonce, &h_key, 7);
        let run = PostedRun::replay(&chain, &msg, &[payer.clone(), counter.clone()], &aside, 0)
            .expect("replay sequential counter");
        payer = run.after()[0].clone();
        counter = run.after()[1].clone();
        runs.push(run);
    }

    let mut payer_z = init_payer.clone();
    payer_z.lamports = 0;
    let mut counter_z = init_counter.clone();
    counter_z.lamports = 0;
    let genesis = Ledger::genesis(
        vec![
            (dg(&h_key), evidence::step_account_of(&payer_z, &aside.marks).unwrap()),
            (dg(&COUNTER), evidence::step_account_of(&counter_z, &aside.marks).unwrap()),
        ],
        &[],
    )
    .unwrap();
    let mut seed = Batch::new(inst, &genesis);
    seed.deposit(dg(&h_key), init_payer.lamports).unwrap();
    seed.deposit(dg(&COUNTER), init_counter.lamports).unwrap();
    let before_ledger = seed.ledger().clone();

    // E20: close_posts positive control + empty runs, mismatched run count, and missing sparse key.
    {
        let mut one_batch = Batch::new(inst, &before_ledger);
        one_batch
            .call(dg(&h_key), 0, dg(&h_key), runs[0].transaction())
            .unwrap();
        // Positive control: full 7-key registry + matched 1-claim batch & 1 run succeeds cleanly.
        let (closed_ok, _) = close_posts(
            &keys,
            &chain,
            sbpf_evidence_book(),
            &ev_room(),
            "open",
            one_batch.clone(),
            &runs[..1],
            || [0x77; 32],
        )
        .expect("positive control: valid 1-run close_posts with sparse key must succeed");
        assert!(closed_ok.claims.is_empty(), "closed batch must have zero residual claims");

        // Negative 1: empty runs on empty batch.
        let empty_batch = Batch::new(inst, &before_ledger);
        let err_empty = close_posts(
            &keys,
            &chain,
            sbpf_evidence_book(),
            &ev_room(),
            "small",
            empty_batch,
            &[],
            || [1; 32],
        )
        .unwrap_err();
        assert!(
            format!("{err_empty:?}").contains("no posted runs")
                || format!("{err_empty:?}").contains("empty"),
            "close_posts must refuse empty runs with empty-runs error, got: {err_empty:?}"
        );

        // Negative 2: mismatched run count (1-claim batch with 2 valid runs, full 7-key registry).
        let err_mismatch = close_posts(
            &keys,
            &chain,
            sbpf_evidence_book(),
            &ev_room(),
            "open",
            one_batch.clone(),
            &runs[..2],
            || [3; 32],
        )
        .unwrap_err();
        assert!(
            format!("{err_mismatch:?}").contains("claims")
                || format!("{err_mismatch:?}").contains("count")
                || format!("{err_mismatch:?}").contains("match"),
            "close_posts must refuse mismatched claim/run count, got: {err_mismatch:?}"
        );

        // Negative 3: identical 1-claim batch & 1 run with keys lacking sparse slot.
        let err_no_sparse = close_posts(
            &keys_no_sparse,
            &chain,
            sbpf_evidence_book(),
            &ev_room(),
            "open",
            one_batch,
            &runs[..1],
            || [2; 32],
        )
        .unwrap_err();
        assert!(
            format!("{err_no_sparse:?}").contains("sparse")
                || format!("{err_no_sparse:?}").contains("evidence")
                || format!("{err_no_sparse:?}").contains("key"),
            "close_posts must refuse keys without sparse slot, got: {err_no_sparse:?}"
        );
    }

    // Build 3-claim batch in open room.
    let mut batch3 = Batch::new(inst, &before_ledger);
    for run in &runs {
        batch3
            .call(dg(&h_key), 0, dg(&h_key), run.transaction())
            .unwrap();
    }
    let claims = batch3.claims().to_vec();
    assert_eq!(claims.len(), 3);
    let step_child = batch3.proving_tape().prove_child("open", [0x11; 32]).unwrap();

    // Prove 2-claim stretch [claims[1], claims[2]] starting at non-zero prefix acc = h(ZERO, claims[0]).
    let acc1 = h(ZERO, claims[0].digest(&inst).unwrap());
    let proof_12 = Stretch::new(&chain, acc1, &runs[1..3], &claims[1..3])
        .unwrap()
        .prove_default([0x22; 32])
        .unwrap();

    // E14: Executed::new checks ABI, outcome, args, pre_root, outs EVEN WHEN settled_root matches.
    {
        let mut bad_args = proof_12.clone();
        bad_args.statement.args[0] ^= 1;
        assert!(Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], bad_args).is_err());

        let mut bad_pre = proof_12.clone();
        bad_pre.statement.pre_root[0] ^= 1;
        assert!(Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], bad_pre).is_err());

        let mut bad_outcome = proof_12.clone();
        bad_outcome.statement.outcome = SemOutcome::Trap;
        assert!(Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], bad_outcome).is_err());

        let mut bad_outs = proof_12.clone();
        bad_outs.statement.outs = vec![1];
        assert!(Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], bad_outs).is_err());

        let mut bad_abi = step_child.proof.clone();
        bad_abi.statement.outcome = SemOutcome::Ok;
        bad_abi.statement.args = inst.to_vec();
        bad_abi.statement.pre_root = acc1;
        bad_abi.statement.settled_root = proof_12.statement.settled_root;
        bad_abi.statement.outs = vec![2];
        assert!(Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], bad_abi).is_err());
    }

    // E22a: Shown::Left followed by Shown::Executed at consumed == 1 (nonzero offset).
    let executed_12 = Executed::new(Engine::Sparse, inst, acc1, &claims[1..3], proof_12).unwrap();
    let closed_tail = closing_book()
        .prove_child(
            &inst,
            &keys,
            &step_child,
            &[Shown::Left, Shown::Executed(&executed_12)],
            [0x33; 32],
        )
        .expect("ClosingBook must accept Shown::Left followed by Shown::Executed at offset 1");
    assert_eq!(closed_tail.claims, vec![step_child.claims[0]]);

    // E22b: 2-claim Shown::Executed followed by Shown::Left must advance prove_run cursor by 2.
    let proof_01 = Stretch::new(&chain, ZERO, &runs[0..2], &claims[0..2])
        .unwrap()
        .prove_default([0x44; 32])
        .unwrap();
    let executed_01 = Executed::new(Engine::Sparse, inst, ZERO, &claims[0..2], proof_01).unwrap();
    let closed_head = closing_book()
        .prove_child(
            &inst,
            &keys,
            &step_child,
            &[Shown::Executed(&executed_01), Shown::Left],
            [0x55; 32],
        )
        .expect("ClosingBook must accept 2-claim Shown::Executed followed by Shown::Left");
    assert_eq!(
        closed_head.claims,
        vec![step_child.claims[2]],
        "prove_run must advance claim cursor by by.count() == 2, leaving claim[2]"
    );
}
