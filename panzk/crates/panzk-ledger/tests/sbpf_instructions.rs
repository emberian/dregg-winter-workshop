// SPDX-License-Identifier: AGPL-3.0-or-later

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::inbox_payload_hash_v3, claim_run::{TOKEN, dg}, crossing::marked, keccak::HostKeccak256,
};
use litesvm::LiteSVM;
use panzk_ledger::{
    sbpf_zk_exec::{SbpfVersion, cpi::{Program, Programs, RENT, Reserved}, insn},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    sbpf_instructions::{Cursor, SignedMessage},
    solana_squared::{
        evidence::{self, Aside, Chain, INSTRUCTION_UNITS, Instruction, Marks},
        step::{Batch, Ledger, claims::{self, Claim, EvItem}, sbpf_evidence_book::{PostedRun, opening}},
    },
};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction as Ix};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const ELF: &[u8] = include_bytes!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const BALANCE: u64 = 5_000_000;

struct Case {
    chain: Chain,
    payer: Keypair,
    before: [Image; 2],
    aside: Aside,
}

impl Case {
    fn new() -> Self {
        let payer = Keypair::new_from_array([0x61; 32]);
        let chain = Chain {
            id: [0x42; 50], assets: Default::default(), bridged: Default::default(),
            profile: BinZkProfile::Common128,
            programs: Programs {
                deployed: vec![(PROGRAM, Program::from_elf(ELF).unwrap())],
                token: TOKEN, rent: RENT, reserved: Reserved::runtime(),
            },
        };
        let image = |pubkey, owner, data| Image { pubkey, owner, data, lamports: BALANCE, executable: false };
        let before = [image(payer.pubkey().to_bytes(), [0; 32], vec![]), image(COUNTER, PROGRAM, vec![0; 40])];
        let aside = Aside::from(Marks::from([(COUNTER, 1)]));
        Self { chain, payer, before, aside }
    }

    fn ix(&self, data: Vec<u8>) -> Instruction {
        Instruction {
            program: PROGRAM,
            accounts: vec![(COUNTER, false, true), (self.before[0].pubkey, true, false)],
            data,
        }
    }

    fn message(&self, ixs: &[Instruction]) -> Vec<u8> {
        evidence::message(&self.chain, 101, &self.before[0].pubkey, ixs)
    }

    fn sign(&self, m: &[u8]) -> [u8; 64] {
        self.payer.sign_message(m).into()
    }

    fn signed<'a>(&'a self, message: &'a [u8], signature: &'a [u8; 64]) -> SignedMessage<'a> {
        SignedMessage { chain: &self.chain, message, signature, before: &self.before, aside: &self.aside }
    }

    fn batch(&self) -> Batch {
        let mut b = Batch::new(opening(&self.chain).unwrap().instance(), &Ledger::genesis(vec![], &[]).unwrap());
        let holder = dg(&self.before[0].pubkey);
        b.arrive(dg(&COUNTER), BALANCE, holder, marked(1, &PROGRAM, &self.before[1].data)).unwrap();
        b.deposit(holder, BALANCE).unwrap();
        b
    }

    // Run the same signed bytes in Agave. The instance lifetime replaces
    // Solana's recent blockhash, so disable just the blockhash lookup.
    fn agave(&self, ixs: &[Instruction], success: bool) -> [Image; 2] {
        let mut svm = LiteSVM::new().with_mainnet_features().with_builtins().with_blockhash_check(false);
        svm.add_program(Address::new_from_array(PROGRAM), ELF).unwrap();
        for a in &self.before {
            svm.set_account(Address::new_from_array(a.pubkey), Account {
                lamports: a.lamports, data: a.data.clone(), owner: Address::new_from_array(a.owner),
                executable: false, rent_epoch: u64::MAX,
            }).unwrap();
        }
        let calls: Vec<_> = ixs.iter().map(|ix| Ix {
            program_id: Address::new_from_array(ix.program),
            data: ix.data.clone(),
            accounts: ix.accounts.iter().map(|&(k, s, w)| AccountMeta {
                pubkey: Address::new_from_array(k), is_signer: s, is_writable: w,
            }).collect(),
        }).collect();
        let tx = Transaction::new_signed_with_payer(&calls, Some(&self.payer.pubkey()), &[&self.payer], self.chain.lifetime(101).into());
        assert_eq!(tx.message_data(), self.message(ixs));
        assert_eq!(tx.signatures.len(), 1);
        let result = svm.send_transaction(tx);
        if success {
            eprintln!("LiteSVM units {}", result.unwrap().compute_units_consumed);
        } else {
            let err = result.unwrap_err();
            assert!(format!("{:?}", err.err).contains("InstructionError(1,"), "{err:?}");
        }
        self.before.clone().map(|mut a| {
            let b = svm.get_account(&Address::new_from_array(a.pubkey)).unwrap();
            a.data = b.data;
            a.owner = b.owner.to_bytes();
            a.executable = b.executable;
            a.lamports = b.lamports;
            a
        })
    }
}

#[test]
fn signed_pair_and_atomic_failure() {
    let c = Case::new();
    let holder = c.before[0].pubkey;
    // Initialization installs the holder. The add refuses a fresh counter.
    // Request read-only in the second call: privileges are message-wide,
    // including the repeated position in the legacy input.
    let init = c.ix(vec![0]);
    let mut add = c.ix(vec![7]);
    add.accounts[0].2 = false;
    add.accounts.push((COUNTER, false, false));
    let pair = [init.clone(), add.clone()];
    let m = c.message(&pair);
    let sig = c.sign(&m);
    let signed = c.signed(&m, &sig);
    let runtime = |msg: &[u8]| claims::solana_run(&c.chain, msg.to_vec(), vec![c.sign(msg)], c.before.to_vec(), &c.aside, vec![]);
    let (tx, _, walked) = runtime(&m).unwrap();
    assert_eq!(walked.after, c.agave(&pair, true));
    assert_eq!(walked.ports.len(), 1);
    assert_eq!(walked.after[0].lamports, BALANCE - 5000);
    assert_eq!(walked.after[1].data, [&holder[..], &7u64.to_le_bytes()].concat());
    assert_eq!(signed.cursors().unwrap(), [
        Cursor { program: 133, accounts: 135, data: 138, end: 139 },
        Cursor { program: 139, accounts: 141, data: 145, end: 146 },
    ]);
    let mut runs = signed.prove([7; 32]).unwrap();
    let checked = signed.verify(&runs).unwrap();
    assert_eq!(checked.after(), walked.after);
    assert_eq!(checked.units(), walked.units);
    assert_eq!(checked.transaction().writes, tx.writes);
    assert_eq!(checked.transaction().digest(), claims::message_tx(&c.chain, &m, &[]).unwrap());
    assert_ne!(checked.transaction().salt, dg(&inbox_payload_hash_v3(&HostKeccak256, &m)));
    let mut batch = c.batch();
    batch.transaction(checked.transaction()).unwrap();
    assert_eq!(batch.ledger().fees, 5000);
    assert_eq!(batch.claims(), &[checked.claim(batch.ledger().slot)]);
    let Claim::Evidence { items, fee: 5000, .. } = &batch.claims()[0] else { panic!() };
    assert!(matches!(items.as_slice(), [EvItem::Write { .. }, EvItem::Write { .. }]));
    eprintln!("signed bytes {}, fee {}, claims {}, writes {}, total units {}, per call (CU, words, proof bytes) {:?}",
        m.len(), tx.fee, batch.claims().len(), tx.writes.len(), checked.units(),
        runs.iter().map(|r| (r.proof.public_io.cu_used, r.slots.len(), r.proof.proof_byte_len())).collect::<Vec<_>>());

    assert!(signed.verify(&runs[..1]).is_err());
    runs[1].proof.public_io.cu_used += 1;
    assert!(signed.verify(&runs).is_err());
    runs[1].proof.public_io.cu_used -= 1;
    runs[0].slots[0].post_val ^= 1;
    assert!(signed.verify(&runs).is_err());
    runs[0].slots[0].post_val ^= 1;
    let mut readonly = pair.clone();
    readonly[0].accounts[0].2 = false;
    let ro = c.message(&readonly);
    assert!(c.signed(&ro, &c.sign(&ro)).verify(&runs).is_err());
    runs.swap(0, 1);
    assert!(signed.verify(&runs).is_err());
    // Even relabeling the byte cursors cannot reorder the actual proofs.
    for (run, cursor) in runs.iter_mut().zip(signed.cursors().unwrap()) { run.cursor = cursor; }
    assert!(signed.verify(&runs).is_err());
    runs.swap(0, 1);
    for (run, cursor) in runs.iter_mut().zip(signed.cursors().unwrap()) { run.cursor = cursor; }
    let reversed = c.message(&[add.clone(), init.clone()]);
    assert!(c.signed(&reversed, &sig).cursors().is_err());
    assert!(runtime(&reversed).is_err());
    assert!(PostedRun::reexecute(&c.chain, &m, &c.before, &c.aside).is_err());

    // The very same first proof works on the separately signed prefix.
    let prefix = c.message(&[init.clone()]);
    assert!(c.signed(&prefix, &sig).verify(&runs[..1]).is_err());
    let first = c.signed(&prefix, &c.sign(&prefix)).verify(&runs[..1]).unwrap();
    assert_eq!(first.after()[1].data[..32], holder);
    // A second initialization sees the now nonempty account and fails.
    // The suffix has the same length and account positions as the good one.
    add.data[0] = 0;
    let failed = [init, add];
    let bad = c.message(&failed);
    let bad_sig = c.sign(&bad);
    let failing = c.signed(&bad, &bad_sig);
    assert_eq!(failing.cursors().unwrap(), signed.cursors().unwrap());
    assert!(runtime(&bad).is_err());
    assert_eq!(c.agave(&failed, false)[1], c.before[1]);
    let mut untouched = c.batch();
    let root = untouched.ledger().root();
    assert!(failing.verify(&runs[..1]).is_err());
    assert!(failing.verify(&runs).map(|r| untouched.transaction(r.transaction())).is_err());
    assert_eq!(untouched.ledger().root(), root);
    assert!(untouched.claims().is_empty());
    assert!(PostedRun::reexecute(&c.chain, &bad, &c.before, &c.aside).is_err());
    assert!(failing.prove([9; 32]).unwrap_err().contains("instruction 1"));
}

#[test]
fn cursor_and_privilege_controls() {
    let c = Case::new();
    let good = |m: &[u8]| c.signed(m, &c.sign(m)).cursors();
    let m = c.message(&[c.ix(vec![0; 128]), c.ix(vec![])]);
    let cursors = good(&m).unwrap();
    assert_eq!(cursors[0].data, 139);
    assert_eq!(cursors[1].program, 267);
    assert_eq!(cursors[1].end, m.len());
    let mut duplicate = m.clone();
    duplicate.copy_within(4..36, 36);
    assert!(good(&duplicate).is_err());
    let mut bad_index = m.clone();
    bad_index[cursors[1].accounts] = 3;
    assert!(good(&bad_index).is_err());
    let mut overlong = c.message(&[c.ix(vec![0]), c.ix(vec![7])]);
    overlong.splice(137..138, [129, 0]);
    assert!(good(&overlong).is_err());
    assert!(good(&m[..m.len() - 1]).is_err());
    assert!(good(&[&m[..], &[0]].concat()).is_err());
    assert!(good(&c.message(&vec![c.ix(vec![7]); 9])).is_err());
    assert_eq!(good(&c.message(&vec![c.ix(vec![7]); 8])).unwrap().len(), 8);
    let mut ro = c.ix(vec![0]);
    ro.accounts[0].2 = false;
    let m = c.message(&[ro.clone(), ro]);
    assert!(claims::solana_run(&c.chain, m.clone(), vec![c.sign(&m)], c.before.to_vec(), &c.aside, vec![]).is_err());
}

#[test]
fn ledger_budget_is_per_instruction() {
    let mut c = Case::new();
    // Two metered loops. Both fit independently and
    // together may exceed 200k. One over-budget call cannot borrow slack.
    let other = [0xc2; 32];
    let run = |c: &Case| {
        let m = c.message(&[c.ix(vec![]), Instruction { program: other, ..c.ix(vec![]) }]);
        claims::solana_run(&c.chain, m.clone(), vec![c.sign(&m)], c.before.to_vec(), &c.aside, vec![])
    };
    let loop_program = |n| Program::new(SbpfVersion::V3, vec![
        insn::mov64_imm(2, n), insn::sub64_imm(2, 1), insn::jne_imm(2, 0, -2),
        insn::mov64_imm(0, 0), insn::exit(),
    ], 0, vec![]);
    c.chain.programs.deployed[0].1 = loop_program(51_000);
    c.chain.programs.deployed.push((other, loop_program(51_000)));
    let (_, _, walked) = run(&c).unwrap();
    eprintln!("two loops consumed {} CU, fee {}", walked.units, walked.fee);
    assert_eq!(walked.fee, 5000);
    assert!(walked.units > INSTRUCTION_UNITS && walked.units <= 2 * INSTRUCTION_UNITS);
    c.chain.programs.deployed[1].1 = loop_program(101_000);
    assert!(run(&c).err().unwrap().contains("out of compute fuel budget"));
}
