// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Solana program that uses the ledger by cross-program calls alone (`solana-squared-caller-sbf`): it sends a message with lamports down, the
//! message runs below as its own, the vault calls it back, once, and it reads an account of the settled ledger. And a message that is not run: it
//! is given back, and no batch settles that leaves it behind when its window is over.
use super::*;
use dsig_solana_wire::ledger_run::CALL;
use panzk_zkvm::solana_squared::evidence::{call_bytes, call_data};

const DESK_PROGRAM: Pubkey = Pubkey::new_from_array([0xDE; 32]);
const SEND: u8 = 0;
const ANSWER: u8 = 1;
const LOOK: u8 = 2;

fn program_so() -> std::path::PathBuf {
    let own = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/solana-squared-caller-sbf/target/deploy/solana_squared_caller_sbf.so");
    std::env::var_os("SOLANA_SQUARED_CALLER_SO").map_or(own, Into::into)
}

struct Desk {
    l: L1,
    chain: Chain,
    of: StepChain,
    world: World,
    genesis: StepLedger,
    desk: Pubkey,
    bump: u8,
    /// Who signs on L1 for the desk's account below.
    caller: Pubkey,
}

impl Desk {
    fn new() -> Self {
        let mut world = World::default();
        let id = solana_key(&L1::vault_address().to_bytes());
        let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs: Programs { deployed: vec![], token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT }, profile: E80 };
        let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
        let genesis = StepLedger::genesis(vec![], &[]).unwrap();
        let mut l = L1::open(&genesis.commitment());
        l.svm.add_program(DESK_PROGRAM, &std::fs::read(program_so()).expect("the caller program: cargo build-sbf --arch v3 in dsig-v2/crates/solana-squared-caller-sbf")).unwrap();
        let (desk, bump) = Pubkey::find_program_address(&[b"desk"], &DESK_PROGRAM);
        let caller = Pubkey::find_program_address(&[l1::CALLER_SEED, l.vault.as_ref(), desk.as_ref()], &PROGRAM).0;
        let data = [PROGRAM.as_ref(), caller.as_ref(), &[0; 48]].concat();
        let lamports = l.svm.minimum_balance_for_rent_exemption(data.len());
        l.svm.set_account(desk, SvmAccount { lamports, data, owner: DESK_PROGRAM, executable: false, rent_epoch: u64::MAX }).unwrap();
        Desk { l, chain, of, world, genesis, desk, bump, caller }
    }

    fn said(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.l.svm.get_account(&self.desk).unwrap().data[at..at + 8].try_into().unwrap())
    }

    /// The desk sends `message` down with `lamports`.
    fn send(&mut self, lamports: u64, message: &[u8]) -> TransactionResult {
        let record = self.l.record(l1::DEPOSIT_SEED, self.l.vault_u64(l1::V_DEPOSITS));
        let data = [&[SEND, self.bump][..], &lamports.to_le_bytes(), self.desk.as_ref(), message].concat();
        let accounts = vec![AccountMeta::new(self.l.payer.pubkey(), true), rw(self.l.vault), rw(record), ro(Pubkey::default()), ro(self.desk), ro(PROGRAM)];
        self.l.send(&[L1Instruction { program_id: DESK_PROGRAM, accounts, data }], false)
    }

    /// The desk's message `n`: 300,000 lamports for `bob`, and with 100,000 more for the desk above the number `n`, by a call of its program.
    fn message(&self, n: u64, bob: Address) -> Vec<u8> {
        let desk = self.desk.to_bytes();
        let answer = [&[ANSWER][..], &n.to_le_bytes()].concat();
        let call = call_bytes(&DESK_PROGRAM.to_bytes(), true, &[(self.caller.to_bytes(), false), (desk, true)], &answer);
        let above = Instruction {
            program: BRIDGE_PROGRAM,
            accounts: vec![(desk, true, true)],
            data: call_data(100_000, &desk, &call),
        };
        message(&self.chain, n, &desk, &[transfer(desk, true, bob, 300_000), above])
    }

    fn header(&self, after: Digest, inbox: u64, exits: &[Exit]) -> Header {
        let chain = self.l.svm.get_account(&self.l.record(l1::DEPOSIT_SEED, inbox - 1)).unwrap().data[l1::D_CHAIN..l1::D_SUM].try_into().unwrap();
        Header { inbox, inbox_chain: chain, ..header_of(&self.l, &self.genesis.commitment(), after, exits) }
    }

    fn settle(&mut self, h: &Header) -> TransactionResult {
        let cert = self.l.certificate(h, &[0, 1, 2]);
        self.l.settle_with(h, &cert, true, &[])
    }

    /// The call that exit `i` is.
    fn invoke(&mut self, h: &Header, exits: &[Exit], i: usize, call: &[u8]) -> TransactionResult {
        let batch = self.l.record(l1::BATCH_SEED, h.seq);
        let invoker = Pubkey::find_program_address(&[b"SSQINVOK", self.l.vault.as_ref()], &PROGRAM).0;
        let paid = self.l.paid_for(batch, l1::B_PAYER);
        let data = [&[l1::INVOKE][..], &claim_data(&h.instance, h.seq, exits, i), self.desk.as_ref(), call].concat();
        let accounts = vec![
            rw(self.l.vault), rw(batch), rw(Pubkey::new_from_array(exits[i].recipient)), rw(paid), ro(invoker), ro(PROGRAM), ro(DESK_PROGRAM), ro(self.caller), rw(self.desk),
        ];
        let ix = self.l.ix(accounts, data);
        self.l.send(&[ix], false)
    }
}

fn units(r: TransactionResult) -> u64 {
    r.expect("a transaction").compute_units_consumed
}

#[test]
fn a_program_sends_a_message_and_is_called_back() {
    let (mut d, bob) = (Desk::new(), [0xB0; 32]);
    let m = d.message(7, bob);
    let sent = units(d.send(1_000_000, &m));
    let q = d.l.queue();
    let entry = q[0].crossing().unwrap();
    assert_eq!((entry.kind, entry.to, entry.n), (CALL, root_of(&d.desk.to_bytes()), 1_000_000));
    // Whoever runs the ledger has the message from the vault's own account.
    let record = d.l.svm.get_account(&d.l.record(l1::DEPOSIT_SEED, 0)).unwrap().data;
    assert_eq!(record[l1::DEPOSIT_LEN..], m[..]);

    // Below: the desk's account pays for its message, which nobody signed there.
    let before = vec![wallet(d.desk.to_bytes(), 1_000_000)];
    let (t, proof, after) = claims::solana_transaction(&d.chain, m.clone(), vec![], before, &Default::default(), vec![], [4; 32]).unwrap();
    let mut b = Batch::new(d.of.instance(), &d.genesis);
    b.call(entry.to, entry.n, root_of(&d.desk.to_bytes()), &t).unwrap();
    let z = b.clone().prove(E80, [5; 32]).unwrap().0;
    step::verify_batch_zk(&d.of.instance(), &d.genesis.root(), &[entry], b.exits(), E80, &z).expect("a proof of the call");
    claims::discharge(&d.world, &d.of, b.claims(), &ClaimBundle { proofs: vec![proof.clone()], pq: None }).unwrap();
    // The same evidence does not pass for a transaction that was signed here, nor a signed one for this.
    let Claim::Evidence { tx, slot, fee, items } = &b.claims()[0] else { panic!("evidence") };
    assert_eq!(items[0], EvItem::Posted);
    let unsigned = Claim::Evidence { tx: *tx, slot: *slot, fee: *fee, items: items[1..].to_vec() };
    assert!(claims::discharge(&d.world, &d.of, &[unsigned], &ClaimBundle { proofs: vec![proof], pq: None }).is_err());
    assert_eq!(after.iter().find(|a| a.pubkey == bob).unwrap().lamports, 300_000);

    let exits: Vec<Exit> = b.exits().iter().map(Exit::of).collect();
    let h = d.header(b.ledger().commitment(), 1, &exits);
    units(d.settle(&h));
    let call = m[m.len() - call_len(&m)..].to_vec();
    // A plain claim does not burn the call, and another call than the exit's is not made.
    assert!(d.l.claim(&h, &exits, 0, 100_000).is_err());
    let mut other = call.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(d.invoke(&h, &exits, 0, &other).is_err());
    let held = d.l.svm.get_account(&d.desk).unwrap().lamports;
    let called = units(d.invoke(&h, &exits, 0, &call));
    // Once, with the batch, the exit and the lamports; and the lamports are there.
    assert_eq!([64, 72, 80, 88, 96].map(|at| d.said(at)), [1, 0, 0, 100_000, 7]);
    assert_eq!(d.l.svm.get_account(&d.desk).unwrap().lamports, held + 100_000);
    assert!(d.invoke(&h, &exits, 0, &call).is_err());
    // Nobody else's word is an answer.
    let forged = [&[ANSWER][..], &9u64.to_le_bytes(), &l1::origin(0, 0, 1, &d.desk.to_bytes())].concat();
    let by = vec![AccountMeta::new_readonly(d.l.payer.pubkey(), true), rw(d.desk)];
    assert!(d.l.send(&[L1Instruction { program_id: DESK_PROGRAM, accounts: by, data: forged }], false).is_err());

    // The desk reads what bob has below, and cannot be told another thing.
    let look = |d: &mut Desk, of: &[u8], path: &[u8]| {
        let accounts = vec![rw(d.desk), ro(d.l.vault), ro(PROGRAM)];
        d.l.send(&[L1Instruction { program_id: DESK_PROGRAM, accounts, data: [&[LOOK][..], of, &[0], path].concat() }], false)
    };
    let path = b.ledger().escape(&root_of(&bob), 0).unwrap()[1..].to_vec();
    let mut lie = path.clone();
    lie[96 + 72] ^= 1;
    assert!(look(&mut d, &bob[..], &lie).is_err());
    assert!(look(&mut d, &[0x11; 32], &path).is_err());
    let read = units(look(&mut d, &bob[..], &path));
    assert_eq!(d.said(104), 300_000);
    println!("units: send {sent}, call back {called}, read {read}; message {} B, record {} B", m.len(), record.len());
}

/// Bytes of the call at the end of a message.
fn call_len(m: &[u8]) -> usize {
    // The call is what follows a tag, lamports and a recipient in the last instruction: two accounts, nine bytes of data.
    let len = 34 + 2 * 33 + 9;
    assert_eq!(m[m.len() - len..][..32], DESK_PROGRAM.to_bytes());
    len
}

#[test]
fn a_message_is_taken_or_returned_in_time() {
    let mut d = Desk::new();
    let m = d.message(1, [0xB0; 32]);
    d.l.deposit(5_000, A);
    units(d.send(1_000_000, &m));
    let home = root_of(&d.desk.to_bytes());

    // A batch may leave the message behind while its window is open, and not after.
    let mut first = Batch::new(d.of.instance(), &d.genesis);
    first.deposit(root_of(&A), 5_000).unwrap();
    let early = d.header(first.ledger().commitment(), 1, &[]);
    let slot = d.l.svm.get_sysvar::<solana_clock::Clock>().slot;
    let ready = d.l.svm.clone();
    units(d.settle(&early));
    d.l.svm = ready;
    d.l.svm.warp_to_slot(slot + ENTRY_GAP + WINDOW);
    let ready = d.l.svm.clone();
    units(d.settle(&early));
    d.l.svm = ready;
    d.l.svm.warp_to_slot(slot + ENTRY_GAP + WINDOW + 1);
    assert!(d.settle(&early).is_err());

    // One that gives it back settles, and the lamports are the desk's again, by anybody's claim, once.
    let mut b = first.clone();
    b.bounce(home, 1_000_000, home, l1::message_salt(&m)).unwrap();
    assert_eq!(b.exits(), [Crossing::given_back(home, 1_000_000, 1)]);
    let exits: Vec<Exit> = b.exits().iter().map(Exit::of).collect();
    let h = d.header(b.ledger().commitment(), 2, &exits);
    units(d.settle(&h));
    let held = d.l.svm.get_account(&d.desk).unwrap().lamports;
    units(d.l.claim(&h, &exits, 0, 1_000_000));
    assert_eq!(d.l.svm.get_account(&d.desk).unwrap().lamports, held + 1_000_000);
    assert!(d.l.claim(&h, &exits, 0, 1_000_000).is_err());
}

/// A stranger sends more entries in one slot than a batch has room for, and the settler goes on (Lean `Boundary.many_entries_stop_nobody`). Without the gap between them the second batch here
/// would leave behind an entry past its time, and so would every batch after it.
#[test]
fn many_entries_wait_and_stop_nobody() {
    const ROOM: u64 = 4;
    const SENT: u64 = 3 * ROOM;
    let mut d = Desk::new();
    let made = d.l.svm.get_sysvar::<solana_clock::Clock>().slot;
    for _ in 0..SENT {
        d.l.deposit(1, A);
    }
    let from: Vec<u64> = (0..SENT).map(|i| rd(&d.l.svm.get_account(&d.l.record(l1::DEPOSIT_SEED, i)).unwrap().data, l1::D_SLOT)).collect();
    assert_eq!(from, (0..SENT).map(|i| made + ENTRY_GAP * i).collect::<Vec<_>>());
    assert_eq!(d.l.vault_u64(l1::V_NEXT), made + ENTRY_GAP * SENT);

    // The vault checks a quorum's word here, and not what the states are.
    let mut state = d.genesis.commitment();
    for (n, inbox) in (ROOM..=SENT).step_by(ROOM as usize).enumerate() {
        // The last slot in which the entries before `inbox` may still be waiting.
        d.l.svm.warp_to_slot(from[inbox as usize - 1] + WINDOW);
        let of = |d: &Desk, inbox: u64| Header { prev_state: state, ..d.header([n as u8 + 1; 50], inbox, &[]) };
        if inbox < SENT {
            let (ready, short) = (d.l.svm.clone(), of(&d, inbox - 1));
            d.l.svm.warp_to_slot(from[inbox as usize - 1] + WINDOW + 1);
            assert!(d.settle(&short).is_err(), "a batch leaves behind an entry past its time");
            d.l.svm = ready;
        }
        let h = of(&d, inbox);
        units(d.settle(&h));
        state = h.post_state;
    }
    assert_eq!(d.l.vault_u64(l1::V_INBOX), SENT);

    // An entry made when nothing waits is counted from its own slot.
    let now = d.l.svm.get_sysvar::<solana_clock::Clock>().slot;
    d.l.deposit(1, A);
    assert_eq!(rd(&d.l.svm.get_account(&d.l.record(l1::DEPOSIT_SEED, SENT)).unwrap().data, l1::D_SLOT), now);
}

fn rd(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}
