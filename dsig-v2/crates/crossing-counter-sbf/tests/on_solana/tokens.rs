// SPDX-License-Identifier: AGPL-3.0-or-later
//! Token accounts go down to an instance and come home (Lean `PanZk.Zkvm.TokenHomes`), with the token programs that a cluster has.

use super::*;
use dsig_solana_wire::claim_run::{TOKEN, TOKEN_2022};

const MINT: Address = Address::new_from_array([0x31; 32]);
const HERS: Address = Address::new_from_array([0x32; 32]);
const HIS: Address = Address::new_from_array([0x33; 32]);
/// Whoever else.
const CAROL: [u8; 32] = [0x34; 32];

fn token_bytes(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0; TOKEN_LEN];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// The account with a close authority.
fn closable(mut d: Vec<u8>, by: &[u8; 32]) -> Vec<u8> {
    d[129] = 1;
    d[133..165].copy_from_slice(by);
    d
}

fn custom(e: Unfit) -> String {
    format!("Custom({})", e as u32)
}

struct Tokens {
    net: Net,
    token: Address,
    /// What a token account needs.
    rent: u64,
}

impl Tokens {
    /// Alice has 100 and the payer 5.
    fn new(token: [u8; 32]) -> Self {
        let net = Net::new();
        let rent = net.svm.minimum_balance_for_rent_exemption(TOKEN_LEN);
        let mut t = Tokens { net, token: Address::new_from_array(token), rent };
        let mut mint = vec![0; MINT_LEN];
        mint[0] = 1;
        mint[4..36].copy_from_slice(&CAROL);
        mint[36..44].copy_from_slice(&105u64.to_le_bytes());
        mint[45] = 1;
        t.net.put(MINT, t.token, 10_000_000, mint);
        let (alice, bob) = (t.net.alice.pubkey(), t.net.payer.pubkey());
        t.net.put(HERS, t.token, rent + 500, token_bytes(&MINT, &alice, 100));
        t.net.put(HIS, t.token, rent, token_bytes(&MINT, &bob, 5));
        t
    }

    fn reserve(&self) -> Address {
        at(&[RESERVE_SEED, self.net.vault.as_ref(), MINT.as_ref()], &PROGRAM)
    }

    fn tokens(&self, k: &Address) -> u64 {
        word(&self.net.get(k).data, 64)
    }

    fn owner(&self, k: &Address) -> Vec<u8> {
        self.net.get(k).data[32..64].to_vec()
    }

    fn accounts(&self, k: Address, owner: Address) -> Vec<AccountMeta> {
        let net = &self.net;
        let shell = at(&[SHELL_SEED, k.as_ref()], &PROGRAM);
        let payer = AccountMeta::new(net.payer.pubkey(), true);
        vec![rw(k), AccountMeta::new_readonly(owner, true), payer, rw(shell), rw(net.vault), rw(net.queued()), ro(SYSTEM), ro(MINT), rw(self.reserve()), ro(self.token)]
    }

    fn leave(&mut self, k: Address, owner: Address) -> Result<u64, String> {
        self.net.counter = k;
        let accounts = self.accounts(k, owner);
        self.net.send(PROGRAM, accounts, vec![SEND_TOKEN])
    }

    fn fetch(&mut self, k: Address) -> Result<u64, String> {
        let shell = at(&[SHELL_SEED, k.as_ref()], &PROGRAM);
        let accounts = vec![rw(k), rw(shell), rw(self.net.payer.pubkey()), rw(self.net.vault), rw(self.reserve()), ro(self.token)];
        self.net.send(PROGRAM, accounts, vec![FETCH_TOKEN])
    }

    /// The exit of `k`, which left under `mark` and is `data` now, with `lamports`; and its landing.
    fn land(&mut self, k: Address, mark: u64, data: &[u8], lamports: u64) -> Result<u64, String> {
        self.net.counter = k;
        let x = Crossing { to: dg(k.as_ref()), n: lamports, kind: ACCOUNT, data: marked(mark, self.token.as_array(), data) };
        self.net.land_as(&x, &[self.token.as_ref(), &[0], data].concat(), &[])
    }

    /// An instruction of the token program.
    fn token(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, String> {
        self.net.send(self.token, accounts, data)
    }

    fn transfer(&mut self, from: Address, to: Address, by: Address, n: u64) -> Result<u64, String> {
        self.token(vec![rw(from), rw(to), AccountMeta::new_readonly(by, true)], [&[3][..], &n.to_le_bytes()].concat())
    }
}

#[test]
fn entries_only_vault_refuses_token_departure_without_transferring_tokens() {
    for program in [TOKEN, TOKEN_2022] {
        let mut t = Tokens::new(program);
        let owner = t.net.alice.pubkey();
        t.net.vault_put(v::V_ENTRIES, &[1]);
        let before = t.net.get(&t.net.vault);
        refused(t.leave(HERS, owner), STATE);
        assert_eq!(t.net.get(&t.net.vault), before);
        assert_eq!(t.tokens(&HERS), 100);
    }
}

/// Alice's account and another's leave, she pays 30 there, and the other is home first, with more than it left with. The reserve is what is away at every moment.
#[test]
fn token_accounts_go_down_and_come_home_with_what_they_have_then() {
    for program in [TOKEN, TOKEN_2022] {
        let mut t = Tokens::new(program);
        let (alice, bob, vault, rent) = (t.net.alice.pubkey(), t.net.payer.pubkey(), t.net.vault, t.rent);
        let purse = |t: &Tokens| t.net.get(&bob).lamports + t.net.fees;
        // It is for its owner to send.
        refused(t.leave(HERS, bob), DENIED);
        let left = t.leave(HERS, alice).unwrap();
        t.leave(HIS, bob).unwrap();
        assert_eq!((t.tokens(&t.reserve()), t.tokens(&HERS), t.tokens(&HIS)), (105, 0, 0));
        assert_eq!((t.owner(&HERS), t.net.get(&HERS).owner, t.owner(&t.reserve())), (vault.as_ref().to_vec(), t.token, vault.as_ref().to_vec()));
        // The queue has the account as it was, at its own address, with the lamports that one needs.
        let shell = at(&[SHELL_SEED, HERS.as_ref()], &PROGRAM);
        let x = marked(0, &program, &token_bytes(&MINT, &alice, 100));
        let entry = t.net.get(&at(&[v::DEPOSIT_SEED, vault.as_ref(), &0u64.to_le_bytes()], &PROGRAM)).data;
        assert_eq!((word(&entry, v::D_KIND), word(&entry, v::D_AMOUNT), &entry[v::DEPOSIT_LEN..], &entry[v::D_TO..v::D_TO + 32]), (ACCOUNT, rent, &bytes(&x)[..], HERS.as_ref()));
        assert_eq!((&entry[v::D_DATA..v::D_SLOT], t.net.get(&shell).data[S_PHASE]), (&bytes(&carried(&dg(shell.as_ref()), &x))[..], AWAY));

        // While it is away nobody spends from it, closes it, gives it to another or sends it again.
        assert!(t.transfer(HERS, HIS, alice, 0).is_err());
        assert!(t.token(vec![rw(HERS), rw(alice), AccountMeta::new_readonly(alice, true)], vec![9]).is_err());
        assert!(t.leave(HERS, alice).is_err() && t.fetch(HERS).is_err());
        // Somebody who does not know pays 7 into it here.
        let dave = Address::new_from_array([0x35; 32]);
        t.net.put(dave, t.token, rent, token_bytes(&MINT, &bob, 7));
        t.transfer(dave, HERS, bob, 7).unwrap();

        // Below she paid 30 to the other, whose account got another owner, somebody who may close it, and 900 lamports.
        let his = closable(token_bytes(&MINT, &Address::new_from_array(CAROL), 35), &[0x36; 32]);
        // Not as another mint's, nor as another program's, nor as nothing.
        let other = token_bytes(&Address::new_from_array([0x37; 32]), &bob, 35);
        refused(t.land(HIS, 1, &other, rent), STATE);
        refused(t.land(HIS, 1, &his[..164], rent), STATE);
        let before = purse(&t);
        let landed = t.land(HIS, 1, &his, rent + 900).unwrap();
        assert_eq!((t.tokens(&HIS), t.tokens(&t.reserve())), (0, 105));
        let fetched = t.fetch(HIS).unwrap();
        let home = t.net.get(&HIS);
        assert_eq!((home.data, home.owner, home.lamports), (his, t.token, rent + 900));
        assert_eq!(t.tokens(&t.reserve()), 70);
        // Who paid has back what the shell cost and what the account was lent, and the batch's record of the test.
        assert_eq!(purse(&t) - before, 10_000_000 + rent + t.net.svm.minimum_balance_for_rent_exemption(S_DATA + TOKEN_LEN));
        assert!(t.fetch(HIS).is_err(), "once");

        t.land(HERS, 0, &token_bytes(&MINT, &alice, 70), rent).unwrap();
        t.fetch(HERS).unwrap();
        assert_eq!((t.net.get(&HERS).data, t.net.get(&HERS).lamports, t.tokens(&t.reserve())), (token_bytes(&MINT, &alice, 77), rent + 500, 0));
        // It is hers as before, and may go again.
        t.transfer(HERS, HIS, alice, 1).unwrap();
        t.leave(HERS, alice).unwrap();
        assert_eq!((t.tokens(&t.reserve()), word(&t.net.get(&shell).data, S_MARK)), (76, 2));
        println!("units: a token account leaves {left}, lands {landed}, is fetched {fetched}");
    }
}

/// No more comes out of the reserve of a mint than went in, whatever an instance says.
#[test]
fn the_reserve_pays_what_it_has() {
    let mut t = Tokens::new(TOKEN);
    let (alice, rent) = (t.net.alice.pubkey(), t.rent);
    t.leave(HERS, alice).unwrap();
    t.land(HERS, 0, &token_bytes(&MINT, &alice, 101), rent).unwrap();
    // The token program's own refusal: insufficient funds.
    refused(t.fetch(HERS), "Custom(1)");
    assert_eq!((t.tokens(&t.reserve()), t.tokens(&HERS)), (100, 0));
}

#[test]
fn what_could_not_be_given_back_does_not_leave() {
    let own = Net::new().alice.pubkey();
    let as_hers = || token_bytes(&MINT, &own, 100);
    let with = |at: usize, b: &[u8]| {
        let mut d = as_hers();
        d[at..at + b.len()].copy_from_slice(b);
        d
    };
    // Token-2022's associated accounts all have the first of these: an owner that cannot change.
    let extension = |kind: u16| [&as_hers()[..], &[2], &kind.to_le_bytes(), &[0, 0]].concat();
    for (what, program, data, why) in [
        ("an immutable owner", TOKEN_2022, extension(7), Unfit::Extended),
        ("a transfer hook", TOKEN_2022, [extension(15), vec![0]].concat(), Unfit::Extended),
        ("a frozen account", TOKEN, with(108, &[2]), Unfit::Frozen),
        ("wrapped lamports", TOKEN, with(109, &[1]), Unfit::Native),
        ("a delegate", TOKEN, with(72, &[1]), Unfit::Delegated),
        ("somebody who may close it", TOKEN, closable(as_hers(), &CAROL), Unfit::Closable),
    ] {
        println!("{what}");
        let mut t = Tokens::new(program);
        t.net.put(HERS, t.token, 10_000_000, data.clone());
        refused(t.leave(HERS, own), &custom(why));
        assert_eq!(t.net.get(&HERS).data, data);
    }
    // A mint with an extension, which its accounts need not show: a delegate for good, say.
    let mut t = Tokens::new(TOKEN_2022);
    let mut mint = t.net.get(&MINT).data;
    mint.resize(165, 0);
    mint.extend([&[1u8][..], &12u16.to_le_bytes(), &32u16.to_le_bytes(), &CAROL].concat());
    t.net.put(MINT, t.token, 10_000_000, mint);
    refused(t.leave(HERS, own), &custom(Unfit::Extended));
    // Another mint than its own, and an account that only looks like one.
    let mut t = Tokens::new(TOKEN);
    let mut accounts = t.accounts(HERS, own);
    accounts[7] = ro(HIS);
    assert!(t.net.send(PROGRAM, accounts, vec![SEND_TOKEN]).is_err());
    t.net.put(HERS, COUNTERS, 10_000_000, as_hers());
    refused(t.leave(HERS, own), "InvalidInstructionData");
}

/// The committee is gone. An account that no batch took in is back as it left; one that was below is back as it last was, with somebody whom its owner there had let spend forgotten.
#[test]
fn a_dead_instance_gives_token_accounts_back() {
    let mut t = Tokens::new(TOKEN);
    let (alice, bob, rent) = (t.net.alice.pubkey(), t.net.payer.pubkey(), t.rent);
    t.leave(HERS, alice).unwrap();
    t.leave(HIS, bob).unwrap();
    let mut now = token_bytes(&MINT, &alice, 60);
    now[72] = 1;
    now[76..108].copy_from_slice(&CAROL);
    now[121..129].copy_from_slice(&9u64.to_le_bytes());
    let (state, opening) = state_of(1, &[[dg(HERS.as_ref()), marked(0, &TOKEN, &now), [1, rent, 0, 0], ZERO, ZERO, ZERO]]);
    t.net.settled_at(&state, rent);
    let data = |d: &[u8]| [&[ESCAPE, 0, 0][..], &opening[0], &[0], &TOKEN, &[0], d].concat();
    t.net.counter = HERS;
    refused(t.net.escape(data(&now), &[]), STATE); // The instance lives.
    t.net.vault_put(v::V_FROZEN, &[1]);
    let mut more = now.clone();
    more[64] += 1;
    refused(t.net.escape(data(&more), &[]), DENIED);
    let units = t.net.escape(data(&now), &[]).unwrap();
    t.fetch(HERS).unwrap();
    assert_eq!((t.net.get(&HERS).data, t.net.get(&HERS).lamports), (token_bytes(&MINT, &alice, 60), rent + 500));

    let shell = at(&[SHELL_SEED, HIS.as_ref()], &PROGRAM);
    let record = at(&[v::DEPOSIT_SEED, t.net.vault.as_ref(), &1u64.to_le_bytes()], &PROGRAM);
    t.net.send(PROGRAM, vec![rw(t.net.vault), rw(record), rw(bob), rw(HIS), rw(shell)], vec![RECLAIM]).unwrap();
    t.fetch(HIS).unwrap();
    assert_eq!((t.net.get(&HIS).data, t.net.get(&HIS).lamports, t.tokens(&t.reserve())), (token_bytes(&MINT, &bob, 5), rent, 40));
    println!("units: a token account out of a dead instance {units}");
}

/// The mint's authority may freeze an account while it is away. It is landed all the same, and fetched when it is thawed.
#[test]
fn a_frozen_account_waits() {
    let mut t = Tokens::new(TOKEN);
    let (alice, rent) = (t.net.alice.pubkey(), t.rent);
    t.leave(HERS, alice).unwrap();
    let mut a = t.net.get(&HERS);
    a.data[108] = 2;
    t.net.svm.set_account(HERS, a.clone()).unwrap();
    t.land(HERS, 0, &token_bytes(&MINT, &alice, 100), rent).unwrap();
    assert!(t.fetch(HERS).is_err());
    a.data[108] = 1;
    t.net.svm.set_account(HERS, a).unwrap();
    t.fetch(HERS).unwrap();
    assert_eq!(t.net.get(&HERS).data, token_bytes(&MINT, &alice, 100));
}
