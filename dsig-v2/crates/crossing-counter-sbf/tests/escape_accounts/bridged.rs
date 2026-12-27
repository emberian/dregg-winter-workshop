// SPDX-License-Identifier: AGPL-3.0-or-later
//! What of a token of Solana's leaves a frozen vault, and the number of the check that refuses the rest (Lean `SolanaLift.Shown.EscapeBridged`). A client of the network makes few of these: they are what somebody sends who writes the
//! instruction by hand. That the tokens come to their owner is `solana-squared-runtime`'s `l1::way_out::bridged_tests`.
use super::*;
use dsig_solana_wire::note_out;
use item::bridged::{OPEN_TOKEN_NOTE, account_token_id, asset_count_name, below_token_id, statement_asset};
use item::program::{bridge_of, l1_key, mint_asset};

const MINT: [u8; 32] = [0x5C; 32];
const DECIMALS: u8 = 6;
const TOKENS: u64 = 300_000;

fn asset() -> u64 { mint_asset(&MINT, DECIMALS) }

/// A registry whose one entry says that `asset` is the mint, and what shows it: the mint, its decimals and the path.
fn registry(asset: u64, mint: &[u8; 32], decimals: u8) -> (Dg, Vec<u8>) {
    let key = l1_key(asset);
    let at = digit(&place(&key), 0);
    let (path, root) = among(&[(at, chain_from(ZERO, &[key, bridge_of(mint, decimals)]))], at);
    (root, [&mint[..], &[decimals], &le(&[1]), &le(path.as_flattened())].concat())
}

/// An address with lamports and `TOKENS` of `asset`, and no account of a key.
fn holds(key: Dg, asset: u64) -> [Dg; 6] { [key, EMPTY_DATA, [2, HELD, asset, TOKENS], ZERO, ZERO, ZERO] }

fn signer_vk(k: &Keypair) -> Dg { short(digest50_framed(b"solana-squared.vk.signer/v1", &[k.pubkey().as_ref()])) }

/// Who asks for the tokens of record `i`, by what, with which mint, and what signs.
struct Tokens<'a> { i: usize, by: u8, unmade: Option<&'a Unmade>, mint: &'a [u8], shows: &'a [u8], auth: AccountMeta }

impl Net {
    fn tokens(&mut self, a: &Tokens<'_>, first: Vec<Instruction>, extra: &[&Keypair]) -> Result<Address, Option<u32>> {
        self.salt += 1;
        let (me, p) = (self.payer.pubkey(), pins());
        let at = Address::find_program_address(&[ACCOUNT_SEED, me.as_ref(), &self.salt.to_le_bytes()], &PROGRAM).0;
        let ask = self.asks(a.i, a.by, &p, &TO, a.unmade);
        let data = ask.token_data(self.salt, Ok(&ask.token_payload(a.mint, a.shows)));
        self.send(first, PROGRAM, vec![signer(me), rw(at), ro(SYSTEM), ro(SYSTEM), a.auth.clone()], data, extra)?;
        Ok(at)
    }

    /// The receipt at `at` says that `TOKENS` of the mint are for `TO`.
    fn says(&self, at: &Address, id: [u8; 32]) {
        let said = statement_asset(self.vault.as_array(), &self.root, id, &MINT, TO.as_array(), DECIMALS, TOKENS)
            .to_verified_receipt(&pinned_name(&H, &pins()), &[0; 32], &[0; 32], self.payer.pubkey().as_array());
        assert_eq!(&self.data(at)[..said.len()], &said[..]);
    }
}

/// The mint of a token is the one that the ledger's registry has for it.
#[test]
fn a_token_leaves_as_the_mint_that_the_registry_has() {
    let ann = Keypair::new_from_array([1; 32]);
    let hers = dg(ann.pubkey().as_ref());
    let auth = AccountMeta::new_readonly(ann.pubkey(), true);
    let ask = |of: u64, (root, _): &(Dg, Vec<u8>), shown: &[u8]| {
        let mut n = Net::at_state(registered_state(&[holds(hers, of), notes()], *root));
        n.tokens(&Tokens { i: 0, by: SELF, unmade: None, mint: shown, shows: &[], auth: auth.clone() }, vec![], &[&ann]).map(|at| (n, at))
    };
    let known = registry(asset(), &MINT, DECIMALS);
    let (n, at) = ask(asset(), &known, &known.1).unwrap();
    n.says(&at, account_token_id(&H, &hers, &MINT));
    let refused = |of, by: &(Dg, Vec<u8>), shown: &[u8]| ask(of, by, shown).map(|_| ()).unwrap_err();

    // The mint of nothing, which a receipt has where it pays lamports, though the registry had it.
    let nothing = mint_asset(&[0; 32], DECIMALS);
    let of_nothing = registry(nothing, &[0; 32], DECIMALS);
    assert_eq!(refused(nothing, &of_nothing, &of_nothing.1), Some(1702));
    // Another mint than the token is named for, though the registry had them so.
    let crossed = registry(asset(), &[0x22; 32], DECIMALS);
    assert_eq!(refused(asset(), &crossed, &crossed.1), Some(1703));
    let mut decimals = known.1.clone();
    decimals[32] += 1;
    assert_eq!(refused(asset(), &known, &decimals), Some(1703));
    // The right mint, of which the registry says nothing.
    assert_eq!(refused(asset(), &registry(nothing, &[0; 32], DECIMALS), &known.1), Some(1704));
    let mut path = known.1.clone();
    *path.last_mut().unwrap() ^= 1;
    assert_eq!(refused(asset(), &known, &path), Some(1704));
}

/// What waits at the address of an account that nobody made leaves by that account's key, and by no other that signs well.
#[test]
fn tokens_that_wait_for_an_account_are_for_its_key() {
    let (ann, eve) = (holder(), Keypair::new_from_array([2; 32]));
    let of = |k: &Keypair| Unmade { vk: signer_vk(k), floor: None, commitment: [8; 4], number: 11 };
    let hers = of(&ann).address();
    let (root, mint) = registry(asset(), &MINT, DECIMALS);
    let mut n = Net::at_state(registered_state(&[holds(hers, asset()), notes()], root));
    let mut ask = |by: &Keypair| {
        let says = vec![signed(by, &consent(n.vault.as_array(), &hers, TO.as_array()))];
        n.tokens(&Tokens { i: 0, by: SIGNER, unmade: Some(&of(by)), mint: &mint, shows: &[0], auth: ro(SYSVAR) }, says, &[])
    };
    assert_eq!(ask(&eve), Err(Some(1719)));
    let at = ask(&ann).unwrap();
    n.says(&at, account_token_id(&H, &hers, &MINT));
}

/// An account in a ledger below has out of the vault what is held there for its ledger, and that is one token.
#[test]
fn a_token_below_is_the_one_that_is_held_for_the_ledger() {
    let ann = Keypair::new_from_array([1; 32]);
    let hers = dg(ann.pubkey().as_ref());
    let (root, mint) = registry(asset(), &MINT, DECIMALS);
    let child = Child::new(1, 0, &[holds(hers, asset())]);
    let ask = |held: u64| {
        let mut above = child.record();
        above[5] = [2, HELD, held, TOKENS];
        let mut n = Net::at_state(registered_state(&[above, notes()], root));
        n.salt += 1;
        let (me, p, name) = (n.payer.pubkey(), pins(), n.name(&[child.key]));
        let id = below_token_id(&H, &name, &hers, &MINT);
        let find = |seeds: &[&[u8]]| Address::find_program_address(seeds, &PROGRAM).0;
        let at = find(&[ACCOUNT_SEED, me.as_ref(), &n.salt.to_le_bytes()]);
        let counted = [(item::SHARE_SEED, id), (item::COUNT_SEED, asset_count_name(&H, &name, &MINT))].map(|(seed, of)| rw(find(&[seed, n.vault.as_ref(), &n.root, &of])));
        let ask = Leaves { opening: &child.opened[0], ..n.asks(0, SELF, &p, &TO, None) };
        // What is shown does not fit a transaction, and waits in an account.
        let all = ask.below_token_payload(&[child.down(&n.opened[0])], &mint, &[]);
        let data = ask.below_token_data(n.salt, 1, Err((0, all.len() as u32)));
        let from = Address::new_from_array([0xBB; 32]);
        n.svm.set_account(from, Account { lamports: 1 << 30, data: all, owner: SYSTEM, ..Account::default() }).unwrap();
        let accounts = [&[signer(me), rw(at), ro(SYSTEM), ro(from), AccountMeta::new_readonly(ann.pubkey(), true)][..], &counted].concat();
        n.send(vec![], PROGRAM, accounts, data, &[&ann]).map(|_| n.says(&at, id))
    };
    assert_eq!(ask(mint_asset(&[0x22; 32], DECIMALS)), Err(Some(1731)));
    assert_eq!(ask(asset()), Ok(()));
}

/// A run for a private note is begun under the key that the notes' account has, for the token that its key names, and for no more than it holds.
#[test]
fn a_run_for_a_note_is_of_the_accounts_own_key_and_token() {
    let (root, mint) = registry(asset(), &MINT, DECIMALS);
    let words = le(&[asset(), 0, 0, 1, 2, note_out::START_DEPTH as u64, note_out::MAX_DEPTH as u64, 1 << 12, 300]);
    let key = [&[1; 50][..], &[2; 50], &[3; 50], &words, &[5; 32], &[6; 32], &[1]].concat();
    let under = |key: &[u8]| short(digest50_framed(b"solana-squared.vk.shielded/v5", &[&key[..50], &key[50..100], &key[100..150], &key[150..222], &key[222..]]));
    // The account is under `has`, and `key` is shown.
    let shown = |has: &[u8], port: Dg, key: &[u8], out: u64| {
        let vk = under(has);
        let mut n = Net::at_state(registered_state(&[[NOTES, vk, [5, 3, 0, 0], ZERO, [13; 4], port], bare([1; 4], HELD)], root));
        n.salt += 1;
        let me = n.payer.pubkey();
        let run = Address::find_program_address(&[b"SSQESRUN", me.as_ref(), &n.salt.to_le_bytes()], &PROGRAM).0;
        // The note's root is anything here: it is looked for among the account's when its state is shown.
        let head = [&[1][..], n.vault.as_ref(), &n.root, &INBOX.to_le_bytes(), &pins(), TO.as_ref(), &out.to_le_bytes(), &[0x41; 32], &[0x52; 33]].concat();
        let data = [&[OPEN_TOKEN_NOTE][..], &n.salt.to_le_bytes(), &head, &[0], key, &n.opened[0], &mint].concat();
        n.send(vec![], PROGRAM, vec![signer(me), rw(run), ro(SYSTEM), ro(SYSTEM)], data, &[]).map(|_| ())
    };
    let held = [2, HELD, asset(), TOKENS];
    let begin = |port, out| shown(&key, port, &key, out);
    assert_eq!(begin(held, TOKENS), Ok(()));
    assert_eq!((begin(held, 0), begin(held, TOKENS + 1)), (Err(Some(1216)), Err(Some(1216))));
    for port in [[2, HELD, mint_asset(&[0x22; 32], DECIMALS), TOKENS], [1, HELD, asset(), TOKENS]] {
        assert_eq!(begin(port, TOKENS), Err(Some(1743)));
    }
    let with = |at: usize, b: u8| { let mut k = key.clone(); k[at] = b; k };
    // A key with a verifier of somebody's own.
    assert_eq!(shown(&key, held, &with(222, 9), TOKENS), Err(Some(1215)));
    // The account's own key, of a tree of other depths or of a tier that there is not.
    for odd in [with(150 + 40, note_out::START_DEPTH as u8 - 1), with(150 + 48, note_out::MAX_DEPTH as u8 + 1), with(286, 0), with(286, 3)] {
        assert_eq!(shown(&odd, held, &odd, TOKENS), Err(Some(1215)));
    }
}
