// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recover a wallet's leg notes locally. Only public market data is requested.
use super::*;
use panzk_zkvm::solana_squared::partition_market::{Market, MarketKey};
use crate::wire::ShieldedRecordWire;

fn raw(v: &Value, key: &str) -> Result<Vec<u8>, String> {
    hex::decode(v[key].as_str().ok_or_else(|| format!("missing {key}"))?).map_err(|_| format!("invalid {key}"))
}

/// Recreate the public tree and compare both commitments with the account
/// authenticated under the vault's root, before asking the holder for a proof.
fn restore(v: &Value, notes: &Value, inst: &Root, key: &Root, root: &[u8; 32]) -> Result<Market, String> {
    let bytes = raw(v, "account_hex")?;
    let mut b = &bytes[..];
    let a = Account::read(&mut b).filter(|_| b.is_empty()).ok_or("bad account")?;
    let open = Opening::from_bytes(&raw(v, "opening_hex")?).ok_or("bad account opening")?;
    if !open.root(key, &a).is_some_and(|r| wide(&r)[..32] == root[..]) {
        return Err("this market opening is from another state, try --from with a server at the frozen state".into());
    }
    let vk = a.as_vk().ok_or("expected a partition account")?;
    let raw_key = raw(notes, "key_hex")?;
    let mut b = &raw_key[..];
    let k = MarketKey::read(&mut b).filter(|k| b.is_empty() && k.sound()).ok_or("invalid partition key")?;
    if vk.vk != wide(&vk_of(&VkDesc::Partition(Box::new(k.clone())))) {
        return Err("the account names another market key".into());
    }
    Market::from_bytes(k, inst, key, &raw(notes, "history_hex")?)
        .filter(|m| m.state.commitment() == vk.commitment).ok_or_else(|| "market history does not open the settled commitment".into())
}

pub(super) fn escape(by: &Payer, address: Pubkey, to: Pubkey, code: &Path, from: Option<String>) -> Result<(), String> {
    let (m, l1) = by.open()?;
    let m = asked_at(m, from);
    if m.custody.is_none() {
        return Err("partition notes require the custody vault's receipt program".into());
    }
    let head = l1.head()?;
    if !head.can_wind_out() {
        return Err("the vault still settles, use the live market".into());
    }
    let key = key_of(address.as_array());
    let v = account(&m, address.as_array())?;
    let query = json!({"venue":"claim_notes", "address": hex::encode(address.as_array())});
    let notes = ask(&format!("{}/markets/quote", base(&m.light_client_url)), Some(query.to_string().as_bytes()), LOOK)?;
    let market = restore(&v, &notes, &m.step_chain()?.instance(), &key, &head.state)?;
    let opening = raw(&v["escape"], "one_time")?;
    let record = opening.get(1..).ok_or("missing market opening")?;
    let secret = secrets_of(&std::fs::read_to_string(code).map_err(|e| format!("{}: {e}", code.display()))?)?;
    let keys = note_history::Keys::new(secret("drgpool5-spend"), &secret("drgpool5-view"));
    let mut seen = BTreeSet::new();
    let spent: BTreeSet<_> = market.spent().iter().map(|p| p.0).collect();
    let mut mine = Vec::new();
    if notes["recordsWhole"] != true {
        eprintln!("this server only has part of the payment history, check another server for missing notes");
    }
    for r in notes["records"].as_array().ok_or("no market records")? {
        let record = ShieldedRecordWire {
            commitment_hex: r["commitment"].as_str().ok_or("missing note commitment")?.into(),
            ciphertext_hex: r["ciphertext"].as_str().ok_or("missing note ciphertext")?.into(),
            body_hex: r["body"].as_str().ok_or("missing note body")?.into(),
            leaf_index: r["leafIndex"].as_str().and_then(|v| v.parse().ok()).ok_or("missing leaf index")?,
            sealed_hex: None,
        };
        for o in keys.opens(&record, NATIVE) {
            let (leg, amount, id) = market.frozen_claim(&o)?;
            if amount > 0 && !spent.contains(&id) && seen.insert(id) {
                mine.push((leg, amount, o));
            }
        }
    }
    if mine.is_empty() {
        return Err("no unspent note with a positive payout found for this wallet and market".into());
    }
    each(mine, |(leg, amount, owned)| {
        let paid = l1.escape_partition(&m, &head.state, &market, &key, record, &owned, to.as_array(), crate::cli::fresh_secret()?)?;
        Ok(if paid { format!("leg {leg} paid {amount} lamports to {to}") } else { format!("leg {leg} was already paid") })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;
    use crate::cli::{Cli, Commands};
    use panzk_zkvm::solana_squared::VkAccount;
    use panzk_zkvm::solana_squared::market_rule::{Bits, Feed, Path as FeedPath, Read, Rule, Stat, Window};
    use panzk_zkvm::solana_squared::partition_market::Basis;
    use panzk_zkvm::solana_squared::step::Ledger;

    #[test]
    fn partition_escape_needs_an_address_recipient_and_wallet() {
        let args = ["solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "payer.json", "--partition",
            "--address", "11111111111111111111111111111111", "--to", "11111111111111111111111111111111", "--recovery-code", "wallet.txt"];
        let cmd = Cli::try_parse_from(args).unwrap().command;
        assert!(matches!(cmd, Commands::Ops(Ops::Escape { partition: true, .. })));
        for skip in [6, 8, 10] {
            assert!(Cli::try_parse_from(args[..skip].iter().chain(&args[skip + 2..])).is_err());
        }
    }

    #[test]
    fn partition_escape_checks_the_public_history_before_proving() {
        let feed = Feed::Solana { chain: [3; 32], address: [5; 32], offset: 8 };
        let rule = Rule::Path(FeedPath { feed, read: Read::Whole(Bits::word(0)), window: Window { start: 1, every: 1, count: 1 }, stat: Stat::Last });
        let k = MarketKey { basis: Basis::Escrow, q: 101, rule, opens: 1, deadline: 10, epoch_slots: 3, hall: None };
        let (inst, key) = ([9; 4], [7; 4]);
        let market = Market::new(k.clone(), &inst, &key, 0);
        let vk = wide(&vk_of(&VkDesc::Partition(Box::new(k.clone()))));
        let acc = Account::Vk(VkAccount { vk, floor: None, commitment: market.state.commitment(), port: vec![(NATIVE, 0)], nonce: 0 });
        let ledger = Ledger::genesis(vec![(key, acc.clone())], &[]).unwrap();
        let v = json!({"account_hex": hex::encode(acc.to_bytes()), "opening_hex": hex::encode(ledger.open(&key).to_bytes())});
        let mut notes = json!({"key_hex":hex::encode(k.to_bytes()), "history_hex":hex::encode(market.to_bytes())});
        let root = bytes(&ledger.root());
        assert!(restore(&v, &notes, &inst, &key, &root).is_ok());
        assert!(restore(&v, &notes, &inst, &key, &[0; 32]).is_err());
        let mut other = Market::new(k, &inst, &key, 9);
        other.state.sets = 1;
        notes["history_hex"] = json!(hex::encode(other.to_bytes()));
        assert!(restore(&v, &notes, &inst, &key, &root).is_err());
    }
}
