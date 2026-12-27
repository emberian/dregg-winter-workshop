// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node can give the holder along with the account proof, and how a holder
//! uses it later, including when all that survives is the saved response.
use super::*;
use dsig_solana_wire::escape_item::public_share::{self, Share};
use panzk_zkvm::solana_squared::fission_lob;
use crate::book::DeskState;

fn maker(state: &DeskState, listing: &crate::markets::Listing, j: usize) -> Option<Value> {
    let (book, ring) = (&listing.book, &listing.key);
    let s = book.slots.get(j)?;
    let account = ring.makers.get(usize::try_from(s.maker.checked_sub(1)?).ok()?)?;
    let amount = u64::try_from(s.holds()[0]).ok().filter(|n| *n > 0)?;
    let mut signer = state.ledger.escape(&narrow(account)?, wind_out::SIGNER)?;
    let t = ring.terms;
    let words = [t.fee.parts, t.fee.cap, t.transfer.parts, t.transfer.cap, ring.asset];
    let r = book.reserves;
    let mut blocks = [[0; 4]; public_share::BOOK_BLOCKS];
    blocks[0] = [r.lamports, r.tokens, r.fees, r.withheld];
    blocks[1] = [book.next, 0, 0, u64::from_le_bytes(*b"lob-book")];
    for (pair, s) in blocks[2..].chunks_exact_mut(2).zip(&book.slots) {
        pair[0] = [s.maker, s.price, s.qty, (s.seq << 1) | s.ask as u64];
        pair[1][0] = s.owed;
    }
    let body = public_share::maker_body(&signer.split_off(1), fission_lob::book().book_digest(), words, &blocks, &ring.makers);
    Some(json!({"lamports": amount.to_string(), "body_hex": hex::encode(body)}))
}

/// Only the account's own shares. The program reopens the two records, the ring and the state.
pub(crate) fn describe(_env: &crate::book::Env, state: &DeskState, key: &Root, proof: &mut Value) {
    let Some(markets) = &state.markets else { return };
    if let Some(book) = markets.books.get(key) {
        for j in 0..fission_lob::SLOTS {
            if let Some(v) = maker(state, book, j) {
                proof["escape"]["shares"][format!("maker:{j}")] = v;
            }
        }
    }
}

fn select(which: &str) -> Result<(u8, [u8; 32]), String> {
    let mut selector = [0; 32];
    let i = which.strip_prefix("maker:").and_then(|n| n.parse::<u64>().ok()).filter(|n| *n < 8).ok_or("use --share maker:0 through maker:7")?;
    selector[..8].copy_from_slice(&i.to_le_bytes());
    Ok((public_share::MAKER, selector))
}

pub(super) fn take(by: &Payer, address: Pubkey, to: Pubkey, signer: Option<&Path>, which: &str, from: Option<String>, kept: Option<&Path>) -> Result<(), String> {
    let (op, selector) = select(which)?;
    let signer = signer.ok_or("--signer-key")?;
    let (m, l1) = by.open()?;
    let m = asked_at(m, from);
    if m.custody.is_none() {
        return Err("public share receipts require a proof-settled vault".into());
    }
    let at = address.to_bytes();
    let v = match kept {
        Some(path) => account_kept(path, &at, &l1.observe_vault()?.state)?,
        None => account(&m, &at)?,
    };
    let entry = &v["escape"]["shares"][which];
    let amount = entry["lamports"].as_str().and_then(|s| s.parse().ok()).filter(|n| *n > 0)
        .ok_or("no payable share of that name in the account response. Ask a node with the market state or use --kept")?;
    let body = hex::decode(entry["body_hex"].as_str().ok_or("missing share opening")?).map_err(|e| e.to_string())?;
    let mut opening = hex::decode(v["escape"]["self"].as_str().ok_or("missing account opening")?).map_err(|e| e.to_string())?;
    if opening.is_empty() {
        return Err("empty account opening".into());
    }
    let mut opening = opening.split_off(1);
    opening.extend(body);
    let key = solana_keypair::Keypair::new_from_array(load_ed25519_signing_key(signer)?.to_bytes());
    has_room(&l1, &to.to_bytes(), amount)?;
    let share = Share { op, holding: key_of(&at), selector, amount, to: to.to_bytes() };
    let units = l1.escape_share(&m, &share, &opening, &key)?;
    println!("{amount} lamports from {which} of {address} went to {to} ({units} units)");
    Ok(())
}
