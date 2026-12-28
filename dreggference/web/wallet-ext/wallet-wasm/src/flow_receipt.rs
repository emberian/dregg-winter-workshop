// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read a local approval under an independently obtained vault. The caller checks
//! RPC finality, address and owner. No approval, proof job or order lookup here.
//! The root proves a set of credits. Even a signed tip need not identify the
//! transaction that made them, particularly for multi-header custody settlements.
use super::*;
use crate::engine::shielded_note::{nullifiers_commitment_of_shown, pending_growing, pending_leaf};
use dsig_solana_wire::bridge_vault as v;
use dreggference_wire::pool5::DrgPool5Note;

record! {
    pub struct Receipt {
        order: Swap,
        // The first six words of Spend::to_bytes, including the second
        // nullifier when the prover padded a single-input order.
        statement: Hex<192>,
        shown: Hex<50>,
        two: bool,
        fee: Num,
        before: usize,
        proof: PendingProof,
        reserve: [Num; 2],
    }
}

record! {
    pub struct Credit {
        commitment: Hex<32>,
        amount: Num,
        // None for another recipient. A later spend does not identify an exit.
        spent: Option<bool>,
    }
}

record! {
    pub struct Outcome {
        state: String,
        intent: Hex<32>,
        asset: Num,
        debit: Num,
        fee: Num,
        change: Option<Credit>,
        money: Option<Credit>,
        goods: Option<Credit>,
        settlements: Num,
        certified_next: Num,
        consumed: Num,
        root: Hex<50>,
    }
}

// Open the frontier as View::flow_pending_base does. The siblings to the
// left of the next leaf are independent of the value we insert there.
pub(super) fn base(of: &Shielded, reserve: [u64; 2]) -> Option<Digest> {
    let mut tree = (*of.tree()?).clone();
    let (next, _) = tree.insert([1; 32])?;
    let mut left = Vec::new();
    for step in tree.opening(next)?.0 {
        left.extend_from_slice(step.siblings[..step.position as usize].as_flattened());
    }
    let tree = digest50(b"solana-squared.shielded-notes/v1", &[&next.to_le_bytes(), &left]);
    Some(if reserve == [0, 0] { tree } else {
        digest50(b"solana-squared.flow-reserve/v1", &[&tree, reserve.map(u64::to_le_bytes).as_flattened()])
    })
}

impl Receipt {
    fn authenticate(&self, pins: &Pins, vault: &[u8], intent: &[u8; 32]) -> Result<(Outcome, Option<FlowClear>), String> {
        let p = &self.proof;
        let of = &self.order.of;
        let anchor = pinned(pins.anchor, "committee")?.0;
        let h = crate::light::verify(&anchor, &p.package.0)?;
        let next = h.seq.0.checked_add(1).ok_or("Header overflow.")?;
        if h.instance != pinned(pins.vault, "vault")? || p.account.at() != of.account.0 {
            return Err("Another vault or notes account.".into());
        }
        let settlements = if vault.len() == v::VAULT_V3_LEN {
            // Validate the pinned PDA. A V3 receipt does not bind a unique
            // logical interval. Only the header supplies the logical cursor.
            crate::custody::head(pins, vault, None)?;
            let at = |i| u64::from_le_bytes(vault[i..i + 8].try_into().unwrap());
            let count = at(v::V3_BATCH_SEQ);
            if count == 0 || count > next || at(v::V3_CONSUMED_SEQ) != h.inbox.0
                || vault[v::V3_STATE_ROOT..v::V3_STATE_ROOT + 32] != h.post_state.0[..32]
                || h.post_state.0[32..] != [0; 18] {
                return Err("The certified account is outside the settled custody state.".into());
            }
            Num(count)
        } else {
            crate::light::settled(&anchor, &p.package.0, vault)?.settled
        };
        if settlements.0 == 0 { return Err("No settled state.".into()); }
        let shown = p.account.verify(&anchor, &p.package.0, None, None)?;
        if shown.under.as_ref().map(|x| x.0.as_slice()) != Some(&of.key().digest()[..32]) {
            return Err("Another shielded account key.".into());
        }
        let root = shown.commitment.ok_or("No notes account.")?;
        let nfs = nullifiers_commitment_of_shown(&p.notes.0, &short(&root.0)).ok_or("Unverified notes.")?;
        // The commitment binds the entire insertion order, not epoch borders.
        Ladder::starting(0).absorb(&[of.spent.iter().map(|n| n.0).collect()], &nfs)?;
        if base(of, self.reserve.map(|n| n.0)) != Some(p.base.0) {
            return Err("The leaves or reserve differ from the account.".into());
        }
        let mut pending = None;
        let mut leaves = Vec::new();
        let mut prev = [0; 32];
        for e in &p.entries {
            let c = FlowClear { tick: e.tick, price: e.price.0, size: e.size.0, k_buy: e.k_buy.0, k_sell: e.k_sell.0 };
            if e.escrow_cm.0 <= prev || !c.well_formed() { return Err("Invalid pending order list.".into()); }
            prev = e.escrow_cm.0;
            leaves.push(pending_leaf(&prev, &c.to_bytes()));
            if prev == *intent { pending = Some(c); }
        }
        if !p.notes.0.starts_with(&pending_growing(&p.base.0, &leaves)) {
            return Err("The pending orders differ from the account.".into());
        }
        Ok((Outcome {
            state: "ambiguous".into(), intent: Hex(*intent), asset: of.asset, debit: Num(0), fee: self.fee,
            change: None, money: None, goods: None, settlements, certified_next: Num(next), consumed: h.inbox, root: h.post_state,
        }, pending))
    }

    pub fn check(mut self: Box<Self>, pins: &Pins, me: &Account, keys: &NoteKeys, vault: &[u8]) -> Result<Outcome, String> {
        let words = self.statement.0.as_chunks::<32>().0;
        let [anchor, first, second, intent, change, fee] = words else { unreachable!() };
        let (mut out, waiting) = self.authenticate(pins, vault, intent)?;
        let of = &mut self.order.of;
        let scope = of.scope(pins)?;
        let leaves = std::mem::take(&mut of.leaves);
        of.leaves = leaves.get(..self.before).ok_or("Stale notes.")?.to_vec();
        let mine = of.mine(keys, &scope);
        let input = |nf: &[u8; 32]| mine.iter().find(|m| m.nullifier == *nf).cloned().ok_or("Missing owner input.");
        if first == second { return Err("Duplicate input.".into()); }
        let pick = Pick { first: input(first)?, second: self.two.then(|| input(second)).transpose()? };
        let give = if self.order.sell { of.asset.0 } else { 0 };
        if pick.first.owned.note.asset_id != note_asset(give) {
            return Err("Different input asset.".into());
        }
        let total = pick.total()?;
        let plan = self.order.plan_order(pins, me, keys, Some(pick))?;
        let flow = plan.flow.as_ref().ok_or("No order.")?;
        let [escrow, back, charge] = plan.spending.made;
        if plan.shown() != self.shown.0 || plan.spending.root != *anchor || escrow.commitment() != *intent
            || back.commitment() != *change || charge.commitment() != *fee || charge.amount != self.fee.0 {
            return Err("Different order, disclosure, inputs or fee.".into());
        }
        let of = &self.order.of;
        let spent = |nf: &[u8; 32]| of.spent.contains(&Hex(*nf));
        let positions = |cm: &[u8; 32]| leaves.iter().position(|x| x.0 == *cm);
        if !spent(first) && !spent(second) && positions(change).is_none() && waiting.is_none() {
            out.state = "unspent".into();
            return Ok(out);
        }
        if !of.spent.windows(2).any(|pair| pair == [Hex(*first), Hex(*second)]) { return Ok(out); }
        let credit = |note: DrgPool5Note, ours: bool| {
            let cm = note.commitment();
            let at = positions(&cm)?;
            if at < self.before || leaves[at + 1..].contains(&Hex(cm)) { return None; }
            Some(Credit { commitment: Hex(cm), amount: Num(note.amount),
                spent: ours.then(|| spent(&keys.nullifier(&cm, at as u64, &scope))) })
        };
        let Some(left) = credit(back, true) else { return Ok(out) };
        out.change = Some(left);
        out.debit = Num(total);
        let cap = &flow.cap;
        if let Some(c) = waiting {
            if !of.key().on_l1() && FlowClear::new(&flow.ladder, c.tick, c.k_buy, c.k_sell) == Some(c)
                && let Some(pair) = cap.mint(&c, &flow.money, &flow.goods)
                && positions(&pair.money.commitment()).is_none() && positions(&pair.goods.commitment()).is_none()
            {
                let due = |n: DrgPool5Note| Some(Credit { commitment: Hex(n.commitment()), amount: Num(n.amount), spent: None });
                out.money = due(pair.money);
                out.goods = due(pair.goods);
                out.state = "entitled".into();
            }
            return Ok(out);
        }
        // A filled order receives a whole lot unless its limit is the
        // clearing tick. At that tick try every allowed ration. This checks
        // the exact pair even after another clearing replaces /state.cleared,
        // for a zero credit or for a recipient other than the sender.
        let mut found: Option<(Credit, Credit)> = None;
        for tick in 0..128 {
            let last = if tick == cap.spec.limit_tick { GRAINS } else { 0 };
            for k in 0..=last {
                let Some(c) = FlowClear::new(&flow.ladder, tick, k, k) else { continue };
                let Some(pair) = cap.mint(&c, &flow.money, &flow.goods) else { continue };
                let ours = self.order.to.is_none();
                let Some(m) = credit(pair.money, ours) else { continue };
                let Some(g) = credit(pair.goods, ours) else { continue };
                if positions(&g.commitment.0) != positions(&m.commitment.0).map(|i| i + 1) { continue; }
                if let Some((ref a, ref b)) = found {
                    if a.commitment != m.commitment || b.commitment != g.commitment { return Ok(out); }
                }
                found = Some((m, g));
            }
        }
        if let Some((money, goods)) = found {
            out.money = Some(money);
            out.goods = Some(goods);
            out.state = "credited".into();
        }
        Ok(out)
    }
}
