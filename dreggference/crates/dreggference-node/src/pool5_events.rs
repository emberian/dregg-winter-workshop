// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The `DRGPOOL5` state a reader rebuilds from the pool's transaction history alone; see
//! [`dreggference_wire::pool5_memo`].
//!
//! The core program logs every appended leaf (`DRGLEAF1 [index, commitment]`), every spent
//! nullifier marker (`DRGNULL1 [nullifier]`), every published memo (`DRGMEMO1 [memo_hash,
//! content]`, checked against `memo_hash` before it is logged) and every JoinSplit's discovery
//! event (`DRGDISC2 [memo_hash, cm_out0, cm_out1, index0, ...]`). [`read_pool_tx`] reads one
//! transaction; [`assemble`] puts a set of them together into the leaf sequence from a given
//! index, the spent set, and the encrypted pairs with their places. A relay that starts on an
//! empty ledger, or a wallet with no relay, needs nothing else.

use std::collections::{BTreeMap, BTreeSet};

use base64::{engine::general_purpose::STANDARD as BASE64, Engine as _};
use dreggference_wire::coreceipt_flash::{ix, SpendPool5PrivateArgs};
use dreggference_wire::pool5_joinsplit::{pool5_joinsplit_memo_hash, POOL5_JS_DISCOVERY_EVENT_TAG};
use dreggference_wire::pool5_memo::{
    content_frames, POOL5_LEAF_EVENT_TAG, POOL5_MEMO_EVENT_TAG, POOL5_NULLIFIER_EVENT_TAG,
};
use solana_address::Address;

/// What `program_id` itself logged in one transaction. Events from other programs, including
/// ones the program invoked, are ignored. Published frames are rehashed here: a memo whose
/// frames do not hash to its `memo_hash` is an error.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pool5Events {
    pub leaves: Vec<(u32, [u8; 32])>,
    pub nullifiers: Vec<[u8; 32]>,
    pub memos: Vec<([u8; 32], Vec<Vec<u8>>)>,
    /// `DRGDISC2` of each executed JoinSplit: `(memo_hash, index of cm_out0)`.
    pub joinsplits: Vec<([u8; 32], u32)>,
}

pub fn pool5_events(logs: &[String], program_id: &Address) -> Result<Pool5Events, String> {
    let invoke = format!("Program {program_id} invoke [");
    let mut ours = Vec::<bool>::new();
    let mut events = Pool5Events::default();
    for line in logs {
        if let Some(rest) = line.strip_prefix("Program ") {
            if rest.contains(" invoke [") {
                ours.push(line.starts_with(&invoke));
                continue;
            }
            if rest.ends_with(" success") || rest.contains(" failed") {
                ours.pop();
                continue;
            }
        }
        let Some(data) = line.strip_prefix("Program data: ") else { continue };
        if ours.last() != Some(&true) {
            continue;
        }
        let fields = data
            .split(' ')
            .map(|f| BASE64.decode(f).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let a32 = |f: &Vec<u8>, what: &str| -> Result<[u8; 32], String> {
            f.as_slice().try_into().map_err(|_| format!("malformed {what}"))
        };
        let u32_of = |f: &Vec<u8>| -> Result<u32, String> {
            Ok(u32::from_le_bytes(f.as_slice().try_into().map_err(|_| "malformed leaf index")?))
        };
        match fields.first().map(Vec::as_slice) {
            Some(tag) if tag == POOL5_LEAF_EVENT_TAG => {
                let [_, idx, cm] = fields.as_slice() else { return Err("malformed DRGLEAF1 event".into()) };
                events.leaves.push((u32_of(idx)?, a32(cm, "leaf commitment")?));
            }
            Some(tag) if tag == POOL5_NULLIFIER_EVENT_TAG => {
                let [_, nf] = fields.as_slice() else { return Err("malformed DRGNULL1 event".into()) };
                events.nullifiers.push(a32(nf, "nullifier")?);
            }
            Some(tag) if tag == POOL5_MEMO_EVENT_TAG => {
                let [_, hash, content] = fields.as_slice() else { return Err("malformed DRGMEMO1 event".into()) };
                let hash = a32(hash, "memo hash")?;
                let frames = content_frames(content).ok_or("malformed published memo")?;
                if pool5_joinsplit_memo_hash(&frames) != hash {
                    return Err("published memo frames do not hash to their memo_hash".into());
                }
                events.memos.push((hash, frames.into_iter().map(<[u8]>::to_vec).collect()));
            }
            Some(tag) if tag == POOL5_JS_DISCOVERY_EVENT_TAG => {
                let [_, hash, _, _, idx, ..] = fields.as_slice() else { return Err("malformed DRGDISC2 event".into()) };
                events.joinsplits.push((a32(hash, "memo hash")?, u32_of(idx)?));
            }
            _ => {}
        }
    }
    Ok(events)
}

/// One instruction of a confirmed transaction, with its account keys resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolIx {
    pub program: Address,
    pub accounts: Vec<Address>,
    pub data: Vec<u8>,
}

/// A confirmed, successful transaction that touched the pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolTx {
    pub signature: String,
    pub instructions: Vec<PoolIx>,
    pub logs: Vec<String>,
}

/// An encrypted output pair announced by a spend: its writer (whose memo buffer published the
/// frames), `memo_hash`, the index of its first output and whether it is a swap's change pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairSpec {
    pub writer: Address,
    pub memo_hash: [u8; 32],
    pub first: u32,
    pub atomic_swap: bool,
}

/// What one transaction contributes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TxAppends {
    pub signature: String,
    pub leaves: Vec<(u32, [u8; 32])>,
    pub nullifiers: Vec<[u8; 32]>,
    pub memos: Vec<([u8; 32], Vec<Vec<u8>>)>,
    pub pairs: Vec<PairSpec>,
}

/// Read one pool transaction. JoinSplit pairs are placed by their `DRGDISC2` events; a swap's
/// change pair (opcode `98` with a memo hash) by the logged index of its second output.
pub fn read_pool_tx(tx: &PoolTx, program_id: &Address) -> Result<TxAppends, String> {
    let events = pool5_events(&tx.logs, program_id)?;
    let ours = || tx.instructions.iter().filter(|i| i.program == *program_id);
    let mut pairs = Vec::new();
    if !events.joinsplits.is_empty() {
        let writer = ours()
            .find(|i| i.data.first() == Some(&ix::EXECUTE_POOL5_JOINSPLIT))
            .and_then(|i| i.accounts.first())
            .ok_or("JoinSplit event without its instruction")?;
        for (memo_hash, first) in &events.joinsplits {
            pairs.push(PairSpec { writer: *writer, memo_hash: *memo_hash, first: *first, atomic_swap: false });
        }
    }
    for spend in ours().filter(|i| i.data.first() == Some(&ix::SPEND_POOL5_PRIVATE)) {
        let Some(args) = spend.data.get(1..1 + SpendPool5PrivateArgs::BODY_LEN).and_then(SpendPool5PrivateArgs::decode) else {
            return Err(format!("invalid private spend in {}", tx.signature));
        };
        if args.memo_hash == [0; 32] || args.cm_out.contains(&[0; 32]) {
            continue;
        }
        let first = events
            .leaves
            .iter()
            .find(|(_, cm)| *cm == args.cm_out[1])
            .map(|(i, _)| *i)
            .ok_or("swap change output was not logged")?;
        let writer = *spend.accounts.first().ok_or("private spend without a fee payer")?;
        pairs.push(PairSpec { writer, memo_hash: args.memo_hash, first, atomic_swap: true });
    }
    Ok(TxAppends {
        signature: tx.signature.clone(),
        leaves: events.leaves,
        nullifiers: events.nullifiers,
        memos: events.memos,
        pairs,
    })
}

/// A pair placed in the rebuilt tree with its two published frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RebuiltPair {
    pub first: u32,
    pub memo_hash: [u8; 32],
    pub frames: [Vec<u8>; 2],
    pub atomic_swap: bool,
    pub tx_signature: String,
}

/// The pool's leaves from `start`, its spent nullifiers, its placed pairs, and the one-frame memos
/// (sealed deliveries that carry their own leaf index, such as a swap's proceeds).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Rebuilt {
    pub leaves: Vec<[u8; 32]>,
    pub nullifiers: Vec<[u8; 32]>,
    pub pairs: Vec<RebuiltPair>,
    pub deliveries: Vec<Vec<u8>>,
}

/// Frames that a writer published for a memo hash, found outside the transactions given.
pub type Published<'a> = dyn Fn(&Address, &[u8; 32]) -> Result<Option<Vec<Vec<u8>>>, String> + 'a;

/// Put transactions (in any order) together. Their logged leaves must be exactly the indices
/// `start, start + 1, ...` once each. A pair whose frames are neither in these transactions nor
/// found by `published` is left out.
pub fn assemble(txs: &[TxAppends], start: u32, published: &Published<'_>) -> Result<Rebuilt, String> {
    let mut leaves = BTreeMap::new();
    for (idx, cm) in txs.iter().flat_map(|t| &t.leaves) {
        if leaves.insert(*idx, *cm).is_some() {
            return Err(format!("leaf {idx} logged twice"));
        }
    }
    if leaves.keys().copied().ne(start..start + leaves.len() as u32) {
        return Err(format!("logged leaves do not continue the tree at index {start}"));
    }
    let mut spent = BTreeSet::new();
    let mut nullifiers = Vec::new();
    for nf in txs.iter().flat_map(|t| &t.nullifiers) {
        if !spent.insert(*nf) {
            return Err("nullifier logged twice".into());
        }
        nullifiers.push(*nf);
    }
    let memos: BTreeMap<_, _> = txs.iter().flat_map(|t| &t.memos).map(|(h, f)| (*h, f)).collect();
    let mut pairs = Vec::new();
    for (tx, spec) in txs.iter().flat_map(|t| t.pairs.iter().map(move |p| (t, p))) {
        let frames = match memos.get(&spec.memo_hash) {
            Some(frames) => Some((*frames).clone()),
            None => published(&spec.writer, &spec.memo_hash)?,
        };
        let Some(frames) = frames else { continue };
        let frames: [Vec<u8>; 2] = frames.try_into().map_err(|_| "a pair's publication must hold two frames")?;
        if !leaves.contains_key(&spec.first) || !leaves.contains_key(&(spec.first + 1)) {
            return Err("a pair's outputs are not among the logged leaves".into());
        }
        pairs.push(RebuiltPair {
            first: spec.first,
            memo_hash: spec.memo_hash,
            frames,
            atomic_swap: spec.atomic_swap,
            tx_signature: tx.signature.clone(),
        });
    }
    pairs.sort_by_key(|p| p.first);
    let deliveries = memos.values().filter(|f| f.len() == 1).map(|f| f[0].clone()).collect();
    Ok(Rebuilt { leaves: leaves.into_values().collect(), nullifiers, pairs, deliveries })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_memo::memo_content;

    fn enc(fields: &[&[u8]]) -> String {
        format!("Program data: {}", fields.iter().map(|f| BASE64.encode(f)).collect::<Vec<_>>().join(" "))
    }

    #[test]
    fn events_are_read_only_from_the_program_and_memos_are_rehashed() {
        let program = Address::new_unique();
        let frames: [&[u8]; 2] = [&[1u8; 40], &[2u8; 40]];
        let hash = pool5_joinsplit_memo_hash(&frames);
        let leaf = enc(&[POOL5_LEAF_EVENT_TAG, &7u32.to_le_bytes(), &[9; 32]]);
        let memo = enc(&[POOL5_MEMO_EVENT_TAG, &hash, &memo_content(&frames)]);
        let logs = vec![
            format!("Program {program} invoke [1]"),
            leaf.clone(),
            enc(&[POOL5_NULLIFIER_EVENT_TAG, &[4; 32]]),
            "Program Other invoke [2]".into(),
            leaf.clone(),
            "Program Other success".into(),
            memo,
            format!("Program {program} success"),
        ];
        let events = pool5_events(&logs, &program).unwrap();
        assert_eq!(events.leaves, vec![(7, [9; 32])]);
        assert_eq!(events.nullifiers, vec![[4; 32]]);
        assert_eq!(events.memos, vec![(hash, frames.iter().map(|f| f.to_vec()).collect())]);
        let wrong = enc(&[POOL5_MEMO_EVENT_TAG, &[0; 32], &memo_content(&frames)]);
        let logs = vec![format!("Program {program} invoke [1]"), wrong];
        assert!(pool5_events(&logs, &program).is_err());
    }

    /// A JoinSplit's pair is placed by its DRGDISC2 event and its frames found in an earlier
    /// publication; leaves must continue the tree exactly once each.
    #[test]
    fn transactions_assemble_into_the_tree_from_a_start_index() {
        let program = Address::new_unique();
        let relayer = Address::new_unique();
        let frames: [&[u8]; 2] = [&[5u8; 50], &[6u8; 50]];
        let hash = pool5_joinsplit_memo_hash(&frames);
        let tx = |sig: &str, data: Vec<u8>, events: Vec<String>| {
            let mut logs = vec![format!("Program {program} invoke [1]")];
            logs.extend(events);
            logs.push(format!("Program {program} success"));
            PoolTx {
                signature: sig.into(),
                instructions: vec![PoolIx { program, accounts: vec![relayer], data }],
                logs,
            }
        };
        let publish = tx("publish", vec![123], vec![enc(&[POOL5_MEMO_EVENT_TAG, &hash, &memo_content(&frames)])]);
        let join = tx("join", vec![ix::EXECUTE_POOL5_JOINSPLIT], vec![
            enc(&[POOL5_NULLIFIER_EVENT_TAG, &[1; 32]]),
            enc(&[POOL5_NULLIFIER_EVENT_TAG, &[2; 32]]),
            enc(&[POOL5_LEAF_EVENT_TAG, &3u32.to_le_bytes(), &[30; 32]]),
            enc(&[POOL5_LEAF_EVENT_TAG, &4u32.to_le_bytes(), &[40; 32]]),
            enc(&[POOL5_JS_DISCOVERY_EVENT_TAG, &hash, &[30; 32], &[40; 32], &3u32.to_le_bytes()]),
        ]);
        let deposit = tx("fund", vec![97], vec![enc(&[POOL5_LEAF_EVENT_TAG, &2u32.to_le_bytes(), &[20; 32]])]);
        let read = |t: &PoolTx| read_pool_tx(t, &program).unwrap();
        let none = |_: &Address, _: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> { Ok(None) };
        let all = [read(&join), read(&publish), read(&deposit)];
        let rebuilt = assemble(&all, 2, &none).unwrap();
        assert_eq!(rebuilt.leaves, vec![[20; 32], [30; 32], [40; 32]]);
        assert_eq!(rebuilt.nullifiers, vec![[1; 32], [2; 32]]);
        assert_eq!(rebuilt.pairs.len(), 1);
        assert_eq!((rebuilt.pairs[0].first, rebuilt.pairs[0].tx_signature.as_str()), (3, "join"));
        assert!(assemble(&all, 1, &none).is_err());
        assert!(assemble(&[read(&join), read(&deposit), read(&deposit)], 2, &none).is_err());
        // Without the publication the pair is found through the writer's buffer, or left out.
        let found = |w: &Address, h: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> {
            assert_eq!((w, h), (&relayer, &hash));
            Ok(Some(frames.iter().map(|f| f.to_vec()).collect()))
        };
        let late = [read(&join)];
        assert_eq!(assemble(&late, 3, &found).unwrap().pairs.len(), 1);
        assert!(assemble(&late, 3, &none).unwrap().pairs.is_empty());
    }
}
