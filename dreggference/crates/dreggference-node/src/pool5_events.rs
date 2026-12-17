// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `DRGPOOL5` events the core program logs in a transaction: every appended leaf
//! (`DRGLEAF1`) and every published memo (`DRGMEMO1`); see
//! [`dreggference_wire::pool5_memo`]. A reader of the pool's transaction history rebuilds the
//! leaf sequence and the discovery frames from these alone.

use base64::{engine::general_purpose::STANDARD as BASE64, Engine as _};
use dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash;
use dreggference_wire::pool5_memo::{content_frames, POOL5_LEAF_EVENT_TAG, POOL5_MEMO_EVENT_TAG};
use solana_address::Address;

/// What `program_id` itself logged in one transaction: appended leaves `(index, commitment)`
/// and published memos `(memo_hash, frames)`. Events from other programs, including ones the
/// program invoked, are ignored. Published frames are rehashed here: a memo whose frames do not
/// hash to its `memo_hash` is an error.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pool5Events {
    pub leaves: Vec<(u32, [u8; 32])>,
    pub memos: Vec<([u8; 32], Vec<Vec<u8>>)>,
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
        match fields.first().map(Vec::as_slice) {
            Some(tag) if tag == POOL5_LEAF_EVENT_TAG => {
                let [_, idx, cm] = fields.as_slice() else { return Err("malformed DRGLEAF1 event".into()) };
                let idx = u32::from_le_bytes(idx.as_slice().try_into().map_err(|_| "malformed leaf index")?);
                events.leaves.push((idx, cm.as_slice().try_into().map_err(|_| "malformed leaf commitment")?));
            }
            Some(tag) if tag == POOL5_MEMO_EVENT_TAG => {
                let [_, hash, content] = fields.as_slice() else { return Err("malformed DRGMEMO1 event".into()) };
                let hash: [u8; 32] = hash.as_slice().try_into().map_err(|_| "malformed memo hash")?;
                let frames = content_frames(content).ok_or("malformed published memo")?;
                if pool5_joinsplit_memo_hash(&frames) != hash {
                    return Err("published memo frames do not hash to their memo_hash".into());
                }
                events.memos.push((hash, frames.into_iter().map(<[u8]>::to_vec).collect()));
            }
            _ => {}
        }
    }
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_memo::memo_content;

    #[test]
    fn events_are_read_only_from_the_program_and_memos_are_rehashed() {
        let program = Address::new_unique();
        let frames: [&[u8]; 2] = [&[1u8; 40], &[2u8; 40]];
        let hash = pool5_joinsplit_memo_hash(&frames);
        let enc = |fields: &[&[u8]]| {
            format!("Program data: {}", fields.iter().map(|f| BASE64.encode(f)).collect::<Vec<_>>().join(" "))
        };
        let leaf = enc(&[POOL5_LEAF_EVENT_TAG, &7u32.to_le_bytes(), &[9; 32]]);
        let memo = enc(&[POOL5_MEMO_EVENT_TAG, &hash, &memo_content(&frames)]);
        let logs = vec![
            format!("Program {program} invoke [1]"),
            leaf.clone(),
            "Program Other invoke [2]".into(),
            leaf.clone(),
            "Program Other success".into(),
            memo,
            format!("Program {program} success"),
        ];
        let events = pool5_events(&logs, &program).unwrap();
        assert_eq!(events.leaves, vec![(7, [9; 32])]);
        assert_eq!(events.memos, vec![(hash, frames.iter().map(|f| f.to_vec()).collect())]);
        let wrong = enc(&[POOL5_MEMO_EVENT_TAG, &[0; 32], &memo_content(&frames)]);
        let logs = vec![format!("Program {program} invoke [1]"), wrong];
        assert!(pool5_events(&logs, &program).is_err());
    }
}
