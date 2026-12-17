//! Both launchers check exactly the byte strings they subsequently copy.
use checkpoint_relay::{
    query::{Plan, Request, TrustedTip},
    Outcome,
};
use dreggference_wire::solana_fill::evidence::Checkpoint;
use std::{collections::BTreeMap, fs, io::Read, path::Path};

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn path(index: u64) -> String {
    match index {
        0 => "reader/tip".into(),
        1 => "reader/paid".into(),
        2 => "reader/unfilled".into(),
        3 => "archive/fill".into(),
        4 => "archive/gap".into(),
        n => format!("archive/{n}"),
    }
}

pub fn checked(root: &Path) -> Result<BTreeMap<u64, Vec<u8>>> {
    let mut data = BTreeMap::new();
    for i in (0..=4).chain(11..=74) {
        let limit = match i {
            0 => 100,
            1 | 2 => 596,
            3 | 4 => 65535,
            _ => 4096,
        };
        let mut bytes = Vec::new();
        fs::File::open(root.join(path(i)))?
            .take(limit + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() as u64 > limit {
            return Err("oversized history record".into());
        }
        data.insert(i, bytes);
    }
    let raw: &[u8; 100] = data[&0].as_slice().try_into()?;
    let paid: &[u8; 596] = data[&1].as_slice().try_into()?;
    let other: &[u8; 596] = data[&2].as_slice().try_into()?;
    let tip = TrustedTip {
        checkpoint: Checkpoint::decode(&raw[..92]).ok_or("invalid history pin")?,
        timestamp: u64::from_be_bytes(raw[92..].try_into()?),
        height: 74,
        spine_scope: paid[156..188].try_into()?,
    };
    let a = Request::delivered(paid, 10);
    let b = Request::unfilled_after_expiry(other, 26);
    let answers = Plan::new(tip, [a, b, a], 64)?.verify(
        |height| Ok(data[&height].clone()),
        |q| Ok(data[&if q == a { 3 } else { 4 }].clone()),
    )?;
    if paid == other
        || !matches!(&answers[&a], Outcome::Fill(v) if (v.index, v.note.amount) == (5, 100))
        || !matches!(answers[&b], Outcome::Empty(_))
    {
        return Err("wrong local history outcomes".into());
    }
    Ok(data)
}
