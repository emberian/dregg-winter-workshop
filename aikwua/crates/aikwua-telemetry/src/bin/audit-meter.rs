//! Replay archived public proofs using an independent auditor's enrollment and ordered tickets.
//! Each ticket must already be authenticated by the calling participant.
use aikwua_telemetry::defense::{Archive, Enrollment, Ticket};
use std::{env, fs, path::Path, time::Instant};

fn main() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [directory, pins] = args.as_slice() else {
        return Err("usage: audit-meter EPOCH_DIRECTORY TRUSTED_PINS".into());
    };
    let input = fs::read(pins).map_err(|e| e.to_string())?;
    let Some((policy, entries)) = input.split_at_checked(93) else {
        return Err("missing enrollment".into());
    };
    let policy = Enrollment::from_bytes(policy.try_into().unwrap())
        .map_err(|e| format!("enrollment {e:?}"))?;
    let (entries, tail) = entries.as_chunks::<96>();
    if !tail.is_empty() {
        return Err("partial ticket".into());
    }
    let tickets = entries
        .iter()
        .map(Ticket::from_bytes)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("ticket {e:?}"))?;
    let start = Instant::now();
    let archive = Archive::reopen(Path::new(directory), policy, &tickets)
        .map_err(|e| format!("meter {} audit failed {e:?}", policy.meter_id))?;
    let (epoch, head) = archive.head();
    println!(
        "meter={} {} epoch={} state={:?} replay={:?}",
        policy.meter_id,
        policy.tier.name(),
        epoch,
        head.map(|x| x.value()),
        start.elapsed()
    );
    Ok(())
}
