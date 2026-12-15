//! Host-side v1 staging for VKs, slab proofs, rows and lattice stages.
//! The caller prices real message shapes including its accounts and signer.
use crate::wire::{MAX_ACCOUNT_BYTES, MAX_CHUNK_V1, MAX_RESIZE_STEP};
use alloc::vec::Vec;
pub const MAX_PURE_GROW_IXS_PER_TX: usize = 16;

/// Upload a contiguous payload (possibly only the frozen prefix) and grow
/// the account to its final size before running the finish instructions.
pub fn upload_account<I: Clone>(
    init: I,
    make_write: impl Fn(u32, &[u8]) -> I,
    finish: Vec<I>,
    payload: &[u8],
    payload_off: usize,
    account_bytes: usize,
    remaining: impl Fn(&[I]) -> Option<usize>,
) -> Option<Vec<Vec<I>>> {
    if account_bytes > MAX_ACCOUNT_BYTES || payload_off.checked_add(payload.len())? > account_bytes {
        return None;
    }
    // Init and the first write each resize once. Subsequent writes can
    // grow faster than the payload arrives, leaving only the final size.
    const _: () = assert!(MAX_CHUNK_V1 <= MAX_RESIZE_STEP);
    let first = (payload_off + payload.len().min(MAX_CHUNK_V1))
        .div_ceil(MAX_RESIZE_STEP)
        .saturating_sub(2);
    let steps = account_bytes.div_ceil(MAX_RESIZE_STEP).checked_sub(1)?;
    upload(init, make_write, finish, payload, first, steps, remaining)
}

/// Each write and each grow advances allocation by one resize step. The
/// first write needs `first` pure grows beyond init, the whole upload
/// needs `steps` resize steps beyond init (including writes).
pub fn upload<I: Clone>(
    init: I,
    make_write: impl Fn(u32, &[u8]) -> I,
    mut finish: Vec<I>,
    payload: &[u8],
    first: usize,
    steps: usize,
    remaining: impl Fn(&[I]) -> Option<usize>,
) -> Option<Vec<Vec<I>>> {
    if payload.is_empty() || first > MAX_PURE_GROW_IXS_PER_TX {
        return None;
    }
    // A pure grow has exactly the write header size. V1 has fixed-width
    // instruction lengths, so measure the four packet shapes once without
    // serializing the payload. Repeated grows add no new account keys.
    let room = |setup: bool, seal: bool, extra: bool| {
        let mut ixs = Vec::new();
        if setup {
            ixs.push(init.clone());
        }
        ixs.push(make_write(0, &[]));
        if extra {
            ixs.push(make_write(0, &[]));
        }
        if seal {
            ixs.extend_from_slice(&finish);
        }
        remaining(&ixs)
    };
    let plain = room(false, false, false)?;
    let grow_size = plain.checked_sub(room(false, false, true)?)?;
    let capacity = [
        plain,
        room(true, false, false)?,
        room(false, true, false)?,
        room(true, true, false)?,
    ];

    // A second write can use the last few dozen bytes in an otherwise
    // full packet. Try this only if it reduces the number of packets.
    if grow_size == 0
        || grow_size >= plain
        || capacity
            .iter()
            .any(|&x| x / grow_size <= MAX_PURE_GROW_IXS_PER_TX)
    {
        return None;
    }
    let mut count = payload
        .len()
        .div_ceil(plain - grow_size)
        .max(steps.div_ceil(MAX_PURE_GROW_IXS_PER_TX + 1));
    let mut layout = loop {
        if count > payload.len() {
            return None;
        }
        let mut left = steps.saturating_sub(count).max(first);
        let mut packets = Vec::with_capacity(count);
        for i in 0..count {
            let room = capacity[usize::from(i == 0) + 2 * usize::from(i + 1 == count)];
            let free = room.saturating_sub(MAX_CHUNK_V1) / grow_size;
            let grows =
                left.min(
                    free.min(MAX_PURE_GROW_IXS_PER_TX)
                        .max(if i == 0 { first } else { 0 }),
                );
            left -= grows;
            packets.push((grows, room - grows * grow_size));
        }
        // Spend space in the already short first packet before shrinking
        // any full writes. The last packet reserves its freeze/crank space.
        let mut single_capacity = 0;
        for (grows, room) in &mut packets {
            let extra = left.min(MAX_PURE_GROW_IXS_PER_TX - *grows);
            *grows += extra;
            *room -= extra * grow_size;
            single_capacity += (*room).min(MAX_CHUNK_V1);
            left -= extra;
        }
        let mut deficit = payload.len().saturating_sub(single_capacity);
        for (grows, room) in &mut packets {
            // A second write also grows the stage, so replace one pure
            // grow if present. Init never has spare room for two writes.
            let overhead = if *grows == 0 { grow_size } else { 0 };
            let extra = deficit.min(room.saturating_sub(MAX_CHUNK_V1 + overhead));
            if extra != 0 {
                *grows = grows.saturating_sub(1);
                deficit -= extra;
            }
            *room = (*room).min(MAX_CHUNK_V1) + extra;
        }
        if left == 0 && deficit == 0 {
            break packets;
        }
        count += 1;
    };

    // Give the slack to the first write, preserving contiguous offsets.
    let mut remaining = payload.len();
    for (i, (_, bytes)) in layout.iter_mut().enumerate().rev() {
        *bytes = (*bytes).min(remaining - i);
        remaining -= *bytes;
    }
    let mut packets = Vec::with_capacity(count);
    let mut offset = 0;
    let mut tag = u32::MAX;
    for (grows, bytes) in layout {
        let mut packet = Vec::new();
        if offset == 0 {
            packet.push(init.clone());
        }
        for _ in 0..grows {
            packet.push(make_write(tag, &[]));
            tag -= 1;
        }
        for chunk in payload[offset..offset + bytes].chunks(MAX_CHUNK_V1) {
            packet.push(make_write(offset as u32, chunk));
            offset += chunk.len();
        }
        if offset == payload.len() {
            packet.append(&mut finish);
        }
        packets.push(packet);
    }
    Some(packets)
}
