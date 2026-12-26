// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::durable::{Damage, FRAME_HEADER, Frames, HEAD, Records};
use crate::seeded::{Rng, check};

const LOG: Frames = Frames { magic: *b"PROP", domain: b"node.test.keyed" };

fn scan(raw: &[u8]) -> Result<(Vec<Vec<u8>>, usize), Damage> {
    let mut next = 0;
    LOG.scan(raw, |seq, payload| {
        assert_eq!(seq, next);
        next += 1;
        Ok(payload.to_vec())
    })
}

#[test]
fn keyed_prefix_and_interior_damage() {
    let dir = tempfile::tempdir().unwrap();
    let records = Records::open(dir.path()).unwrap();
    let path = dir.path().join("prop.log");
    check(0x4c4f_4731, 12, |words| {
        let mut rng = Rng(words[0]);
        let key = std::array::from_fn(|_| rng.next() as u8);
        let mut bytes = LOG.head(&key).to_vec();
        let mut ends = vec![HEAD];
        let mut payloads = vec![];
        // At least two frames, so even the smallest case has an interior.
        for seed in words.iter().copied().chain([rng.next()]) {
            let mut r = Rng(seed);
            let len = [0, 1, FRAME_HEADER, r.below(257) as usize][r.below(4) as usize];
            let payload: Vec<_> = (0..len).map(|_| r.next() as u8).collect();
            bytes.extend(LOG.frame(&key, payloads.len() as u64, &payload));
            ends.push(bytes.len());
            payloads.push(payload);
        }
        let n = payloads.len();
        let prefix = |raw: &[u8], count: usize| {
            let (read, end) = scan(raw).unwrap();
            assert_eq!(end, ends[count]);
            assert_eq!(read, payloads[..count]);
        };
        prefix(&bytes, n);
        let i = rng.below(n as u64) as usize;
        let start = ends[i];
        let cut = start + rng.below((ends[i + 1] - start) as u64) as usize;
        prefix(&bytes[..cut], i);

        // Random bytes too short to be a header are a torn append. Reopen
        // through the disk API too, checking the actual truncation and next seq.
        let mut noisy = bytes[..start].to_vec();
        noisy.extend((0..=rng.below(FRAME_HEADER as u64 - 1)).map(|_| rng.next() as u8));
        prefix(&noisy, i);
        std::fs::write(&path, &noisy).unwrap();
        let (mut log, read) = records.log("prop", &LOG).unwrap();
        assert_eq!(read, payloads[..i]);
        // This handle has written no bytes yet, even with a nonempty prefix.
        assert_eq!((log.frames(), log.written()), (i as u64, 0));
        assert_eq!(std::fs::read(&path).unwrap(), bytes[..start]);
        log.append(&payloads[i]).unwrap();
        assert_eq!((log.frames(), log.written()), ((i + 1) as u64, (ends[i + 1] - start) as u64));
        drop(log);
        assert_eq!(std::fs::read(&path).unwrap(), bytes[..ends[i + 1]]);

        // Noise replacing the last bytes of a complete append (checksum
        // or payload) is also a torn tail. A full bad header is damage.
        let mut torn = bytes[..ends[i + 1]].to_vec();
        *torn.last_mut().unwrap() ^= (rng.next() as u8) | 1;
        prefix(&torn, i);
        noisy.truncate(start);
        noisy.extend((0..FRAME_HEADER + rng.below(64) as usize).map(|_| rng.next() as u8 | 1));
        noisy[start] = b'!';
        assert_eq!(scan(&noisy).unwrap_err().offset, start as u64);

        let j = rng.below((n - 1) as u64) as usize;
        let (lo, hi) = (ends[j], ends[j + 1]);
        let rejected = |raw: &[u8]| assert_eq!(scan(raw).unwrap_err().offset, lo as u64);
        for at in [lo, lo + 4, lo + 8, lo + 16, hi - 1, lo + rng.below((hi - lo) as u64) as usize] {
            let mut changed = bytes.clone();
            changed[at] ^= 1 << rng.below(8);
            rejected(&changed);
        }
        let mut other = key;
        other[0] ^= 1;
        let mut changed = bytes.clone();
        changed[lo..hi].copy_from_slice(&LOG.frame(&other, j as u64, &payloads[j]));
        rejected(&changed);
        // A length reaching beyond EOF must not hide the following frame.
        changed[lo + 4..lo + 8].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
        rejected(&changed);
    });
}
