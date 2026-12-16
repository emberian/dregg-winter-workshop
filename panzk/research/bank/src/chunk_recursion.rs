mod chunk_relation;
use chunk_relation::*;
use panzk_xorand::blake3::{IV, compress_words};
use std::{env, fs, time::Instant};
fn cv_arg(s: &str) -> [u32; 8] {
    let bytes = hex::decode(s).unwrap();
    assert_eq!(bytes.len(), 32);
    core::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()))
}

fn main() {
    let a: Vec<_> = env::args().collect();
    if a[1] == "test" {
        for counter in [0, 1, 17, 0x123456789abcdef] {
            let mut cv = IV;
            for i in 0..16 {
                let block = core::array::from_fn(|j| (i * 73 + j * 97) as u32);
                let (b, _, _, out) = build(cv, counter, 1 << i, block);
                assert!(b.rows.iter().all(|r| r.holds(&b.words)));
                let flags = if i == 0 { 1 } else { 0 } | if i == 15 { 2 } else { 0 };
                assert_eq!(out, compress_words(&cv, &block, counter, 64, flags)[..8]);
                cv = out;
            }
        }
        let key = register();
        eprintln!("{:?}", key.capacity());
        return;
    }
    if a[1] == "pin" {
        use blake3::hazmat::HasherExt;
        let data = fs::read(&a[2]).unwrap();
        assert_eq!(data.len(), 1024);
        let offset: u64 = a[3].parse().unwrap();
        assert_eq!(offset % 1024, 0);
        let cv = blake3::Hasher::new()
            .set_input_offset(offset)
            .update(&data)
            .finalize_non_root();
        println!("{}", hex::encode(cv));
        return;
    }
    if a[1] == "verify" {
        let offset: u64 = a[3].parse().unwrap();
        let count: u64 = a[4].parse().unwrap();
        assert_eq!(count, 16);
        let t = Instant::now();
        verify_chunk(&fs::read(&a[2]).unwrap(), offset, cv_arg(&a[5])).unwrap();
        println!("verified complete chunk {:?}", t.elapsed());
        return;
    }
    let now = Instant::now();
    let key = register();
    eprintln!("key={:?} {:?}", key.key_digest(), now.elapsed());
    if a[1] == "step" {
        let data = fs::read(&a[2]).unwrap();
        assert_eq!(data.len(), 64);
        let offset: u64 = a[3].parse().unwrap();
        assert_eq!(offset % 1024, 0);
        let counter = offset / 1024;
        let i: usize = a[4].parse().unwrap();
        assert!(i < 16);
        let cv = cv_arg(&a[5]);
        let words = core::array::from_fn(|j| {
            u32::from_le_bytes(data[4 * j..4 * j + 4].try_into().unwrap())
        });
        let (mut b, input, output, next) = build(cv, counter, 1 << i, words);
        let before = input.map(|j| b.words[j]);
        let after = output.map(|j| b.words[j]);
        assert_eq!(before, state(cv, counter, 1 << i));
        assert_eq!(after, state(next, counter, 2 << i));
        let prior = if i == 0 {
            assert_eq!(a[6], "-");
            None
        } else {
            Some(fs::read(&a[6]).unwrap())
        };
        b.words.resize(key.lane_words(), 0);
        let t = Instant::now();
        let wire = key
            .append_receipt(
                state(IV, counter, 1),
                prior.as_ref().map(|p| (p.as_slice(), i as u64, before)),
                &[b.words],
                [i as u8; 32],
            )
            .unwrap();
        fs::write(&a[7], &wire).unwrap();
        println!(
            "{}",
            serde_json::json!({"cv":hex::encode(next.into_iter().flat_map(u32::to_le_bytes).collect::<Vec<_>>()),"bytes":wire.len(),"ms":t.elapsed().as_millis()})
        );
    } else {
        assert_eq!(a[1], "verify-prefix");
        let offset: u64 = a[3].parse().unwrap();
        assert_eq!(offset % 1024, 0);
        let count: u64 = a[4].parse().unwrap();
        assert!((1..=16).contains(&count));
        let cv = cv_arg(&a[5]);
        let t = Instant::now();
        key.verify(
            &fs::read(&a[2]).unwrap(),
            state(IV, offset / 1024, 1),
            count,
            state(cv, offset / 1024, 1 << count),
        )
        .unwrap();
        println!("verified prefix count={count} {:?}", t.elapsed());
    }
}
