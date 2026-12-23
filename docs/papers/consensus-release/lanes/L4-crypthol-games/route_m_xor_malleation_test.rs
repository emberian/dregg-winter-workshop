
/// Route M with the XOR pad: a copy of an honest order whose padded share
/// for one member is flipped passes the batch rule in place of the
/// original, the batch output stays right, and the released sums reveal
/// that order's vector on its own (n = 4, t = 2, member 3 corrupted).
#[cfg(test)]
mod xor_malleation {
    use super::*;
    use crate::schedule::Member;
    use pqtr_core::Slot;

    #[test]
    fn xor_malleation_reveals_one_order() {
        let (n, t, ticks) = (4usize, 2usize, 1usize);
        let agg = Tag::new(Kind::Aggregate, Slot { chain_id: 1, epoch: 1, round: 1, outcome: 0 });
        let mut masters: Vec<Master> = (0..n).map(|_| Master::generate().unwrap()).collect();
        let epochs: Vec<Epoch> = masters
            .iter()
            .enumerate()
            .map(|(i, m)| m.commit(i as Member, &[agg]).unwrap())
            .collect();
        let members: Vec<_> = epochs.iter().map(|e| (e.commitment(), e.publish(agg).unwrap())).collect();
        let policy = LinearPolicy::new(agg, t, ticks, &members).unwrap();
        let (x1, x2) = (123_456_789u32, 987_654_321u32);
        let o1 = policy.seal(b"", &[x1]).unwrap();
        let o2 = policy.seal(b"", &[x2]).unwrap();
        // Member 0's padded share in order 1, all 32 bits flipped.
        let at = policy.wraps_at() + KEM;
        let mut o1m = o1.clone();
        for b in &mut o1m[at..at + 4] {
            *b ^= 0xff;
        }
        let batch: [&[u8]; 2] = [&o1m, &o2];
        policy.batch(b"", &batch).expect("the batch rule accepts the altered copy");
        // The corrupted member 3: its own share of order 1, before it releases.
        let s13 = {
            let pair = masters[3].key_pair(&epochs[3], agg).unwrap();
            let alone: [&[u8]; 1] = [&o1];
            let (_, keyed) = policy.digests(b"", &alone).unwrap();
            policy.member_sum(3, pair.private_key(), &alone, &keyed).unwrap()[0]
        };
        // Every member releases its sum as the code does.
        let releases: Vec<SumRelease> = (0..n)
            .map(|j| masters[j].release_sum(&epochs[j], &policy, b"", &batch).unwrap())
            .collect();
        // The published result is still the sum: decoding drops member 0's sum.
        let total = policy.combine(b"", &batch, &releases).unwrap();
        assert_eq!(u64::from(total[0]), (u64::from(x1) + u64::from(x2)) % F32::P);
        // From the public sums and member 3's share: x1 alone.
        let s = |j: usize| u64::from(releases[j].sum[0]);
        let p1 = sub::<F32>(mul::<F32>(2, s(1)), s(2)); // the true sum polynomial at point 1
        let d = sub::<F32>(s(0), p1); // = 4 - 2 * s10
        let s10 = mul::<F32>(sub::<F32>(4, d), inv::<F32>(2));
        let a = mul::<F32>(sub::<F32>(s13, s10), inv::<F32>(3));
        let r1 = sub::<F32>(s10, a);
        let y_at = policy.prefix(b"").len();
        let y1 = u64::from(u32::from_le_bytes(o1[y_at..y_at + 4].try_into().unwrap()));
        assert_eq!(sub::<F32>(y1, r1), u64::from(x1), "order 1's vector recovered alone");
        println!("recovered x1 = {} from the released sums", sub::<F32>(y1, r1));
    }
}
