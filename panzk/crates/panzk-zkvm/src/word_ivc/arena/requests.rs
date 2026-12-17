//! Group pure, public indexed observations within one receiver-owned
//! namespace. Neither the requests nor an approval token come from the packet.
use super::*;
use std::collections::BTreeMap;

const MULTI: &[u8; 4] = b"AOB1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupCost {
    pub observations: usize,
    pub words: usize,
    pub rows: usize,
    pub lane_words: usize,
    pub registrations: usize,
}

/// Resolve each distinct index once against the same immutable source.
/// Reordering and repeating an identical request needs no new proof.
/// The resulting tuple confers no authority over a call or payment.
pub struct ObservationSet<'a> {
    goals: Vec<ArenaQuery<'a>>,
    order: Vec<usize>,
}

impl<'a> ObservationSet<'a> {
    pub fn new(
        indices: &[usize],
        mut resolve: impl FnMut(usize) -> Option<ArenaQuery<'a>>,
    ) -> Result<Self, StepError> {
        if indices.is_empty() {
            return Err(StepError::BadStatement("empty observation request"));
        }
        let mut positions: BTreeMap<_, _> = indices.iter().map(|&i| (i, 0)).collect();
        let mut goals = Vec::with_capacity(positions.len());
        for (&index, pos) in &mut positions {
            *pos = goals.len();
            goals.push(resolve(index).ok_or(StepError::BadStatement("unknown observation"))?);
        }
        let order = indices.iter().map(|i| positions[i]).collect();
        Ok(Self { goals, order })
    }

    pub fn distinct(&self) -> usize {
        self.goals.len()
    }

    /// Prover only. Take the longest prefix that actually registers.
    /// Capacity is not monotone in batch size, so try every shorter prefix
    /// after a bank refusal. Do not run a search on the receiving side.
    fn groups(
        &self,
        mut strategy: impl FnMut(&ArenaQuery<'a>) -> Result<ReadPlan, StepError>,
        mut consume: impl FnMut(
            &[ArenaQuery<'a>],
            &[ReadPlan],
            (Transition, Vec<ArenaRelation<'a>>),
        ) -> Result<(), StepError>,
    ) -> Result<Vec<GroupCost>, StepError> {
        let mut costs = Vec::new();
        let mut rest = self.goals.as_slice();
        while !rest.is_empty() {
            let mut plans = Vec::new();
            let mut parts = Vec::new();
            let mut widths = Vec::new();
            let (mut words, mut rows) = (0, 0);
            for q in rest {
                let plan = strategy(q)?;
                let r = q.compile(&plan)?;
                words = words.max(r.system.word_count);
                rows += r.system.num_rows();
                let n = plans.len() + 1;
                let total = rows + if n > 1 { 8 * n } else { 0 };
                if total > 2048 || words * n > 4096 {
                    break;
                }
                plans.push(plan);
                parts.push(r);
                widths.push((words, total));
            }
            let mut n = plans.len();
            if n == 0 {
                return Err(TOO_LARGE);
            }
            loop {
                match ArenaQuery::register(&rest[..n], &parts[..n], widths[n - 1].0) {
                    Err(StepError::Capacity(_)) if n > 1 => n -= 1,
                    Err(e) => return Err(e),
                    Ok(key) => {
                        costs.push(GroupCost {
                            observations: n,
                            words: widths[n - 1].0 * n,
                            rows: widths[n - 1].1,
                            lane_words: key.lane_words(),
                            registrations: plans.len() - n + 1,
                        });
                        parts.truncate(n);
                        consume(&rest[..n], &plans[..n], (key, parts))?;
                        rest = &rest[n..];
                        break;
                    }
                }
            }
        }
        Ok(costs)
    }

    /// Dry run uses the actual recursive key compiler.
    pub fn plan(&self) -> Result<Vec<GroupCost>, StepError> {
        self.groups(ArenaQuery::automatic, |_, _, _| Ok(()))
    }

    /// Emit a single native packet when possible. Otherwise frame each
    /// group by its number of observations and byte length. The caller
    /// supplies a seed per independently produced receipt.
    pub fn prove(
        &self,
        seed: impl FnMut() -> [u8; 32],
    ) -> Result<(Vec<u8>, Vec<GroupCost>), StepError> {
        self.prove_with(ArenaQuery::automatic, seed)
    }

    /// Override the producer strategy for individual observations. This
    /// callback must be deterministic because a boundary may be retried.
    /// The receiver still compiles each supplied plan independently.
    pub fn prove_with(
        &self,
        strategy: impl FnMut(&ArenaQuery<'a>) -> Result<ReadPlan, StepError>,
        mut seed: impl FnMut() -> [u8; 32],
    ) -> Result<(Vec<u8>, Vec<GroupCost>), StepError> {
        let mut out = Vec::new();
        let costs = self.groups(strategy, |goals, plans, bundle| {
            let p = ArenaQuery::issue(goals, plans, bundle, seed())?;
            if goals.len() != self.goals.len() {
                if out.is_empty() {
                    out.extend(MULTI);
                }
                for value in [goals.len(), p.len()] {
                    out.extend(
                        u32::try_from(value)
                            .map_err(|_| StepError::Codec)?
                            .to_le_bytes(),
                    );
                }
            }
            out.extend(p);
            Ok(())
        })?;
        Ok((out, costs))
    }

    /// The issuer may choose a different partition. Check exact coverage
    /// against the receiver's own sorted, distinct requests and return
    /// answers only after every group verifies.
    pub fn verify(&self, packet: &[u8]) -> Result<Vec<State>, StepError> {
        for (indices, bytes) in partition(packet, self.goals.len())? {
            ArenaQuery::verify_all(&self.goals[indices], bytes)?;
        }
        Ok(self.order.iter().map(|&i| self.goals[i].expected).collect())
    }
}

type Part<'a> = (std::ops::Range<usize>, &'a [u8]);

fn partition(packet: &[u8], count: usize) -> Result<Vec<Part<'_>>, StepError> {
    let Some(mut rest) = packet.strip_prefix(MULTI) else {
        return Ok(vec![(0..count, packet)]);
    };
    let mut at = 0usize;
    let mut parts = Vec::new();
    while at < count {
        let (n, tail) = rest.split_first_chunk::<4>().ok_or(StepError::Codec)?;
        let (len, tail) = tail.split_first_chunk::<4>().ok_or(StepError::Codec)?;
        let end = at
            .checked_add(u32::from_le_bytes(*n) as usize)
            .ok_or(StepError::Codec)?;
        let len = u32::from_le_bytes(*len) as usize;
        if end <= at || end > count || len == 0 || len > tail.len() {
            return Err(StepError::Codec);
        }
        parts.push((at..end, &tail[..len]));
        rest = &tail[len..];
        at = end;
    }
    if !rest.is_empty() || parts.len() < 2 {
        return Err(StepError::Codec);
    }
    Ok(parts)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    #[ignore = "two independently verified observation receipts"]
    fn mixed_arity_and_policy() {
        use super::super::super::tests::{HOL, real_entry};
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let mut image = real_entry();
        // A 32-cell full decoder cannot share one receipt with the
        // projected 15-cell entry. The same program accepts both.
        image.resize(2 * 32, 0);
        let mut high = real_entry();
        high[0] = 2;
        high[1] = u64::MAX;
        let mut seen = vec![];
        let request = ObservationSet::new(&[1, 0, 1], |i| {
            seen.push(i);
            Some(ArenaQuery {
                program: &program,
                entry: 9,
                args: [0, 0],
                image: if i == 0 { &image } else { &high },
                expected: [if i == 0 { 1 << 62 } else { u64::MAX }, 0, 0, 0],
            })
        })
        .unwrap();
        assert_eq!(seen, [0, 1]);
        let mut seed = 0;
        let (packet, costs) = request
            .prove_with(
                |q| {
                    if q.image.len() == 64 {
                        Ok(ReadPlan::Full)
                    } else {
                        q.project()
                    }
                },
                || {
                    seed += 1;
                    [seed; 32]
                },
            )
            .unwrap();
        assert_eq!(costs.len(), 2);
        assert_eq!(
            request.verify(&packet).unwrap(),
            [[u64::MAX, 0, 0, 0], [1 << 62, 0, 0, 0], [u64::MAX, 0, 0, 0]]
        );
        let parts = partition(&packet, 2).unwrap();
        assert_eq!(parts[0].1[0], 0);
        assert_eq!(parts[1].1[0], 1);
        let mut reversed = MULTI.to_vec();
        for (_, bytes) in parts.into_iter().rev() {
            reversed.extend(1u32.to_le_bytes());
            reversed.extend((bytes.len() as u32).to_le_bytes());
            reversed.extend(bytes);
        }
        assert!(request.verify(&reversed).is_err());
        assert!(request.verify(&packet[..packet.len() - 1]).is_err());
        let mut damaged = packet.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(request.verify(&damaged).is_err());
        // A group carried alone verifies against its own requests only.
        let first = partition(&packet, 2).unwrap()[0].1.to_vec();
        assert!(request.verify(&first).is_err());
    }

    #[test]
    fn partition_requires_exact_coverage() {
        let mut p = MULTI.to_vec();
        for n in [8u32, 1] {
            p.extend(n.to_le_bytes());
            p.extend(2u32.to_le_bytes());
            p.extend([9, 8]);
        }
        assert_eq!(
            partition(&p, 9).unwrap(),
            [(0..8, &[9, 8][..]), (8..9, &[9, 8][..])]
        );
        for n in [0, 8, 10, usize::MAX] {
            assert!(partition(&p, n).is_err());
        }
        for i in 4..p.len() {
            assert!(partition(&p[..i], 9).is_err());
        }
        for i in [4, 8, 14, 18] {
            for v in [0u32, u32::MAX] {
                let mut bad = p.clone();
                bad[i..i + 4].copy_from_slice(&v.to_le_bytes());
                assert!(partition(&bad, 9).is_err());
            }
        }
        p.push(0);
        assert!(partition(&p, 9).is_err());
    }
}
