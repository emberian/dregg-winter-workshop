//! Alpenglow (Votor) finality of a Solana slot under a dated epoch
//! snapshot the receiver trusts.
//!
//! The snapshot is the epoch's rank map as Agave builds it
//! (`getVatActiveSetRankMap`, runtime/src/epoch_stakes.rs in Agave 4.5):
//! vote account, node identity, compressed BLS key and stake per rank,
//! ordered by descending stake then ascending key, no key or node twice,
//! at most 2000 ranks. Its genesis hash, shred version and epoch schedule
//! name the cluster. A snapshot fetched over RPC is a trusted pin: nothing
//! here authenticates it, and a new epoch needs a new one (or a proof of
//! the epoch transition, `Dreggference.Finality.SolanaChain.Succession`).
//!
//! A certificate finalizes (slot, BlockId) on the fast path with one
//! FinalizeFast aggregate over the notarize payload and at least 80% of
//! the stake, or on the slow path with a Notarize and a Finalize
//! aggregate of at least 60% each (docs/notes/votor-finality.md). Bitmaps
//! are Agave's Base2 layout. The BlockId still has to be opened to a bank
//! hash (`crate::footer`) before any account is read.
use serde_json::Value;

type Check<T> = Result<T, &'static str>;
type Key = [u8; 32];

fn require(b: bool, e: &'static str) -> Check<()> {
    if b {
        Ok(())
    } else {
        Err(e)
    }
}

fn base58<const N: usize>(v: &Value) -> Check<[u8; N]> {
    let raw = bs58::decode(v.as_str().ok_or("base58 string")?)
        .into_vec()
        .map_err(|_| "base58")?;
    raw.try_into().map_err(|_| "base58 width")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Voter {
    pub vote: Key,
    pub node: Key,
    pub key: [u8; 48],
    pub stake: u64,
}

/// One epoch's signer set for one cluster, as the receiver pinned it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Schedule {
    pub genesis: Key,
    pub shred_version: u16,
    pub epoch: u64,
    pub slots_per_epoch: u64,
    pub first_normal_slot: u64,
    pub first_normal_epoch: u64,
    pub voters: Vec<Voter>,
    pub total: u128,
    /// The Unix time the receiver took the snapshot.
    pub captured_at: u64,
}

impl Schedule {
    /// Read a snapshot `{genesisHash, shredVersion, epochSchedule, rankMap,
    /// capturedAt}` and check that its ranks follow Agave's rules.
    pub fn from_snapshot(s: &Value) -> Check<Self> {
        let schedule = &s["epochSchedule"];
        require(schedule["warmup"] == false, "epoch warmup")?;
        let map = &s["rankMap"]["value"];
        let rows = map["validators"].as_array().ok_or("rank map")?;
        require(!rows.is_empty() && rows.len() <= 2000, "rank count")?;
        let mut voters = Vec::with_capacity(rows.len());
        for (i, row) in rows.iter().enumerate() {
            require(row["rank"].as_u64() == Some(i as u64), "rank order")?;
            let voter = Voter {
                vote: base58(&row["votePubkey"])?,
                node: base58(&row["nodePubkey"])?,
                key: base58(&row["blsPubkeyCompressed"])?,
                stake: row["stake"].as_u64().ok_or("stake")?,
            };
            require(voter.stake > 0, "zero stake")?;
            if let Some(prior) = voters.last() {
                let prior: &Voter = prior;
                require(
                    prior.stake > voter.stake || prior.stake == voter.stake && prior.key < voter.key,
                    "rank order",
                )?;
            }
            voters.push(voter);
        }
        for (i, a) in voters.iter().enumerate() {
            require(
                voters[i + 1..]
                    .iter()
                    .all(|b| a.key != b.key && a.node != b.node && a.vote != b.vote),
                "repeated voter",
            )?;
        }
        let total: u128 = voters.iter().map(|v| u128::from(v.stake)).sum();
        require(
            map["totalStake"].as_u64().map(u128::from) == Some(total),
            "total stake",
        )?;
        Ok(Self {
            genesis: base58(&s["genesisHash"])?,
            shred_version: u16::try_from(s["shredVersion"].as_u64().ok_or("shred version")?)
                .map_err(|_| "shred version")?,
            epoch: map["epoch"].as_u64().ok_or("epoch")?,
            slots_per_epoch: schedule["slotsPerEpoch"].as_u64().filter(|n| *n > 0).ok_or("epoch length")?,
            first_normal_slot: schedule["firstNormalSlot"].as_u64().ok_or("epoch schedule")?,
            first_normal_epoch: schedule["firstNormalEpoch"].as_u64().ok_or("epoch schedule")?,
            voters,
            total,
            captured_at: s["capturedAt"].as_u64().ok_or("capture time")?,
        })
    }

    /// The epoch a slot belongs to (no warmup).
    pub fn epoch_of(&self, slot: u64) -> Option<u64> {
        Some(
            (slot.checked_sub(self.first_normal_slot)? / self.slots_per_epoch)
                + self.first_normal_epoch,
        )
    }
}

/// One BLS aggregate: Agave's Base2 bitmap (`00 || LE16(n) || ceil(n/8)`
/// bytes, least significant bit first) and a G2 signature (96 compressed
/// or 192 uncompressed bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Aggregate {
    pub bitmap: Vec<u8>,
    pub signature: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Certificate {
    Fast(Aggregate),
    Slow { notarize: Aggregate, finalize: Aggregate },
}

fn ranks(schedule: &Schedule, bitmap: &[u8]) -> Check<Vec<usize>> {
    require(bitmap.len() >= 3 && bitmap[0] == 0, "bitmap encoding")?;
    let n = usize::from(u16::from_le_bytes([bitmap[1], bitmap[2]]));
    require(n <= schedule.voters.len(), "bitmap width")?;
    require(bitmap.len() == 3 + n.div_ceil(8), "bitmap length")?;
    Ok((0..n)
        .filter(|i| bitmap[3 + i / 8] & (1 << (i % 8)) != 0)
        .collect())
}

/// The stake behind an aggregate that verifies over `message`.
fn signed(schedule: &Schedule, a: &Aggregate, message: &[u8]) -> Check<u128> {
    use blst::{
        min_pk::{AggregatePublicKey, PublicKey, Signature},
        BLST_ERROR,
    };
    let chosen = ranks(schedule, &a.bitmap)?;
    require(!chosen.is_empty(), "empty aggregate")?;
    let keys = chosen
        .iter()
        .map(|&i| PublicKey::key_validate(&schedule.voters[i].key).map_err(|_| "voter key"))
        .collect::<Check<Vec<_>>>()?;
    let aggregate = AggregatePublicKey::aggregate(&keys.iter().collect::<Vec<_>>(), false)
        .map_err(|_| "aggregate key")?
        .to_public_key();
    let signature = Signature::sig_validate(&a.signature, true).map_err(|_| "signature")?;
    require(
        signature.verify(
            true,
            message,
            b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_",
            &[],
            &aggregate,
            false,
        ) == BLST_ERROR::BLST_SUCCESS,
        "aggregate",
    )?;
    Ok(chosen
        .iter()
        .map(|&i| u128::from(schedule.voters[i].stake))
        .sum())
}

/// The notarize payload `01 || LE64 slot || BlockId || LE16 shred version`.
pub fn notarize(slot: u64, block: &Key, version: u16) -> Vec<u8> {
    [&[1][..], &slot.to_le_bytes(), block, &version.to_le_bytes()].concat()
}
/// The finalize payload `02 || LE64 slot || LE16 shred version`.
pub fn finalize(slot: u64, version: u16) -> Vec<u8> {
    [&[2][..], &slot.to_le_bytes(), &version.to_le_bytes()].concat()
}

/// Check that `cert` finalizes `(slot, block)` under the pinned schedule.
/// Returns the stake fraction that signed, as (signed, total).
pub fn verify(
    schedule: &Schedule,
    slot: u64,
    block: &Key,
    cert: &Certificate,
) -> Check<(u128, u128)> {
    require(schedule.epoch_of(slot) == Some(schedule.epoch), "certified epoch")?;
    let n = notarize(slot, block, schedule.shred_version);
    let total = schedule.total;
    match cert {
        Certificate::Fast(a) => {
            let s = signed(schedule, a, &n)?;
            require(5 * s >= 4 * total, "fast quorum")?;
            Ok((s, total))
        }
        Certificate::Slow { notarize, finalize: f } => {
            let a = signed(schedule, notarize, &n)?;
            let b = signed(schedule, f, &finalize(slot, schedule.shred_version))?;
            require(5 * a >= 3 * total && 5 * b >= 3 * total, "slow quorum")?;
            Ok((a.min(b), total))
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use blst::min_pk::{AggregateSignature, SecretKey};

    /// Solana Devnet, read from api.devnet.solana.com on 2026-12-17: the
    /// epoch 1236 rank map at finalized slot 534,012,931, the genesis hash,
    /// the shred version every cluster node reported and the epoch schedule.
    const DEVNET: &str = include_str!("../research/epoch/devnet-2026-12-17.json");

    #[test]
    fn devnet_snapshot_follows_agave_rank_rules() {
        let s: Value = serde_json::from_str(DEVNET).unwrap();
        let schedule = Schedule::from_snapshot(&s).unwrap();
        assert_eq!(schedule.epoch, 1236);
        assert_eq!(schedule.voters.len(), 23);
        assert_eq!(schedule.shred_version, 7016);
        assert_eq!(schedule.total, 166_042_669_598_042_492);
        assert_eq!(schedule.epoch_of(534_012_931), Some(1236));
        assert_eq!(schedule.epoch_of(534_384_000), Some(1237));
        // A rank map whose order or totals differ from Agave's is refused.
        let mut swapped = s.clone();
        swapped["rankMap"]["value"]["validators"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1);
        assert!(Schedule::from_snapshot(&swapped).is_err());
        let mut total = s.clone();
        total["rankMap"]["value"]["totalStake"] = serde_json::json!(1u64);
        assert_eq!(Schedule::from_snapshot(&total).unwrap_err(), "total stake");
        // A certificate for this epoch must verify under these keys: an
        // aggregate from other keys is refused whatever its bitmap says.
        let other = SecretKey::key_gen(&[7; 32], &[]).unwrap();
        let block = [3; 32];
        let n = notarize(534_012_931, &block, 7016);
        let sig = other.sign(&n, b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_", &[]);
        let mut bitmap = vec![0, 23, 0];
        bitmap.extend([0xff, 0xff, 0x7f]);
        let cert = Certificate::Fast(Aggregate {
            bitmap,
            signature: sig.compress().to_vec(),
        });
        assert_eq!(
            verify(&schedule, 534_012_931, &block, &cert).unwrap_err(),
            "aggregate"
        );
        assert_eq!(
            verify(&schedule, 534_384_000, &block, &cert).unwrap_err(),
            "certified epoch"
        );
    }

    /// Five local voters with unequal stakes, one epoch, both paths.
    fn local() -> (Schedule, Vec<SecretKey>) {
        // Distinct stakes in descending order, so rank order is stake order.
        let mut keys: Vec<_> = (0u8..5)
            .map(|i| SecretKey::key_gen(&[i + 1; 32], &[]).unwrap())
            .collect();
        keys.sort_by_key(|k| k.sk_to_pk().compress());
        let voters = keys
            .iter()
            .zip([40u64, 25, 20, 10, 5])
            .enumerate()
            .map(|(i, (k, stake))| Voter {
                vote: [i as u8; 32],
                node: [i as u8 + 100; 32],
                key: k.sk_to_pk().compress(),
                stake,
            })
            .collect();
        (
            Schedule {
                genesis: [9; 32],
                shred_version: 42,
                epoch: 3,
                slots_per_epoch: 100,
                first_normal_slot: 0,
                first_normal_epoch: 0,
                voters,
                total: 100,
                captured_at: 0,
            },
            keys,
        )
    }

    fn aggregate(keys: &[SecretKey], who: &[usize], message: &[u8]) -> Aggregate {
        let sigs: Vec<_> = who
            .iter()
            .map(|&i| keys[i].sign(message, b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_", &[]))
            .collect();
        let sig = AggregateSignature::aggregate(&sigs.iter().collect::<Vec<_>>(), true)
            .unwrap()
            .to_signature();
        let mut bitmap = vec![0, keys.len() as u8, 0, 0];
        for &i in who {
            bitmap[3 + i / 8] |= 1 << (i % 8);
        }
        Aggregate {
            bitmap,
            signature: sig.compress().to_vec(),
        }
    }

    #[test]
    fn fast_and_slow_paths_count_stake() {
        let (s, keys) = local();
        let (slot, block) = (310, [5; 32]);
        let n = notarize(slot, &block, 42);
        let f = finalize(slot, 42);
        // 40 + 25 + 20 = 85% signs FinalizeFast.
        let fast = Certificate::Fast(aggregate(&keys, &[0, 1, 2], &n));
        assert_eq!(verify(&s, slot, &block, &fast), Ok((85, 100)));
        // 40 + 25 = 65% is below the fast threshold but enough for each
        // round of the slow path.
        let short = Certificate::Fast(aggregate(&keys, &[0, 1], &n));
        assert_eq!(verify(&s, slot, &block, &short).unwrap_err(), "fast quorum");
        let slow = Certificate::Slow {
            notarize: aggregate(&keys, &[0, 1], &n),
            finalize: aggregate(&keys, &[0, 2, 3], &f),
        };
        assert_eq!(verify(&s, slot, &block, &slow), Ok((65, 100)));
        // Finalize alone signs no block: swapping the rounds is refused.
        let swapped = Certificate::Slow {
            notarize: aggregate(&keys, &[0, 2, 3], &f),
            finalize: aggregate(&keys, &[0, 1], &n),
        };
        assert_eq!(verify(&s, slot, &block, &swapped).unwrap_err(), "aggregate");
        // Another block, slot or shred version under the same signatures.
        assert_eq!(verify(&s, slot, &[6; 32], &fast).unwrap_err(), "aggregate");
        assert_eq!(verify(&s, slot + 1, &block, &fast).unwrap_err(), "aggregate");
        let other = Schedule {
            shred_version: 43,
            ..s.clone()
        };
        assert_eq!(verify(&other, slot, &block, &fast).unwrap_err(), "aggregate");
        // A bitmap claiming a rank that did not sign.
        let Certificate::Fast(mut padded) = fast.clone() else {
            unreachable!()
        };
        padded.bitmap[3] |= 1 << 3;
        assert_eq!(
            verify(&s, slot, &block, &Certificate::Fast(padded)).unwrap_err(),
            "aggregate"
        );
    }
}
