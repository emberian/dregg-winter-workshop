//! Canonical persistent state of a `LayerlessSpineHost` (`SPNSNAP2`).

use super::*;
use crate::spine_sheetpan::SHEETPAN_CURSOR_BYTES;
use crate::spined::{Dec, SpinedError, put_u32, put_u64};

const MAGIC: &[u8; 8] = b"SPNSNAP2";

fn put_u128(out: &mut Vec<u8>, value: u128) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn get_u128(d: &mut Dec<'_>) -> Result<u128, SpinedError> {
    Ok(u128::from_le_bytes(d.arr()?))
}

fn put_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn get_i64(d: &mut Dec<'_>) -> Result<i64, SpinedError> {
    Ok(i64::from_le_bytes(d.arr()?))
}

fn count(out: &mut Vec<u8>, n: usize) {
    put_u64(out, n as u64);
}

fn get_count(d: &mut Dec<'_>, width: usize) -> Result<usize, SpinedError> {
    let n =
        usize::try_from(d.u64()?).map_err(|_| SpinedError::Malformed("spine snapshot count"))?;
    if width == 0 || n > d.remaining() / width {
        return Err(SpinedError::Malformed(
            "spine snapshot count exceeds its input",
        ));
    }
    Ok(n)
}

fn get_usize(d: &mut Dec<'_>) -> Result<usize, SpinedError> {
    usize::try_from(d.u64()?)
        .map_err(|_| SpinedError::Malformed("spine snapshot index does not fit usize"))
}

fn put_blob(out: &mut Vec<u8>, bytes: &[u8]) {
    put_u64(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn get_blob(d: &mut Dec<'_>) -> Result<Vec<u8>, SpinedError> {
    let n = get_usize(d)?;
    Ok(d.take(n)?.to_vec())
}

fn put_params(out: &mut Vec<u8>, params: &SpineParams) {
    put_u64(out, params.native_asset);
    put_i64(out, params.target_gas);
    put_i64(out, params.small_weight);
    put_i64(out, params.large_weight);
    put_u64(out, params.small_factor);
    put_u64(out, params.large_factor);
    put_u64(out, params.fee_den);
    put_u64(out, params.era_len);
    put_u64(out, params.era_window as u64);
    put_u64(out, params.mortal_window_eras);
    put_u64(out, params.mortal_bucket_stride);
    put_u64(out, params.nft_depth as u64);
    put_u32(out, params.tct_log2_capacity);
    out.push(params.zk_profile.id());
}

fn get_params(d: &mut Dec<'_>) -> Result<SpineParams, SpinedError> {
    let params = SpineParams {
        native_asset: d.u64()?,
        target_gas: get_i64(d)?,
        small_weight: get_i64(d)?,
        large_weight: get_i64(d)?,
        small_factor: d.u64()?,
        large_factor: d.u64()?,
        fee_den: d.u64()?,
        era_len: d.u64()?,
        era_window: get_usize(d)?,
        mortal_window_eras: d.u64()?,
        mortal_bucket_stride: d.u64()?,
        nft_depth: get_usize(d)?,
        tct_log2_capacity: d.u32()?,
        zk_profile: BinZkProfile::from_id(d.u8()?)
            .ok_or(SpinedError::Malformed("spine snapshot profile"))?,
    };
    params
        .validate()
        .map_err(|_| SpinedError::Malformed("invalid spine snapshot parameters"))?;
    Ok(params)
}

fn put_mortal_commit(out: &mut Vec<u8>, commit: &MortalRingCommit) {
    count(out, commit.buckets.len());
    for bucket in &commit.buckets {
        put_u64(out, bucket.expiry_era);
        out.extend_from_slice(&bucket.nft_root);
        put_u64(out, bucket.nft_next_free);
    }
}

fn get_mortal_commit(d: &mut Dec<'_>) -> Result<MortalRingCommit, SpinedError> {
    let n = get_count(d, 66)?;
    let mut buckets = Vec::with_capacity(n);
    for _ in 0..n {
        let bucket = MortalBucketCommit {
            expiry_era: d.u64()?,
            nft_root: d.arr()?,
            nft_next_free: d.u64()?,
        };
        if buckets
            .last()
            .is_some_and(|last: &MortalBucketCommit| last.expiry_era >= bucket.expiry_era)
        {
            return Err(SpinedError::Malformed(
                "mortal commitments are not strictly ordered",
            ));
        }
        buckets.push(bucket);
    }
    Ok(MortalRingCommit { buckets })
}

fn put_tree(out: &mut Vec<u8>, tree: &SortedGapTree) {
    put_u64(out, tree.depth() as u64);
    count(out, tree.live_leaves().len());
    for leaf in tree.live_leaves() {
        out.extend_from_slice(&leaf.to_bytes());
    }
}

fn get_tree(d: &mut Dec<'_>, expected_depth: usize) -> Result<SortedGapTree, SpinedError> {
    let depth = get_usize(d)?;
    if depth != expected_depth {
        return Err(SpinedError::Malformed(
            "nullifier tree depth differs from its parameters",
        ));
    }
    let n = get_count(d, 100)?;
    let mut leaves = Vec::with_capacity(n);
    for _ in 0..n {
        leaves.push(GapLeaf {
            lo: d.arr()?,
            hi: d.arr()?,
        });
    }
    if leaves.first().is_none_or(|leaf| leaf.lo != KEY_MIN)
        || leaves.last().is_none_or(|leaf| leaf.hi != KEY_MAX)
        || leaves.iter().any(|leaf| !leaf.is_live())
        || leaves.windows(2).any(|pair| pair[0].hi != pair[1].lo)
    {
        return Err(SpinedError::Malformed("invalid sorted-gap leaf chain"));
    }
    let nullifiers: Vec<Digest50> = leaves[..leaves.len() - 1]
        .iter()
        .map(|leaf| leaf.hi)
        .collect();
    let mut tree =
        SortedGapTree::new(depth).map_err(|_| SpinedError::Malformed("nullifier tree depth"))?;
    if !nullifiers.is_empty() {
        tree.apply_batch(&nullifiers)
            .map_err(|_| SpinedError::Malformed("nullifier snapshot insertion"))?;
    }
    if tree.live_leaves() != leaves {
        return Err(SpinedError::Malformed(
            "nullifier snapshot leaves do not reproduce",
        ));
    }
    Ok(tree)
}

impl<A: CallAuthenticator + Clone, F: FloorChecker + Clone> LayerlessSpineHost<A, F> {
    pub(crate) fn snapshot_bytes(&self) -> Result<Vec<u8>, SpinedError> {
        let mut out = MAGIC.to_vec();
        out.extend_from_slice(&self.chain_id);
        put_params(&mut out, &self.params);
        out.extend_from_slice(&self.state.tct_root);
        out.extend_from_slice(&self.state.nft_root);
        put_u64(&mut out, self.state.nft_next_free);
        put_u64(&mut out, self.state.era_ring.era);
        count(&mut out, self.state.era_ring.anchors.len());
        for (root, excess) in &self.state.era_ring.anchors {
            out.extend_from_slice(root);
            put_i64(&mut out, *excess);
        }
        put_i64(&mut out, self.state.fee_excess);
        put_u64(&mut out, self.state.height);
        put_u128(&mut out, self.state.cum_work);
        out.extend_from_slice(&self.state.weight_registry_root);
        put_mortal_commit(&mut out, &self.state.mortal_ring);
        put_u64(&mut out, self.tct.len());
        count(&mut out, self.tct.peaks().len());
        for (height, peak) in self.tct.peaks() {
            put_u32(&mut out, *height);
            out.extend_from_slice(peak);
        }
        let prover_tree = self.prover_nft_mirror.as_ref().ok_or(SpinedError::Malformed(
            "stateless host cannot serialize full eternal SortedGapTree snapshot",
        ))?;
        put_tree(&mut out, prover_tree);
        put_u64(&mut out, self.nullifier_validator.current_era());
        put_u64(&mut out, self.nullifier_validator.max_window());
        put_u64(&mut out, self.nullifier_validator.bucket_stride());
        put_u64(&mut out, self.nullifier_validator.mortal_wheel().nft_depth() as u64);
        let mut live_buckets: Vec<(u64, &SortedGapTree)> = self
            .nullifier_validator
            .mortal_wheel()
            .iter_live_buckets()
            .filter_map(|b| Some((b.expiry_era.checked_sub(1)?, &b.tree)))
            .collect();
        live_buckets.sort_by_key(|(exp, _)| *exp);
        count(&mut out, live_buckets.len());
        for (expiry, tree) in live_buckets {
            put_u64(&mut out, expiry);
            put_tree(&mut out, tree);
        }
        count(&mut out, self.chain.0.len());
        for word in &self.chain.0 {
            put_u64(&mut out, *word);
        }
        put_blob(&mut out, &self.workers.snapshot_bytes());
        out.extend_from_slice(&self.tip_hash);
        match self.proof_policy {
            SpineProofPolicy::PureHashOnly => out.push(0),
            SpineProofPolicy::AllowLatticeTransport { tier } => {
                out.push(1);
                out.push(match tier {
                    SecurityTier::Everyday80 => 0,
                    SecurityTier::Standard128 => 1,
                });
            }
        }
        count(&mut out, self.lattice_exposure.len());
        for ((height, turn), anchored) in &self.lattice_exposure {
            put_u64(&mut out, *height);
            put_u64(&mut out, *turn as u64);
            for word in anchored.pub_io {
                put_u64(&mut out, word);
            }
            put_blob(&mut out, &anchored.context);
            out.extend_from_slice(&anchored.proof_digest);
        }
        out.extend_from_slice(&self.sheetpan.to_bytes());
        out.extend_from_slice(&self.sheetpan_prev.to_bytes());
        put_u128(&mut out, self.total_burned_spine_fees);
        put_u128(&mut out, self.batch_co_receipt_burned_fees);
        put_blob(&mut out, &self.bushel_host.snapshot_bytes()?);
        Ok(out)
    }

    pub(crate) fn from_snapshot_bytes(base: &Self, bytes: &[u8]) -> Result<Self, SpinedError> {
        let mut d = Dec(bytes);
        if d.take(8)? != MAGIC {
            return Err(SpinedError::Malformed("spine snapshot magic"));
        }
        let chain_id = d.arr()?;
        let params = get_params(&mut d)?;
        if chain_id != base.chain_id || params != base.params {
            return Err(SpinedError::Malformed(
                "spine snapshot deployment or parameters differ from genesis",
            ));
        }
        let tct_root = d.arr()?;
        let nft_root = d.arr()?;
        let nft_next_free = d.u64()?;
        let era = d.u64()?;
        let anchors_n = get_count(&mut d, 58)?;
        let mut anchors = Vec::with_capacity(anchors_n);
        for _ in 0..anchors_n {
            anchors.push((d.arr()?, get_i64(&mut d)?));
        }
        if anchors.is_empty() || anchors.len() > params.era_window {
            return Err(SpinedError::Malformed("invalid era anchor window"));
        }
        let fee_excess = get_i64(&mut d)?;
        let height = d.u64()?;
        let cum_work = get_u128(&mut d)?;
        let weight_registry_root = d.arr()?;
        let mortal_commit = get_mortal_commit(&mut d)?;
        let state = NecessityState {
            tct_root,
            nft_root,
            nft_next_free,
            era_ring: EraRing { era, anchors },
            fee_excess,
            height,
            cum_work,
            weight_registry_root,
            mortal_ring: mortal_commit,
        };
        let tct_size = d.u64()?;
        let peaks_n = get_count(&mut d, 54)?;
        let mut peaks = Vec::with_capacity(peaks_n);
        for _ in 0..peaks_n {
            peaks.push((d.u32()?, d.arr()?));
        }
        let tct = MmrPeaks::from_snapshot_parts(tct_size, peaks).ok_or(SpinedError::Malformed(
            "MMR peaks do not match their leaf count",
        ))?;
        let nft_tree = get_tree(&mut d, params.nft_depth)?;
        if tct.root() != state.tct_root
            || nft_tree.root() != state.nft_root
            || nft_tree.next_free_idx() != state.nft_next_free
            || tct.len() > (1u64 << params.tct_log2_capacity)
        {
            return Err(SpinedError::Malformed(
                "snapshot roots differ from their accumulators",
            ));
        }
        let current_era = d.u64()?;
        let max_window = d.u64()?;
        let bucket_stride = d.u64()?;
        let mortal_depth = get_usize(&mut d)?;
        let buckets_n = get_count(&mut d, 8)?;
        let mut buckets = BTreeMap::new();
        for _ in 0..buckets_n {
            let expiry = d.u64()?;
            let tree = get_tree(&mut d, mortal_depth)?;
            if expiry < current_era || buckets.insert(expiry, tree).is_some() {
                return Err(SpinedError::Malformed("expired or duplicate mortal bucket"));
            }
        }
        if current_era != state.era_ring.era
            || max_window != params.mortal_window_eras
            || bucket_stride != params.mortal_bucket_stride
            || mortal_depth != params.nft_depth
        {
            return Err(SpinedError::Malformed(
                "mortal ring differs from consensus state",
            ));
        }
        let nullifier_validator = StatelessSpineNullifierValidator::from_verified_snapshot(
            current_era,
            max_window,
            bucket_stride,
            mortal_depth,
            nft_tree.root(),
            nft_tree.next_free_idx(),
            buckets,
        )
        .map_err(|_| SpinedError::Malformed("invalid stateless nullifier validator snapshot"))?;
        if nullifier_validator.mortal_ring_commit() != state.mortal_ring {
            return Err(SpinedError::Malformed(
                "mortal ring differs from consensus state",
            ));
        }
        let chain_n = get_count(&mut d, 8)?;
        let chain = ChainWords((0..chain_n).map(|_| d.u64()).collect::<Result<_, _>>()?);
        let workers = BondedWorkerSet::from_snapshot_bytes(&get_blob(&mut d)?)
            .ok_or(SpinedError::Malformed("bonded worker snapshot"))?;
        let class = ChainClass::pinned().map_err(|_| SpinedError::Malformed("chain cell artifacts"))?;
        let agrees = chain_n == class.state_words()
            && class.same_rules(&chain, &base.chain).unwrap_or(false)
            && class.cum_work(&chain).ok() == Some(state.cum_work)
            && class.count(&chain).ok() == Some(state.height)
            && class.era(&chain).ok() == Some(state.era_ring.era)
            && class.ledger(&chain).ok() == Some(state.digest());
        if !agrees
            || workers.era_length_blocks != params.era_len
            || state.weight_registry_root != base.state.weight_registry_root
        {
            return Err(SpinedError::Malformed(
                "chain cell and spine snapshot state are desynchronized",
            ));
        }
        let tip_hash = d.arr()?;
        if class.spine_tip_of(&chain).ok() != Some(tip_hash) {
            return Err(SpinedError::Malformed("snapshot tip digest"));
        }
        let proof_policy = match d.u8()? {
            0 => SpineProofPolicy::PureHashOnly,
            1 => SpineProofPolicy::AllowLatticeTransport {
                tier: match d.u8()? {
                    0 => SecurityTier::Everyday80,
                    1 => SecurityTier::Standard128,
                    _ => return Err(SpinedError::Malformed("lattice snapshot tier")),
                },
            },
            _ => return Err(SpinedError::Malformed("spine proof policy")),
        };
        let lattice_n = get_count(&mut d, 16 + 27 * 8 + 8 + 50)?;
        let mut lattice_exposure = BTreeMap::new();
        for _ in 0..lattice_n {
            let key = (d.u64()?, get_usize(&mut d)?);
            let mut pub_io = [0u64; 27];
            for word in &mut pub_io {
                *word = d.u64()?;
            }
            let context = get_blob(&mut d)?;
            let proof_digest = d.arr()?;
            if key.0 > state.height
                || lattice_exposure
                    .insert(
                        key,
                        LatticeAnchoredTurn {
                            pub_io,
                            context,
                            proof_digest,
                        },
                    )
                    .is_some()
            {
                return Err(SpinedError::Malformed(
                    "invalid or duplicate lattice-anchored turn",
                ));
            }
        }
        if matches!(proof_policy, SpineProofPolicy::PureHashOnly) && !lattice_exposure.is_empty() {
            return Err(SpinedError::Malformed(
                "pure-hash snapshot carries lattice exposure",
            ));
        }
        let sheetpan = SheetpanCursor::from_bytes(d.take(SHEETPAN_CURSOR_BYTES)?)
            .ok_or(SpinedError::Malformed("sheetpan cursor"))?;
        let sheetpan_prev = SheetpanCursor::from_bytes(d.take(SHEETPAN_CURSOR_BYTES)?)
            .ok_or(SpinedError::Malformed("previous sheetpan cursor"))?;
        if sheetpan.spine_height != state.height
            || sheetpan.nft_state != nft_state_digest(&state.nft_root, state.nft_next_free)
            || (state.height == 0 && sheetpan_prev != sheetpan)
            || (state.height > 0 && sheetpan_prev.spine_height.checked_add(1) != Some(state.height))
        {
            return Err(SpinedError::Malformed(
                "sheetpan cursors do not match spine state",
            ));
        }
        let total_burned_spine_fees = get_u128(&mut d)?;
        let batch_co_receipt_burned_fees = get_u128(&mut d)?;
        if batch_co_receipt_burned_fees > total_burned_spine_fees {
            return Err(SpinedError::Malformed("batch burned fees exceed total"));
        }
        let bushel_host = BushelHost::from_snapshot_bytes(&base.bushel_host, &get_blob(&mut d)?)?;
        d.end()?;
        Ok(Self {
            chain_id,
            params,
            state,
            tct,
            nullifier_validator,
            prover_nft_mirror: Some(nft_tree),
            chain,
            workers,
            validator_now_ms: base.validator_now_ms,
            bushel_host,
            tip_hash,
            proof_policy,
            lattice_exposure,
            sheetpan,
            sheetpan_prev,
            total_burned_spine_fees,
            batch_co_receipt_burned_fees,
        })
    }
}
