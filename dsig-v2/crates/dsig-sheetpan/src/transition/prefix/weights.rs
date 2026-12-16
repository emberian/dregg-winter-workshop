//! SDW1 view-local target and joint-point weight. Reuse the verifier
//! VM's physical banks, independent of the enclosing table's segment IDs.
//! Inputs are assigned by view::record and view::bind_point. The caller
//! links the two output slots to the corresponding joint inner inputs.
use crate::circuit::StepVk;
use crate::circuit_vm::compile_view_prefix;
use crate::structured::{LinkRangeRule, RowBinExtLin as Lin, RowBinExtRegion as Region};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt;
use dsig_slab::{Layout, SegId};

pub const VARS: [usize; 6] = [25, 24, 24, 24, 24, 23];

pub struct Ports {
    /// Word offsets relative to the view's main segment.
    pub target_word: usize,
    pub weight_word: usize,
    pub target: BinExt,
    pub weight: BinExt,
}

#[allow(clippy::too_many_arguments)]
pub fn compile_into(
    layout: &Layout,
    main: SegId,
    extra: [SegId; 6],
    vk: &StepVk,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Ports, String> {
    if words.len() != layout.words() || layout.segments().get(main.0).is_none_or(|s| s.vars != 25) {
        return Err("invalid view VM arena".into());
    }
    for (i, seg) in extra.iter().enumerate() {
        if *seg == main
            || extra[..i].contains(seg)
            || layout
                .segments()
                .get(seg.0)
                .is_none_or(|s| s.vars != VARS[i])
        {
            return Err("invalid SDW1 bank assignment".into());
        }
    }

    let (mut program, target, weight) =
        compile_view_prefix(vk, child_spec, pins).map_err(|e| format!("{e:?}"))?;
    let g = &mut program.geom;
    let src = &vk.segs;
    let old = [
        src.alg_vm1,
        src.alg_vm2,
        src.alg_vm3,
        src.fold0,
        src.canopy,
        src.keccak_gkr,
    ];
    for b in g
        .mul2_banks
        .iter_mut()
        .chain(&mut g.dot2_banks)
        .chain(&mut g.dot2_pair_banks)
        .chain(&mut g.eq2_banks)
        .chain(&mut g.xor7_banks)
        .chain(&mut g.fma2_banks)
    {
        b.seg = if b.seg == g.arena_seg {
            main
        } else {
            extra[old
                .iter()
                .position(|&s| s == b.seg)
                .ok_or("unmapped view VM bank")?]
        };
    }
    g.arena_seg = main;
    let arena = spec
        .binext_regions
        .iter_mut()
        .find(|r| r.seg == main && r.lane_vars == 13 && r.slot_vars == 3)
        .ok_or("missing view VM input region")?;
    g.emit_rows_for_region(arena);
    for (&slot, &v) in g.const_slots.iter().zip(&program.const_pool) {
        arena.push_lin(
            slot as usize / 8,
            1,
            Lin::same((slot % 8) as u32).with_const(v),
        );
    }
    for (&seg, vars) in extra.iter().zip(VARS) {
        let mut bank = Region::new(seg, vars - 12, 3);
        g.emit_rows_for_region(&mut bank);
        spec.binext_regions.push(bank);
    }
    g.emit_mirror_links(&mut spec.link_ranges);

    // Each input address belongs to the compiled key. Materialize the
    // same map as direct links, so both views can share one unified
    // reduction without introducing a second lookup argument.
    let mut ranges = Vec::new();
    let n = g.emit_bshout_val_ranges(0, &mut ranges);
    let addresses = program.bshout_query_addrs();
    if addresses.len() != n {
        return Err("SDW1 bank operand count".into());
    }
    for r in ranges {
        let src = &addresses[r.q_start..r.q_start + r.count];
        // Five words per extension slot. Bound the pair table to 256.
        for (chunk, ids) in src.chunks(51).enumerate() {
            let mut pairs = Vec::with_capacity(ids.len() * 5);
            for (i, &address) in ids.iter().enumerate() {
                for limb in 0..5 {
                    pairs.push((address * 8 + limb, i * 64 + limb));
                }
            }
            spec.link_ranges.push(LinkRangeRule {
                src_seg: main,
                src_word_base: 0,
                src_stride_log: 0,
                dst_seg: r.seg,
                dst_word_base: (r.lane_start + chunk * 51) * 64 + r.slot_idx * 8,
                dst_stride_log: 0,
                count: 1,
                word_pairs: pairs,
            });
        }
    }
    program.execute(layout, words);
    let am = &words[layout.word_range(main)];
    Ok(Ports {
        target_word: target as usize * 8,
        weight_word: weight as usize * 8,
        target: Region::read_slot(am, 0, target as usize, 0),
        weight: Region::read_slot(am, 0, weight as usize, 0),
    })
}

#[test]
fn prefix_outputs_match_native_at_an_independent_point() {
    use crate::circuit_layout::build_genesis_dummy_parent;
    use crate::transcript_tape::TranscriptRecorder;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;
    let vk = StepVk::build();
    let mut child = vk.spec.clone();
    child
        .dynamic_positions
        .extend(0..63 - child.dynamic_positions.len());
    let pins: Vec<_> = (10..73).collect();
    let mut proof = build_genesis_dummy_parent(vk.step_vk_digest).unified;
    proof.inner.clear();
    proof.bshout.as_mut().unwrap().oh_finals[0] = BinExt::ONE;

    let main = vk.segs.alg_main;
    let s = &vk.segs;
    let extra = [
        s.alg_vm1,
        s.alg_vm2,
        s.alg_vm3,
        s.fold0,
        s.canopy,
        s.keccak_gkr,
    ];
    let layout = &vk.layout;
    let mut words = vec![0; layout.words()];
    let mut spec = UnifiedStepSpec {
        word_regions: vec![],
        binext_regions: vec![],
        link_ranges: vec![],
        link_triples: vec![],
        dynamic_positions: vec![],
        min_link_dims: [0; 3],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        transcript: None,
        squeeze: None,
    };
    let context = b"sdw1/prefix-vm";
    let mut tx = BinTranscript::new(context);
    let co = UnifiedStepCo {
        spec: &child,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &pins,
        prior_claims: &[],
    };
    let (target, weight) = co.verify_prefix(layout, &proof, &mut tx).unwrap();
    let rho = tx.challenge_exts(28);
    let mut rec = TranscriptRecorder::new(context);
    super::view::record(
        layout,
        main,
        &vk,
        &child,
        &pins,
        &proof,
        &mut rec,
        &mut vec![],
        &mut words,
        &mut spec,
    )
    .unwrap();
    super::view::bind_point(layout, main, &vk.slots, &rho, &mut words).unwrap();
    let ports = compile_into(
        layout, main, extra, &vk, &child, &pins, &mut words, &mut spec,
    )
    .unwrap();
    assert_eq!(ports.target, target);
    assert_eq!(ports.weight, weight(&rho));
    spec.validate(layout).unwrap();
    let check = |words: &[u64]| spec.check_witness(&Bits { layout, words }, &[]);
    check(&words).unwrap();
    for i in [
        layout.word_range(main).start + ports.target_word,
        layout.word_range(main).start + ports.weight_word,
        layout.word_range(extra[0]).start + 4,
        layout.word_range(main).start + 8 * vk.slots.const_slots[1] as usize,
    ] {
        words[i] ^= 1;
        assert!(check(&words).is_err(), "accepted modified word {i}");
        words[i] ^= 1;
    }
}
