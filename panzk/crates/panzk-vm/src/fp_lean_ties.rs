//! The constants the Lean fixed-point verifier books check a child against, held to the Rust
//! that writes the child. Lean `FixedPointSemVmVerifier.rustTies` emits them beside the book
//! (`fixed_point_semvm_verifier.ties`, `name value` lines); each is compared here with the Rust
//! constant or computation it stands for. `panzk/docs/WORKLOADS.md` lists them.

use std::collections::BTreeMap;

use dsig_slab::word_ops::{WordAndCo, WordSystem};
use dsig_slab::Layout;
use dsig_slab::hidden::Coprocessor;

const TIES: &str = include_str!("../../panzk-zkvm/artifacts/sem_vm/fixed_point_semvm_verifier.ties");

fn ties() -> BTreeMap<&'static str, &'static str> {
    let mut map = BTreeMap::new();
    for line in TIES.lines() {
        let (name, value) = line.split_once(' ').expect("`name value`");
        assert!(map.insert(name, value).is_none(), "{name} twice");
    }
    map
}

/// The number Lean emitted under `name`.
pub(crate) fn tie(name: &str) -> usize {
    ties()[name].parse().unwrap()
}

#[test]
fn lean_ties_match_rust() {
    let mut lean = ties();
    let take = |lean: &mut BTreeMap<_, &'static str>, name: &str| {
        lean.remove(name).unwrap_or_else(|| panic!("no {name}"))
    };
    let word = |lean: &mut BTreeMap<_, _>, name: &str| -> u64 { take(lean, name).parse().unwrap() };
    let checks: [(&str, u64); 11] = [
        ("format_word", dsig_binfield::transcript::FORMAT_WORD),
        ("descriptor_version", dsig_binfield::pcs::DESCRIPTOR_VERSION),
        ("dom_fp_vk", super::DOM_FP_VK),
        ("dom_fp_settled", super::DOM_FP_SETTLED),
        ("schema_fp_vp_bus", super::SCHEMA_FP_VP_BUS),
        ("fp_bank_tag", crate::sem_vm::pcs_advice::fp_pcs::BANK_TAG),
        ("domain_params", crate::sem_vm::DOMAIN_BINPCS_PARAMS.into()),
        ("domain_statement", dsig_field::keccak::DOMAIN_SEM_STATEMENT.into()),
        ("domain_duplex", dsig_field::keccak::DOMAIN_DUPLEX.into()),
        ("plan_uniform_rows", dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128 as u64),
        ("family_count", crate::sem_vm::HIDDEN_FAMILY_COUNT as u64),
    ];
    for (name, rust) in checks {
        assert_eq!(word(&mut lean, name), rust, "{name}");
    }

    let labels: [(&str, &[u8]); 5] = [
        ("protocol_zk", crate::sem_vm::PROTOCOL_ZK),
        ("zk_uniform_label", dsig_slab::zk::LABEL_PCS_MODE_UNIFORM),
        ("fold_group_label", crate::dag_pcd::FOLD_GROUP_LABEL),
        ("keccak_statement", dsig_slab::keccak::STATEMENT),
        ("keccak_in_place_statement", dsig_slab::keccak_in_place::STATEMENT),
    ];
    for (name, rust) in labels {
        assert_eq!(take(&mut lean, name).as_bytes(), rust, "{name}");
    }

    let tag = take(&mut lean, "pointer_link_shared_tag");
    assert_eq!(
        u64::from_le_bytes(tag.as_bytes().try_into().unwrap()),
        dsig_slab::pointer_link::SHARED_BATCH_WORD
    );

    // The security budget: QROM bits of the three profiles, the two profiles' ids and their
    // targets' transcript tags, and the round-by-round margin.
    use dsig_binfield::accounting::{EVERYDAY80, QROM148, QROM_RBR_MARGIN_BITS, STANDARD128};
    use dsig_binfield::{BinZkProfile, pcs::BinTarget};
    let budget: [(&str, u64); 8] = [
        ("budget_everyday_bits", EVERYDAY80.qrom_bits),
        ("budget_standard_bits", STANDARD128.qrom_bits),
        ("budget_qrom148_bits", QROM148.qrom_bits),
        ("qrom_rbr_margin_bits", QROM_RBR_MARGIN_BITS),
        ("profile_standard128", BinZkProfile::Standard128.id().into()),
        ("profile_qrom148", BinZkProfile::Qrom148.id().into()),
        ("target_tag_qrom128", BinTarget::Qrom128.transcript_tag().into()),
        ("target_tag_qrom148", BinTarget::Qrom148.transcript_tag().into()),
    ];
    for (name, rust) in budget {
        assert_eq!(word(&mut lean, name), rust, "{name}");
    }

    // Every hiding plan Rust opens a 2^22..2^40-bit child table with, under either profile the
    // fixed-point verifier admits, passes the plan bounds of `fp_child_plan_row`, and its
    // descriptor carries each field at the word the row reads. Smaller tables use the
    // small-table rows, whose children the recorder refuses.
    let mut plan = |name: &str| word(&mut lean, name) as usize;
    let (min_bits, max_bits) = (plan("plan_min_bit_vars"), plan("plan_max_bit_vars"));
    let (min_f0, max_folds) = (plan("plan_min_f0"), plan("plan_max_folds"));
    let (pad_bound, max_rate) = (plan("plan_pad_bits_bound"), plan("plan_max_log_inv_rate"));
    let (pad_slack, per_column) = (plan("plan_pad_slack"), plan("plan_per_column"));
    let (deg, need_base, need_per_f0) = (plan("plan_deg"), plan("plan_need_base"), plan("plan_need_per_f0"));
    let [d_version, d_bits, d_rate, d_queries, d_tag, d_pow, d_enc, d_offset, d_folds, d_header] = [
        "desc_version", "desc_bit_vars", "desc_log_inv_rate", "desc_queries", "desc_target_tag",
        "desc_pow_bits", "desc_encoding", "desc_domain_offset", "desc_folds", "desc_header_words",
    ]
    .map(&mut plan);
    let mut checked = 0;
    for profile in [BinZkProfile::Standard128, BinZkProfile::Qrom148] {
        let target = dsig_slab::zk::uniform_target(profile);
        for bits in 22.max(min_bits)..=max_bits {
            let Ok(params) = dsig_binfield::pcs::BinPcsParams::for_target(bits, target) else { continue };
            let Ok(p) = dsig_binfield::pcs::uniform::UniformPlan::from_params(params, dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128) else { continue };
            let q = p.params.queries;
            let f0 = p.f0();
            assert!(min_f0 <= f0 && f0 < p.params.word_vars, "{bits} {target:?}: f0 {f0}");
            let folds = p.params.fold_schedule.len();
            assert!((1..=max_folds).contains(&folds), "{bits} {target:?}: {folds} folds");
            assert!(p.pad_bits < pad_bound && p.pad_bits < p.row_bits(), "{bits} {target:?}");
            assert!(q + pad_slack <= 1 << p.pad_bits, "{bits} {target:?}: pad slack");
            assert!((1..=max_rate).contains(&p.params.log_inv_rate), "{bits} {target:?}: rate");
            let multiples = (need_base + need_per_f0 * f0).div_ceil(per_column);
            let (rust_deg, rust_multiples, _) = p.check_shape(1, q).expect("check_shape");
            assert_eq!((rust_deg, rust_multiples), (deg, multiples), "{bits} {target:?}");
            assert!(q + multiples + deg <= 1 << p.row_bits(), "{bits} {target:?}: columns");
            let d = p.params.descriptor_words();
            assert_eq!(d.len(), d_header + folds);
            assert_eq!(
                [d[d_version], d[d_bits], d[d_rate], d[d_queries], d[d_tag], d[d_pow]],
                [
                    dsig_binfield::pcs::DESCRIPTOR_VERSION,
                    bits as u64,
                    p.params.log_inv_rate as u64,
                    q as u64,
                    target.transcript_tag().into(),
                    p.params.pow_bits.into(),
                ]
            );
            assert!(d[d_enc] < 2, "{bits} {target:?}: encoding word {}", d[d_enc]);
            assert_eq!(d[d_offset], p.params.domain_offset);
            assert_eq!((d[d_folds], d[d_header]), (folds as u64, f0 as u64));
            checked += 1;
        }
    }
    assert!(checked > 0);

    // The statement as a child's transcript absorbs it: the byte count, then `statement_bytes`.
    let program = crate::sem_vm::SemVmProgram::from_lean_book_bytes(crate::sem_vm::RECURSIVE_TREE_SEMBOOK).unwrap();
    let stmt = crate::sem_vm::SemVmStatement {
        entry_region: 101,
        arg0: 102,
        arg1: 103,
        fuel_limit: 104,
        pre_root: [105, 106, 107, 108],
        ret0: 109,
        fuel_out: 110,
        outcome: crate::sem_vm::SemOutcome::Trap,
        settled_root: [111, 112, 113, 114],
        args: vec![],
        outs: vec![],
    };
    let shape = crate::sem_vm::SemTraceShape {
        region_lane_vars: vec![None; program.regions().len()],
        arena: None,
        hash_log_instances: None,
        intmul_log_n: None,
        outerlab_pad: false,
        tiles: None,
    };
    let bytes = program.statement_bytes(&stmt, &shape);
    let words: Vec<u64> = std::iter::once(bytes.len() as u64)
        .chain(bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())))
        .collect();
    let mut at = |name: &str| word(&mut lean, name) as usize;
    let (book, entry, pre) = (at("stmt_book_word"), at("stmt_entry_word"), at("stmt_pre_word"));
    let (outcome, settled, header) = (at("stmt_outcome_word"), at("stmt_settled_word"), at("stmt_header_words"));
    let digest: Vec<u64> =
        program.book_digest().chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(&words[book..book + digest.len()], &digest[..]);
    assert_eq!(&words[entry..entry + 3], &[101, 102, 103]);
    assert_eq!(&words[pre..pre + 4], &[105, 106, 107, 108]);
    assert_eq!(words[outcome], 2);
    assert_eq!(&words[settled..settled + 4], &[111, 112, 113, 114]);
    assert!(header <= words.len() && header == settled + 4);

    // The entry run, from Rust's WordAndCo on both plain Lean-emitted entry circuits.
    let segment = take(&mut lean, "entry_segment");
    let (segment_vars, outer, sends, products) = (
        word(&mut lean, "entry_segment_vars") as usize,
        word(&mut lean, "entry_outer_rounds") as usize,
        word(&mut lean, "entry_sends") as usize,
        word(&mut lean, "entry_products") as usize,
    );
    for artifact in [
        crate::sem_vm::ENTRY_ARENAHASH_PLAIN_SEMENTRY,
        crate::sem_vm::ENTRY_RETWORD_PLAIN_SEMENTRY,
    ] {
        // SVE1 header, then the sized WPRG.
        assert_eq!(&artifact[..4], b"SVE1");
        let end = 14 + u32::from_le_bytes(artifact[10..14].try_into().unwrap()) as usize;
        let sys = WordSystem::from_lean_wprg_bytes(&artifact[14..end]).unwrap();
        assert_eq!(WordAndCo::segment_vars(&sys), segment_vars);
        // The outer sum-check is of the rows with a product.
        assert_eq!(6 + sys.split_linear().0.transparent_row_vars(), outer);
        let layout = Layout::new(&[(segment, WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::bound(&layout, segment, &sys).unwrap();
        let shape = co.hidden_shape(&layout);
        assert_eq!((shape.sends, shape.products), (sends, products));
    }
    // fp_bank's differential reads the native run's words at the offsets FpBank.entryRun gives
    // (the segment value and the challenges after the run), so it holds this count.
    take(&mut lean, "entry_run_words");

    assert!(lean.is_empty(), "Lean ties without a Rust check: {lean:?}");
}
