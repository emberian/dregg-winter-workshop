//! The constants the Lean fixed-point verifier books check a child against, held to the Rust
//! that writes the child. Lean `FixedPointSemVmVerifier.rustTies` emits them beside the book
//! (`fixed_point_semvm_verifier.ties`, `name value` lines); each is compared here with the Rust
//! constant or computation it stands for. `panzk/docs/WORKLOADS.md` lists them.

use std::collections::BTreeMap;

use dsig_slab::word_ops::{WordAndCo, WordSystem};
use dsig_slab::Layout;
use dsig_slab::hidden::Coprocessor;

const TIES: &str = include_str!("../artifacts/sem_vm/fixed_point_semvm_verifier.ties");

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

    let labels: [(&str, &[u8]); 3] = [
        ("protocol_zk", crate::sem_vm::PROTOCOL_ZK),
        ("zk_uniform_label", dsig_slab::zk::LABEL_PCS_MODE_UNIFORM),
        ("fold_group_label", crate::dag_pcd::FOLD_GROUP_LABEL),
    ];
    for (name, rust) in labels {
        assert_eq!(take(&mut lean, name).as_bytes(), rust, "{name}");
    }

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
        assert_eq!(6 + sys.transparent_row_vars(), outer);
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
