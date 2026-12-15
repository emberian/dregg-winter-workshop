//! Both endpoints select the same local GGUF. A supplied path must never
//! quietly switch to the synthetic fixture, even after worker restart.
use dreggference_node::bonsai_engine::{synth_bonsai_model, BonsaiGgufModel};
use dreggference_node::paid_service::PaidModel;
use std::{env, path::PathBuf};

pub const PATH: &str = "DREGG_BONSAI_2B_GGUF";
pub use dreggference_node::paid_service::REGISTERED;

pub fn real() -> bool {
    env::var_os(PATH).is_some()
}

pub fn prompt() -> &'static [u32] {
    if real() {
        &[760, 6511, 314, 9338, 369] // The capital of France is
    } else {
        &[3, 4, 5, 6, 7, 8, 9]
    }
}

pub fn load() -> Result<BonsaiGgufModel, String> {
    let Some(path) = env::var_os(PATH).map(PathBuf::from) else {
        return Ok(synth_bonsai_model(false, &mut 0x57A9_1ED1));
    };
    let model = PaidModel::load(&path)?.into_weights();
    if model.decode_tokens_lossy(prompt()).as_deref() != Some("The capital of France is") {
        return Err("Unexpected Bonsai tokenizer".into());
    }
    Ok(model)
}

#[test]
#[ignore = "requires DREGG_BONSAI_2B_GGUF"]
fn pinned_2b_greedy_reference() {
    use dreggference_node::bonsai_engine::{generate_greedy, ClearFp32Backend};
    assert!(real(), "set {PATH}");
    let weights = load().unwrap();
    let result = generate_greedy(
        &weights,
        &mut ClearFp32Backend::default(),
        prompt(),
        4,
        &super::config(),
        true,
        None,
    )
    .unwrap();
    eprintln!(
        "FP32 reference only: {:?} {:?}",
        result.generated_tokens, result.text
    );
    assert_eq!(result.generated_tokens, [11751, 13, 198, 760]);
    assert_eq!(
        result.text.as_deref(),
        Some("The capital of France is Paris.\nThe")
    );
}
