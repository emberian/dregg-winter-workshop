//! Both endpoints select the same local GGUF. A supplied path must never
//! quietly switch to the synthetic fixture, even after worker restart.
use dreggference_node::bonsai_engine::{BonsaiGgufModel, synth_bonsai_model};
use dreggference_wire::receipt::sha256;
use std::{env, fs, path::PathBuf};

pub const PATH: &str = "DREGG_BONSAI_2B_GGUF";
const SHA256: &str = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa";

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
    let fixed = fs::metadata(&path).map_err(super::err)?;
    if !fixed.is_file()
        || fixed.len() != 429_183_456
        || super::hex(&sha256(&[&fs::read(&path).map_err(super::err)?])) != SHA256
    {
        return Err(format!(
            "Expected Ternary-Bonsai-2-2B-PTQ1_0.gguf SHA-256 {SHA256}"
        ));
    }
    let model = BonsaiGgufModel::load(&path, true).map_err(super::err)?;
    if model.layers.len() != 24 || model.config.hidden_size != 2048 {
        return Err("Unexpected Bonsai 2B shape".into());
    }
    if model.decode_tokens_lossy(prompt()).as_deref() != Some("The capital of France is") {
        return Err("Unexpected Bonsai tokenizer".into());
    }
    Ok(model)
}

#[test]
#[ignore = "requires DREGG_BONSAI_2B_GGUF"]
fn pinned_2b_greedy_reference() {
    use dreggference_node::bonsai_engine::{ClearFp32Backend, generate_greedy};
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
