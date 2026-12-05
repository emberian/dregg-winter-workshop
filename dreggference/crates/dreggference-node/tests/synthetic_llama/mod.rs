//! A two-layer Llama model directory with seeded random weights and a byte-level tokenizer:
//! the whole chat pipeline on matrices small enough to run in minutes.
#![allow(dead_code)]

use std::path::Path;

use dreggference_node::enclave_quorum::seeded_words;

const HIDDEN: usize = 64;
const INTERMEDIATE: usize = 128;
const HEADS: usize = 4;
const KV_HEADS: usize = 2;
const LAYERS: usize = 2;

/// The GPT-2 byte alphabet, in byte order.
fn byte_chars() -> Vec<char> {
    let printable = |b: u8| (b'!'..=b'~').contains(&b) || (0xa1..=0xac).contains(&b) || b >= 0xae;
    let mut next = 0u32;
    (0..=255u8)
        .map(|b| {
            if printable(b) {
                b as char
            } else {
                next += 1;
                char::from_u32(255 + next).unwrap()
            }
        })
        .collect()
}

pub fn write(dir: &Path) {
    let chars = byte_chars();
    // Whole phrases of the chat template are single tokens, which keeps prompts short.
    let added = [
        "<|im_start|>",
        "<|im_end|>",
        "You are a helpful AI assistant named SmolLM, trained by Hugging Face",
        "system\n",
        "user\n",
        "assistant\n",
    ];
    let vocab_size = 256 + added.len();
    let vocab: serde_json::Map<String, serde_json::Value> =
        chars.iter().enumerate().map(|(i, c)| (c.to_string(), serde_json::json!(i))).collect();
    let tokenizer = serde_json::json!({
        "model": { "type": "BPE", "vocab": vocab, "merges": [] },
        "added_tokens": added
            .iter()
            .enumerate()
            .map(|(i, s)| serde_json::json!({ "id": 256 + i, "content": s, "special": true }))
            .collect::<Vec<_>>(),
    });
    let config = serde_json::json!({
        "hidden_size": HIDDEN, "intermediate_size": INTERMEDIATE, "num_hidden_layers": LAYERS,
        "num_attention_heads": HEADS, "num_key_value_heads": KV_HEADS, "vocab_size": vocab_size,
        "rope_theta": 10000.0, "rms_norm_eps": 1e-5, "tie_word_embeddings": true,
    });
    let kv = KV_HEADS * HIDDEN / HEADS;
    let mut tensors: Vec<(String, Vec<usize>)> = vec![
        ("model.embed_tokens.weight".into(), vec![vocab_size, HIDDEN]),
        ("model.norm.weight".into(), vec![HIDDEN]),
    ];
    for l in 0..LAYERS {
        let p = format!("model.layers.{l}");
        tensors.push((format!("{p}.input_layernorm.weight"), vec![HIDDEN]));
        tensors.push((format!("{p}.post_attention_layernorm.weight"), vec![HIDDEN]));
        for (name, out, inp) in [("q", HIDDEN, HIDDEN), ("k", kv, HIDDEN), ("v", kv, HIDDEN), ("o", HIDDEN, HIDDEN)] {
            tensors.push((format!("{p}.self_attn.{name}_proj.weight"), vec![out, inp]));
        }
        for (name, out, inp) in [("gate", INTERMEDIATE, HIDDEN), ("up", INTERMEDIATE, HIDDEN), ("down", HIDDEN, INTERMEDIATE)] {
            tensors.push((format!("{p}.mlp.{name}_proj.weight"), vec![out, inp]));
        }
    }
    let mut words = seeded_words(b"synthetic llama");
    let mut header = serde_json::Map::new();
    let mut body = Vec::new();
    for (name, shape) in tensors {
        let start = body.len();
        let norm = name.contains("norm");
        for _ in 0..shape.iter().product::<usize>() {
            let v = if norm { 1.0f32 } else { ((words() % 2001) as f32 - 1000.0) / 4000.0 };
            body.extend_from_slice(&v.to_le_bytes());
        }
        header.insert(name, serde_json::json!({ "dtype": "F32", "shape": shape, "data_offsets": [start, body.len()] }));
    }
    let header = serde_json::to_vec(&header).unwrap();
    let mut model = (header.len() as u64).to_le_bytes().to_vec();
    model.extend_from_slice(&header);
    model.extend_from_slice(&body);
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join("config.json"), config.to_string()).unwrap();
    std::fs::write(dir.join("tokenizer.json"), tokenizer.to_string()).unwrap();
    std::fs::write(dir.join("model.safetensors"), model).unwrap();
}
