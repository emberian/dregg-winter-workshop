//! Dragon's Breath condenser: tensor programs, TEE triad, dead-drop PIR, tiny-LLM runner.
pub mod program;
pub mod tee_triad;
pub mod dead_drop;
pub mod tiny_llm;
pub mod gguf;
pub mod backend;
pub mod hypergraph_bridge;
pub mod sparse_moe;
#[cfg(not(target_arch = "wasm32"))]
pub mod net_pool;
pub mod spec_verify;
#[cfg(not(target_arch = "wasm32"))]
pub mod wire;
#[cfg(not(target_arch = "wasm32"))]
pub mod condenser_net;
#[cfg(not(target_arch = "wasm32"))]
pub mod dead_drop_net;
