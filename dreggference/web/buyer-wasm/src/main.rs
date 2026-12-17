//! Browser guest for the funded, pinned Bonsai R1 client. The producer and
//! consumer of lease bytes are separate from the DPW transport.
#![allow(dead_code, unused_imports)]
mod custody;
#[path = "../gpu/mod.rs"]
mod gpu;
mod stream;
use crate::dpw_packed_gpu::private_replay;
use custody::{save_query, save_reply};
#[path = "../../../crates/dreggference-node/examples/conditional/private_resume.rs"]
mod private_resume;

macro_rules! native {
    ($($name:ident),* $(,)?) => {
        $(mod $name {
            include!(concat!(env!("OUT_DIR"), "/", stringify!($name), ".rs"));
        })*
    };
}
native!(
    bonsai_engine,
    gguf_import,
    paid_service,
    inference,
    verifiable_math,
    dsketch,
    channel,
    http_node,
    worker_ed448,
    verified_receipt,
    row_bucket,
    slot_clock,
    dpw_packed_gpu,
);
include!(concat!(env!("OUT_DIR"), "/buyer.rs"));

#[cfg(test)]
mod r1;
