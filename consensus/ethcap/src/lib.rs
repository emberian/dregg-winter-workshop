//! Record one Ethereum mainnet block with everything needed to re-execute it offline, and
//! re-verify such a recording without the network. See [`recording`] for the files.

pub mod block;
pub mod capture;
pub mod recording;
pub mod rlp;
pub mod rpc;
pub mod trie;
