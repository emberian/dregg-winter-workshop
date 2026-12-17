//! Typed paid inference RPC over an authenticated iroh connection.
//! The SDK codecs own signed offer, reservation and payment bytes.
use irpc::{
    channel::{mpsc, oneshot},
    rpc_requests,
};
use serde::{Deserialize, Serialize};

pub const ALPN: &[u8] = b"/dreggference/market/2";
pub const PROOF_CHUNK_BYTES: usize = 128 * 1024;

/// Send nonempty chunks, then exactly one End with the full proof length and
/// SHA-256 digest. The buyer checks both, then EOF, before inference replay.
#[derive(Serialize, Deserialize)]
pub enum ProofPart {
    Chunk(Vec<u8>),
    End { len: u64, digest: [u8; 32] },
}

pub fn proof_chunks(proof: &[u8]) -> std::slice::Chunks<'_, u8> {
    proof.chunks(PROOF_CHUNK_BYTES)
}

/// Check peer chunks before adding them to a separately bounded response.
pub fn check_chunk(chunk: &[u8]) -> Result<(), String> {
    if !(1..=PROOF_CHUNK_BYTES).contains(&chunk.len()) {
        return Err("invalid proof chunk length".into());
    }
    Ok(())
}

/// Busy means the dispatcher never took the request. A signed decision,
/// a malformed request and an unavailable funded slot are not transport races.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AdmissionError {
    Busy,
    Declined,
}

#[derive(Serialize, Deserialize)]
pub struct Quote {
    pub request: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Reserve {
    pub reservation: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Identify {
    pub reservation: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Activate {
    pub pin: [u8; 32],
    pub index: u64,
    pub secret: [u8; 32],
    pub salt: [u8; 24],
    pub challenge: Vec<u8>,
    /// On a Pool5 ledger on chain, the buyer's grant of the funded channel
    /// (`inference_funding::wallet::Grant`, JSON): its opening, from which the
    /// operator admits the lease by reading the pool. Empty on an ordered
    /// local ledger, whose funding peer holds the opening's snapshot.
    pub grant: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Activation {
    pub signature: Vec<u8>,
    pub nonce: [u8; 32],
}

#[derive(Serialize, Deserialize)]
pub struct Begin {
    pub proof: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Prompt {
    pub tokens: Vec<u32>,
    pub temperature: u32,
    /// Serve the order as an open run ([`OpenRun`]); `None` for ordinary signed replay.
    pub open: Option<OpenRun>,
}

/// An open run: the buyer fixes the lease every receipt names and both draw nonces of every
/// step, so the worker chooses nothing. A buyer agent sends one under its spending grant: the
/// operator admits the purchase (`market_authority::PurchaseBook::admit`) with `order` =
/// the SHA-256 of `lease` and the reservation, and the reservation's amount.
#[derive(Clone, Serialize, Deserialize)]
pub struct OpenRun {
    pub lease: [u8; 32],
    /// `(client, server)` nonces of each step.
    pub draws: Vec<([u8; 32], [u8; 32])>,
    /// The buyer's spending grant to the agent (`dregg_authmesh::GrantRecord` bytes).
    pub grant: Vec<u8>,
    /// The pin of the buyer's principal, as the buyer's name resolves it.
    pub buyer: [u8; 32],
    /// The agent's ML-DSA-44 public key.
    pub agent: Vec<u8>,
    /// The agent's tag on its presentation of the grant for this purchase.
    pub tag: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Authenticate {
    pub challenge: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Offer {
    pub slot: u64,
}

#[derive(Serialize, Deserialize)]
pub struct Prove {
    pub nonce: [u8; 32],
    pub slot: u64,
}

#[derive(Serialize, Deserialize)]
pub struct History {}

#[derive(Serialize, Deserialize)]
pub struct Tip {
    pub leaf: [u8; 32],
    pub index: u64,
    pub voucher: Vec<u8>,
    pub tokens: Vec<u32>,
}

#[derive(Serialize, Deserialize)]
pub struct Pay {
    pub frame: Vec<u8>,
    pub tick: u32,
    pub digest: [u8; 32],
}

#[derive(Serialize, Deserialize)]
pub struct Finish {}

// irpc requires Debug even for nested private messages. Log operation names only.
macro_rules! private_debug {
    ($($name:ident),+ $(,)?) => {
        $(impl std::fmt::Debug for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(stringify!($name))
            }
        })+
    };
}
private_debug!(
    ProofPart,
    Quote,
    Reserve,
    Identify,
    Activate,
    Activation,
    Begin,
    Prompt,
    OpenRun,
    Authenticate,
    Offer,
    Prove,
    History,
    Tip,
    Pay,
    Finish
);

#[rpc_requests(message = MarketMessage)]
#[derive(Serialize, Deserialize, Debug)]
pub enum MarketProtocol {
    #[rpc(tx=oneshot::Sender<Result<Vec<u8>, AdmissionError>>)]
    Quote(Quote),
    #[rpc(tx=oneshot::Sender<Result<Vec<u8>, AdmissionError>>)]
    Reserve(Reserve),
    #[rpc(tx=oneshot::Sender<Result<Vec<u8>, String>>)]
    Identify(Identify),
    #[rpc(tx=oneshot::Sender<Result<Activation, String>>)]
    Activate(Activate),
    #[rpc(tx=oneshot::Sender<Result<(), String>>)]
    Begin(Begin),
    #[rpc(tx=oneshot::Sender<Result<(), String>>)]
    Prompt(Prompt),
    #[rpc(tx=oneshot::Sender<Result<Vec<u8>, String>>)]
    Authenticate(Authenticate),
    #[rpc(tx=oneshot::Sender<Result<[u8;32], String>>)]
    Offer(Offer),
    #[rpc(tx=mpsc::Sender<Result<ProofPart, String>>)]
    Prove(Prove),
    #[rpc(tx=oneshot::Sender<Result<Tip, String>>)]
    History(History),
    #[rpc(tx=oneshot::Sender<Result<bool, String>>)]
    Pay(Pay),
    #[rpc(tx=oneshot::Sender<Result<(), String>>)]
    Finish(Finish),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_chunks_reject_empty_or_oversized_messages() {
        let proof = vec![77; 2 * PROOF_CHUNK_BYTES + 1];
        let chunks: Vec<_> = proof_chunks(&proof).collect();
        assert_eq!(chunks.len(), 3);
        for chunk in &chunks {
            check_chunk(chunk).unwrap();
        }
        assert_eq!(chunks.concat(), proof);
        assert!(check_chunk(&[]).is_err());
        assert!(check_chunk(&proof[..PROOF_CHUNK_BYTES + 1]).is_err());
    }

    #[test]
    fn protocol_debug_does_not_disclose_openings_or_tokens() {
        let a = MarketProtocol::Activate(Activate {
            pin: [145; 32],
            index: 145,
            secret: [145; 32],
            salt: [145; 24],
            challenge: vec![145; 40],
            grant: b"145".to_vec(),
        });
        let p = MarketProtocol::Prompt(Prompt {
            tokens: vec![145],
            temperature: 145,
            open: None,
        });
        for request in [a, p] {
            assert!(!format!("{request:?}").contains("145"));
        }
        assert!(!format!("{:?}", ProofPart::Chunk(vec![145])).contains("145"));
    }
}
