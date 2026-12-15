//! Fixed-size spend memo for the EVM vault: every shielded action carries the same
//! [`UNIFORM_MEMO_LEN`] bytes, whatever it does.
//!
//! A vault spend (`spendPrivate`) creates three output notes. Its memo is one `DRGDISC2`
//! `ML-KEM-1024` discovery envelope per output, in output order, each exactly one `512 B` bucket
//! (`NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES = 2,126 B`):
//!
//! ```text
//! "DRGUMEM1" (8) || envelope(cm_out[0]) || envelope(cm_out[1]) || envelope(cm_out[2])
//! ```
//!
//! `UNIFORM_MEMO_LEN = 8 + 3 * 2,126 = 6,386 B`. The clear header is a constant; what the action
//! is ([`MemoKind`]: transfer, pending note, withdrawal, yield conversion) is inside the encrypted
//! plaintext. A transfer seals to the recipient, the sender (change) and the relayer (fee note);
//! a withdrawal seals its change to the sender and the two unused outputs to the sender as well, so
//! a transfer and a withdrawal memo are the same length and the same shape. The proof binds
//! `memoHash = keccak256(uniform memo)` through the vault statement (`SpendParams.memoHash`).
//!
//! Envelope plaintext (`192 B`, one bucket):
//! `"DRGPM5K\x01" || pool_scope (32) || kind (1) || note preimage (143, DRGPN5K layout) || reserved (8)`.

use dreggference_wire::pool5_joinsplit_evm::{evm_note_preimage, EvmNote, EVM_NOTE_PREIMAGE_LEN};
use dsig_solana_wire::keccak::host_keccak256;
use dsig_realcrypto::mlkem1024::EK_BYTES as MLKEM1024_EK_BYTES;
use panzk_passkey::prf_custody::{
    seal_note_discovery_with_host_entropy, FaceIdPrfCustody, NoteDiscoveryEnvelope,
};
use zeroize::Zeroizing;

/// Constant clear header of a uniform memo.
pub const UNIFORM_MEMO_MAGIC: &[u8; 8] = b"DRGUMEM1";
/// Envelopes per memo: one per vault spend output.
pub const UNIFORM_MEMO_SLOTS: usize = 3;
/// One `DRGDISC2` envelope of a single `512 B` bucket.
pub const UNIFORM_MEMO_ENVELOPE_LEN: usize = NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES;
/// Byte length of every vault spend memo.
pub const UNIFORM_MEMO_LEN: usize = 8 + UNIFORM_MEMO_SLOTS * UNIFORM_MEMO_ENVELOPE_LEN;

const _: () = assert!(UNIFORM_MEMO_ENVELOPE_LEN == 2_126);
const _: () = assert!(UNIFORM_MEMO_LEN == 6_386);

/// Plaintext magic of an EVM vault note discovery payload.
pub const EVM_MEMO_PLAINTEXT_MAGIC: &[u8; 8] = b"DRGPM5K\x01";
/// Envelope plaintext length.
pub const EVM_MEMO_PLAINTEXT_LEN: usize = 8 + 32 + 1 + EVM_NOTE_PREIMAGE_LEN + 8;

const _: () = assert!(EVM_MEMO_PLAINTEXT_LEN == 192);

/// What a spend does; sealed inside every envelope, never in the clear.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum MemoKind {
    Transfer = 1,
    Pending = 2,
    Withdrawal = 3,
    YieldConversion = 4,
}

impl MemoKind {
    pub fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Self::Transfer),
            2 => Some(Self::Pending),
            3 => Some(Self::Withdrawal),
            4 => Some(Self::YieldConversion),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniformMemoError {
    /// An envelope is not one `DRGDISC2` bucket (`2,126 B`) or does not parse.
    Envelope,
    /// The memo is not `UNIFORM_MEMO_LEN` bytes with the constant header.
    Framing,
    /// Sealing or opening failed.
    Crypto(String),
    /// A decrypted payload is not an EVM vault note payload.
    Plaintext,
}

/// Who can open one output's envelope.
#[derive(Clone, Copy)]
pub struct MemoRecipient<'a> {
    pub ek_1024: &'a [u8; MLKEM1024_EK_BYTES],
    pub dir_id: &'a [u8; 32],
}

/// The sealed plaintext of one output.
pub fn evm_memo_plaintext(pool_scope: &[u8; 32], kind: MemoKind, note: &EvmNote) -> Zeroizing<[u8; EVM_MEMO_PLAINTEXT_LEN]> {
    let mut pt = Zeroizing::new([0u8; EVM_MEMO_PLAINTEXT_LEN]);
    pt[0..8].copy_from_slice(EVM_MEMO_PLAINTEXT_MAGIC);
    pt[8..40].copy_from_slice(pool_scope);
    pt[40] = kind as u8;
    pt[41..41 + EVM_NOTE_PREIMAGE_LEN].copy_from_slice(&evm_note_preimage(
        &note.asset,
        note.amount,
        &note.owner_root,
        &note.app_tag,
        &note.salt,
    ));
    pt
}

/// Frame three single-bucket envelopes into a uniform memo.
pub fn encode_uniform_memo(envelopes: [&[u8]; UNIFORM_MEMO_SLOTS]) -> Result<Vec<u8>, UniformMemoError> {
    let mut out = Vec::with_capacity(UNIFORM_MEMO_LEN);
    out.extend_from_slice(UNIFORM_MEMO_MAGIC);
    for env in envelopes {
        if env.len() != UNIFORM_MEMO_ENVELOPE_LEN || NoteDiscoveryEnvelope::decode(env).is_err() {
            return Err(UniformMemoError::Envelope);
        }
        out.extend_from_slice(env);
    }
    debug_assert_eq!(out.len(), UNIFORM_MEMO_LEN);
    Ok(out)
}

/// Split a uniform memo into its three envelopes.
pub fn decode_uniform_memo(memo: &[u8]) -> Result<[NoteDiscoveryEnvelope; UNIFORM_MEMO_SLOTS], UniformMemoError> {
    if memo.len() != UNIFORM_MEMO_LEN || &memo[0..8] != UNIFORM_MEMO_MAGIC {
        return Err(UniformMemoError::Framing);
    }
    let env = |k: usize| {
        let at = 8 + k * UNIFORM_MEMO_ENVELOPE_LEN;
        NoteDiscoveryEnvelope::decode(&memo[at..at + UNIFORM_MEMO_ENVELOPE_LEN]).map_err(|_| UniformMemoError::Envelope)
    };
    Ok([env(0)?, env(1)?, env(2)?])
}

/// `SpendParams.memoHash`: `keccak256` of the memo bytes.
pub fn uniform_memo_hash(memo: &[u8]) -> [u8; 32] {
    host_keccak256(memo)
}

/// Seal the memo of a vault spend: output `k` to `recipients[k]`, all under `kind`. `entropy[k]`
/// (non-zero) is mixed with the OS CSPRNG for the `k`-th encapsulation.
pub fn seal_evm_spend_memo(
    pool_scope: &[u8; 32],
    kind: MemoKind,
    outputs: &[EvmNote; UNIFORM_MEMO_SLOTS],
    recipients: [MemoRecipient<'_>; UNIFORM_MEMO_SLOTS],
    entropy: &[[u8; 32]; UNIFORM_MEMO_SLOTS],
) -> Result<Vec<u8>, UniformMemoError> {
    let mut sealed: Vec<Vec<u8>> = Vec::with_capacity(UNIFORM_MEMO_SLOTS);
    for k in 0..UNIFORM_MEMO_SLOTS {
        let pt = evm_memo_plaintext(pool_scope, kind, &outputs[k]);
        let env = seal_note_discovery_with_host_entropy(recipients[k].ek_1024, recipients[k].dir_id, &pt[..], &entropy[k])
            .map_err(|e| UniformMemoError::Crypto(format!("{e:?}")))?;
        sealed.push(env.encode().map_err(|e| UniformMemoError::Crypto(format!("{e:?}")))?);
    }
    encode_uniform_memo([&sealed[0], &sealed[1], &sealed[2]])
}

/// An output a wallet opened from a memo.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedMemoNote {
    pub slot: usize,
    pub kind: MemoKind,
    pub pool_scope: [u8; 32],
    pub preimage: [u8; EVM_NOTE_PREIMAGE_LEN],
}

/// Try every envelope of `memo` with `custody`'s decapsulation key; return those it opens.
pub fn open_uniform_memo(custody: &FaceIdPrfCustody, memo: &[u8]) -> Result<Vec<OpenedMemoNote>, UniformMemoError> {
    let mut out = Vec::new();
    for (slot, env) in decode_uniform_memo(memo)?.iter().enumerate() {
        let Ok(pt) = custody.open_note_discovery(env) else { continue };
        if pt.len() != EVM_MEMO_PLAINTEXT_LEN || &pt[0..8] != EVM_MEMO_PLAINTEXT_MAGIC {
            return Err(UniformMemoError::Plaintext);
        }
        let kind = MemoKind::from_byte(pt[40]).ok_or(UniformMemoError::Plaintext)?;
        out.push(OpenedMemoNote {
            slot,
            kind,
            pool_scope: pt[8..40].try_into().unwrap(),
            preimage: pt[41..41 + EVM_NOTE_PREIMAGE_LEN].try_into().unwrap(),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_joinsplit_evm::{address_word, evm_pool_scope};

    fn custody(seed: u8) -> FaceIdPrfCustody {
        FaceIdPrfCustody::from_prf_secret([seed; 32]).unwrap()
    }

    fn notes(owner: [u8; 32]) -> [EvmNote; 3] {
        let usdc = address_word(&[0xA0; 20]);
        [
            EvmNote::standard(usdc, 900_000, [0xB0; 32], [1; 24]),
            EvmNote::standard(usdc, 95_000, owner, [2; 24]),
            EvmNote::standard(usdc, 5_000, [0xC0; 32], [3; 24]),
        ]
    }

    #[test]
    fn transfer_and_withdrawal_memos_have_the_same_length_and_open_for_their_owners() {
        let scope = evm_pool_scope(1, &[0x77; 20], &[0x01; 32]);
        let (sender, recipient, relayer) = (custody(0x11), custody(0x22), custody(0x33));
        let (s_ek, s_dir) = (*sender.mlkem1024_encapsulation_key(), sender.dir_id());
        let (r_ek, r_dir) = (*recipient.mlkem1024_encapsulation_key(), recipient.dir_id());
        let (f_ek, f_dir) = (*relayer.mlkem1024_encapsulation_key(), relayer.dir_id());
        let s = MemoRecipient { ek_1024: &s_ek, dir_id: &s_dir };
        let r = MemoRecipient { ek_1024: &r_ek, dir_id: &r_dir };
        let f = MemoRecipient { ek_1024: &f_ek, dir_id: &f_dir };
        let ent = [[7u8; 32], [8u8; 32], [9u8; 32]];

        let transfer = seal_evm_spend_memo(&scope, MemoKind::Transfer, &notes([0x5A; 32]), [r, s, f], &ent).unwrap();
        let withdrawal = seal_evm_spend_memo(&scope, MemoKind::Withdrawal, &notes([0x5A; 32]), [s, s, s], &ent).unwrap();
        let pending = seal_evm_spend_memo(&scope, MemoKind::Pending, &notes([0x5A; 32]), [r, s, f], &ent).unwrap();
        let yield_conv = seal_evm_spend_memo(&scope, MemoKind::YieldConversion, &notes([0x5A; 32]), [s, s, f], &ent).unwrap();
        for m in [&transfer, &withdrawal, &pending, &yield_conv] {
            assert_eq!(m.len(), UNIFORM_MEMO_LEN);
            assert_eq!(&m[0..8], UNIFORM_MEMO_MAGIC);
        }

        let got = open_uniform_memo(&recipient, &transfer).unwrap();
        assert_eq!(got.len(), 1);
        assert_eq!((got[0].slot, got[0].kind, got[0].pool_scope), (0, MemoKind::Transfer, scope));
        let n0 = notes([0x5A; 32])[0];
        assert_eq!(got[0].preimage, evm_note_preimage(&n0.asset, n0.amount, &n0.owner_root, &n0.app_tag, &n0.salt));
        let fee = open_uniform_memo(&relayer, &transfer).unwrap();
        assert_eq!(fee.iter().map(|n| n.slot).collect::<Vec<_>>(), vec![2]);
        let own = open_uniform_memo(&sender, &withdrawal).unwrap();
        assert_eq!(own.iter().map(|n| n.slot).collect::<Vec<_>>(), vec![0, 1, 2]);
        assert!(own.iter().all(|n| n.kind == MemoKind::Withdrawal));
        assert!(open_uniform_memo(&recipient, &withdrawal).unwrap().is_empty());
    }

    #[test]
    fn memo_hash_binds_every_byte_and_framing_is_strict() {
        let scope = [0x42; 32];
        let c = custody(0x44);
        let (ek, dir) = (*c.mlkem1024_encapsulation_key(), c.dir_id());
        let r = MemoRecipient { ek_1024: &ek, dir_id: &dir };
        let memo = seal_evm_spend_memo(&scope, MemoKind::Transfer, &notes([0x5A; 32]), [r, r, r], &[[1; 32], [2; 32], [3; 32]]).unwrap();
        let h = uniform_memo_hash(&memo);
        for at in [0usize, 8, 8 + UNIFORM_MEMO_ENVELOPE_LEN, UNIFORM_MEMO_LEN - 1] {
            let mut bad = memo.clone();
            bad[at] ^= 1;
            assert_ne!(uniform_memo_hash(&bad), h, "byte {at}");
        }
        assert_eq!(decode_uniform_memo(&memo[..UNIFORM_MEMO_LEN - 1]).err(), Some(UniformMemoError::Framing));
        let mut long = memo.clone();
        long.push(0);
        assert_eq!(decode_uniform_memo(&long).err(), Some(UniformMemoError::Framing));
        // A two-bucket envelope cannot be framed.
        let big = seal_note_discovery_with_host_entropy(&ek, &dir, &[0u8; 600], &[5; 32]).unwrap().encode().unwrap();
        assert_eq!(big.len(), UNIFORM_MEMO_ENVELOPE_LEN + 512);
        let one = &memo[8..8 + UNIFORM_MEMO_ENVELOPE_LEN];
        assert_eq!(encode_uniform_memo([one, one, &big]).err(), Some(UniformMemoError::Envelope));
    }
}
