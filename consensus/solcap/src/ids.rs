//! Addresses the capture needs by name, and program-derived addresses.

use sha2::{Digest, Sha256};

pub type Key = [u8; 32];

pub fn b58(s: &str) -> Key {
    let v = bs58::decode(s).into_vec().expect("a base58 address");
    v.try_into().expect("a 32-byte address")
}

pub fn show(k: &Key) -> String {
    bs58::encode(k).into_string()
}

/// The sysvars Firedancer's block dump includes (`fd_dump_sysvar_ids`).
pub const SYSVARS: [&str; 11] = [
    "SysvarRecentB1ockHashes11111111111111111111",
    "SysvarC1ock11111111111111111111111111111111",
    "SysvarS1otHistory11111111111111111111111111",
    "SysvarS1otHashes111111111111111111111111111",
    "SysvarEpochSchedu1e111111111111111111111111",
    "SysvarEpochRewards1111111111111111111111111",
    "SysvarFees111111111111111111111111111111111",
    "SysvarRent111111111111111111111111111111111",
    "SysvarStakeHistory1111111111111111111111111",
    "SysvarLastRestartS1ot1111111111111111111111",
    "Sysvar1nstructions1111111111111111111111111",
];

/// The builtin programs Firedancer's block dump includes (`fd_dump_builtin_ids`), and the
/// incinerator, whose balance every block burns.
pub const BUILTINS: [&str; 13] = [
    "11111111111111111111111111111111",
    "Vote111111111111111111111111111111111111111",
    "Stake11111111111111111111111111111111111111",
    "LoaderV411111111111111111111111111111111111",
    "BPFLoader1111111111111111111111111111111111",
    "BPFLoader2111111111111111111111111111111111",
    "BPFLoaderUpgradeab1e11111111111111111111111",
    "ComputeBudget111111111111111111111111111111",
    "KeccakSecp256k11111111111111111111111111111",
    "Secp256r1SigVerify1111111111111111111111111",
    "ZkE1Gama1Proof11111111111111111111111111111",
    "Ed25519SigVerify111111111111111111111111111",
    "1nc1nerator11111111111111111111111111111111",
];

/// The program loaders, which own every program and program-data account.
pub const LOADERS: [&str; 4] = [
    "BPFLoader1111111111111111111111111111111111",
    "BPFLoader2111111111111111111111111111111111",
    "BPFLoaderUpgradeab1e11111111111111111111111",
    "LoaderV411111111111111111111111111111111111",
];

pub const FEATURE_PROGRAM: &str = "Feature111111111111111111111111111111111111";
pub const UPGRADEABLE_LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";

/// The `alpenglow` feature id, which derives the migration's accounts (Svm
/// `Vote.alpenglowFeatureId`, Firedancer `fd_alpenglow_pda`).
pub const ALPENGLOW_FEATURE: Key = [
    0x85, 0xef, 0x0f, 0xe4, 0x19, 0x36, 0x51, 0xb2, 0xce, 0x05, 0xd0, 0x3e, 0x6a, 0xc1, 0x16, 0x80, 0x53, 0x9b, 0x0a,
    0x2e, 0xf6, 0xba, 0xa0, 0xe8, 0x3a, 0x98, 0x02, 0x13, 0x0b, 0xdf, 0x14, 0x73,
];

/// Seeds of the Alpenglow accounts a block's footer and epoch rewards read: the producer
/// clock, the genesis certificate, the epoch's reward budget and its delegated stakes.
pub const ALPENGLOW_SEEDS: [&str; 4] = ["alpenclock", "carlgration", "vote_reward_account", "reward_epoch_delegated_stakes"];

/// `create_program_address`: the hash of the seeds, the program and the marker, refused when
/// it is a point of the curve.
pub fn create_pda(seeds: &[&[u8]], program: &Key) -> Option<Key> {
    let mut h = Sha256::new();
    for s in seeds {
        h.update(s);
    }
    h.update(program);
    h.update(b"ProgramDerivedAddress");
    let k: Key = h.finalize().into();
    let on_curve = curve25519_dalek::edwards::CompressedEdwardsY(k).decompress().is_some();
    (!on_curve).then_some(k)
}

/// `find_program_address`: the first bump from 255 down that gives an address off the curve.
pub fn find_pda(seeds: &[&[u8]], program: &Key) -> Option<Key> {
    (0..=255u8).rev().find_map(|bump| {
        let b = [bump];
        let mut all: Vec<&[u8]> = seeds.to_vec();
        all.push(&b);
        create_pda(&all, program)
    })
}

/// The program-data account of an upgradeable program.
pub fn programdata(program: &Key) -> Option<Key> {
    find_pda(&[program], &b58(UPGRADEABLE_LOADER))
}
