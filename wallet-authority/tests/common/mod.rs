// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet on Solana and an EVM chain, its people, and the transactions they sign.
#![allow(dead_code)]

use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::solana_squared::guarded_wallet::{Formula, Policy as Recovery, event};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, WALLET_CTX, strip};
use pqtr_sched::{Commitment, Epoch, Master, Release, Tag};
use wallet_authority::decode_evm::{Argument, EvmCall, PermitDomain};
use wallet_authority::decode_solana::{AmmAccount, SolanaAmm, TokenAccount};
use wallet_authority::floor::{Holding, Quote};
use wallet_authority::policy::{AssetLimit, Charter, Limits};
use wallet_authority::recovery::clock_event;
use wallet_authority::{Asset, Authority, Digest, Party, Payload, Proof};

pub use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};

pub const WALLET: [u8; 32] = [0xA1; 32];
pub const USER: [u8; 32] = WALLET;
pub const SHOP: [u8; 32] = [0xB1; 32];
pub const HAVEN: [u8; 32] = [0xC1; 32];
pub const USDC: [u8; 32] = [0x11; 32];
pub const BONK: [u8; 32] = [0x12; 32];
pub const WALLET_USDC: [u8; 32] = [0xA2; 32];
pub const WALLET_BONK: [u8; 32] = [0xA3; 32];
pub const SHOP_USDC: [u8; 32] = [0xB2; 32];
pub const AMM: [u8; 32] = [0xD1; 32];
pub const POOL: [u8; 32] = [0xD2; 32];
pub const EVM_WALLET: [u8; 20] = [0xA1; 20];
pub const EVM_SHOP: [u8; 20] = [0xB1; 20];
pub const EVM_HAVEN: [u8; 20] = [0xC1; 20];
pub const DAI: [u8; 20] = [0x21; 20];
pub const WETH: [u8; 20] = [0x22; 20];
pub const ROUTER: [u8; 20] = [0x23; 20];
pub const PERMIT2: [u8; 20] = [0x24; 20];
pub const TRANSFER: [u8; 4] = [0xa9, 0x05, 0x9c, 0xbb];
pub const APPROVE: [u8; 4] = [0x09, 0x5e, 0xa7, 0xb3];
/// `exactInputSingle((address,address,uint24,address,uint256,uint256,uint160))`.
pub const SWAP: [u8; 4] = [0x04, 0xe4, 0x5a, 0xaf];

pub const HOUR: u64 = 3_600;
pub const DAY: u64 = 24 * HOUR;
pub const TIMELOCK: u64 = 2 * DAY;

pub fn dai() -> Asset {
    Asset::Erc20 { chain_id: 1, token: DAI }
}

pub fn weth() -> Asset {
    Asset::Erc20 { chain_id: 1, token: WETH }
}

pub fn limits() -> Limits {
    let l = |asset, decimals, tx_cap, hot_cap, cap| AssetLimit { asset, decimals, tx_cap, hot_cap, cap };
    let evm = |address| Party::Evm { chain_id: 1, address };
    Limits {
        assets: vec![
            l(Asset::Sol, 9, 100_000, 1_000_000, 5_000_000),
            l(Asset::Spl(USDC), 6, 1_000, 3_000, 100_000),
            l(Asset::Spl(BONK), 6, 1_000, 3_000, 100_000),
            l(Asset::EvmNative(1), 18, 10u128.pow(16), 10u128.pow(17), 10u128.pow(18)),
            l(dai(), 6, 1_000, 3_000, 100_000),
            l(weth(), 6, 1_000, 3_000, 100_000),
        ],
        pinned: vec![Party::Solana(SHOP), Party::Solana(AMM), evm(EVM_SHOP), evm(ROUTER)],
        token_accounts: vec![TokenAccount { address: WALLET_USDC, mint: USDC }, TokenAccount { address: WALLET_BONK, mint: BONK }],
        amms: vec![SolanaAmm {
            program: AMM,
            discriminator: vec![0xF8, 0xC6],
            min_out_first: false,
            tail: vec![1],
            sell: USDC,
            buy: BONK,
            accounts: vec![AmmAccount::Wallet, AmmAccount::Source, AmmAccount::Destination, AmmAccount::Pinned(POOL), AmmAccount::Any],
        }],
        calls: vec![EvmCall {
            chain_id: 1,
            contract: ROUTER,
            selector: SWAP,
            words: vec![
                Argument::Fixed(addr(DAI)), Argument::Fixed(addr(WETH)), Argument::Fixed(num(500)), Argument::Wallet, Argument::AmountIn,
                Argument::MinOut, Argument::Fixed(num(0)),
            ],
            swap: Some((DAI, WETH)),
        }],
        permits: vec![PermitDomain { chain_id: 1, token: DAI, name: "Dai".into(), version: "1".into() }],
        permit2: vec![evm(PERMIT2)],
        max_permit: HOUR,
        max_slippage_bps: 100,
        max_drawdown_bps: 500,
    }
}

/// Everything at a dollar, but the two coins, whose balances are too small to count.
pub fn quote() -> Quote {
    let h = |asset, balance, price| Holding { asset, balance, price };
    Quote(vec![
        h(Asset::Sol, 10_000_000, 1),
        h(Asset::Spl(USDC), 1_000_000, 1_000_000),
        h(Asset::Spl(BONK), 0, 1_000_000),
        h(Asset::EvmNative(1), 10u128.pow(18), 1),
        h(dai(), 1_000_000, 1_000_000),
        h(weth(), 0, 1_000_000),
    ])
}

pub fn charter(witnesses: &[&Device], clocks: &[&Authorities], guardians: &[&Authorities]) -> Charter {
    let of = |l: &[&Authorities]| l.iter().map(|a| a.1.commitment()).collect::<Vec<_>>();
    Charter {
        name: [7; 32],
        solana: Some(WALLET),
        evm: Some(EVM_WALLET),
        window: DAY,
        freeze_for: 12 * HOUR,
        vetoes: 1,
        witnesses: witnesses.iter().map(|d| d.authority()).collect(),
        need_witnesses: 3,
        clocks: of(clocks),
        need_clocks: 2,
        tick: HOUR,
        anonymous_guardians: None,
        recovery: Recovery {
            guardians: of(guardians),
            posters: vec![Device::new(0x70).digest(), Device::new(0x71).digest()],
            recovery: Formula::Threshold(2, (0..3).map(Formula::Guardian).collect()),
            delay: TIMELOCK,
        },
        haven: vec![Party::Solana(HAVEN), Party::Evm { chain_id: 1, address: EVM_HAVEN }],
    }
}

// --- People ---

pub struct Device {
    sk: ExpandedSigningKey<MlDsa65>,
    pub pk: Vec<u8>,
}

impl Device {
    pub fn new(n: u8) -> Self {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device { sk, pk }
    }

    pub fn digest(&self) -> Digest {
        DeviceKeys::default().add(&self.pk).unwrap()
    }

    pub fn authority(&self) -> Authority {
        Authority::MlDsa65(self.digest())
    }

    pub fn raw(&self, message: &[u8], ctx: &[u8]) -> Vec<u8> {
        self.sk.sign_deterministic(message, ctx).unwrap().encode().as_slice().to_vec()
    }

    pub fn sign(&self, digest: &Digest) -> Proof {
        Proof::Signature(self.raw(digest, WALLET_CTX))
    }

    /// The signature's challenge hash, and the signature for whoever proves the aggregate.
    pub fn strip(&self, digest: &Digest) -> (Proof, dsig_realcrypto::mldsa65::Signature) {
        let (c, s) = strip(&self.pk, digest, &self.raw(digest, WALLET_CTX)).expect("a signature of two SampleInBall blocks");
        (Proof::Stripped(c), s)
    }
}

/// A guardian or a clock authority: its secret and the one schedule it published.
pub struct Authorities(pub Master, pub Epoch);

impl Authorities {
    fn publish(member: u32, tag: impl Fn(&Commitment, u64) -> Tag, lanes: impl Iterator<Item = u64>) -> Self {
        let master = Master::from_secret([member as u8; 32].into());
        let blank = Commitment { member, chain_id: 0xA8, epoch: 1, count: 0, root: [0; 32] };
        let epoch = master.commit(member, &lanes.map(|l| tag(&blank, l)).collect::<Vec<_>>()).unwrap();
        Self(master, epoch)
    }

    pub fn guardian(member: u32) -> Self {
        Self::publish(member, event, 0..8)
    }

    /// Ten days of hours.
    pub fn clock(member: u32) -> Self {
        Self::publish(member, clock_event, 0..240)
    }

    pub fn release(&self, lane: u64) -> Release {
        self.0.release(&self.1, event(&self.1.commitment(), lane)).unwrap()
    }

    pub fn tick(&self, time: u64) -> Release {
        self.0.release(&self.1, clock_event(&self.1.commitment(), time / HOUR)).unwrap()
    }
}

// --- Transactions ---

#[derive(Clone)]
pub struct Ix {
    pub program: [u8; 32],
    pub accounts: Vec<[u8; 32]>,
    pub data: Vec<u8>,
}

/// A legacy message. Only `payer` signs.
pub fn solana(ixs: &[Ix], payer: [u8; 32]) -> Payload {
    let mut keys = vec![payer];
    for k in ixs.iter().flat_map(|i| i.accounts.iter().chain([&i.program])) {
        if !keys.contains(k) {
            keys.push(*k);
        }
    }
    let at = |k: &[u8; 32]| keys.iter().position(|e| e == k).unwrap() as u8;
    let mut m = vec![1, 0, 0, keys.len() as u8];
    keys.iter().for_each(|k| m.extend(k));
    m.extend([0x5A; 32]);
    m.push(ixs.len() as u8);
    for i in ixs {
        m.extend([at(&i.program), i.accounts.len() as u8]);
        m.extend(i.accounts.iter().map(at));
        m.push(i.data.len() as u8);
        m.extend(&i.data);
    }
    Payload::Solana(m)
}

pub fn sol_transfer(from: [u8; 32], to: [u8; 32], amount: u64) -> Ix {
    Ix { program: SYSTEM, accounts: vec![from, to], data: [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat() }
}

pub fn token_ix(tag: u8, amount: u64, accounts: &[[u8; 32]], decimals: Option<u8>) -> Ix {
    let mut data = vec![tag];
    data.extend(amount.to_le_bytes());
    data.extend(decimals);
    Ix { program: TOKEN, accounts: accounts.to_vec(), data }
}

pub fn usdc(to: [u8; 32], amount: u64) -> Payload {
    solana(&[token_ix(12, amount, &[WALLET_USDC, USDC, to, WALLET], Some(6))], WALLET)
}

pub fn amm_data(amount_in: u64, min_out: u64) -> Vec<u8> {
    [&[0xF8, 0xC6][..], &amount_in.to_le_bytes(), &min_out.to_le_bytes(), &[1]].concat()
}

pub fn amm_swap(amount_in: u64, min_out: u64) -> Payload {
    let accounts = vec![WALLET, WALLET_USDC, WALLET_BONK, POOL, [9; 32]];
    solana(&[Ix { program: AMM, accounts, data: amm_data(amount_in, min_out) }], WALLET)
}

pub fn addr(a: [u8; 20]) -> [u8; 32] {
    std::array::from_fn(|i| if i < 12 { 0 } else { a[i - 12] })
}

pub fn num(n: u128) -> [u8; 32] {
    std::array::from_fn(|i| if i < 16 { 0 } else { n.to_be_bytes()[i - 16] })
}

pub fn call(selector: [u8; 4], words: &[[u8; 32]]) -> Vec<u8> {
    [&selector[..], words.as_flattened()].concat()
}

/// EIP-1559, 100,000 gas at 30 gwei at most.
pub fn evm(chain_id: u64, to: [u8; 20], value: u128, data: &[u8]) -> Payload {
    let mut r = rlp::RlpStream::new_list(9);
    r.append(&chain_id).append(&0u64).append(&1_000_000_000u64).append(&30_000_000_000u64).append(&100_000u64);
    r.append(&to.as_slice()).append(&value).append(&data).begin_list(0);
    Payload::Evm([&[2], &r.out()[..]].concat())
}

pub fn evm_swap(amount_in: u128, min_out: u128) -> Payload {
    let words = [addr(DAI), addr(WETH), num(500), addr(EVM_WALLET), num(amount_in), num(min_out), num(0)];
    evm(1, ROUTER, 0, &call(SWAP, &words))
}
