// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

/// Ethereum's block 26,711,054 of 26 December 2026, with the contracts of both rollups opened in its state, and Uniswap's WETH and USDC pool in the state of Base's anchor.
pub(super) struct Mainnet(HashMap<&'static str, Nodes>);

impl Mainnet {
    pub(super) fn load() -> Self {
        let bytes = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
        let line = |l: &'static str| {
            let mut parts = l.split(' ');
            (parts.next().unwrap(), parts.map(bytes).collect())
        };
        Mainnet(include_str!("../../../panzk-zkvm/tests/data/rollup_anchors.txt").lines().map(line).collect())
    }

    pub(super) fn nodes(&self, name: &str) -> Nodes {
        self.0[name].clone()
    }

    pub(super) fn one(&self, name: &str) -> Vec<u8> {
        self.0[name][0].clone()
    }

    pub(super) fn word(&self, name: &str) -> Word {
        self.one(name).try_into().unwrap()
    }

    pub(super) fn base(&self) -> OpStackAnchorProof {
        let raw = self.one("base_header");
        let block_hash = keccak256_hash(&raw);
        OpStackAnchorProof {
            account: self.nodes("registry"),
            logic: vec![self.nodes("registry_logic")],
            anchor: self.nodes("registry_anchor"),
            validity: std::array::from_fn(|i| self.nodes(&format!("validity{i}"))),
            parent_header: self.one("l1_header"),
            game: self.nodes("game"),
            code: self.one("game_code"),
            state_root: header(&raw, &block_hash).unwrap().state,
            message_passer_root: self.word("base_passer"),
            block_hash,
            header: raw,
        }
    }

    pub(super) fn robinhood(&self) -> ArbitrumOrbitConfirmProof {
        let w: Vec<Word> = self.nodes("assertion").into_iter().map(|x| x.try_into().unwrap()).collect();
        let int = |w: &Word| u64::from_be_bytes(w[24..].try_into().unwrap());
        assert_eq!(w[5], small(1));
        ArbitrumOrbitConfirmProof {
            account: self.nodes("rollup"),
            logic: vec![self.nodes("rollup_logic0"), self.nodes("rollup_logic1")],
            confirmed: self.nodes("rollup_confirmed"),
            parent_assertion: w[0],
            block_hash: w[1],
            send_root: w[2],
            inbox_position: int(&w[3]),
            position_in_message: int(&w[4]),
            end_history_root: w[6],
            inbox_acc: w[7],
            header: self.one("robinhood_header"),
        }
    }
}
