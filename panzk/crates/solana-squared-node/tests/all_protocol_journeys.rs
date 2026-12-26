// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live protocol journeys. Socket tests have a local Solana vault, sequencer,
//! committee, provers and gateway. In-process tests compare independent
//! producer and member executions with a third replay from the batch script.
#![cfg(feature = "litesvm-backend")]

use dsig_solana_wire::ledger_run::Crossing;
use std::cell::Cell;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address as Payee, Wallet};
use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::evidence::{StepChain, VkDesc};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Owned, Spending};
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_note::flow_order_binding;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening as AccountOpening, light_verify};
use panzk_zkvm::solana_squared::step::{self, Moves, Root, home_of, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net, solana_key};
use serde_json::{Value, json};
use solana_squared_node::book::{PoolEnv, address_of, flows_of};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{L1ExecutionKind, NetworkManifest, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::l1::{L1Action, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client};
use solana_squared_node::watch::{Watcher, Word};
use solana_squared_node::wire::{
    BinReader, BinWriter, MempoolAction, PeerId, WireMsg, decode_availability, read_op_cert,
};

/// The wallet's own light client, which checks what the gateway shows it.
#[macro_use]
#[allow(dead_code, unused_macros)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;
#[allow(dead_code)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/light.rs"]
mod light;
mod engine {
    pub use panzk_zkvm::solana_squared::operator;
}

include!("multi_node/network.rs");

#[path = "multi_node/names_v2.rs"]
mod directory;

#[path = "multi_node/keyless.rs"]
mod keyless;

use solana_squared_node::book::{Assembled, DeskState, Entry, Env, PublicPart, again, assemble};

/// The same bytes go through the proposer's and the member's engines.
/// A fixture supplies the preceding block draw for agent episodes.
struct Pair {
    maker: Env,
    member: Env,
    state: DeskState,
}

impl Pair {
    fn new(m: &NetworkManifest, dir: &Path) -> Self {
        let maker = Env::new(m, None, &dir.join("maker")).unwrap();
        let member = Env::new(m, None, &dir.join("member")).unwrap();
        Self { state: DeskState::genesis(&member, m).unwrap(), maker, member }
    }

    fn batch(&mut self, entries: &[Entry], actions: Vec<MempoolAction>) -> Assembled {
        let items: Vec<_> = actions.into_iter().map(Into::into).collect();
        let public = PublicPart {
            slot: self.state.tip.slot + 1, inbox: self.state.ledger.inbox,
            deposits: entries.iter().map(|e| hex::encode(e.to_bytes())).collect(),
            prices: [1, 1, 1_000], tables: self.maker.tables_in(&items), items, ..Default::default()
        };
        let a = assemble(&mut self.maker, &self.state, &public, &[], true).unwrap();
        let wire = PublicPart::from_bytes(&public.to_bytes()).unwrap();
        let b = assemble(&mut self.member, &self.state, &wire, &[], false).unwrap();
        assert_eq!(a.header, b.header);
        assert_eq!(a.results, b.results);
        let bytes = a.after.to_bytes();
        assert_eq!(b.after.to_bytes(), bytes);
        assert_eq!(again(&mut self.member, &self.state, &a.script, &a.header).unwrap().to_bytes(), bytes);
        self.state = DeskState::from_bytes(&self.member, &bytes).unwrap();
        assert_eq!(self.state.ledger.commitment(), a.header.post_state);
        a
    }
}
