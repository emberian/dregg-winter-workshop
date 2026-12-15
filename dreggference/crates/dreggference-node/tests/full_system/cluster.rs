// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One protocol deployment on the bridged `LiteSVM`: the compiled `dreggference_program.so`,
//! `dreggference_col_dispute.so` and (as an unrelated SBF program that can own accounts)
//! `qsag_solana_sbf.so`; `INIT_CONFIG`, a registered model, and one bonded operator whose Ed448
//! node identity was proven on chain. Workers started from [`Deployment::worker`] read the chain
//! only through the JSON-RPC bridge.

use std::path::PathBuf;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::chain::{derive_ata, ChainClient, LiteSvmChainClient};
use dreggference_node::channel::{PqTabPayer, PqTabTerms};
use dreggference_node::http_node::{WorkerHttpServer, WorkerServerConfig};
use dreggference_node::inference::{Ptq1MatrixWorker, SecurityTier};
use dreggference_sdk::ed448_slash::{
    ix_finalize_node_id, ix_register_operator_node_id, ix_step_ed448, node_id_pda, pop_job_pda,
    register_node_id_args,
};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_compute_unit_limit, ix_init_config,
    ix_register_stream_model, token_2022_program_address,
};
use dreggference_wire::ed448_slash::{job_state, Ed448Job, OperatorNodeIdentity};
use dreggference_wire::protocol::{
    InitConfigArgs, ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs, DEFAULT_SLASH_BPS,
    DEFAULT_TREASURY_BPS,
};
use dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::rpc_bridge::LiteSvmRpc;
use crate::bonsai_column;

/// The model every deployment registers: one Bonsai column block, `5120 x 128`.
pub const MODEL_ID: u64 = 1;
/// Ed448 proof-of-possession transactions run past the default 200k CU budget.
const ED448_TX_CU_LIMIT: u32 = 1_400_000;
/// The operator's Ed448 seed; its ML-DSA-44 receipt key derives from it.
pub const OPERATOR_ED448_SEED: [u8; 57] = [0x61; 57];

pub fn deploy_so(name: &str) -> PathBuf {
    // Match the SDK's override so a fresh SBF build can be tested in place.
    if name == "dreggference_program.so" {
        if let Some(path) = std::env::var_os("DREGG_PROGRAM_SO") {
            return PathBuf::from(path);
        }
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/deploy")
        .join(name)
}

pub struct Deployment {
    pub rpc: LiteSvmRpc,
    pub program_id: Address,
    /// The `Dispute58` column court the config names.
    pub court_id: Address,
    /// A deployed SBF program that is not the escrow program: it can own escrow-shaped bytes.
    /// It is the real `qsag` PQ treasury.
    pub foreign_id: Address,
    /// The config and program upgrade authority (registers models, initializes pools).
    pub authority: Keypair,
    pub operator: Keypair,
    pub operator_ed448_id: [u8; 32],
}

impl Deployment {
    pub fn boot() -> Self {
        let mut chain = LiteSvmChainClient::new();
        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        let foreign_id = Address::new_unique();
        for (id, so) in [
            (program_id, "dreggference_program.so"),
            (court_id, "dreggference_col_dispute.so"),
            (foreign_id, "qsag_solana_sbf.so"),
        ] {
            chain.load_program_from_file(id, &deploy_so(so)).unwrap();
        }

        let authority = Keypair::new();
        chain.request_airdrop(&authority.pubkey(), 100_000_000_000).unwrap();
        chain.set_program_authority(&program_id, &authority.pubkey()).unwrap();
        let dregg_mint = dregg_mint_address();
        let tok22 = token_2022_program_address();
        chain.create_mint(dregg_mint, tok22, authority.pubkey(), 6).unwrap();
        let treasury_pk = Address::new_unique();
        chain.request_airdrop(&treasury_pk, 1_000_000).unwrap();
        let treasury_dregg = derive_ata(&treasury_pk, &dregg_mint, &tok22);
        chain
            .create_token_account_at(treasury_dregg, tok22, dregg_mint, treasury_pk, 0)
            .unwrap();
        let init = ix_init_config(
            &program_id,
            &authority.pubkey(),
            &InitConfigArgs {
                col_dispute_program_id: court_id.to_bytes(),
                dregg_mint: dregg_mint.to_bytes(),
                builder_treasury: treasury_pk.to_bytes(),
                treasury_bps: DEFAULT_TREASURY_BPS,
                slash_bps: DEFAULT_SLASH_BPS,
                unbond_slots: ProtocolConfig::min_required_unbond_slots(16).unwrap(),
                challenge_window_slots: 16,
                max_bond_cap: 100_000_000_000,
                min_operator_bond: 1_000_000_000,
                dregg_decimals: 6,
            },
        );
        chain.send_and_confirm(&[init], &authority, &[&authority]).unwrap();
        let model = ix_register_stream_model(
            &program_id,
            &authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: MODEL_ID,
                    ptq1_merkle_root: bonsai_column::ROOT,
                    dim_m: 1,
                    dim_k: 5120,
                    dim_n: 128,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: bonsai_column::ROOT,
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: 0,
                scale_shift_s: 0,
            },
        );
        chain.send_and_confirm(&[model], &authority, &[&authority]).unwrap();

        let operator = Keypair::new();
        chain.request_airdrop(&operator.pubkey(), 10_000_000_000).unwrap();
        let operator_ata = chain
            .create_token_account(tok22, dregg_mint, operator.pubkey(), 100_000_000_000)
            .unwrap();
        let bond = ix_bond_operator(
            &program_id,
            &operator.pubkey(),
            &operator_ata,
            &dregg_mint,
            50_000_000_000,
            true,
        );
        chain.send_and_confirm(&[bond], &operator, &[&operator]).unwrap();
        let operator_ed448_id = register_node_id(&mut chain, &program_id, &operator);

        Self {
            rpc: LiteSvmRpc::serve(chain),
            program_id,
            court_id,
            foreign_id,
            authority,
            operator,
            operator_ed448_id,
        }
    }

    /// Start a worker for the operator serving the deployment's model at `fee_per_prompt`, whose
    /// only view of the chain is the JSON-RPC bridge.
    pub fn worker(&self, fee_per_prompt: u64) -> (WorkerHttpServer, Ptq1MatrixWorker) {
        // One-row sessions, the shape every acceptance query uses.
        let weights = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        let srv = WorkerHttpServer::start(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id: self.program_id,
                model_id: MODEL_ID,
                worker_keypair: self.operator.insecure_clone(),
                weights: weights.clone(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: None,
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt,
                rpc_url: Some(self.rpc.url().to_string()),
                defense_cache_capacity: 4096,
                ed448_signer: None,
            },
        )
        .unwrap();
        (srv, weights)
    }

    pub fn slot(&self) -> u64 {
        self.rpc.lock().chain.get_slot().unwrap()
    }

    pub fn warp_to_slot(&self, slot: u64) {
        self.rpc.lock().chain.warp_to_slot(slot);
    }

    /// `OPEN_PQ_TAB` in lamports from a fresh funded `owner` to the operator, expiring
    /// `expiry_in` slots from now. Returns the owner and its payer session.
    pub fn open_sol_tab(&self, max_ticks: u32, unit_price: u64, expiry_in: u64, salt: u8) -> (Keypair, PqTabPayer) {
        let owner = Keypair::new();
        let mut ledger = self.rpc.lock();
        ledger.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
        let terms = PqTabTerms {
            nonce: [salt; 32],
            allowance_id: [0x5A; 32],
            max_ticks,
            unit_price,
            expiry_slot: ledger.chain.get_slot().unwrap() + expiry_in,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: [0x71; 32],
            worker_ed448_id: self.operator_ed448_id,
            model_id: MODEL_ID,
            payment_decimals: 9,
        };
        let session = PqTabPayer::new(
            self.program_id,
            &owner.pubkey(),
            self.operator.pubkey(),
            terms,
            None,
            [salt.wrapping_add(1); 32],
        )
        .unwrap();
        let open = session.open_ix().expect("payer-funded session");
        ledger.chain.send_and_confirm(&[open], &owner, &[&owner]).unwrap();
        (owner, session)
    }
}

/// Register `operator`'s Ed448 node identity and crank its proof of possession to acceptance.
fn register_node_id(chain: &mut LiteSvmChainClient, program_id: &Address, operator: &Keypair) -> [u8; 32] {
    let op = operator.pubkey();
    let ed448_sk = Ed448SigningKey::from_seed(OPERATOR_ED448_SEED);
    let mldsa44_pk_hash = dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&ed448_sk).pk_hash();
    let args = register_node_id_args(&op, &ed448_sk, [0x62; 56], [0x63; 32], mldsa44_pk_hash);
    let send = |chain: &mut LiteSvmChainClient, ix| {
        chain
            .send_and_confirm(&[ix_compute_unit_limit(ED448_TX_CU_LIMIT), ix], operator, &[operator])
            .unwrap();
    };
    send(chain, ix_register_operator_node_id(program_id, &op, &args));
    let job = pop_job_pda(program_id, &op);
    for _ in 0..64 {
        let state = chain
            .get_account_data(&job)
            .unwrap()
            .and_then(|d| Ed448Job::read_header(&d))
            .expect("proof-of-possession job")
            .state;
        if state != job_state::RUNNING {
            assert_eq!(state, job_state::ACCEPTED);
            break;
        }
        send(chain, ix_step_ed448(program_id, &op, &job, None));
    }
    send(chain, ix_finalize_node_id(program_id, &op, &op));
    let id = chain
        .get_account_data(&node_id_pda(program_id, &op).0)
        .unwrap()
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .expect("registered identity");
    assert_eq!(id.verified, 1);
    id.operator_id
}
