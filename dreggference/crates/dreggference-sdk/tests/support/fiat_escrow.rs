// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fiat escrows decided on chain (opcode `124`): two escrows are recorded and funded by the
//! maker's own JoinSplits, each bound in its funding transaction. A taker posts a notarized
//! statement whose context names its proceeds note; one seat's endorsement does not release it,
//! a repeated or misattributed endorsement is refused, and a second seat's releases it to the
//! proceeds note. The other escrow, which no seat endorsed, returns to the maker after expiry; the
//! endorsed one cannot be reclaimed. Every refusal is `FiatRelease`'s, through the program.
use super::*;
use dreggference_sdk::coreceipt_flash::ix_execute_pool5_joinsplit;
use dreggference_sdk::fiat_escrow::{
    escrow_endorsement, fiat_claim_pda, fiat_escrow_pda, ix_fiat_bind, ix_fiat_endorse, ix_fiat_open,
    ix_fiat_post, ix_fiat_reclaim, ix_fiat_release, statement_bytes, FiatSeat,
};
use dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms;
use dreggference_wire::fiat_escrow::{
    fiat_context, proceeds_note, refund_note, status, Core, FiatClaim, FiatEscrow, FiatEscrowSpec, Release,
    SeatPin, Shared, ENGINE_AUTHENTICATED,
};
use dreggference_wire::pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf};
use dreggference_wire::pool5_joinsplit::{
    prove_pool5_joinsplit_sbf, ExecutePool5JoinSplitArgs, Pool5JoinSplitInput, Pool5JoinSplitRelayerTerms,
    Pool5JoinSplitWitness,
};

const EXPIRY: u64 = 1_000;
const SERVER: [u8; 32] = [0xB5; 32];
const TEMPLATE: [u8; 32] = [0x7E; 32];
const SEAT_KEYS: [u8; 32] = [0x5E; 32];

pub(super) struct Fixture<'a> {
    pub program: Address,
    pub verifier: Address,
    pub vk: Address,
    pub payload: &'a [u8],
    pub pool_id: [u8; 32],
    pub scope: [u8; 32],
    pub pool5: Address,
    pub depositor: &'a Keypair,
    pub depositor_tok: Address,
    pub relayer: &'a Keypair,
    pub mint: Address,
    pub depth: usize,
    pub form: Pool5JoinSplitForm,
    pub budget: usize,
}

fn escrow_at(svm: &LiteSVM, key: &Address) -> FiatEscrow {
    FiatEscrow::unpack(&svm.get_account(key).unwrap().data).unwrap()
}

fn root(svm: &LiteSVM, pool5: &Address) -> [u8; 32] {
    Pool5State::load(svm.get_account(pool5).unwrap().data.as_slice()).unwrap().current_root()
}

impl Fixture<'_> {
    fn spec(&self, salt: u8, owner: [u8; 32], seats: &[FiatSeat; 3]) -> FiatEscrowSpec {
        let terms = ShieldedCoReceiptTerms {
            sell_mint: self.mint.to_bytes(),
            buy_mint: [0xF1; 32],
            total_sell: 1_000,
            start_min_buy: 1,
            end_min_buy: 1,
            auction_start_slot: 0,
            auction_end_slot: 0,
            expiry_slot: EXPIRY,
            min_lot: 1_000,
            receive_precommit: owner,
            owner_root: owner,
            predicate_vk_digest: [0; 32],
            linked_context_digest: [0; 32],
            nonce: [salt; 32],
        };
        let fill_secret = [salt ^ 0x5A; 32];
        FiatEscrowSpec {
            fill_key: dreggference_wire::coreceipt_flash::coreceipt_fill_key(&terms.app_tag(), &fill_secret),
            terms,
            salt: [salt; 24],
            server_id: SERVER,
            template: TEMPLATE,
            payment_terms: [0x9A; 32],
            not_before: 100,
            not_after: 200,
            seats: 3,
            threshold: 2,
            seat_keys: SEAT_KEYS,
            pins: [seats[0].pin(), seats[1].pin(), seats[2].pin(), SeatPin::NONE],
        }
    }

    /// Record `spec`, then fund it with the maker's JoinSplit of `inputs` and bind it in the same
    /// transaction. Returns the escrow account.
    #[allow(clippy::too_many_arguments)]
    fn open_and_fund(
        &self,
        svm: &mut LiteSVM,
        tree: &mut SparsePool5Tree,
        spec: &FiatEscrowSpec,
        sk: [u8; 32],
        guard: [u8; 32],
        inputs: [(DrgPool5Note, u32); 2],
        salt: u8,
    ) -> Address {
        let digest = spec.digest(self.program.as_array(), &self.pool_id);
        let escrow = fiat_escrow_pda(&self.program, &self.pool_id, &digest);
        send_meta(svm, &[ix_fiat_open(&self.program, &self.relayer.pubkey(), &self.pool_id, spec)], self.relayer, &[self.relayer]);
        let e = escrow_at(svm, &escrow);
        assert_eq!(e.status, status::UNFUNDED);
        assert_eq!(e.escrow_cm, spec.escrow_note().commitment());

        let escrow_index = tree.len();
        let nf = pool5_nullifier(&spec.fill_key, &e.escrow_cm, u64::from(escrow_index), &self.scope);
        // Without the funding JoinSplit before it, the bind is refused.
        let alone = send_err(
            svm,
            &[ix_fiat_bind(&self.program, &self.relayer.pubkey(), &self.pool_id, &digest, &nf)],
            self.relayer,
            &[self.relayer],
        );
        expect_custom(&alone, DreggError::FiatEscrowInvalid as u32, "fiat_bind_without_funding");

        let owner = spec.terms.owner_root;
        let input = |(note, idx): (DrgPool5Note, u32), bus: u8| Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note,
            leaf_idx: u64::from(idx),
            path: tree.opening(idx).unwrap().0,
            bus_salt: [bus; 32],
        };
        let total = inputs[0].0.amount + inputs[1].0.amount;
        let recipient = Address::new_unique();
        let wit = Pool5JoinSplitWitness {
            depth: self.depth,
            pool_root: tree.root(),
            pool_scope: self.scope,
            tx_asset_id: self.mint.to_bytes(),
            inputs: [input(inputs[0], salt), input(inputs[1], salt ^ 0xFF)],
            out_note0: spec.escrow_note(),
            out_note1: DrgPool5Note::standard(self.mint.to_bytes(), total - spec.terms.total_sell, owner, [salt ^ 0x33; 24]),
            relayer_terms: Pool5JoinSplitRelayerTerms {
                recipient: recipient.to_bytes(),
                relayer: self.relayer.pubkey().to_bytes(),
                relayer_fee: 0,
                public_withdraw_amount: 0,
                target_chain_scope: self.scope,
                memo_hash: digest,
            },
        };
        let (stmt, _, proved) =
            prove_pool5_joinsplit_sbf(&wit, self.form, SolanaSecurityTier::Everyday80, &[salt; 32]).unwrap();
        assert_eq!(stmt.cm_out0, e.escrow_cm);
        let stage = stage_and_crank_proof(
            svm, &self.verifier, self.relayer, &self.vk, self.payload, &[salt; 32], &proved.statements_root,
            ZK_RECEIPT_TIER, &proved.proof_bytes, Cranks::Verify(self.budget),
        );
        let args = ExecutePool5JoinSplitArgs::from_public(&stmt, digest, 6);
        let fund = ix_execute_pool5_joinsplit(
            &self.program, &self.relayer.pubkey(), &self.verifier, &stage, &self.pool_id, &recipient, &args, None,
        );
        let bind = ix_fiat_bind(&self.program, &self.relayer.pubkey(), &self.pool_id, &digest, &nf);
        send_meta(svm, &[fund, bind], self.relayer, &[self.relayer]);
        tree.insert(stmt.cm_out0).unwrap();
        tree.insert(stmt.cm_out1).unwrap();
        assert_eq!(root(svm, &self.pool5), tree.root());

        let e = escrow_at(svm, &escrow);
        assert_eq!((e.status, e.leaf_index, e.nullifier), (status::OPEN, escrow_index, nf));
        // The escrow note's nullifier marker exists from funding on: opcodes 99, 100 and 101 admit
        // a CoReceipt spend only while it is absent.
        assert!(svm.get_account(&pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0).is_some());
        escrow
    }

    fn statement(&self, e: &FiatEscrow, proceeds_cm: &[u8; 32], server: [u8; 32]) -> Shared {
        let s = &e.spec;
        Shared {
            core: Core {
                sid: [0x11; 32],
                context: fiat_context(&e.escrow_cm, &s.terms.sell_mint, s.terms.total_sell, &s.template, proceeds_cm),
                time_unix: 150,
                group: 0x11EC,
                suite: 0x1303,
                server_id: server,
                template: TEMPLATE,
                req_commit: [0x12; 32],
                sats_commit: [0x13; 32],
                cats_commit: [0x14; 32],
                seat_keys: SEAT_KEYS,
                share_root: [0x15; 32],
            },
            engine: ENGINE_AUTHENTICATED,
            binding: 0,
            split: 0,
            seats: 3,
            threshold: 2,
            transcript_id: [0x16; 32],
            release: Release::Relayed { resp_commit: [0x17; 32] },
        }
    }

    pub(super) fn exercise(self, svm: &mut LiteSVM) {
        let tok_prog = token_2022_program_address();
        let sk = [0x41u8; 32];
        let guard = [0x52u8; 32];
        let maker = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let mut tree = SparsePool5Tree::new(self.depth).unwrap();
        let mut notes = Vec::new();
        for (i, amount) in [700u64, 500, 300, 900].into_iter().enumerate() {
            let note = DrgPool5Note::standard(self.mint.to_bytes(), amount, maker, [0x60 + i as u8; 24]);
            send_meta(
                svm,
                &[ix_deposit_pool5_note(
                    &self.program, &self.depositor.pubkey(), &self.pool_id,
                    &DepositPool5NoteArgs { note, decimals: 6 }, Some((&self.depositor_tok, &tok_prog)),
                )],
                self.depositor,
                &[self.depositor],
            );
            notes.push((note, tree.insert(note.commitment()).unwrap().0));
        }
        let seats: [FiatSeat; 3] = core::array::from_fn(|i| {
            FiatSeat::generate([0x51 + i as u8; 32], [0x71 + i as u8; 32], [0x81 + i as u8; 20], 8)
        });

        let spec_a = self.spec(0xA1, maker, &seats);
        let a = self.open_and_fund(svm, &mut tree, &spec_a, sk, guard, [notes[0], notes[1]], 0xA1);
        let spec_b = self.spec(0xB2, maker, &seats);
        let b = self.open_and_fund(svm, &mut tree, &spec_b, sk, guard, [notes[2], notes[3]], 0xB2);

        // The taker's statement names its proceeds note through the context.
        let taker = [0x99u8; 32];
        let proceeds_salt = [0x98u8; 24];
        let ea = escrow_at(svm, &a);
        let proceeds = proceeds_note(&ea.spec, &taker, proceeds_salt);
        let wrong_server = self.statement(&ea, &proceeds.commitment(), [0xB6; 32]);
        let refused = send_err(
            svm,
            &[ix_fiat_post(&self.program, &self.relayer.pubkey(), &a, &wrong_server, &taker, &proceeds_salt)],
            self.relayer,
            &[self.relayer],
        );
        expect_custom(&refused, DreggError::FiatEscrowInvalid as u32, "fiat_post_other_server");
        let redirected = send_err(
            svm,
            &[ix_fiat_post(&self.program, &self.relayer.pubkey(), &a, &self.statement(&ea, &proceeds.commitment(), SERVER), &[0x97; 32], &proceeds_salt)],
            self.relayer,
            &[self.relayer],
        );
        expect_custom(&redirected, DreggError::FiatEscrowInvalid as u32, "fiat_post_other_proceeds");
        let statement = self.statement(&ea, &proceeds.commitment(), SERVER);
        send_meta(svm, &[ix_fiat_post(&self.program, &self.relayer.pubkey(), &a, &statement, &taker, &proceeds_salt)], self.relayer, &[self.relayer]);
        let (_, digest) = statement_bytes(&statement);
        let claim = fiat_claim_pda(&self.program, &a, &digest);
        assert_eq!(FiatClaim::unpack(&svm.get_account(&claim).unwrap().data).unwrap().endorsed, 0);

        let endorse = |seat: u8, signer: usize, leaf: u32| {
            let pin = &seats[usize::from(seat)];
            let e = escrow_endorsement(&self.program, &a, &pin.pin().seat, &statement, &digest);
            let sig = seats[signer].sign(leaf, &e).unwrap();
            ix_fiat_endorse(&self.program, &a, seat, &e, &sig)
        };
        send_meta(svm, &[endorse(0, 0, 0)], self.relayer, &[self.relayer]);
        let release = ix_fiat_release(&self.program, &self.pool_id, &a, &digest);
        let one_seat = send_err(svm, std::slice::from_ref(&release), self.relayer, &[self.relayer]);
        expect_custom(&one_seat, DreggError::FiatReleaseRefused as u32, "fiat_release_one_seat");
        let again = send_err(svm, &[endorse(0, 0, 1)], self.relayer, &[self.relayer]);
        expect_custom(&again, DreggError::FiatEndorsementRefused as u32, "fiat_endorse_twice");
        let misattributed = send_err(svm, &[endorse(2, 1, 0)], self.relayer, &[self.relayer]);
        expect_custom(&misattributed, DreggError::FiatEndorsementRefused as u32, "fiat_endorse_other_key");

        // Past expiry: the endorsed escrow is never reclaimed; the other returns to the maker.
        warp_slot(svm, EXPIRY + 1);
        let closed = send_err(svm, &[ix_fiat_reclaim(&self.program, &self.pool_id, &a)], self.relayer, &[self.relayer]);
        expect_custom(&closed, DreggError::FiatReclaimRefused as u32, "fiat_reclaim_after_endorsement");
        let eb = escrow_at(svm, &b);
        send_meta(svm, &[ix_fiat_reclaim(&self.program, &self.pool_id, &b)], self.relayer, &[self.relayer]);
        tree.insert(refund_note(&eb.spec, &eb.nullifier).commitment()).unwrap();
        assert_eq!(root(svm, &self.pool5), tree.root());
        assert_eq!(escrow_at(svm, &b).status, status::RECLAIMED);
        let twice = send_err(svm, &[ix_fiat_reclaim(&self.program, &self.pool_id, &b)], self.relayer, &[self.relayer]);
        expect_custom(&twice, DreggError::FiatReclaimRefused as u32, "fiat_reclaim_twice");

        // A second seat: the committee's majority releases the proceeds note the statement names.
        send_meta(svm, &[endorse(1, 1, 0)], self.relayer, &[self.relayer]);
        let meta = send_meta(svm, std::slice::from_ref(&release), self.relayer, &[self.relayer]);
        eprintln!("fiat release cu={}", meta.compute_units_consumed);
        tree.insert(proceeds.commitment()).unwrap();
        assert_eq!(root(svm, &self.pool5), tree.root());
        let done = escrow_at(svm, &a);
        assert_eq!((done.status, done.released, done.endorsed), (status::RELEASED, digest, 0b011));
        let twice = send_err(svm, std::slice::from_ref(&release), self.relayer, &[self.relayer]);
        expect_custom(&twice, DreggError::FiatReleaseRefused as u32, "fiat_release_twice");
    }
}
