// SPDX-License-Identifier: AGPL-3.0-or-later
//! Instruction builders for fiat escrows decided on chain ([`dreggference_wire::fiat_escrow`],
//! opcode `124`), and the seat's side of an endorsement.
//!
//! A fiat escrow is funded by the maker's own `Pool5JoinSplit` whose first output is
//! [`FiatEscrowSpec::escrow_note`] and whose memo hash is the spec's digest
//! ([`FiatEscrowSpec::digest`]). The transaction order is: [`ix_fiat_open`] (any earlier
//! transaction), then in one transaction the JoinSplit's `EXECUTE_POOL5_JOINSPLIT` immediately
//! followed by [`ix_fiat_bind`]. A taker computes the statement context with
//! [`dreggference_wire::fiat_escrow::fiat_context`] for the proceeds note it wants paid, runs its
//! notarized session, and [`ix_fiat_post`] records the statement; every seat that signed it sends
//! [`ix_fiat_endorse`] (a seat held here signs with [`FiatSeat::sign`]); anyone sends
//! [`ix_fiat_release`] once a majority of the committee endorsed. After `terms.expiry_slot`, an
//! escrow no seat endorsed is returned to the maker by [`ix_fiat_reclaim`].

use dreggference_wire::fiat_escrow::{
    accounts as acc, encode_open, encode_post, sub, Endorsement, FiatEscrowSpec, SeatPin, Shared, WireKeccak,
    OP, SEED_FIAT_CLAIM, SEED_FIAT_ESCROW, STATEMENT_LEN,
};
use pqtlsn_sol_wire::jorts;
use pqtlsn_wire::Keccak as _;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::coreceipt_flash::{pool5_nullifier_pda, pool5_pda};
use crate::instructions_sysvar_address;
use crate::pool5_ledger::pool5_ledger_pda;

/// `[SEED_FIAT_ESCROW, pool_id, spec_digest]`.
pub fn fiat_escrow_pda(program: &Address, pool_id: &[u8; 32], spec_digest: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_FIAT_ESCROW, pool_id, spec_digest], program).0
}

/// `[SEED_FIAT_CLAIM, escrow, statement_digest]`.
pub fn fiat_claim_pda(program: &Address, escrow: &Address, statement_digest: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_FIAT_CLAIM, escrow.as_ref(), statement_digest], program).0
}

fn place(len: usize) -> Vec<AccountMeta> {
    vec![AccountMeta::new_readonly(Address::default(), false); len]
}

/// `OPEN`: `[payer (s, w), pool5, escrow (w), system]`.
pub fn ix_fiat_open(program: &Address, payer: &Address, pool_id: &[u8; 32], spec: &FiatEscrowSpec) -> Instruction {
    let digest = spec.digest(program.as_array(), pool_id);
    let mut accounts = place(acc::OPEN_LEN);
    accounts[acc::OPEN_PAYER] = AccountMeta::new(*payer, true);
    accounts[acc::OPEN_POOL5] = AccountMeta::new_readonly(pool5_pda(program, pool_id).0, false);
    accounts[acc::OPEN_ESCROW] = AccountMeta::new(fiat_escrow_pda(program, pool_id, &digest), false);
    accounts[acc::OPEN_SYSTEM] = AccountMeta::new_readonly(system_program::ID, false);
    Instruction { program_id: *program, accounts, data: encode_open(spec).to_vec() }
}

/// `BIND`: `[payer (s, w), pool5, escrow (w), nullifier (w), instructions, system]`. It must
/// directly follow the funding `EXECUTE_POOL5_JOINSPLIT` in its transaction. `nullifier` is the
/// escrow note's at the leaf the JoinSplit appends it to:
/// `FiatEscrow::nullifier_at(leaf_index, pool_scope)`.
pub fn ix_fiat_bind(
    program: &Address,
    payer: &Address,
    pool_id: &[u8; 32],
    spec_digest: &[u8; 32],
    nullifier: &[u8; 32],
) -> Instruction {
    let mut accounts = place(acc::BIND_LEN);
    accounts[acc::BIND_PAYER] = AccountMeta::new(*payer, true);
    accounts[acc::BIND_POOL5] = AccountMeta::new_readonly(pool5_pda(program, pool_id).0, false);
    accounts[acc::BIND_ESCROW] = AccountMeta::new(fiat_escrow_pda(program, pool_id, spec_digest), false);
    accounts[acc::BIND_NULLIFIER] = AccountMeta::new(pool5_nullifier_pda(program, pool_id, nullifier).0, false);
    accounts[acc::BIND_INSTRUCTIONS] = AccountMeta::new_readonly(instructions_sysvar_address(), false);
    accounts[acc::BIND_SYSTEM] = AccountMeta::new_readonly(system_program::ID, false);
    Instruction { program_id: *program, accounts, data: vec![OP, sub::BIND] }
}

/// `POST`: `[payer (s, w), escrow, claim (w), system]`: the statement and the opening of the
/// proceeds note its context names.
pub fn ix_fiat_post(
    program: &Address,
    payer: &Address,
    escrow: &Address,
    statement: &Shared,
    proceeds_owner_root: &[u8; 32],
    proceeds_salt: &[u8; 24],
) -> Instruction {
    let (bytes, digest) = statement_bytes(statement);
    let mut accounts = place(acc::POST_LEN);
    accounts[acc::POST_PAYER] = AccountMeta::new(*payer, true);
    accounts[acc::POST_ESCROW] = AccountMeta::new_readonly(*escrow, false);
    accounts[acc::POST_CLAIM] = AccountMeta::new(fiat_claim_pda(program, escrow, &digest), false);
    accounts[acc::POST_SYSTEM] = AccountMeta::new_readonly(system_program::ID, false);
    Instruction { program_id: *program, accounts, data: encode_post(&bytes, proceeds_owner_root, proceeds_salt).to_vec() }
}

/// A shared statement's bytes and its digest (`Statement::digest`).
pub fn statement_bytes(statement: &Shared) -> ([u8; STATEMENT_LEN], [u8; 32]) {
    use dreggference_wire::fiat_escrow::Statement;
    let st = Statement::Shared(*statement);
    let mut bytes = [0u8; STATEMENT_LEN];
    bytes.copy_from_slice(st.to_bytes().as_bytes());
    (bytes, st.digest(&WireKeccak))
}

/// `ENDORSE`: `[escrow (w), claim (w)]`, data `OP || ENDORSE || seat || endorsement ||
/// signature`: sol-pqtlsn's endorsement of the claim's statement and the seat's Jorts signature on
/// its digest. Any fee payer may send it; at a seat height of 16 it needs a v1 transaction.
pub fn ix_fiat_endorse(
    program: &Address,
    escrow: &Address,
    seat: u8,
    endorsement: &Endorsement,
    signature: &[u8],
) -> Instruction {
    let mut accounts = place(acc::ENDORSE_LEN);
    accounts[acc::ENDORSE_ESCROW] = AccountMeta::new(*escrow, false);
    accounts[acc::ENDORSE_CLAIM] =
        AccountMeta::new(fiat_claim_pda(program, escrow, &endorsement.statement_digest), false);
    let data = [&[OP, sub::ENDORSE, seat][..], &endorsement.to_bytes()[..], signature].concat();
    Instruction { program_id: *program, accounts, data }
}

/// `RELEASE`: `[escrow (w), claim, pool5 (w), ledger]`. Anyone may send it.
pub fn ix_fiat_release(program: &Address, pool_id: &[u8; 32], escrow: &Address, statement_digest: &[u8; 32]) -> Instruction {
    let mut accounts = place(acc::RELEASE_LEN);
    accounts[acc::RELEASE_ESCROW] = AccountMeta::new(*escrow, false);
    accounts[acc::RELEASE_CLAIM] = AccountMeta::new_readonly(fiat_claim_pda(program, escrow, statement_digest), false);
    accounts[acc::RELEASE_POOL5] = AccountMeta::new(pool5_pda(program, pool_id).0, false);
    accounts[acc::RELEASE_LEN - 1] = AccountMeta::new_readonly(pool5_ledger_pda(program, pool_id), false);
    Instruction { program_id: *program, accounts, data: vec![OP, sub::RELEASE] }
}

/// `RECLAIM`: `[escrow (w), pool5 (w), ledger]`. Anyone may send it.
pub fn ix_fiat_reclaim(program: &Address, pool_id: &[u8; 32], escrow: &Address) -> Instruction {
    let mut accounts = place(acc::RECLAIM_LEN);
    accounts[acc::RECLAIM_ESCROW] = AccountMeta::new(*escrow, false);
    accounts[acc::RECLAIM_POOL5] = AccountMeta::new(pool5_pda(program, pool_id).0, false);
    accounts[acc::RECLAIM_LEN - 1] = AccountMeta::new_readonly(pool5_ledger_pda(program, pool_id), false);
    Instruction { program_id: *program, accounts, data: vec![OP, sub::RECLAIM] }
}

/// The endorsement a seat that serves no sol-pqtlsn request gives for an escrow's claim: the
/// program and the escrow account in place of the request, the statement and its released
/// response commitment. The escrow reads only `seat` and `statement_digest`.
pub fn escrow_endorsement(
    program: &Address,
    escrow: &Address,
    seat: &[u8; 32],
    statement: &Shared,
    statement_digest: &[u8; 32],
) -> Endorsement {
    use dreggference_wire::fiat_escrow::Statement;
    Endorsement {
        program_id: program.to_bytes(),
        request: escrow.to_bytes(),
        instance: 0,
        attempt: 0,
        seat: *seat,
        statement_digest: *statement_digest,
        resp_commit: Statement::Shared(*statement).resp_commit().unwrap_or([0; 32]),
        lock: [0; 32],
        commit_by: 0,
    }
}

/// What a spec's `payment_terms` pins: `keccak256("DREGGFI/FIAT-PAYMENT/v1" || each field)`, every
/// string length-prefixed (`u32` LE), the amounts little-endian. A seat's operator checks a
/// receipt's response against the payment whose digest this is before it endorses.
pub fn payment_terms_digest(payment: &crate::dreggfi_router::PqtlsnFiatPaymentSpec) -> [u8; 32] {
    let mut h = dsig_field::keccak::Keccak256::new();
    h.update(b"DREGGFI/FIAT-PAYMENT/v1");
    for s in [
        &payment.server_name,
        &payment.request_prefix,
        &payment.expected_status,
        &payment.expected_reference,
        &payment.expected_recipient_iban_hash,
        &payment.expected_currency,
    ] {
        h.update(&(s.len() as u32).to_le_bytes());
        h.update(s.as_bytes());
    }
    h.update(&payment.min_amount_cents.to_le_bytes());
    h.update(&payment.escrow_usdc_amount.to_le_bytes());
    h.finalize()
}

/// Height of a seat's tree: `2^10` one-time leaves.
const SEAT_HEIGHT: usize = 10;

/// A committee seat held in this process: its seat id and a Jorts Everyday80 key of height 10,
/// hashed by the program's own definitions ([`pqtlsn_sol_wire::jorts`]), of which the first
/// `leaves` one-time leaves sign. The holder never signs two digests with one leaf.
pub struct FiatSeat {
    seat: [u8; 32],
    sk_seed: zeroize::Zeroizing<[u8; 32]>,
    pk: [u8; jorts::PK_LEN],
    leaves: u32,
    /// Every node of the tree, `levels[0]` the leaves and `levels[SEAT_HEIGHT]` the root.
    levels: Vec<Vec<[u8; jorts::N]>>,
}

/// The secret start of chain `c` of `leaf`: the profile's `WotsPrf` address over
/// `pk_seed || sk_seed`.
fn chain_start(pk_seed: &[u8; jorts::N], sk_seed: &[u8; 32], leaf: u32, c: u32) -> zeroize::Zeroizing<[u8; jorts::N]> {
    let hash = zeroize::Zeroizing::new(
        WireKeccak.hashv(&[&jorts::adrs(jorts::Role::WotsPrf, leaf, c, 0), pk_seed, sk_seed]),
    );
    let mut start = zeroize::Zeroizing::new([0u8; jorts::N]);
    start.copy_from_slice(&hash[..jorts::N]);
    start
}

impl FiatSeat {
    /// The seat's key. A leaf at or past `leaves` never signs, and its tree node is a public
    /// filler no signature opens.
    pub fn generate(seat: [u8; 32], sk_seed: [u8; 32], pk_seed: [u8; jorts::N], leaves: usize) -> Self {
        let sk_seed = zeroize::Zeroizing::new(sk_seed);
        let leaves = leaves.min(jorts::leaves(SEAT_HEIGHT)) as u32;
        let leaf_node = |leaf: u32| {
            let mut endpoints = [0u8; jorts::V * jorts::N];
            if leaf < leaves {
                for (c, end) in endpoints.as_chunks_mut::<{ jorts::N }>().0.iter_mut().enumerate() {
                    let start = chain_start(&pk_seed, &sk_seed, leaf, c as u32);
                    *end = jorts::chain(&WireKeccak, &pk_seed, leaf, c as u32, 0, jorts::W_STEPS, &start);
                }
            }
            jorts::leaf_digest(&WireKeccak, &pk_seed, leaf, &endpoints)
        };
        let mut levels = vec![(0..jorts::leaves(SEAT_HEIGHT) as u32).map(leaf_node).collect::<Vec<_>>()];
        for level in 0..SEAT_HEIGHT {
            let parents = levels[level]
                .as_chunks::<2>()
                .0
                .iter()
                .enumerate()
                .map(|(i, [l, r])| jorts::tree_node(&WireKeccak, &pk_seed, level as u32, i as u32, l, r))
                .collect();
            levels.push(parents);
        }
        let mut pk = [0u8; jorts::PK_LEN];
        pk[..jorts::N].copy_from_slice(&pk_seed);
        pk[jorts::N..].copy_from_slice(&levels[SEAT_HEIGHT][0]);
        Self { seat, sk_seed, pk, leaves, levels }
    }

    /// What a spec pins for this seat.
    pub fn pin(&self) -> SeatPin {
        SeatPin { seat: self.seat, jorts: self.pk, height: SEAT_HEIGHT as u8 }
    }

    /// The seat's Jorts signature, with one-time `leaf`, of `endorsement`'s digest. The salt is the
    /// digest's own prefix, so signing one endorsement again reproduces the same signature.
    pub fn sign(&self, leaf: u32, endorsement: &Endorsement) -> Option<Vec<u8>> {
        if leaf >= self.leaves {
            return None;
        }
        let digest = endorsement.digest(&WireKeccak);
        let salt: &[u8; jorts::N] = digest[..jorts::N].try_into().ok()?;
        let pk_seed: &[u8; jorts::N] = self.pk[..jorts::N].try_into().ok()?;
        let binding = jorts::message_binding(&WireKeccak, &self.pk, leaf, salt, &digest);
        let mut digits = [0u8; jorts::V];
        let ctr = (0..jorts::MAX_GRIND)
            .find(|&ctr| jorts::digits(&jorts::codeword(&WireKeccak, pk_seed, leaf, ctr, &binding), &mut digits))?;
        let mut sig = Vec::with_capacity(jorts::sig_len(SEAT_HEIGHT));
        sig.extend_from_slice(&leaf.to_le_bytes());
        sig.extend_from_slice(&ctr.to_le_bytes());
        sig.extend_from_slice(salt);
        for (c, &d) in digits.iter().enumerate() {
            let start = chain_start(pk_seed, &self.sk_seed, leaf, c as u32);
            sig.extend_from_slice(&jorts::chain(&WireKeccak, pk_seed, leaf, c as u32, 0, usize::from(d), &start));
        }
        for (level, nodes) in self.levels[..SEAT_HEIGHT].iter().enumerate() {
            sig.extend_from_slice(&nodes[(leaf as usize >> level) ^ 1]);
        }
        Some(sig)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::fiat_escrow::endorsement_checks;

    /// A seat held here signs what the program's check (sol-pqtlsn's Jorts verifier) accepts, for
    /// its own seat and statement only.
    #[test]
    fn a_seat_endorsement_checks_for_its_statement_only() {
        let seat = FiatSeat::generate([1; 32], [2; 32], [3; 20], 4);
        let mut spec_pins = [SeatPin::NONE; 4];
        spec_pins[1] = seat.pin();
        let endorsement = Endorsement {
            program_id: [4; 32],
            request: [5; 32],
            instance: 0,
            attempt: 0,
            seat: [1; 32],
            statement_digest: [6; 32],
            resp_commit: [7; 32],
            lock: [0; 32],
            commit_by: 0,
        };
        let sig = seat.sign(2, &endorsement).unwrap();
        let spec = |pins| FiatEscrowSpec { pins, ..spec_template() };
        assert!(endorsement_checks(&spec(spec_pins), 1, &[6; 32], &endorsement, &sig));
        assert!(!endorsement_checks(&spec(spec_pins), 1, &[8; 32], &endorsement, &sig));
        assert!(!endorsement_checks(&spec(spec_pins), 0, &[6; 32], &endorsement, &sig));
        let mut other_seat = endorsement;
        other_seat.seat = [9; 32];
        assert!(!endorsement_checks(&spec(spec_pins), 1, &[6; 32], &other_seat, &sig));
        assert!(seat.sign(4, &endorsement).is_none());
    }

    fn spec_template() -> FiatEscrowSpec {
        FiatEscrowSpec {
            terms: dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms {
                sell_mint: [1; 32],
                buy_mint: [2; 32],
                total_sell: 10,
                start_min_buy: 1,
                end_min_buy: 1,
                auction_start_slot: 0,
                auction_end_slot: 0,
                expiry_slot: 9,
                min_lot: 10,
                receive_precommit: [3; 32],
                owner_root: [4; 32],
                predicate_vk_digest: [0; 32],
                linked_context_digest: [0; 32],
                nonce: [5; 32],
            },
            fill_key: [6; 32],
            salt: [7; 24],
            server_id: [8; 32],
            template: [9; 32],
            payment_terms: [11; 32],
            not_before: 0,
            not_after: 1,
            seats: 2,
            threshold: 2,
            seat_keys: [10; 32],
            pins: [SeatPin::NONE; 4],
        }
    }
}
