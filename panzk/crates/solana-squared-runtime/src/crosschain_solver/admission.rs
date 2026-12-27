// SPDX-License-Identifier: AGPL-3.0-or-later
//! KeccakSlabVerifierJ128 and WhirOrderGate. The authority registers the
//! anchor independently. The solver proves against that exact anchor, using
//! the immutable records.wprg of the deployment, then asks the verifier for
//! the hand-off words by eth_call before sending either transaction.

use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{encode_vk_payload, os_entropy, prove_solana_slab_with_tier, solve_lean_wprg_trace, verify_solana_slab_host};
use dsig_solana_wire::wprg::WprgView;

use super::Word;

use dreggference_wire::interchain::{EscrowLifecycle, EvmDreggFiNote, SolanaOpenOrder};
use dreggference_wire::solana_fill::{SolanaFillLane, origin::{AdmissionError, RelayBounds, Reservation}};

/// Only a finalized, funded origin PDA can authorize a forward SOL order.
/// The adapter, deployment and relay bounds are the solver's local policy.
pub fn admit_solana_fill(
    rpc: &impl crate::l1::L1Rpc, lane: &SolanaFillLane, adapter: Word, bounds: RelayBounds, intent: Word,
    order: &SolanaOpenOrder, now: u64, delivered: u128, payout: Word,
) -> Result<([u8; 516], EvmDreggFiNote), AdmissionError> {
    use dreggference_wire::solana_fill::origin::SEED;
    use solana_address::Address;
    let (key, _) = Address::find_program_address(&[SEED, &intent], &Address::new_from_array(lane.program));
    let mut bank = rpc.finalized_accounts(&[key]).map_err(|_| AdmissionError::InvalidReservation)?;
    let account = bank.pop().flatten().filter(|a| bank.is_empty() && a.owner == lane.program && !a.executable)
        .ok_or(AdmissionError::InvalidReservation)?;
    let r = Reservation::unpack(&account.data).ok_or(AdmissionError::InvalidReservation)?;
    let rent = rpc.rent_exempt_minimum(account.data.len()).map_err(|_| AdmissionError::InvalidReservation)?;
    if r.terms.intent_id() != intent || r.terms.sell_amount > u128::from(account.lamports.saturating_sub(rent)) {
        return Err(AdmissionError::InvalidReservation);
    }
    checked_fill(lane, adapter, bounds, &r, order, now, delivered, payout)
}

fn checked_fill(
    lane: &SolanaFillLane, adapter: Word, bounds: RelayBounds, r: &Reservation,
    order: &SolanaOpenOrder, now: u64, delivered: u128, payout: Word,
) -> Result<([u8; 516], EvmDreggFiNote), AdmissionError> {
    bounds.check_rule(r.rule)?;
    if r.status != EscrowLifecycle::Open || r.spine != lane.spine_scope || r.adapter != adapter
        || now >= r.terms.expiry_timestamp
    {
        return Err(AdmissionError::InvalidReservation);
    }
    r.terms.validate().map_err(AdmissionError::Fill)?;
    lane.calldata(order, &r.terms, delivered, payout).map_err(AdmissionError::Fill)
}

/// Gas and size limits for an ordinary type-2 call with an empty access
/// list. Even allowing 32 bytes for every integer and the RLP lengths,
/// the signed envelope adds less than 512 bytes.
pub const GAS_LIMIT: u64 = (1 << 24) - 1;
const MAX_DATA: usize = 131_072 - 512;
const HEADER: usize = 44;
const STATE: usize = 64 * 32;
const VERDICT: u16 = 918;

#[derive(Clone, Copy)]
pub struct Batch {
    pub seq: u64,
    pub root: Word,
    pub anchor: Word,
    pub bank_hash: Word,
}

pub(super) fn word(n: u64) -> Word {
    let mut w = [0; 32];
    w[24..].copy_from_slice(&n.to_be_bytes());
    w
}

pub(super) fn call(signature: &str, words: &[Word]) -> Vec<u8> {
    [&H.keccak256(signature.as_bytes())[..4], words.as_flattened()].concat()
}

fn dynamic(mut head: Vec<u8>, data: &[u8]) -> Vec<u8> {
    head.extend(word(data.len() as u64));
    head.extend(data);
    head.resize(head.len() + (32 - data.len() % 32) % 32, 0);
    head
}

fn limbs(bytes: &Word) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()))
}

impl Batch {
    // SolanaRecordsWprg.recordsWitnessInputs. The statement hashes ABI words,
    // while the verifier's public block contains little-endian u64s.
    fn witness(&self, program: &Word, genesis: &Word) -> Vec<u64> {
        let statement = H.keccak256_slices(&[b"DRGXC/RECORDS/v1", &[0; 16], program, genesis, &word(self.seq), &self.root, &self.anchor]);
        let mut inputs: Vec<_> = limbs(&statement).chain(limbs(program)).chain(limbs(genesis)).collect();
        inputs.push(self.seq);
        inputs.extend(limbs(&self.root).chain(limbs(&self.anchor)).chain(limbs(&self.bank_hash)));
        inputs
    }

    /// The verification key is a local deployment pin, never supplied by an order.
    pub fn prove(&self, program: &Word, genesis: &Word, wprg: &[u8], pin: Word) -> Result<Admission, String> {
        if self.seq == 0 || self.seq >= 1 << 63 || self.anchor == [0; 32] || self.bank_hash == [0; 32] {
            return Err("missing batch sequence, bank or anchor".into());
        }
        let (vk, digest) = encode_vk_payload(wprg, &[], &[]);
        if digest != pin {
            return Err("records key differs from the gate's pin".into());
        }
        let circuit = WprgView::parse(wprg).ok_or("invalid records circuit")?;
        let trace = solve_lean_wprg_trace(&circuit, &self.witness(program, genesis)).ok_or("invalid records witness")?;
        if trace.get(VERDICT as usize) != Some(&1) {
            return Err("the anchor does not authenticate this batch".into());
        }
        let public: Vec<_> = (0..21).chain([VERDICT]).map(|i| (i, trace[i as usize])).collect();
        let entropy = os_entropy().map_err(|e| e.to_string())?;
        let proved = prove_solana_slab_with_tier(&vk, &trace, &public, SolanaSecurityTier::EvmJohnson128, &entropy);
        verify_solana_slab_host(&vk, &proved).map_err(|e| format!("records proof refused locally ({e})"))?;
        Admission::split(*self, digest, proved.statements_root, &vk, &proved.proof_bytes)
    }
}

pub struct Admission {
    batch: Batch,
    preview: Vec<u8>,
    opening: Vec<u8>,
}

impl Admission {
    fn split(batch: Batch, key: Word, statements: Word, vk: &[u8], proof: &[u8]) -> Result<Self, String> {
        if proof.len() < HEADER || proof[4] != 3 {
            return Err("expected a format-3 proof".into());
        }
        let outer = 5 + 3 * (7 + usize::from(proof[7]));
        let inner = 3 + 2 * (7 + usize::from(proof[6]));
        let cursor = HEADER + usize::from(u16::from_le_bytes([proof[10], proof[11]])) + 24 * (outer + inner);
        if cursor >= proof.len() || vk.len() > MAX_DATA || proof.len() > MAX_DATA {
            return Err("missing or oversized commitment opening".into());
        }
        let front = [&(vk.len() as u32).to_be_bytes()[..], vk, &proof[..cursor]].concat();
        let preview = dynamic(call("stageFront(bytes32,bytes32,bytes,bytes32)", &[key, statements, word(128), word(0)]), &front);
        if preview.len() >= MAX_DATA {
            return Err("stageFront exceeds the transaction limit".into());
        }
        Ok(Self { batch, preview, opening: [&proof[..HEADER], &proof[cursor..]].concat() })
    }

    /// Simulate at the verifier. This call has a zero digest and is never broadcast.
    pub fn preview(&self) -> &[u8] {
        &self.preview
    }

    /// Return the two calls, respectively to the verifier and the gate.
    pub fn transactions(self, state: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
        if state.len() != STATE || state[STATE - 32..] != word(HEADER as u64) {
            return Err("invalid stageFront hand-off or cursor".into());
        }
        let mut head = call("pcsVerify(uint256[64],bytes)", &[]);
        head.extend(state);
        head.extend(word((STATE + 32) as u64));
        let packet = dynamic(head, &self.opening);
        let mut front = self.preview;
        front[100..132].copy_from_slice(&H.keccak256(&packet));
        let b = self.batch;
        let admit = dynamic(call("admitBatch(bytes32,uint64,bytes32,bytes)", &[b.root, word(b.seq), b.anchor, word(128)]), &packet);
        if admit.len() >= MAX_DATA {
            return Err("admitBatch exceeds the transaction limit".into());
        }
        Ok((front, admit))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forward_fill_checks_the_funded_timer() {
        use dreggference_wire::interchain::CrossChainCoReceiptTerms;
        use dreggference_wire::solana_fill::origin::RefundRule;
        use dreggference_wire::protocol::NATIVE_SOL_MINT;

        let lane = SolanaFillLane { program: [1; 32], genesis: [2; 32], origin_pool: [3; 32], chain_id: 4,
            vault: [5; 20], target_pool: [6; 32], spine_scope: [7; 32] };
        let order = SolanaOpenOrder { salt: [8; 32] };
        let terms = CrossChainCoReceiptTerms {
            origin_chain_scope: dreggference_wire::interchain::solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool),
            target_chain_scope: dreggference_wire::interchain::evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool),
            origin_nullifier: [9; 32], sell_asset: NATIVE_SOL_MINT, sell_amount: 73,
            buy_asset: [0; 32], min_buy_amount: 19, receive_precommit: [10; 32],
            owner_root: [11; 32], target_proceeds_cm: [0; 32], expiry_timestamp: 100,
            drglink_bus_commit48: [12; 48], nonce: order.intent_nonce(lane.scope()).unwrap(),
        };
        let adapter = [13; 32];
        let mut reservation = Reservation {
            terms, maker: [14; 32], adapter, spine: lane.spine_scope, rule: RefundRule::decode(10),
            status: EscrowLifecycle::Open, delivered: 0, destination_index: 0,
        };
        let mut raw = [0; Reservation::LEN];
        reservation.pack(&mut raw).unwrap();
        let bounds = |delay| RelayBounds { max_clock_skew: 5, max_relay_delay: delay };
        let admit = |raw: &[u8], delay| checked_fill(&lane, adapter, bounds(delay), &Reservation::unpack(raw).unwrap(), &order, 90, 19, [15; 32]);
        assert_eq!(admit(&raw, 16).unwrap().0, lane.calldata(&order, &terms, 19, [15; 32]).unwrap().0);
        assert_eq!(admit(&raw, 17).err(), Some(AdmissionError::UnsafeRefundWindow));
        assert!(bounds(u64::MAX).check(u64::MAX, 3).is_err());
        assert!(bounds(u64::MAX).check(u64::MAX, 4).is_ok());
        #[cfg(feature = "litesvm-backend")]
        {
            use solana_address::Address;
            use dreggference_wire::solana_fill::origin::SEED;
            // Populate a bank directly with the bytes the origin program packs.
            let rpc = crate::l1::LiteSvmRpc::new(&[45; 32], crate::vault_program::LEAN).unwrap();
            let id = terms.intent_id();
            let pda = Address::find_program_address(&[SEED, &id], &Address::new_from_array(lane.program)).0.to_bytes();
            let check = |delay| admit_solana_fill(&rpc, &lane, adapter, bounds(delay), id, &order, 90, 19, [15; 32]);
            assert_eq!(check(16).err(), Some(AdmissionError::InvalidReservation));
            rpc.put(&pda, &[41; 32], raw.to_vec()).unwrap();
            assert_eq!(check(16).err(), Some(AdmissionError::InvalidReservation));
            rpc.put(&pda, &lane.program, raw.to_vec()).unwrap();
            assert_eq!(check(16).err(), Some(AdmissionError::InvalidReservation));
            rpc.airdrop(&pda, 73).unwrap();
            assert_eq!(check(17).err(), Some(AdmissionError::UnsafeRefundWindow));
            assert_eq!(check(16).unwrap().0, admit(&raw, 16).unwrap().0);
        }
        reservation.request(111).unwrap();
        reservation.pack(&mut raw).unwrap();
        assert_eq!(admit(&raw, 16).err(), Some(AdmissionError::InvalidReservation));
    }

    #[test]
    fn stage_commits_to_the_exact_rebased_call() {
        let batch = Batch { seq: 42, root: [1; 32], anchor: [2; 32], bank_hash: [3; 32] };
        let mut proof = vec![0; 3000];
        proof[4] = 3;
        proof[12..44].fill(7);
        let cursor = HEADER + 24 * (5 + 21 + 3 + 14);
        proof[cursor..].fill(9);
        let make = || Admission::split(batch, [4; 32], [5; 32], &[6; 20], &proof).unwrap();
        let mut state = [0; STATE];
        assert!(make().transactions(&state).is_err());
        state[STATE - 1] = 44;
        let (front, admit) = make().transactions(&state).unwrap();
        assert_eq!(front[132..164], word((24 + cursor) as u64));
        assert_eq!(admit[4..36], batch.root);
        assert_eq!(admit[68..100], batch.anchor);
        // The enclosing bytes argument pads the PCS call by 28 bytes.
        let len = u64::from_be_bytes(admit[156..164].try_into().unwrap()) as usize;
        let packet = &admit[164..164 + len];
        assert_eq!(admit[164 + len..], [0; 28]);
        assert_eq!(front[100..132], H.keccak256(packet));
        assert_eq!(packet[4..4 + STATE], state);
        let opening = &packet[4 + STATE + 64..];
        assert_eq!(opening[..HEADER], proof[..HEADER]);
        assert_eq!(opening[HEADER..HEADER + proof.len() - cursor], proof[cursor..]);
        assert!(Admission::split(batch, [0; 32], [0; 32], &[], &proof[..cursor]).is_err());
    }
}
