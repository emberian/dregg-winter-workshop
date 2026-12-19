//! Row-lab uploads. Requires an SBF verifier built with `row-verifier`.
pub mod market;
pub mod order;
pub mod rescue;
use super::{
    system_program, upload_packets_v1, zk_ix, zk_write, AccountMeta, Address, Instruction,
};
pub use dsig_solana_wire::row_tree::suffix::Schedule;
use dsig_solana_wire::{keccak::HostKeccak256, row_stage::*};
#[derive(Clone, Copy)]
pub struct RentLease {
    pub sponsor: Address,
    pub deadline: u64,
}
impl RentLease {
    /// Compute locally from the sponsor's policy. No statement, proof
    /// or caller-provided account address participates in funding.
    pub fn reserve(&self, verifier: Address, writer: Address) -> Address {
        Address::find_program_address(
            &[
                RESERVE,
                self.sponsor.as_ref(),
                writer.as_ref(),
                &self.deadline.to_le_bytes(),
            ],
            &verifier,
        )
        .0
    }

    /// Plain system transfer. The balance caps concurrent advances.
    pub fn fund(&self, verifier: Address, writer: Address, lamports: u64) -> Instruction {
        crate::spine_vault::ix_fund_zk_spine_vault(
            &self.sponsor,
            &self.reserve(verifier, writer),
            lamports,
        )
    }

    /// Gross fee budget for one processed turn per outstanding stage
    /// and the final recall. Use a complete, confirmed post-expiry scan.
    /// This excludes unrelated failures, retries and charges above the cap.
    pub fn exit_budget(&self, slot: u64, stages: usize, max_fee: u64) -> Option<u64> {
        if slot < self.deadline {
            return None;
        }
        u64::try_from(stages)
            .ok()?
            .checked_add(1)?
            .checked_mul(max_fee)
    }

    /// Sponsor-only strategy. After each processed packet, read the
    /// confirmed bank again. Pass a live stage header for this line, or
    /// None only after checking there are no stages left. A competing
    /// sweep counts as progress even if this packet has already been sent.
    pub fn exit_turn(
        &self,
        verifier: Address,
        writer: Address,
        slot: u64,
        observed: Option<(Address, Address, &[u8])>,
    ) -> Option<Instruction> {
        if slot < self.deadline {
            return None;
        }
        let Some((stage, owner, data)) = observed else {
            return Some(self.reclaim(verifier, writer, true));
        };
        if data.get(FUNDER..DEADLINE)? != self.reserve(verifier, writer).as_ref()
            || data.get(DEADLINE..LEASE_HEADER)? != self.deadline.to_le_bytes()
            || data.get(WRITER..EXPECTED)? != writer.as_ref()
        {
            return None;
        }
        sweep_expired_stage(self.sponsor, verifier, stage, owner, data, slot)
    }

    /// With the sponsor signature, withdraw idle liquidity early. After
    /// expiry any payer can return the balance to the original sponsor.
    pub fn reclaim(&self, verifier: Address, writer: Address, early: bool) -> Instruction {
        let mut data = vec![CLOSE];
        data.extend_from_slice(writer.as_ref());
        data.extend_from_slice(&self.deadline.to_le_bytes());
        zk_ix(
            &verifier,
            vec![
                AccountMeta::new(self.sponsor, early),
                AccountMeta::new(self.reserve(verifier, writer), false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data,
        )
    }
}

/// A keeper needs just the first LEASE_HEADER bytes from a program
/// account scan. Anyone may return stranded funds to the recorded
/// reserve. The program independently checks the clock and destination.
pub fn sweep_expired_stage(
    keeper: Address,
    verifier: Address,
    stage: Address,
    owner: Address,
    data: &[u8],
    slot: u64,
) -> Option<Instruction> {
    if verifier != owner
        || data.get(..8) != Some(MAGIC)
        || payload_start(data)? != LEASE_HEADER
        || slot < u64::from_le_bytes(data[DEADLINE..LEASE_HEADER].try_into().ok()?)
    {
        return None;
    }
    let reserve = Address::new_from_array(data[FUNDER..DEADLINE].try_into().ok()?);
    if Address::find_program_address(
        &[
            MAGIC,
            &data[WRITER..EXPECTED],
            &data[EXPECTED..PROFILE],
            reserve.as_ref(),
        ],
        &verifier,
    )
    .0 != stage
    {
        return None;
    }
    Some(zk_ix(
        &verifier,
        vec![
            AccountMeta::new(reserve, false),
            AccountMeta::new(stage, false),
            AccountMeta::new(keeper, true),
        ],
        vec![CLOSE],
    ))
}

#[derive(Clone, Copy)]
pub struct RowStage {
    pub lease: Option<RentLease>,
    pub verifier: Address,
    pub writer: Address,
    pub address: Address,
    pub commitment: [u8; 32],
    pub schedule: Schedule,
}
impl RowStage {
    pub fn new(
        verifier: Address,
        writer: Address,
        schedule: Schedule,
        statement: &[u8],
    ) -> Option<Self> {
        let commitment = expected(&HostKeccak256, schedule, statement)?;
        let address =
            Address::find_program_address(&[MAGIC, writer.as_ref(), &commitment], &verifier).0;
        Some(Self {
            lease: None,
            verifier,
            writer,
            address,
            commitment,
            schedule,
        })
    }
    /// Use an allowance funded once for this writer, verifier and
    /// deadline. The sponsor never signs a proof packet.
    pub fn leased(mut self, sponsor: Address, deadline: u64) -> Self {
        let lease = RentLease { sponsor, deadline };
        let reserve = lease.reserve(self.verifier, self.writer);
        self.address = Address::find_program_address(
            &[
                MAGIC,
                self.writer.as_ref(),
                &self.commitment,
                reserve.as_ref(),
            ],
            &self.verifier,
        )
        .0;
        self.lease = Some(lease);
        self
    }
    /// Writer-initiated close. A bonded stage must wait for expiry.
    pub fn close(&self) -> Instruction {
        self.close_by(self.writer)
    }

    /// For an expired lease the signer receives the sweep reward.
    pub fn close_by(&self, keeper: Address) -> Instruction {
        let mut accounts = vec![
            AccountMeta::new(
                self.lease
                    .map_or(self.writer, |l| l.reserve(self.verifier, self.writer)),
                self.lease.is_none(),
            ),
            AccountMeta::new(self.address, false),
        ];
        if self.lease.is_some() {
            accounts.push(AccountMeta::new(keeper, true));
        }
        zk_ix(&self.verifier, accounts, vec![CLOSE])
    }
    pub fn crank(&self, steps: u8) -> Instruction {
        zk_ix(
            &self.verifier,
            vec![AccountMeta::new(self.address, false)],
            vec![CRANK, steps],
        )
    }
    pub fn phase(&self, owner: Address, data: &[u8]) -> Option<u8> {
        if owner != self.verifier
            || data.get(..8) != Some(MAGIC)
            || data.len() < HEADER
            || data[WRITER..EXPECTED] != self.writer.to_bytes()
            || data[EXPECTED..PROFILE] != self.commitment
            || data[PROFILE] != profile(self.schedule)
            || data[PHASE] > COMPLETE
        {
            return None;
        }
        match (payload_start(data)?, self.lease) {
            (HEADER, None) => {}
            (LEASE_HEADER, Some(lease))
                if data[FUNDER..DEADLINE]
                    == lease.reserve(self.verifier, self.writer).to_bytes()
                    && data[DEADLINE..LEASE_HEADER] == lease.deadline.to_le_bytes() => {}
            _ => return None,
        }
        Some(data[PHASE])
    }
    /// The sole signer is the writer. Use signed v1 with a 1.4M CU limit.
    pub fn packets(
        &self,
        statement: &[u8],
        proof: &[u8],
        first_step: bool,
    ) -> Option<Vec<Vec<Instruction>>> {
        if expected(&HostKeccak256, self.schedule, statement)? != self.commitment
            || proof.get(..8) != Some(tag(self.schedule))
        {
            return None;
        }
        let len = statement.len().checked_add(proof.len())?;
        let off = if self.lease.is_some() { LEASE_HEADER } else { HEADER };
        let total = size(len)? + (off - HEADER);
        let mut data = vec![INIT];
        data.extend_from_slice(&self.commitment);
        data.push(profile(self.schedule));
        data.extend_from_slice(&(len as u32).to_le_bytes());
        let mut init = zk_ix(
            &self.verifier,
            vec![
                AccountMeta::new(self.writer, true),
                AccountMeta::new(self.address, false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data,
        );
        let finish = if first_step {
            vec![self.crank(1)]
        } else {
            vec![]
        };
        if let Some(lease) = self.lease {
            init.accounts.push(AccountMeta::new(
                lease.reserve(self.verifier, self.writer),
                false,
            ));
            init.data.extend_from_slice(lease.sponsor.as_ref());
            init.data.extend_from_slice(&lease.deadline.to_le_bytes());
        }
        upload_packets_v1(
            &self.writer,
            init,
            |off, chunk| {
                zk_write(
                    &self.verifier,
                    &self.writer,
                    &self.address,
                    WRITE,
                    off,
                    chunk,
                )
            },
            finish,
            &[statement, proof].concat(),
            off,
            total,
        )
    }
}

use dsig_solana_wire::row_vault as v;

/// The registry and backing are unique per program, genesis and schedule.
#[derive(Clone, Copy)]
pub struct RowVault {
    pub verifier: Address,
    pub genesis: [u8; 32],
    pub schedule: Schedule,
}
/// Authenticated immutable prefix. The record key uses the *first* index
/// of the last publication, which can append one or three leaves.
pub struct RowSnapshot {
    pub leaves: Vec<u8>,
    /// Opaque recovery hints, indexed by leaf. Authenticate the bank
    /// reader and recompute the note commitment after decoding each hint.
    pub capsules: Vec<(u64, [u8; 32])>,
    pub root: [u8; 32],
    pub first: u64,
}

impl RowSnapshot {
    pub fn next(&self) -> u64 {
        (self.leaves.len() / 32) as u64
    }
}

impl RowVault {
    pub fn address(&self) -> Address {
        Address::find_program_address(
            &[v::POOL, &self.genesis, &[profile(self.schedule)]],
            &self.verifier,
        )
        .0
    }
    pub fn scope(&self) -> [u8; 32] {
        v::scope(
            &HostKeccak256,
            self.verifier.as_array(),
            &self.genesis,
            self.address().as_array(),
        )
    }
    fn derive(&self, tag: &[u8], key: &[u8]) -> Address {
        Address::find_program_address(&[tag, self.address().as_ref(), key], &self.verifier).0
    }
    pub fn record(&self, first: u64) -> Address {
        self.derive(v::RECORD, &first.to_le_bytes())
    }
    /// Read the marker from an independently authenticated, current
    /// bank. A known historical root alone does not establish unspentness.
    pub fn spent_marker(&self, nullifier: &[u8; 32]) -> Address {
        self.derive(v::SPENT, nullifier)
    }

    /// Restore the committed prefix from public accounts, even after
    /// all proof stages have been reclaimed. Read the pool first to
    /// pin a consistent append count. A concurrent append is harmless.
    /// Supply an authenticated account reader and a wallet memory bound.
    pub fn history(
        &self,
        max_leaves: usize,
        read: impl FnMut(Address) -> Option<(Address, Vec<u8>)>,
    ) -> Option<Vec<u8>> {
        self.snapshot(max_leaves, read).map(|s| s.leaves)
    }

    /// Return the authenticated publication key and root alongside the
    /// prefix. No mutable proof stage or retained sender state is needed.
    pub fn snapshot(
        &self,
        max_leaves: usize,
        mut read: impl FnMut(Address) -> Option<(Address, Vec<u8>)>,
    ) -> Option<RowSnapshot> {
        let address = self.address();
        let (owner, pool) = read(address)?;
        if owner != self.verifier
            || pool.len() != v::POOL_LEN
            || &pool[..8] != v::POOL
            || pool[v::TIER] != profile(self.schedule)
            || pool[v::SCOPE..v::TIER] != self.scope()
        {
            return None;
        }
        let count = usize::try_from(u64::from_le_bytes(
            pool[v::COUNT..v::COUNT + 8].try_into().ok()?,
        ))
        .ok()?;
        if count == 0 || count > max_leaves {
            return None;
        }
        let mut prefix = Vec::new();
        let mut capsules = Vec::new();
        prefix.try_reserve_exact(count.checked_mul(32)?).ok()?;
        let mut tree = [0u8; v::POOL_LEN];
        let mut first = 0;
        let mut root = [0; 32];
        while prefix.len() / 32 < count {
            first = (prefix.len() / 32) as u64;
            let (owner, data) = read(self.record(first))?;
            let bytes = v::leaf_bytes(data.len())?;
            if owner != self.verifier
                || &data[..8] != v::RECORD
                || &data[8..40] != address.as_ref()
                || data[v::FIRST..v::LEAVES] != first.to_le_bytes()
            {
                return None;
            }
            if bytes / 32 > count - prefix.len() / 32 {
                return None;
            }
            if data.len() == v::CAPSULE_LEN {
                capsules.push((first, data[v::DEPOSIT_LEN..].try_into().ok()?));
            }
            for leaf in data[v::LEAVES..v::LEAVES + bytes].as_chunks::<32>().0 {
                root = v::append(&HostKeccak256, &mut tree, *leaf)?;
                prefix.extend_from_slice(leaf);
            }
            if root != data[v::ROOT..v::FIRST] {
                return None;
            }
        }
        (prefix.len() / 32 == count && pool[v::FRONTIER..] == tree[v::FRONTIER..]).then_some(
            RowSnapshot {
                leaves: prefix,
                capsules,
                root,
                first,
            },
        )
    }

    pub fn deposit(
        &self,
        payer: Address,
        first: u64,
        amount: u64,
        owner: [u8; 32],
        salt: [u8; 24],
    ) -> Instruction {
        let mut data = vec![v::DEPOSIT];
        data.extend_from_slice(&self.genesis);
        data.push(profile(self.schedule));
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&owner);
        data.extend_from_slice(&salt);
        zk_ix(
            &self.verifier,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(self.address(), false),
                AccountMeta::new(self.record(first), false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data,
        )
    }

    /// Preserve the receiver's opaque recovery hint on the deposit record.
    /// Deposit fields themselves are public. Use an authenticated invoice.
    pub fn deposit_with_capsule(
        &self,
        payer: Address,
        first: u64,
        amount: u64,
        owner: [u8; 32],
        salt: [u8; 24],
        capsule: &[u8; 32],
    ) -> Instruction {
        let mut ix = self.deposit(payer, first, amount, owner, salt);
        ix.data.extend_from_slice(capsule);
        ix
    }

    /// Resume from an authenticated account read. The final packet runs
    /// the last scalar step, pays and reclaims rent atomically. If a
    /// concurrent append changes the next record, retry on fresh state.
    pub fn next_packet(
        &self,
        stage: &RowStage,
        owner: Address,
        data: &[u8],
        known: u64,
        next: u64,
    ) -> Option<Vec<Instruction>> {
        self.next_packet_by(stage.writer, stage, owner, data, known, next)
    }

    /// Any relayer can pay for the final record and nullifiers. A leased
    /// stage closes to its funder inside the vault instruction. A different
    /// payer cannot close a self-funded stage on behalf of its writer.
    pub fn next_packet_by(
        &self,
        payer: Address,
        stage: &RowStage,
        owner: Address,
        data: &[u8],
        known: u64,
        next: u64,
    ) -> Option<Vec<Instruction>> {
        let phase = stage.phase(owner, data)?;
        if phase == WRITING && data[LENGTH..LENGTH + 4] != data[WRITTEN..WRITTEN + 4] {
            return None;
        }
        let mut packet = Vec::new();
        if phase != COMPLETE {
            packet.push(stage.crank(1));
        }
        if phase == COMPLETE || (phase == SCALAR && data[SCALAR_DONE] == SCALAR_STEPS - 1) {
            let start = payload_start(data)?;
            let statement = data.get(start..start + STATEMENT)?.try_into().ok()?;
            packet.push(self.spend(payer, stage, statement, known, next)?);
            if stage.lease.is_none() && stage.writer == payer {
                packet.push(stage.close());
            }
        }
        Some(packet)
    }
    /// Reference a known published root and append at the current count.
    /// On concurrent appends only this instruction needs to be rebuilt.
    pub fn spend(
        &self,
        payer: Address,
        stage: &RowStage,
        statement: &[u8; STATEMENT],
        known: u64,
        next: u64,
    ) -> Option<Instruction> {
        let io = &statement[dsig_solana_wire::row_vault::PUBLIC];
        if stage.verifier != self.verifier
            || profile(stage.schedule) != profile(self.schedule)
            || io[..32] != self.scope()
            || expected(&HostKeccak256, self.schedule, statement)? != stage.commitment
        {
            return None;
        }
        let destination = if io[256..288] == [0; 32] {
            payer
        } else {
            Address::new_from_array(io[320..352].try_into().ok()?)
        };
        // A canonical full exit has no dependency on the next append
        // address. Reuse the read-only root in the unused account slot.
        let publication = if io[256..288] != [0; 32] && v::padded_from(&HostKeccak256, io, 0) {
            AccountMeta::new_readonly(self.record(known), false)
        } else {
            AccountMeta::new(self.record(next), false)
        };
        let mut spend = zk_ix(
            &self.verifier,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(self.address(), false),
                AccountMeta::new_readonly(stage.address, false),
                AccountMeta::new_readonly(self.record(known), false),
                publication,
                AccountMeta::new(self.spent_marker(io[64..96].try_into().ok()?), false),
                AccountMeta::new(self.spent_marker(io[96..128].try_into().ok()?), false),
                AccountMeta::new(destination, false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            vec![v::SPEND],
        );
        if let Some(lease) = stage.lease {
            spend.accounts[2].is_writable = true;
            spend.accounts.push(AccountMeta::new(
                lease.reserve(self.verifier, stage.writer),
                false,
            ));
            spend.accounts.push(AccountMeta::new(stage.writer, false));
        }
        Some(spend)
    }
}

/// Fixed service quote for a native transfer. The wallet authorizes
/// exactly total lamports of public withdrawal to destination(). The
/// two fixed shares and the remaining completion bounty are public.
#[derive(Clone, Copy)]
pub struct RowFeeQuote {
    pub total: u64,
    pub capital_bps: u16,
    pub upload_bps: u16,
    pub sponsor: Address,
    pub writer: Address,
}

impl RowFeeQuote {
    pub fn shares(&self) -> Option<[u64; 3]> {
        v::fee_shares(self.total, self.capital_bps, self.upload_bps)
    }

    fn rates(&self) -> [u8; 4] {
        let [a, b] = self.capital_bps.to_le_bytes();
        let [c, d] = self.upload_bps.to_le_bytes();
        [a, b, c, d]
    }

    /// Set this full address as memo and its last twenty bytes as
    /// recipient. The total is bound separately by the withdrawal field.
    pub fn destination(&self, verifier: Address) -> Option<Address> {
        self.shares()?;
        Some(
            Address::find_program_address(
                &[
                    v::FEE,
                    self.sponsor.as_ref(),
                    self.writer.as_ref(),
                    &self.rates(),
                ],
                &verifier,
            )
            .0,
        )
    }

    /// Reject a different public amount, fee route or underwriting pair
    /// before the relay pays for the first upload.
    pub fn check(&self, stage: &RowStage, statement: &[u8; STATEMENT]) -> Option<()> {
        self.check_send(stage, statement, None)
    }

    /// Bind the recovery hint before financing the proof. A general
    /// transfer without a capsule still publishes all three outputs.
    pub fn check_send(
        &self,
        stage: &RowStage,
        statement: &[u8; STATEMENT],
        capsule: Option<&[u8; 32]>,
    ) -> Option<()> {
        let io = &statement[dsig_solana_wire::row_vault::PUBLIC];
        let dest = self.destination(stage.verifier)?;
        let memo = match capsule {
            Some(c) if v::padded_from(&HostKeccak256, io, 1) => {
                v::send_memo(&HostKeccak256, dest.as_array(), c)?
            }
            Some(_) => return None,
            None => dest.to_bytes(),
        };
        if stage.lease?.sponsor != self.sponsor
            || stage.writer != self.writer
            || expected(&HostKeccak256, stage.schedule, statement)? != stage.commitment
            || io[224..280] != [0; 56]
            || io[280..288] != self.total.to_be_bytes()
            || io[288..300] != [0; 12]
            || io[300..320] != dest.as_ref()[12..]
            || io[320..352] != memo
        {
            return None;
        }
        Some(())
    }

    /// Prepare the next crank or the atomic spend and distribution packet.
    /// Re-check the public fee route from the authenticated account so
    /// a substitute payer can finish without the original upload bytes.
    pub fn next_packet(
        &self,
        vault: &RowVault,
        stage: &RowStage,
        owner: Address,
        data: &[u8],
        closer: Address,
        known: u64,
        next: u64,
    ) -> Option<Vec<Instruction>> {
        self.next_send_packet(vault, stage, owner, data, closer, known, next, None)
    }

    pub fn next_send_packet(
        &self,
        vault: &RowVault,
        stage: &RowStage,
        owner: Address,
        data: &[u8],
        closer: Address,
        known: u64,
        next: u64,
        capsule: Option<&[u8; 32]>,
    ) -> Option<Vec<Instruction>> {
        let start = payload_start(data)?;
        self.check_send(stage, data.get(start..start + STATEMENT)?.try_into().ok()?, capsule)?;
        let mut packet = vault.next_packet_by(closer, stage, owner, data, known, next)?;
        let last = packet.last_mut()?;
        if last.data.first() == Some(&v::SPEND) {
            if let Some(c) = capsule {
                last.accounts.get_mut(7)?.pubkey = self.destination(vault.verifier)?;
                last.data.extend_from_slice(c);
            }
            packet.push(self.distribute(vault.verifier, closer)?);
        }
        Some(packet)
    }

    /// Append to the same transaction as spend. A standalone invocation
    /// can also distribute a balance left behind by a bare spend.
    pub fn distribute(&self, verifier: Address, closer: Address) -> Option<Instruction> {
        let mut data = vec![v::SPLIT_FEE];
        data.extend_from_slice(&self.rates());
        Some(zk_ix(
            &verifier,
            vec![
                AccountMeta::new(self.destination(verifier)?, false),
                AccountMeta::new(self.sponsor, false),
                AccountMeta::new(self.writer, false),
                AccountMeta::new(closer, true),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data,
        ))
    }
}

/// Sponsored full withdrawal. The public withdrawal is gross. The verifier
/// debits it once and pays the recipient and all three operators atomically.
#[derive(Clone, Copy)]
pub struct RowExitQuote {
    pub fee: RowFeeQuote,
    pub recipient: Address,
    pub gross: u64,
}

impl RowExitQuote {
    fn terms(&self) -> [u8; 12] {
        let mut t = [0; 12];
        t[..4].copy_from_slice(&self.fee.rates());
        t[4..].copy_from_slice(&self.fee.total.to_le_bytes());
        t
    }

    pub fn net(&self) -> Option<u64> {
        self.fee.shares()?;
        self.gross.checked_sub(self.fee.total).filter(|&n| n > 0)
    }

    /// Check the wallet floor and the capital, writer and closer cost caps
    /// before committing to this exact price. The closer cap should include
    /// the durable marker outlay and any retries it is prepared to absorb.
    pub fn covers(&self, costs: [u64; 3], min_net: u64) -> bool {
        market::exit_range(
            self.fee.capital_bps,
            self.fee.upload_bps,
            costs,
            self.gross,
            min_net,
        )
        .is_some_and(|prices| prices.contains(&self.fee.total))
    }

    pub fn memo(&self, verifier: Address) -> Option<[u8; 32]> {
        self.net()?;
        v::exit_memo(
            &HostKeccak256, verifier.as_array(), self.recipient.as_array(),
            self.fee.sponsor.as_array(), self.fee.writer.as_array(), &self.terms(),
        )
    }

    pub fn check(&self, stage: &RowStage, statement: &[u8; STATEMENT]) -> Option<()> {
        let io = &statement[dsig_solana_wire::row_vault::PUBLIC];
        if stage.lease?.sponsor != self.fee.sponsor
            || stage.writer != self.fee.writer
            || expected(&HostKeccak256, stage.schedule, statement)? != stage.commitment
            || io[224..280] != [0; 56]
            || io[280..288] != self.gross.to_be_bytes()
            || io[288..300] != [0; 12]
            || io[300..320] != self.recipient.as_ref()[12..]
            || io[320..352] != self.memo(stage.verifier)?
        {
            return None;
        }
        Some(())
    }

    pub fn next_packet(
        &self, vault: &RowVault, stage: &RowStage, owner: Address, data: &[u8],
        closer: Address, known: u64, next: u64,
    ) -> Option<Vec<Instruction>> {
        let start = payload_start(data)?;
        self.check(stage, data.get(start..start + STATEMENT)?.try_into().ok()?)?;
        let mut packet = vault.next_packet_by(closer, stage, owner, data, known, next)?;
        let last = packet.last_mut()?;
        if last.data.first() == Some(&v::SPEND) {
            last.accounts.get_mut(7)?.pubkey = self.recipient;
            last.accounts.push(AccountMeta::new(self.fee.sponsor, false));
            last.data.extend_from_slice(&self.terms());
        }
        Some(packet)
    }
}
