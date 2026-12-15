//! Row-lab uploads. Requires an SBF verifier built with `row-verifier`.
use super::{
    system_program, upload_packets_v1, zk_ix, zk_write, AccountMeta, Address, Instruction,
};
pub use dsig_solana_wire::row_tree::suffix::Schedule;
use dsig_solana_wire::{keccak::HostKeccak256, row_stage::*, wire::MAX_RESIZE_STEP};
#[derive(Clone, Copy)]
pub struct RowStage {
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
            verifier,
            writer,
            address,
            commitment,
            schedule,
        })
    }
    pub fn close(&self) -> Instruction {
        zk_ix(
            &self.verifier,
            vec![
                AccountMeta::new(self.writer, true),
                AccountMeta::new(self.address, false),
            ],
            vec![CLOSE],
        )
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
        let total = size(len)?;
        let mut data = vec![INIT];
        data.extend_from_slice(&self.commitment);
        data.push(profile(self.schedule));
        data.extend_from_slice(&(len as u32).to_le_bytes());
        let init = zk_ix(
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
            0,
            total.div_ceil(MAX_RESIZE_STEP) - 1,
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
    /// Restore the committed prefix from public accounts, even after
    /// all proof stages have been reclaimed. Read the pool first to
    /// pin a consistent append count. A concurrent append is harmless.
    /// Supply an authenticated account reader and a wallet memory bound.
    pub fn history(
        &self,
        max_leaves: usize,
        mut read: impl FnMut(Address) -> Option<(Address, Vec<u8>)>,
    ) -> Option<Vec<u8>> {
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
        if count > max_leaves {
            return None;
        }
        let mut prefix = Vec::new();
        prefix.try_reserve_exact(count.checked_mul(32)?).ok()?;
        let mut tree = [0u8; v::POOL_LEN];
        while prefix.len() / 32 < count {
            let first = (prefix.len() / 32) as u64;
            let (owner, data) = read(self.record(first))?;
            if owner != self.verifier
                || !matches!(data.len(), v::DEPOSIT_LEN | v::SPEND_LEN)
                || &data[..8] != v::RECORD
                || &data[8..40] != address.as_ref()
                || data[v::FIRST..v::LEAVES] != first.to_le_bytes()
            {
                return None;
            }
            let mut root = [0; 32];
            for leaf in data[v::LEAVES..].as_chunks::<32>().0 {
                root = v::append(&HostKeccak256, &mut tree, *leaf)?;
                prefix.extend_from_slice(leaf);
            }
            if root != data[v::ROOT..v::FIRST] {
                return None;
            }
        }
        (prefix.len() / 32 == count && pool[v::FRONTIER..] == tree[v::FRONTIER..]).then_some(prefix)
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
        let phase = stage.phase(owner, data)?;
        if phase == WRITING && data[LENGTH..LENGTH + 4] != data[WRITTEN..WRITTEN + 4] {
            return None;
        }
        let mut packet = Vec::new();
        if phase != COMPLETE {
            packet.push(stage.crank(1));
        }
        if phase == COMPLETE || (phase == SCALAR && data[SCALAR_DONE] == SCALAR_STEPS - 1) {
            let statement = data.get(HEADER..HEADER + STATEMENT)?.try_into().ok()?;
            packet.push(self.spend(stage.writer, stage, statement, known, next)?);
            packet.push(stage.close());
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
        let io = &statement[89..441];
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
        Some(zk_ix(
            &self.verifier,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(self.address(), false),
                AccountMeta::new_readonly(stage.address, false),
                AccountMeta::new_readonly(self.record(known), false),
                AccountMeta::new(self.record(next), false),
                AccountMeta::new(self.derive(v::SPENT, &io[64..96]), false),
                AccountMeta::new(self.derive(v::SPENT, &io[96..128]), false),
                AccountMeta::new(destination, false),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            vec![v::SPEND],
        ))
    }
}
