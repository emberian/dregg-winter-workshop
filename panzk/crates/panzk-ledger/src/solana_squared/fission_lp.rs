// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared constant-product pool with tracked LP shares (`PanZk.Zkvm.ProofFission.CpmmLp`).
//!
//! Every LP's position `(holder, shares)` lives in a depth-16 binary Merkle tree (`lp_root`)
//! committed inside the pool's state commitment:
//! `lp_commit(pool, lp_root, total_shares) = H(H(pool, lp_root), [POOL_LP_TAG, total_shares, 0, 0])`.
//!
//! Three sibling `Closing.boundKey(names, terms, asset)` SemVM books share `StateAbi { nargs: 4, nouts: 17 }`:
//! * `cpmm_lp_swap_v1` (entry region `3`): wraps `cpmmFissionBook` regions `0..2`, preserves
//!   `(lp_root, total_shares)` untouched while fees accrue to all LPs pro-rata.
//! * `cpmm_lp_mint_v1` (entry region `0`): admits non-dilutive LP deposits (`mint_shares * tot <= add * total_shares`),
//!   updates `lp_root'`, and binds `tx = tx_of(tx_salt, account, holder)`.
//! * `cpmm_lp_burn_v1` (entry region `0`): proves `(holder, old_shares)` in `lp_root`, pays exact
//!   floor-division pro-rata `(pay_sol, pay_tok)`, updates `lp_root'`, and always binds
//!   `tx = tx_of(tx_salt, account, holder)` so `holder` authorizes every burn both live and frozen
//!   (via `BoundLegBook` + `EscapeProgram` Modes 1 & 2). When the last LP burns `burn == total_shares`,
//!   zero dust remains in the pool.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use super::{Ask, Pool, Terms};
use super::super::step::{LIMIT, Root, chain, h};
use crate::sem_vm::{SemExecution, SemOutcome, SemVmError, SemVmProgram, StateAbi};

/// Domain tag `"cpm-lps1"` (`PanZk.Zkvm.ProofFission.CpmmLp.poolLpTag`).
pub const POOL_LP_TAG: u64 = u64::from_le_bytes(*b"cpm-lps1");

/// Domain tag `"cpm-brn1"` binding `(burn_shares, pay_sol, pay_tok)` into burn `tx`.
pub const BURN_SALT_TAG: u64 = u64::from_le_bytes(*b"cpm-brn1");

/// Domain tag `"cpm-mnt1"` binding `(mint_shares, add_sol, add_tok)` into mint `tx`.
pub const MINT_SALT_TAG: u64 = u64::from_le_bytes(*b"cpm-mnt1");

/// Depth of the binary Merkle tree of LP positions (`2^16 = 65,536` slots).
pub const LP_TREE_DEPTH: usize = 16;

/// Shared `StateAbi` across `cpmmLpBurnBook`, `cpmmLpMintBook`, and `cpmmLpSwapBook`.
pub const CPMM_LP_ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

/// `StateAbi` of `PanZk.Zkvm.FrozenProgram.BoundLegBook.boundLegBook`.
pub const BOUND_LEG_ABI: StateAbi = StateAbi { nargs: 12, nouts: 12 };

const FUEL: u64 = 1 << 32;

/// Emitted Lean SemVM book for `PanZk.Zkvm.ProofFission.CpmmLp.cpmmLpBurnBook`.
pub fn burn_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/cpmm_lp_burn.semstate"))
            .expect("emitted cpmm_lp_burn.semstate loads");
        assert_eq!(b.state_abi(), Some(CPMM_LP_ABI));
        b
    })
}

/// Emitted Lean SemVM book for `PanZk.Zkvm.ProofFission.CpmmLp.cpmmLpMintBook`.
pub fn mint_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/cpmm_lp_mint.semstate"))
            .expect("emitted cpmm_lp_mint.semstate loads");
        assert_eq!(b.state_abi(), Some(CPMM_LP_ABI));
        b
    })
}

/// Emitted Lean SemVM book for `PanZk.Zkvm.ProofFission.CpmmLp.cpmmLpSwapBook`.
pub fn swap_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/cpmm_lp_swap.semstate"))
            .expect("emitted cpmm_lp_swap.semstate loads");
        assert_eq!(b.state_abi(), Some(CPMM_LP_ABI));
        b
    })
}

/// Emitted Lean SemVM book for `PanZk.Zkvm.FrozenProgram.BoundLegBook.boundLegBook`.
pub fn bound_leg_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/bound_leg.semstate"))
            .expect("emitted bound_leg.semstate loads");
        assert_eq!(b.state_abi(), Some(BOUND_LEG_ABI));
        b
    })
}

/// Canonical commitment for one LP slot leaf: empty slots (`shares == 0`) always hash
/// `H([0; 4], [0, 0, 0, 0])` so brand-new LPs can mint into any empty or burned-to-zero slot.
pub fn lp_leaf(holder: Root, shares: u64) -> Root {
    h(if shares == 0 { [0; 4] } else { holder }, [shares, 0, 0, 0])
}

/// Pool commitment including LP share root and total shares.
pub fn lp_commit(pool: &Pool, lp_root: Root, total_shares: u64) -> Root {
    h(h(pool.words(), lp_root), [POOL_LP_TAG, total_shares, 0, 0])
}

/// Compute `tx = txOf H salt [] [account, holder]` (`PanZk.Zkvm.ProofFission.CpmmLp.holderTxM`).
pub fn holder_tx(salt: Root, account: Root, holder: Root) -> Root {
    let z = [0u64; 4];
    let inner = h(salt, z);
    let head = h(z, inner);
    let tx1 = h(head, account);
    h(tx1, holder)
}

/// Burn transaction digest committing `holder` to `(burn_shares, pay_sol, pay_tok)`.
pub fn burn_tx(tx_salt: Root, account: Root, holder: Root, burn_shares: u64, pay_sol: u64, pay_tok: u64) -> Root {
    let salt = h(tx_salt, [BURN_SALT_TAG, burn_shares, pay_sol, pay_tok]);
    holder_tx(salt, account, holder)
}

/// Mint transaction digest committing `holder` to `(mint_shares, add_sol, add_tok)`.
pub fn mint_tx(tx_salt: Root, account: Root, holder: Root, mint_shares: u64, add_sol: u64, add_tok: u64) -> Root {
    let salt = h(tx_salt, [MINT_SALT_TAG, mint_shares, add_sol, add_tok]);
    holder_tx(salt, account, holder)
}

/// Compute binary Merkle root bottom-up from `(idx, leaf)` and `sibs`.
pub fn merkle_root(mut idx: usize, mut cur: Root, sibs: &[Root; LP_TREE_DEPTH]) -> Root {
    for sib in sibs {
        cur = if idx & 1 == 1 { h(*sib, cur) } else { h(cur, *sib) };
        idx >>= 1;
    }
    cur
}

/// Drain `pay` from `(res, fee)` taking `fee` first (`min(pay, fee)`), then `res`.
pub fn drain_pair(res: u64, fee: u64, pay: u64) -> Option<(u64, u64)> {
    let take_fee = pay.min(fee);
    let rem = pay - take_fee;
    let res_after = res.checked_sub(rem)?;
    Some((res_after, fee - take_fee))
}

/// Sparse depth-16 Merkle tree of LP positions `(holder, shares)`.
#[derive(Clone, Debug)]
pub struct LpTree {
    slots: BTreeMap<usize, (Root, u64)>,
    zeros: [Root; LP_TREE_DEPTH + 1],
}

impl Default for LpTree {
    fn default() -> Self {
        Self::new()
    }
}

impl LpTree {
    pub fn new() -> Self {
        let mut zeros = [[0u64; 4]; LP_TREE_DEPTH + 1];
        zeros[0] = lp_leaf([0; 4], 0);
        for d in 0..LP_TREE_DEPTH {
            zeros[d + 1] = h(zeros[d], zeros[d]);
        }
        Self { slots: BTreeMap::new(), zeros }
    }

    pub fn get(&self, idx: usize) -> (Root, u64) {
        self.slots.get(&idx).copied().unwrap_or(([0; 4], 0))
    }

    pub fn set(&mut self, idx: usize, holder: Root, shares: u64) {
        assert!(idx < (1 << LP_TREE_DEPTH), "LP slot index out of range");
        if shares == 0 {
            self.slots.remove(&idx);
        } else {
            self.slots.insert(idx, (holder, shares));
        }
    }

    fn node(&self, depth: usize, base: usize) -> Root {
        if depth == 0 {
            let (holder, shares) = self.get(base);
            return lp_leaf(holder, shares);
        }
        let lo = base << depth;
        let hi = lo + (1 << depth);
        if self.slots.range(lo..hi).next().is_none() {
            return self.zeros[depth];
        }
        h(self.node(depth - 1, base * 2), self.node(depth - 1, base * 2 + 1))
    }

    pub fn root(&self) -> Root {
        self.node(LP_TREE_DEPTH, 0)
    }

    pub fn proof(&self, idx: usize) -> [Root; LP_TREE_DEPTH] {
        assert!(idx < (1 << LP_TREE_DEPTH));
        let mut sibs = [[0u64; 4]; LP_TREE_DEPTH];
        for (d, slot) in sibs.iter_mut().enumerate() {
            let sib_base = (idx >> d) ^ 1;
            *slot = self.node(d, sib_base);
        }
        sibs
    }
}

/// Complete tracked CPMM pool state (reserves + accumulated fees + LP Merkle tree).
#[derive(Clone, Debug)]
pub struct SharedCpmmPool {
    pub pool: Pool,
    pub total_shares: u64,
    pub lps: LpTree,
}

/// Witness & outcome of one LP burn step (`cpmm_lp_burn_v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BurnOutcome {
    pub pre_pool: Pool,
    pub pre_lp_root: Root,
    pub pre_total_shares: u64,
    pub pre_commit: Root,
    pub post_commit: Root,
    pub holder: Root,
    pub pay_sol: u64,
    pub pay_tok: u64,
    pub sibs: [Root; LP_TREE_DEPTH],
    pub old_shares: u64,
    pub new_shares: u64,
}

/// Witness & outcome of one non-dilutive LP mint step (`cpmm_lp_mint_v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintOutcome {
    pub pre_pool: Pool,
    pub pre_lp_root: Root,
    pub pre_total_shares: u64,
    pub pre_commit: Root,
    pub post_commit: Root,
    pub holder: Root,
    pub add_sol: u64,
    pub add_tok: u64,
    pub q_sol: u64,
    pub q_tok: u64,
    pub sibs: [Root; LP_TREE_DEPTH],
    pub old_shares: u64,
    pub mint_shares: u64,
    pub new_shares: u64,
}

/// Witness & outcome of one bound swap batch (`cpmm_lp_swap_v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwapOutcome {
    pub pre_pool: Pool,
    pub post_pool: Pool,
    pub pre_commit: Root,
    pub post_commit: Root,
    pub paid: Vec<u64>,
    pub blocks: Vec<[Root; 2]>,
    pub fills_acc: Root,
    pub gained: [u64; 2],
}

impl SharedCpmmPool {
    /// Canonical single-LP pool genesis (`SharedPool.genesis`): founder holds all `init_shares` in
    /// slot `0`, every other slot is empty, so the slot-sum invariant (`SumInv`) holds by construction.
    pub fn genesis(pool: Pool, founder: Root, init_shares: u64) -> Self {
        assert!(init_shares > 0 && init_shares < LIMIT, "genesis init_shares must be in 1..LIMIT");
        Self::new(pool, &[(0, founder, init_shares)])
    }

    pub fn new(pool: Pool, initial: &[(usize, Root, u64)]) -> Self {
        let mut lps = LpTree::new();
        let mut total_shares = 0u64;
        for &(idx, holder, shares) in initial {
            lps.set(idx, holder, shares);
            total_shares = total_shares.checked_add(shares).expect("total LP shares overflow");
        }
        assert!(total_shares < LIMIT, "total LP shares must stay below LIMIT");
        Self { pool, total_shares, lps }
    }

    pub fn commitment(&self) -> Root {
        lp_commit(&self.pool, self.lps.root(), self.total_shares)
    }

    /// Execute a batch of swaps (`Ask`s), accruing fees to LPs without changing `(lp_root, total_shares)`.
    pub fn apply_swaps(&mut self, terms: &Terms, asks: &[Ask]) -> Option<SwapOutcome> {
        if asks.is_empty() {
            return None;
        }
        let pre_pool = self.pool;
        let pre_commit = self.commitment();
        let mut after = self.pool;
        let mut paid = Vec::with_capacity(asks.len());
        let mut blocks = Vec::with_capacity(asks.len());
        let mut fill_blocks = Vec::with_capacity(asks.len());
        for ask in asks {
            let (out, blk) = after.take(terms, ask)?;
            paid.push(out);
            blocks.push(blk);
            fill_blocks.push([ask.sell as u64, ask.amount, ask.least, out]);
        }
        self.pool = after;
        let post_commit = self.commitment();
        let gained = [
            after.holds()[0].wrapping_sub(pre_pool.holds()[0]),
            after.holds()[1].wrapping_sub(pre_pool.holds()[1]),
        ];
        let fills_acc = chain(&fill_blocks);
        Some(SwapOutcome {
            pre_pool,
            post_pool: after,
            pre_commit,
            post_commit,
            paid,
            blocks,
            fills_acc,
            gained,
        })
    }

    /// Mint `mint_shares` into LP slot `idx` for `holder` by depositing `(add_sol, add_tok)`.
    /// Enforces non-dilution: `mint_shares <= floor(add_sol * total_shares / tot_sol)` and
    /// `mint_shares <= floor(add_tok * total_shares / tot_tok)`.
    pub fn mint(
        &mut self,
        idx: usize,
        holder: Root,
        add_sol: u64,
        add_tok: u64,
        mint_shares: u64,
    ) -> Result<MintOutcome, String> {
        let [tot_sol, tot_tok] = self.pool.holds();
        if self.total_shares == 0 || tot_sol == 0 || tot_tok == 0 {
            return Err("pool must be seeded before minting".into());
        }
        if mint_shares == 0 {
            return Err("mint_shares must be positive".into());
        }
        if add_sol >= LIMIT || add_tok >= LIMIT {
            return Err("deposit exceeds LIMIT".into());
        }
        let (slot_holder, old_shares) = self.lps.get(idx);
        if old_shares > 0 && slot_holder != holder {
            return Err("LP slot belongs to a different holder".into());
        }
        let q_sol = ((add_sol as u128 * self.total_shares as u128) / tot_sol as u128) as u64;
        let q_tok = ((add_tok as u128 * self.total_shares as u128) / tot_tok as u128) as u64;
        if mint_shares != q_sol.min(q_tok) {
            return Err("mint_shares must equal exact non-dilutive fair share min(q_sol, q_tok)".into());
        }
        let lam_after = self.pool.lamports.checked_add(add_sol).ok_or("SOL overflow")?;
        let tok_after = self.pool.tokens.checked_add(add_tok).ok_or("token overflow")?;
        if lam_after + self.pool.fees >= LIMIT || tok_after + self.pool.withheld >= LIMIT {
            return Err("post-mint pool exceeds LIMIT".into());
        }
        let new_shares = old_shares.checked_add(mint_shares).ok_or("share overflow")?;
        let new_total = self.total_shares.checked_add(mint_shares).ok_or("total_shares overflow")?;
        if new_total >= LIMIT {
            return Err("post-mint total_shares exceeds LIMIT".into());
        }
        let pre_pool = self.pool;
        let pre_lp_root = self.lps.root();
        let pre_total_shares = self.total_shares;
        let pre_commit = self.commitment();
        let sibs = self.lps.proof(idx);
        debug_assert_eq!(merkle_root(idx, lp_leaf(holder, old_shares), &sibs), pre_lp_root);
        self.pool = Pool { lamports: lam_after, tokens: tok_after, ..self.pool };
        self.total_shares = new_total;
        self.lps.set(idx, holder, new_shares);
        let post_commit = self.commitment();
        Ok(MintOutcome {
            pre_pool,
            pre_lp_root,
            pre_total_shares,
            pre_commit,
            post_commit,
            holder,
            add_sol,
            add_tok,
            q_sol,
            q_tok,
            sibs,
            old_shares,
            mint_shares,
            new_shares,
        })
    }

    /// Burn `burn_shares` from LP slot `idx`, returning exact floor-division pro-rata payouts
    /// and updating reserves, fees, `total_shares`, and `lps` atomically.
    pub fn burn(&mut self, idx: usize, burn_shares: u64) -> Result<BurnOutcome, String> {
        if burn_shares == 0 {
            return Err("burn_shares must be positive".into());
        }
        let (holder, old_shares) = self.lps.get(idx);
        if burn_shares > old_shares || old_shares > self.total_shares || self.total_shares == 0 {
            return Err("insufficient LP shares".into());
        }
        let pre_pool = self.pool;
        let pre_lp_root = self.lps.root();
        let pre_total_shares = self.total_shares;
        let pre_commit = self.commitment();
        let sibs = self.lps.proof(idx);
        let [tot_sol, tot_tok] = self.pool.holds();
        let pay_sol = ((burn_shares as u128 * tot_sol as u128) / self.total_shares as u128) as u64;
        let pay_tok = ((burn_shares as u128 * tot_tok as u128) / self.total_shares as u128) as u64;
        if pay_sol == 0 && pay_tok == 0 {
            return Err("zero payout burn refused".into());
        }
        let (lam_after, fee_after) = drain_pair(self.pool.lamports, self.pool.fees, pay_sol)
            .ok_or("SOL reserve underflow")?;
        let (tok_after, wh_after) = drain_pair(self.pool.tokens, self.pool.withheld, pay_tok)
            .ok_or("token reserve underflow")?;
        let new_shares = old_shares - burn_shares;
        self.pool = Pool { lamports: lam_after, tokens: tok_after, fees: fee_after, withheld: wh_after };
        self.total_shares -= burn_shares;
        self.lps.set(idx, holder, new_shares);
        let post_commit = self.commitment();
        Ok(BurnOutcome {
            pre_pool,
            pre_lp_root,
            pre_total_shares,
            pre_commit,
            post_commit,
            holder,
            pay_sol,
            pay_tok,
            sibs,
            old_shares,
            new_shares,
        })
    }

    /// Build the exact 96-word heap arena for `PanZk.Zkvm.ProofFission.CpmmLp.burnEntryProg` (`ncarry = 8`).
    #[allow(clippy::too_many_arguments)]
    pub fn burn_arena(
        pre_pool: &Pool,
        pre_lp_root: Root,
        pre_total_shares: u64,
        idx: usize,
        holder: Root,
        old_shares: u64,
        burn_shares: u64,
        pay_sol: u64,
        pay_tok: u64,
        nonce: u64,
        slot: u64,
        account: Root,
        inst: Root,
        tx_salt: Root,
        sibs: &[Root; LP_TREE_DEPTH],
    ) -> Vec<u64> {
        let mut a = Vec::with_capacity(96);
        a.extend_from_slice(&pre_pool.words()); // cells 0..1 (words 0..3)
        a.extend_from_slice(&pre_lp_root); // cells 2..3 (words 4..7)
        a.extend_from_slice(&holder); // cells 4..5 (words 8..11)
        a.extend_from_slice(&account); // cells 6..7 (words 12..15)
        a.extend_from_slice(&inst); // cells 8..9 (words 16..19)
        a.extend_from_slice(&tx_salt); // cells 10..11 (words 20..23)
        a.extend_from_slice(&[pre_total_shares, idx as u64]); // cell 12 (words 24..25)
        a.extend_from_slice(&[old_shares, burn_shares]); // cell 13 (words 26..27)
        a.extend_from_slice(&[pay_sol, pay_tok]); // cell 14 (words 28..29)
        a.extend_from_slice(&[nonce, slot]); // cell 15 (words 30..31)
        for s in sibs {
            a.extend_from_slice(s); // cells 16..47 (words 32..95)
        }
        a
    }

    /// Build the exact 100-word heap arena for `PanZk.Zkvm.ProofFission.CpmmLp.mintEntryProg` (`ncarry = 8`).
    #[allow(clippy::too_many_arguments)]
    pub fn mint_arena(
        pre_pool: &Pool,
        pre_lp_root: Root,
        pre_total_shares: u64,
        idx: usize,
        holder: Root,
        old_shares: u64,
        mint_shares: u64,
        add_sol: u64,
        add_tok: u64,
        nonce: u64,
        slot: u64,
        account: Root,
        inst: Root,
        tx_salt: Root,
        q_sol: u64,
        q_tok: u64,
        sibs: &[Root; LP_TREE_DEPTH],
    ) -> Vec<u64> {
        let mut a = Vec::with_capacity(100);
        a.extend_from_slice(&pre_pool.words()); // cells 0..1
        a.extend_from_slice(&pre_lp_root); // cells 2..3
        a.extend_from_slice(&holder); // cells 4..5
        a.extend_from_slice(&account); // cells 6..7
        a.extend_from_slice(&inst); // cells 8..9
        a.extend_from_slice(&tx_salt); // cells 10..11
        a.extend_from_slice(&[pre_total_shares, idx as u64]); // cell 12
        a.extend_from_slice(&[old_shares, mint_shares]); // cell 13
        a.extend_from_slice(&[add_sol, add_tok]); // cell 14
        a.extend_from_slice(&[nonce, slot]); // cell 15
        a.extend_from_slice(&[q_sol, q_tok]); // cell 16
        a.extend_from_slice(&[0, 0]); // cell 17 padding (2-cell even alignment for sibs)
        for s in sibs {
            a.extend_from_slice(s); // cells 18..49
        }
        a
    }

    /// Build the exact heap arena for `PanZk.Zkvm.ProofFission.CpmmLp.swapBoundProg` (entry region `3`).
    #[allow(clippy::too_many_arguments)]
    pub fn swap_arena(
        pre_pool: &Pool,
        post_pool: &Pool,
        lp_root: Root,
        total_shares: u64,
        blocks: &[[Root; 2]],
        market: Root,
        actor: Root,
        inst: Root,
        nonce: u64,
        slot: u64,
        tx_salt: Root,
    ) -> Vec<u64> {
        let meta_ptr = 4 + 4 * blocks.len();
        let mut a = Vec::with_capacity((meta_ptr + 14) * 2);
        a.extend_from_slice(&pre_pool.words()); // cells 0..1
        a.extend_from_slice(&[blocks.len() as u64, meta_ptr as u64, 0, 0]); // cell 2 = (n, meta_ptr), cell 3 = (0, 0)
        a.extend_from_slice(blocks.as_flattened().as_flattened()); // cells 4..meta_ptr-1
        a.extend_from_slice(&lp_root); // meta_ptr + 0..1
        a.extend_from_slice(&[total_shares, 0]); // meta_ptr + 2
        a.extend_from_slice(&[nonce, slot]); // meta_ptr + 3
        a.extend_from_slice(&market); // meta_ptr + 4..5
        a.extend_from_slice(&actor); // meta_ptr + 6..7
        a.extend_from_slice(&inst); // meta_ptr + 8..9
        a.extend_from_slice(&tx_salt); // meta_ptr + 10..11
        a.extend_from_slice(&post_pool.words()); // meta_ptr + 12..13
        a
    }
}

/// Execute `cpmmLpBurnBook` (`entry = 0`, `StateAbi { nargs: 4, nouts: 17 }`) on one `BurnOutcome`.
#[allow(clippy::too_many_arguments)]
pub fn execute_burn(
    program: &SemVmProgram,
    terms: &Terms,
    idx: usize,
    burn_shares: u64,
    out: &BurnOutcome,
    nonce: u64,
    slot: u64,
    account: Root,
    inst: Root,
    tx_salt: Root,
) -> Result<SemExecution, SemVmError> {
    let arena = SharedCpmmPool::burn_arena(
        &out.pre_pool,
        out.pre_lp_root,
        out.pre_total_shares,
        idx,
        out.holder,
        out.old_shares,
        burn_shares,
        out.pay_sol,
        out.pay_tok,
        nonce,
        slot,
        account,
        inst,
        tx_salt,
        &out.sibs,
    );
    let exec = program.execute_with_args(0, 0, 0, &terms.words(), FUEL, out.pre_commit, arena)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != out.post_commit {
        return Err(SemVmError::Execution("cpmm_lp_burn_v1 rejected witness".into()));
    }
    Ok(exec)
}

/// Execute `cpmmLpMintBook` (`entry = 0`, `StateAbi { nargs: 4, nouts: 17 }`) on one `MintOutcome`.
#[allow(clippy::too_many_arguments)]
pub fn execute_mint(
    program: &SemVmProgram,
    terms: &Terms,
    idx: usize,
    out: &MintOutcome,
    nonce: u64,
    slot: u64,
    account: Root,
    inst: Root,
    tx_salt: Root,
) -> Result<SemExecution, SemVmError> {
    let arena = SharedCpmmPool::mint_arena(
        &out.pre_pool,
        out.pre_lp_root,
        out.pre_total_shares,
        idx,
        out.holder,
        out.old_shares,
        out.mint_shares,
        out.add_sol,
        out.add_tok,
        nonce,
        slot,
        account,
        inst,
        tx_salt,
        out.q_sol,
        out.q_tok,
        &out.sibs,
    );
    let exec = program.execute_with_args(0, 0, 0, &terms.words(), FUEL, out.pre_commit, arena)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != out.post_commit {
        return Err(SemVmError::Execution("cpmm_lp_mint_v1 rejected witness".into()));
    }
    Ok(exec)
}

/// Execute `cpmmLpSwapBook` (`entry = 3`, `StateAbi { nargs: 4, nouts: 17 }`) on one `SwapOutcome`.
#[allow(clippy::too_many_arguments)]
pub fn execute_swap(
    program: &SemVmProgram,
    terms: &Terms,
    lp_root: Root,
    total_shares: u64,
    out: &SwapOutcome,
    market: Root,
    actor: Root,
    inst: Root,
    nonce: u64,
    slot: u64,
    tx_salt: Root,
) -> Result<SemExecution, SemVmError> {
    let arena = SharedCpmmPool::swap_arena(
        &out.pre_pool,
        &out.post_pool,
        lp_root,
        total_shares,
        &out.blocks,
        market,
        actor,
        inst,
        nonce,
        slot,
        tx_salt,
    );
    let exec = program.execute_with_args(3, 0, 0, &terms.words(), FUEL, out.pre_commit, arena)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != out.post_commit {
        return Err(SemVmError::Execution("cpmm_lp_swap_v1 rejected witness".into()));
    }
    Ok(exec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::fission::Rate;

    fn expected_outs(cnt: u64, d0: u64, d1: u64, tx: Root, nonce: u64, slot: u64, account: Root, inst: Root) -> Vec<u64> {
        vec![
            cnt, d0, d1,
            tx[0], tx[1], tx[2], tx[3],
            nonce, slot,
            account[0], account[1], account[2], account[3],
            inst[0], inst[1], inst[2], inst[3],
        ]
    }

    #[test]
    fn live_semvm_books_execute_swap_mint_burn_and_reject_bad_witnesses() {
        let alice = [0xA1, 1, 0, 0];
        let bob = [0xB2, 2, 0, 0];
        let charlie = [0xC3, 3, 0, 0];
        let market = [0xD4, 4, 0, 0];
        let actor = [0xE5, 5, 0, 0];
        let inst = [0xF6, 6, 0, 0];
        let terms = Terms { fee: Rate { parts: 30, cap: u64::MAX }, transfer: Rate { parts: 0, cap: 0 } };

        // Verify all 4 Lean-emitted SVS1 state books load cleanly with exact StateAbis.
        let burn_prog = burn_book();
        let mint_prog = mint_book();
        let swap_prog = swap_book();
        let bl_prog = bound_leg_book();
        assert_ne!(bl_prog.book_digest(), &[0u8; 48]);

        let mut sp = SharedCpmmPool::new(
            Pool { lamports: 9_000_000, tokens: 900_000, fees: 1_000_000, withheld: 100_000 },
            &[(0, alice, 100), (1, bob, 200)],
        );
        let lp_root_before = sp.lps.root();

        // 1. Live SemVM execution of `cpmmLpSwapBook` (entry = 3): fees accrue, `(lp_root, total_shares)` untouched.
        let sw_salt = [0x11, 0x22, 0x33, 0x44];
        let sw = sp.apply_swaps(&terms, &[Ask { sell: false, amount: 1_000_000, least: 1 }]).unwrap();
        assert!(sw.paid[0] > 0);
        assert_eq!(sp.lps.root(), lp_root_before);
        let sw_exec = execute_swap(swap_prog, &terms, lp_root_before, sp.total_shares, &sw, market, actor, inst, 1, 100, sw_salt)
            .expect("honest cpmm_lp_swap_v1 execution must succeed");
        let sw_tx = holder_tx(h(sw_salt, sw.fills_acc), market, actor);
        assert_eq!(
            sw_exec.statement.outs,
            expected_outs(1, sw.gained[0], sw.gained[1], sw_tx, 1, 100, market, inst),
        );

        // 2. Live SemVM execution of `cpmmLpMintBook` (entry = 0): brand-new LP Charlie mints into empty slot 2.
        let [pre_sol, pre_tok] = sp.pool.holds();
        let add_sol = pre_sol / 3;
        let add_tok = pre_tok / 3;
        let max_mint = ((add_sol as u128 * sp.total_shares as u128) / pre_sol as u128)
            .min((add_tok as u128 * sp.total_shares as u128) / pre_tok as u128) as u64;
        assert!(max_mint > 1);
        assert!(sp.mint(0, charlie, add_sol, add_tok, max_mint).is_err(), "cannot overwrite occupied slot");
        assert!(sp.mint(2, charlie, add_sol, add_tok, max_mint + 1).is_err(), "dilutive mint refused");
        assert!(sp.mint(2, charlie, add_sol, add_tok, 1).is_err(), "under-minting 1 share for full deposit refused");
        let mc = sp.mint(2, charlie, add_sol, add_tok, max_mint).unwrap();
        let mint_salt = [0x21, 0x22, 0x23, 0x24];
        let mint_exec = execute_mint(mint_prog, &terms, 2, &mc, 2, 101, market, inst, mint_salt)
            .expect("honest cpmm_lp_mint_v1 execution for new LP Charlie must succeed");
        let charlie_mint_tx = mint_tx(mint_salt, market, charlie, mc.mint_shares, add_sol, add_tok);
        assert_eq!(
            mint_exec.statement.outs,
            expected_outs(1, add_sol, add_tok, charlie_mint_tx, 2, 101, market, inst),
        );
        // M1 negative SemVM witnesses: BOTH dilutive (`q + 1`) AND under-minted (`mint_shares = 1`
        // for the whole deposit!) must trap inside `cpmmLpMintBook`.
        for bad_shares in [mc.mint_shares + 1, 1] {
            let bad_mint_arena = SharedCpmmPool::mint_arena(
                &mc.pre_pool, mc.pre_lp_root, mc.pre_total_shares, 2, charlie,
                mc.old_shares, bad_shares, add_sol, add_tok, 2, 101, market, inst, mint_salt,
                mc.q_sol, mc.q_tok, &mc.sibs,
            );
            let bad_mint_res = mint_prog.execute_with_args(0, 0, 0, &terms.words(), FUEL, mc.pre_commit, bad_mint_arena);
            assert!(
                bad_mint_res.map_or(true, |e| e.statement.outcome != SemOutcome::Ok),
                "bad mint_shares={bad_shares} must be rejected by SemVM"
            );
        }

        // 3. Live SemVM execution of `cpmmLpBurnBook` (entry = 0): Alice, Charlie, and Bob exit to ZERO dust.
        let [tot_sol, tot_tok] = sp.pool.holds();
        assert!(sp.burn(0, 0).is_err());
        assert!(sp.burn(0, 101).is_err());

        let r1 = sp.burn(0, 100).unwrap();
        let s1 = [0x31, 0, 0, 0];
        let b1 = execute_burn(burn_prog, &terms, 0, 100, &r1, 3, 102, market, inst, s1)
            .expect("Alice honest burn must succeed in SemVM");
        let alice_tx_100 = burn_tx(s1, market, alice, 100, r1.pay_sol, r1.pay_tok);
        let alice_tx_10 = burn_tx(s1, market, alice, 10, r1.pay_sol / 10, r1.pay_tok / 10);
        assert_eq!(
            b1.statement.outs,
            expected_outs(1, 0u64.wrapping_sub(r1.pay_sol), 0u64.wrapping_sub(r1.pay_tok), alice_tx_100, 3, 102, market, inst),
        );
        // M1 burn check: a 100-share burn cannot match the tx signed by Alice for a 10-share burn.
        assert_ne!(&b1.statement.outs[3..7], &alice_tx_10[..], "100-share burn must not match tx for 10 shares");
        // Negative SemVM burn witnesses: wrong holder, zero burn, overburn, inflated payout all rejected!
        for bad_arena in [
            SharedCpmmPool::burn_arena(&r1.pre_pool, r1.pre_lp_root, r1.pre_total_shares, 0, bob, r1.old_shares, 100, r1.pay_sol, r1.pay_tok, 3, 102, market, inst, s1, &r1.sibs),
            SharedCpmmPool::burn_arena(&r1.pre_pool, r1.pre_lp_root, r1.pre_total_shares, 0, alice, r1.old_shares, 0, 0, 0, 3, 102, market, inst, s1, &r1.sibs),
            SharedCpmmPool::burn_arena(&r1.pre_pool, r1.pre_lp_root, r1.pre_total_shares, 0, alice, r1.old_shares, 101, r1.pay_sol, r1.pay_tok, 3, 102, market, inst, s1, &r1.sibs),
            SharedCpmmPool::burn_arena(&r1.pre_pool, r1.pre_lp_root, r1.pre_total_shares, 0, alice, r1.old_shares, 100, r1.pay_sol + 1, r1.pay_tok, 3, 102, market, inst, s1, &r1.sibs),
        ] {
            let res = burn_prog.execute_with_args(0, 0, 0, &terms.words(), FUEL, r1.pre_commit, bad_arena);
            assert!(res.map_or(true, |e| e.statement.outcome != SemOutcome::Ok), "malicious burn witness must be rejected by SemVM");
        }
        assert_eq!(merkle_root(0, lp_leaf([0; 4], 0), &r1.sibs), sp.lps.root(), "burned-to-zero slot returns to canonical empty leaf");
        assert!(sp.burn(0, 1).is_err(), "Alice cannot burn a second time");

        let r2 = sp.burn(2, mc.new_shares).unwrap();
        let s2 = [0x32, 0, 0, 0];
        let b2 = execute_burn(burn_prog, &terms, 2, mc.new_shares, &r2, 4, 103, market, inst, s2)
            .expect("Charlie honest burn must succeed in SemVM");
        assert_eq!(
            b2.statement.outs,
            expected_outs(1, 0u64.wrapping_sub(r2.pay_sol), 0u64.wrapping_sub(r2.pay_tok), burn_tx(s2, market, charlie, mc.new_shares, r2.pay_sol, r2.pay_tok), 4, 103, market, inst),
        );

        let r3 = sp.burn(1, 200).unwrap();
        let s3 = [0x33, 0, 0, 0];
        let b3 = execute_burn(burn_prog, &terms, 1, 200, &r3, 5, 104, market, inst, s3)
            .expect("Bob final burn must succeed in SemVM");
        assert_eq!(
            b3.statement.outs,
            expected_outs(1, 0u64.wrapping_sub(r3.pay_sol), 0u64.wrapping_sub(r3.pay_tok), burn_tx(s3, market, bob, 200, r3.pay_sol, r3.pay_tok), 5, 104, market, inst),
        );
        assert_eq!(r1.pay_sol + r2.pay_sol + r3.pay_sol, tot_sol);
        assert_eq!(r1.pay_tok + r2.pay_tok + r3.pay_tok, tot_tok);
        assert_eq!(sp.pool, Pool { lamports: 0, tokens: 0, fees: 0, withheld: 0 });
        assert_eq!(sp.total_shares, 0);
    }
}
