-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Sound
import PanZk.Zkvm.SolanaSquaredBook.ClosedStep
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.FrozenProgram

/-!
# Public constant-product pool with tracked LP shares (`boundKey` live & frozen exit)

Previously, a public constant-product pool (`ProofFission.Book.cpmmFissionBook`) committed only to
`[lamports, tokens, fees, withheld]` with no record of whose liquidity it held, so in a frozen
vault its reserves had no exit.

This module extends the pool commitment to track LP ownership directly across three sibling
`Closing.boundKey(names, terms, asset)` books, each under `StateAbi := ⟨4, 17⟩` (`ncarry = 8` for
`pre (4) ++ terms (4)` and 17 `Closing.Gains` + `Closing.Where` outputs):

* `lpCommit H pool lpRoot totalShares = H (H pool lpRoot) ⟨poolLpTag, totalShares, 0, 0⟩`,
  where `lpRoot` is a depth-16 binary Merkle tree of leaves `H holder ⟨shares, 0, 0, 0⟩` and
  `holder` is always a ledger account (bare Solana key, Ed25519 account, or web-wallet one-time
  key account).
* **Swaps (`cpmmLpSwapBook`, entry region `3`, `StateAbi := ⟨4, 17⟩`)** wrap the already-proved
  `ProofFission.Book.cpmmFissionBook` regions `0..2` verbatim, preserve `(lpRoot, totalShares)`
  untouched (`cpmmLpSwapBook_run`), bind `tx = txOf H (H txSalt acc) [] [market, actor]` (one
  actor per transaction), and emit all 17 `Closing.boundProg` outputs so swaps and LP operations
  coexist under one `boundKey`.
* **LP mints (`cpmmLpMintBook`, entry region `0`, `StateAbi := ⟨4, 17⟩`)** let any ledger holder
  deposit `(addSol, addTok)` into an active pool (`totalShares > 0`, `totSol > 0`, `totTok > 0`;
  canonical single-LP genesis `SharedPool.genesis` seeds slot `0` with `(founder, totalShares)` and
  all other slots empty so `SharedPool.SumInv` holds from creation for any pool initialized that
  way; whoever registers a pool must recompute `lpCommit` from `(pool, founder, initShares)` rather
  than trusting an arbitrary initial root), enforce exact non-dilutive
  fair share minting `mintShares = min(floor(addSol * totalShares / totSol), floor(addTok * totalShares / totTok))`
  (proving `mint_preserves_existing_lp_entitlement` and preventing a batch maker from under-minting
  shares for a holder's deposit), update `lpRoot'`, and bind
  `tx = txOf H (H txSalt ⟨mintSaltTag, mintShares, addSol, addTok⟩) [] [account, holder]` so
  `holder` commits to the exact deposit and share count.
* **LP burns (`cpmmLpBurnBook`, entry region `0`, `StateAbi := ⟨4, 17⟩`)** prove `(holder, oldShares)`
  in `lpRoot`, enforce `0 < burnShares ≤ oldShares ≤ totalShares`, compute exact 128-bit
  floor-division pro-rata payouts `(paySol, payTok)` via `ProofFission.Book.restM`, drain fees
  first then reserves, update `lpRoot'` (reclaiming zero-share slots to canonical `H(Dg.zero, 0)`),
  and always bind `tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder]`
  (never an unauthorized direct exit), so `holder` commits to the exact share count and payouts
  both live (because `[account, holder]` puts the pool's leg first, `holder` cannot be a mere
  `Step.write` and must supply its own authorized leg) and in a frozen vault (`EscapeProgram` Mode 1
  bare/Ed25519 signer or Mode 2 web-wallet `SSQRUN01` Consent run passing `salt'`;
  `burnWitness_yields_boundTx`).

Under `SharedPool.SumInv` (preserved by genesis, mint, burn, and swap), when the final LP burns
`burnShares = totalShares`, `sumInv_last_lp_clears_all` proves no other LP holds remaining shares
and `burn_last_lp_zero_dust` proves exact drain of all remaining lamports, tokens, fees, and
withheld transfer fees with zero stranded dust. After that final burn (`totalShares = 0`), the
pool is retired/dead because `cpmmLpMintBook` requires `totalShares > 0`.
Existing legacy `cpmmFissionBook` pools remain unaffected until migrated to these `boundKey` books.
-/

namespace PanZk.Zkvm.ProofFission.CpmmLp

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp readD allocD sameD hashD dwAt muxD lim w64 recAt dgAt
  readD_bwp hashD_bwp sameD_bwp allocD_bwp muxD_bwp callsOf evalSrc_calls)
open PanZk.Zkvm.ProofFission.Book (mulW restM minM den restM_bwp minM_bwp sub_word add_word
  poolTag entrySrc laneSrc endSrc cpmmFissionBook cpmmContracts cpmmFissionBook_regions Batch Accepted)
open PanZk.Zkvm.FrozenProgram

set_option autoImplicit false

/-! ## Constants and commitment layout -/

/-- Domain tag `"cpm-lps1"` (`0x3173706c2d6d7063`). -/
def poolLpTag : Word := 0x3173706c2d6d7063#64

/-- Domain tag `"cpm-brn1"` binding `(burnShares, paySol, payTok)` into the burn transaction salt. -/
def burnSaltTag : Word := 0x316e72622d6d7063#64

/-- Domain tag `"cpm-mnt1"` binding `(mintShares, addSol, addTok)` into the mint transaction salt. -/
def mintSaltTag : Word := 0x31746e6d2d6d7063#64

/-- Depth of the per-pool binary Merkle tree of LP positions (`2^16 = 65,536` LP slots). -/
def lpTreeDepth : Nat := 16

/-- Pool commitment including LP share root and total share supply. -/
def lpCommit (H : Comp) (pool lpRoot : Dg) (totalShares : Word) : Dg :=
  H (H pool lpRoot) ⟨poolLpTag, totalShares, 0#64, 0#64⟩

/-- Canonical leaf commitment for an LP slot holding `(holder, shares)`: empty slots (`shares = 0`)
always hash `(Dg.zero, 0)` so any new LP can mint into any empty or burned-to-zero slot. -/
def lpLeaf (H : Comp) (holder : Dg) (shares : Word) : Dg :=
  H (if shares = 0#64 then Dg.zero else holder) ⟨shares, 0#64, 0#64, 0#64⟩

/-- Binary Merkle root computed bottom-up from `(idx, leaf)` and sibling list `sibs`. -/
def merkleRoot (H : Comp) : Nat → Dg → List Dg → Dg
  | _, cur, [] => cur
  | idx, cur, s :: rest =>
      let next := if idx % 2 = 1 then H s cur else H cur s
      merkleRoot H (idx / 2) next rest

/-- Binary Merkle subtree value at depth `d` for a complete map `f : Nat → Dg` of leaves. -/
def merkleTree (H : Comp) (f : Nat → Dg) : Nat → Nat → Dg
  | 0, base => f base
  | d + 1, base => H (merkleTree H f d (2 * base)) (merkleTree H f d (2 * base + 1))

/-- Sibling path for leaf `idx` inside a depth-`d` tree of `f`. -/
def merkleSibs (H : Comp) (f : Nat → Dg) : Nat → Nat → List Dg
  | 0, _ => []
  | d + 1, idx =>
      let sibBase := if idx % 2 = 1 then idx - 1 else idx + 1
      merkleTree H f 0 sibBase ::
        merkleSibs H (fun j => H (f (2 * j)) (f (2 * j + 1))) d (idx / 2)

theorem merkleTree_step (H : Comp) (f : Nat → Dg) :
    ∀ d base, merkleTree H f (d + 1) base =
      merkleTree H (fun j => H (f (2 * j)) (f (2 * j + 1))) d base
  | 0, _ => rfl
  | d + 1, base => by
      change H (merkleTree H f (d + 1) (2 * base)) (merkleTree H f (d + 1) (2 * base + 1)) =
        H (merkleTree H (fun j => H (f (2 * j)) (f (2 * j + 1))) d (2 * base))
          (merkleTree H (fun j => H (f (2 * j)) (f (2 * j + 1))) d (2 * base + 1))
      rw [merkleTree_step H f d (2 * base), merkleTree_step H f d (2 * base + 1)]

/-- `merkleRoot` on `merkleSibs` reconstructs `merkleTree H f d 0` for every leaf `idx < 2^d`. -/
theorem merkleRoot_merkleSibs (H : Comp) :
    ∀ d (f : Nat → Dg) idx, idx < 2 ^ d →
      merkleRoot H idx (f idx) (merkleSibs H f d idx) = merkleTree H f d 0
  | 0, f, idx, h => by
      have h0 : idx = 0 := by omega
      subst h0; rfl
  | d + 1, f, idx, h => by
      have hhalf : idx / 2 < 2 ^ d := by omega
      have hstep : (if idx % 2 = 1 then H (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)) (f idx)
          else H (f idx) (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1))) =
          H (f (2 * (idx / 2))) (f (2 * (idx / 2) + 1)) := by
        by_cases hodd : idx % 2 = 1
        · have h1 : idx - 1 = 2 * (idx / 2) := by omega
          have h2 : idx = 2 * (idx / 2) + 1 := by omega
          simp only [hodd, ↓reduceIte, merkleTree, h1, ← h2]
        · have h1 : idx = 2 * (idx / 2) := by omega
          have h2 : idx + 1 = 2 * (idx / 2) + 1 := by omega
          simp only [hodd, ↓reduceIte, merkleTree, ← h1, h2]
      change merkleRoot H (idx / 2)
        (if idx % 2 = 1 then H (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)) (f idx)
          else H (f idx) (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)))
        (merkleSibs H (fun j => H (f (2 * j)) (f (2 * j + 1))) d (idx / 2)) = _
      rw [hstep, merkleRoot_merkleSibs H d (fun j => H (f (2 * j)) (f (2 * j + 1))) (idx / 2) hhalf,
        ← merkleTree_step H f d 0]

/-- Updating leaf `idx` with the same sibling path yields the exact updated `merkleTree`. -/
theorem merkleRoot_update (H : Comp) :
    ∀ d (f : Nat → Dg) idx (v : Dg), idx < 2 ^ d →
      merkleRoot H idx v (merkleSibs H f d idx) =
        merkleTree H (fun j => if j = idx then v else f j) d 0
  | 0, f, idx, v, h => by
      have h0 : idx = 0 := by omega
      subst h0; simp [merkleSibs, merkleRoot, merkleTree]
  | d + 1, f, idx, v, h => by
      have hhalf : idx / 2 < 2 ^ d := by omega
      let g : Nat → Dg := fun j => H (f (2 * j)) (f (2 * j + 1))
      let v' : Dg := if idx % 2 = 1 then H (f (idx - 1)) v else H v (f (idx + 1))
      have hv' : (if idx % 2 = 1 then H (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)) v
          else H v (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1))) = v' := by
        by_cases hodd : idx % 2 = 1 <;> simp [v', hodd, merkleTree]
      have hupd : (fun j => H (if 2 * j = idx then v else f (2 * j))
          (if 2 * j + 1 = idx then v else f (2 * j + 1))) =
          (fun j => if j = idx / 2 then v' else g j) := by
        funext j
        by_cases hj : j = idx / 2
        · subst hj
          by_cases hodd : idx % 2 = 1
          · have h1 : 2 * (idx / 2) ≠ idx := by omega
            have h2 : 2 * (idx / 2) + 1 = idx := by omega
            have h3 : idx - 1 = 2 * (idx / 2) := by omega
            simp [v', hodd, h1, h2, h3]
          · have h1 : 2 * (idx / 2) = idx := by omega
            have h2 : 2 * (idx / 2) + 1 ≠ idx := by omega
            have h3 : idx + 1 = 2 * (idx / 2) + 1 := by omega
            simp [v', hodd, h1, h2, h3]
        · have h1 : 2 * j ≠ idx := by omega
          have h2 : 2 * j + 1 ≠ idx := by omega
          simp [g, hj, h1, h2]
      change merkleRoot H (idx / 2)
        (if idx % 2 = 1 then H (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)) v
          else H v (merkleTree H f 0 (if idx % 2 = 1 then idx - 1 else idx + 1)))
        (merkleSibs H g d (idx / 2)) = _
      rw [hv', merkleTree_step H (fun j => if j = idx then v else f j) d 0, hupd]
      exact merkleRoot_update H d g (idx / 2) v' hhalf

/-- **Other LPs remain openable after any mint or burn**: updating leaf `idx` leaves every other LP
`idx' ≠ idx` (`idx' < 2^d`) with its original value `f idx'` opening to the new root. -/
theorem merkleRoot_preserves_other (H : Comp) {d idx idx' : Nat} {f : Nat → Dg} {v : Dg}
    (hi : idx < 2 ^ d) (hj : idx' < 2 ^ d) (hne : idx' ≠ idx) :
    let f' := fun j => if j = idx then v else f j
    merkleRoot H idx' (f idx') (merkleSibs H f' d idx') =
      merkleRoot H idx v (merkleSibs H f d idx) := by
  intro f'
  have hval : f' idx' = f idx' := ite_eq_right hne
  rw [← hval, merkleRoot_merkleSibs H d f' idx' hj, merkleRoot_update H d f idx v hi]

/-! ## Exact pool reserve & LP share accounting -/

/-- Drain `pay` from `(res, fee)` by taking `fee` first (`min pay fee`), then `res`. -/
def drainPair (res fee pay : Nat) : Nat × Nat :=
  let takeFee := min pay fee
  (res - (pay - takeFee), fee - takeFee)

theorem drainPair_sum {res fee pay : Nat} (h : pay ≤ res + fee) :
    (drainPair res fee pay).1 + (drainPair res fee pay).2 + pay = res + fee := by
  simp only [drainPair]; omega

theorem drainPair_all (res fee : Nat) :
    drainPair res fee (res + fee) = (0, 0) := by
  simp only [drainPair]; ext <;> omega

/-- State of a shared CPMM pool with tracked LP positions. -/
structure SharedPool where
  pool : ProofFission.Pool
  totalShares : Nat
  positions : Nat → (Dg × Nat)

/-- Pool total SOL (`lamports + fees`) and total token (`tokens + withheld`). -/
def SharedPool.totSol (sp : SharedPool) : Nat := sp.pool.lamports + sp.pool.fees
def SharedPool.totTok (sp : SharedPool) : Nat := sp.pool.tokens + sp.pool.withheld

/-- Pro-rata payout for burning `burn` shares out of `sp`. -/
def SharedPool.payout (sp : SharedPool) (burn : Nat) : Nat × Nat :=
  (burn * sp.totSol / sp.totalShares, burn * sp.totTok / sp.totalShares)

/-- Execute one LP burn of `burn` shares from LP slot `idx`. -/
def SharedPool.burn (sp : SharedPool) (idx burn : Nat) : SharedPool × (Nat × Nat) :=
  let (paySol, payTok) := sp.payout burn
  let (lam', fee') := drainPair sp.pool.lamports sp.pool.fees paySol
  let (tok', wh') := drainPair sp.pool.tokens sp.pool.withheld payTok
  let pos' := fun j => if j = idx then ((sp.positions idx).1, (sp.positions idx).2 - burn) else sp.positions j
  ({ pool := ⟨lam', tok', fee', wh'⟩, totalShares := sp.totalShares - burn, positions := pos' }, (paySol, payTok))

theorem burn_payout_le {sp : SharedPool} {burn : Nat} (hpos : 0 < sp.totalShares) (hle : burn ≤ sp.totalShares) :
    (sp.payout burn).1 ≤ sp.totSol ∧ (sp.payout burn).2 ≤ sp.totTok := by
  have hne : sp.totalShares ≠ 0 := by omega
  have hs := FrozenProgram.proRata_le_reserve sp.totSol burn sp.totalShares hle
  have ht := FrozenProgram.proRata_le_reserve sp.totTok burn sp.totalShares hle
  simp only [FrozenProgram.proRata, hne, ↓reduceIte] at hs ht
  exact ⟨by simpa [SharedPool.payout, Nat.mul_comm] using hs, by simpa [SharedPool.payout, Nat.mul_comm] using ht⟩

theorem burn_preserves_totals {sp : SharedPool} {idx burn : Nat}
    (hpos : 0 < sp.totalShares) (hle : burn ≤ sp.totalShares) :
    let r := sp.burn idx burn
    r.1.totSol + r.2.1 = sp.totSol ∧ r.1.totTok + r.2.2 = sp.totTok := by
  have ⟨hs, ht⟩ := burn_payout_le hpos hle
  refine ⟨?_, ?_⟩
  · simpa [SharedPool.burn, SharedPool.totSol] using drainPair_sum hs
  · simpa [SharedPool.burn, SharedPool.totTok] using drainPair_sum ht

/-- **Zero stranded dust on final LP exit**: burning `burn = totalShares > 0` drains 100% of
lamports, tokens, accumulated fees, and withheld transfer fees, leaving `(0, 0, 0, 0)`. -/
theorem burn_last_lp_zero_dust {sp : SharedPool} {idx : Nat} (hpos : 0 < sp.totalShares) :
    let r := sp.burn idx sp.totalShares
    r.2 = (sp.totSol, sp.totTok) ∧
    r.1.pool = ⟨0, 0, 0, 0⟩ ∧
    r.1.totalShares = 0 := by
  have hsol : sp.totalShares * sp.totSol / sp.totalShares = sp.totSol :=
    Nat.mul_div_cancel_left sp.totSol hpos
  have htok : sp.totalShares * sp.totTok / sp.totalShares = sp.totTok :=
    Nat.mul_div_cancel_left sp.totTok hpos
  have hds := drainPair_all sp.pool.lamports sp.pool.fees
  have hdt := drainPair_all sp.pool.tokens sp.pool.withheld
  simp only [SharedPool.burn, SharedPool.payout, hsol, htok]
  rw [SharedPool.totSol, SharedPool.totTok] at *
  rw [hds, hdt]
  exact ⟨trivial, rfl, Nat.sub_self _⟩

/-- **Order-invariant LP safety**: burning LP `idx`'s shares leaves every other LP `j ≠ idx` with
their exact shares intact AND weakly higher pro-rata SOL & token entitlement (`cpmm_floor_monotone`). -/
theorem burn_preserves_other_lp_entitlement {sp : SharedPool} {idx j burn : Nat}
    (hne : j ≠ idx) (hlt : burn < sp.totalShares) :
    let sp' := (sp.burn idx burn).1
    sp'.positions j = sp.positions j ∧
    (sp.payout (sp.positions j).2).1 ≤ (sp'.payout (sp'.positions j).2).1 ∧
    (sp.payout (sp.positions j).2).2 ≤ (sp'.payout (sp'.positions j).2).2 := by
  have hpos : 0 < sp.totalShares := by omega
  have hneT : sp.totalShares ≠ 0 := by omega
  have hneT' : sp.totalShares - burn ≠ 0 := by omega
  have hle : burn ≤ sp.totalShares := by omega
  have ⟨hsolTot, htokTot⟩ := burn_preserves_totals (idx := idx) hpos hle
  have hposEq : (sp.burn idx burn).1.positions j = sp.positions j := ite_eq_right hne
  have hsolEq : (sp.burn idx burn).1.totSol = sp.totSol - (burn * sp.totSol / sp.totalShares) := by
    have := hsolTot; dsimp only [SharedPool.burn, SharedPool.payout] at this ⊢; omega
  have htokEq : (sp.burn idx burn).1.totTok = sp.totTok - (burn * sp.totTok / sp.totalShares) := by
    have := htokTot; dsimp only [SharedPool.burn, SharedPool.payout] at this ⊢; omega
  have hmSol := FrozenProgram.cpmm_floor_monotone (R := sp.totSol) (s := burn) (T := sp.totalShares) (sw := (sp.positions j).2) hlt
  have hmTok := FrozenProgram.cpmm_floor_monotone (R := sp.totTok) (s := burn) (T := sp.totalShares) (sw := (sp.positions j).2) hlt
  simp only [FrozenProgram.proRata, hneT, hneT', ↓reduceIte] at hmSol hmTok
  refine ⟨hposEq, ?_, ?_⟩
  · simp only [SharedPool.payout, hposEq, hsolEq]
    simpa [SharedPool.burn, Nat.mul_comm] using hmSol
  · simp only [SharedPool.payout, hposEq, htokEq]
    simpa [SharedPool.burn, Nat.mul_comm] using hmTok

/-- **Non-dilution on LP mint**: if new shares `m` satisfy `m * tot ≤ add * T`, every existing LP
with `s` shares keeps a weakly higher pro-rata claim after `(tot + add, T + m)`. -/
theorem mint_preserves_existing_lp_entitlement {s tot add T m : Nat}
    (hT : 0 < T) (hnd : m * tot ≤ add * T) :
    s * tot / T ≤ s * (tot + add) / (T + m) := by
  have hTm : 0 < T + m := by omega
  rw [Nat.le_div_iff_mul_le hTm]
  have hq : (s * tot / T) * T ≤ s * tot := Nat.div_mul_le_self (s * tot) T
  have h1 : (s * tot / T) * (T + m) * T ≤ s * (tot + add) * T := by
    calc (s * tot / T) * (T + m) * T
        = (s * tot / T) * T * (T + m) := by ac_rfl
      _ ≤ s * tot * (T + m) := Nat.mul_le_mul_right (T + m) hq
      _ = s * tot * T + s * (m * tot) := by
          rw [Nat.mul_add, Nat.mul_assoc s tot m, Nat.mul_comm tot m]
      _ ≤ s * tot * T + s * (add * T) := Nat.add_le_add_left (Nat.mul_le_mul_left s hnd) _
      _ = s * (tot + add) * T := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc s add T]
  exact Nat.le_of_mul_le_mul_right h1 hT

/-! ### Slot-sum invariant (`SumInv`) and single-LP genesis -/

/-- Sum of LP shares across slots `0 .. n - 1`. -/
def sumShares (pos : Nat → Dg × Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumShares pos k + (pos k).2

/-- Invariant: the shares across all `2^16` LP Merkle slots sum exactly to `totalShares`. -/
def SharedPool.SumInv (sp : SharedPool) : Prop :=
  sumShares sp.positions (2 ^ lpTreeDepth) = sp.totalShares

/-- Canonical single-LP pool genesis: `founder` holds all `initShares` in slot `0`; every other
slot is empty (`(Dg.zero, 0)`), so the initial Merkle root is one deterministic leaf hash against
the 16 empty-subtree constants and `SumInv` holds by construction. -/
def SharedPool.genesis (pool : ProofFission.Pool) (founder : Dg) (initShares : Nat) : SharedPool where
  pool := pool
  totalShares := initShares
  positions := fun j => if j = 0 then (founder, initShares) else (Dg.zero, 0)

/-- Pure LP mint transition on `SharedPool`. -/
def SharedPool.mint (sp : SharedPool) (idx : Nat) (holder : Dg) (addSol addTok mintShares : Nat) : SharedPool :=
  let pos' := fun j => if j = idx then (holder, (sp.positions idx).2 + mintShares) else sp.positions j
  { pool := ⟨sp.pool.lamports + addSol, sp.pool.tokens + addTok, sp.pool.fees, sp.pool.withheld⟩
    totalShares := sp.totalShares + mintShares
    positions := pos' }

private theorem sumShares_zero_after (pos : Nat → Dg × Nat) (hz : ∀ j, 0 < j → (pos j).2 = 0) :
    ∀ n, 0 < n → sumShares pos n = (pos 0).2
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [sumShares]
  | k + 2, _ => by
      simp only [sumShares, hz (k + 1) (by omega), Nat.add_zero]
      exact sumShares_zero_after pos hz (k + 1) (by omega)

theorem genesis_sumInv (pool : ProofFission.Pool) (founder : Dg) (initShares : Nat) :
    (SharedPool.genesis pool founder initShares).SumInv := by
  unfold SharedPool.SumInv
  have hpos : 0 < 2 ^ lpTreeDepth := by decide
  have hz : ∀ j, 0 < j → ((SharedPool.genesis pool founder initShares).positions j).2 = 0 := by
    intro j hj
    have hne : j ≠ 0 := by omega
    simp [SharedPool.genesis, hne]
  rw [sumShares_zero_after _ hz (2 ^ lpTreeDepth) hpos]
  simp [SharedPool.genesis]

private theorem sumShares_update_sub (pos : Nat → Dg × Nat) (idx burn : Nat) (h : Dg)
    (hle : burn ≤ (pos idx).2) :
    ∀ n, idx < n →
      sumShares (fun j => if j = idx then (h, (pos idx).2 - burn) else pos j) n + burn = sumShares pos n
  | 0, hi => absurd hi (by omega)
  | k + 1, hi => by
      simp only [sumShares]
      by_cases heq : k = idx
      · subst heq
        have hlt : ∀ j, j < k → (if j = k then (h, (pos k).2 - burn) else pos j) = pos j := by
          intro j hj; exact ite_eq_right (by omega)
        have hrest : ∀ m, m ≤ k →
            sumShares (fun j => if j = k then (h, (pos k).2 - burn) else pos j) m = sumShares pos m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
              simp only [sumShares, hlt m (by omega), ih (by omega)]
        rw [hrest k (Nat.le_refl k), ite_eq_left rfl]
        omega
      · rw [ite_eq_right heq]
        have ih := sumShares_update_sub pos idx burn h hle k (by omega)
        omega

theorem burn_preserves_sumInv {sp : SharedPool} {idx burn : Nat}
    (hinv : sp.SumInv) (hidx : idx < 2 ^ lpTreeDepth) (hle : burn ≤ (sp.positions idx).2) :
    (sp.burn idx burn).1.SumInv := by
  have h := sumShares_update_sub sp.positions idx burn (sp.positions idx).1 hle (2 ^ lpTreeDepth) hidx
  rcases hp : sp.payout burn with ⟨paySol, payTok⟩
  rcases hd1 : drainPair sp.pool.lamports sp.pool.fees paySol with ⟨lam', fee'⟩
  rcases hd2 : drainPair sp.pool.tokens sp.pool.withheld payTok with ⟨tok', wh'⟩
  simp only [SharedPool.SumInv, SharedPool.burn, hp, hd1, hd2] at hinv ⊢
  omega

private theorem sumShares_update_add (pos : Nat → Dg × Nat) (idx m : Nat) (h : Dg) :
    ∀ n, idx < n →
      sumShares (fun j => if j = idx then (h, (pos idx).2 + m) else pos j) n = sumShares pos n + m
  | 0, hi => absurd hi (by omega)
  | k + 1, hi => by
      simp only [sumShares]
      by_cases heq : k = idx
      · subst heq
        have hrest : ∀ r, r ≤ k →
            sumShares (fun j => if j = k then (h, (pos k).2 + m) else pos j) r = sumShares pos r := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r ih =>
              simp only [sumShares, ite_eq_right (show r ≠ k by omega), ih (by omega)]
        rw [hrest k (Nat.le_refl k), ite_eq_left rfl]
        omega
      · rw [ite_eq_right heq]
        have ih := sumShares_update_add pos idx m h k (by omega)
        omega

theorem mint_preserves_sumInv {sp : SharedPool} {idx addSol addTok mintShares : Nat} {holder : Dg}
    (hinv : sp.SumInv) (hidx : idx < 2 ^ lpTreeDepth) :
    (sp.mint idx holder addSol addTok mintShares).SumInv := by
  unfold SharedPool.SumInv SharedPool.mint at *
  rw [sumShares_update_add sp.positions idx mintShares holder (2 ^ lpTreeDepth) hidx, hinv]

private theorem sumShares_pair_le (pos : Nat → Dg × Nat) {idx j : Nat} (hne : j ≠ idx) :
    ∀ n, idx < n → j < n → (pos idx).2 + (pos j).2 ≤ sumShares pos n
  | 0, hi, _ => absurd hi (by omega)
  | k + 1, hi, hj => by
      simp only [sumShares]
      have hsingle : ∀ a m, a < m → (pos a).2 ≤ sumShares pos m := by
        intro a m ha
        induction m with
        | zero => omega
        | succ m ih =>
            simp only [sumShares]
            by_cases h : a = m
            · subst h; omega
            · have := ih (by omega); omega
      by_cases hik : idx = k
      · subst hik
        have := hsingle j idx (by omega); omega
      · by_cases hjk : j = k
        · subst hjk
          have := hsingle idx j (by omega); omega
        · have := sumShares_pair_le pos hne k (by omega) (by omega); omega

/-- Under `SumInv`, when the final LP burns all remaining shares `(sp.positions idx).2 = sp.totalShares`,
every other slot `j ≠ idx` already has `0` shares, so `burn_last_lp_zero_dust` strands no other LP. -/
theorem sumInv_last_lp_clears_all {sp : SharedPool} {idx j : Nat}
    (hinv : sp.SumInv) (hidx : idx < 2 ^ lpTreeDepth) (hj : j < 2 ^ lpTreeDepth)
    (hne : j ≠ idx) (hlast : (sp.positions idx).2 = sp.totalShares) :
    (sp.positions j).2 = 0 := by
  have hle := sumShares_pair_le sp.positions hne (2 ^ lpTreeDepth) hidx hj
  unfold SharedPool.SumInv at hinv
  omega

/-! ## Shared SemVM fragments (`merkleStepProg`, `holderTxM`, `boundOutputsM`) -/

/-- Region `1` for `cpmmLpBurnBook` and `cpmmLpMintBook`: one binary Merkle step looping `left`
levels (`arg0 = sibPtr`, `arg1 = left`, carried `cur : DW` + `idx : W .u64`), returning
`(allocD root).fromHashPtr`. -/
def merkleStepProg : SemM (W .u64) := do
  let sibPtr ← arg0W
  let left ← arg1W
  let cur : DW := dwAt 2
  let idx ← carryInW 4
  let one ← constW 1#64
  let more ← neZeroW left
  let recRes ← withGuard more (do
    let bit ← bit0W idx
    let sib ← readD sibPtr
    let l ← muxD bit sib cur
    let r ← muxD bit cur sib
    let next ← hashD l r
    let idx' ← shrW idx 1
    let sibPtr' ← addKW sibPtr 2#64
    let left' ← left -w one
    callNextW one sibPtr' left' (next.wires ++ [idx']))
  let done ← ~w more
  let endRes ← withGuard done (allocD cur)
  muxW more recRes endRes.fromHashPtr

def merkleStepSrc : SemSrc := SemM.regionC 1 "cpmm_lp_merkle" 1 5 merkleStepProg

/-- Compute `tx = txOf H salt [] [account, holder]` (`4` hashes), binding the ledger holder's own
leg so neither mints nor burns can be executed without `holder`'s authorization. -/
def holderTxM (zero : W .u64) (salt account holder : DW) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let inner ← hashD salt z
  let head ← hashD z inner
  let tx1 ← hashD head account
  hashD tx1 holder

/-- Allocate `cmPost` hash record and the exact 17 `Closing.boundProg` outputs
`[cnt, d0, d1, tx (4), nonce, slot, account (4), inst (4)]`. -/
def boundOutputsM (zero cnt d0 d1 nonce slot : W .u64) (cmPost tx account inst : DW) : SemM (W .u64) := do
  let postPtr ← allocD cmPost
  let w16 ← consAllocW inst.d zero
  let w15 ← consAllocW inst.c w16.fromConsPtr
  let w14 ← consAllocW inst.b w15.fromConsPtr
  let w13 ← consAllocW inst.a w14.fromConsPtr
  let w12 ← consAllocW account.d w13.fromConsPtr
  let w11 ← consAllocW account.c w12.fromConsPtr
  let w10 ← consAllocW account.b w11.fromConsPtr
  let w9 ← consAllocW account.a w10.fromConsPtr
  let w8 ← consAllocW slot w9.fromConsPtr
  let w7 ← consAllocW nonce w8.fromConsPtr
  let w6 ← consAllocW tx.d w7.fromConsPtr
  let w5 ← consAllocW tx.c w6.fromConsPtr
  let w4 ← consAllocW tx.b w5.fromConsPtr
  let w3 ← consAllocW tx.a w4.fromConsPtr
  let w2 ← consAllocW d1 w3.fromConsPtr
  let w1 ← consAllocW d0 w2.fromConsPtr
  let w0 ← consAllocW cnt w1.fromConsPtr
  let ret ← consAllocW postPtr.fromHashPtr w0.fromConsPtr
  pure ret.fromConsPtr

/-- Verify `(holder, oldShares)` in `lpRoot` via region `1` and compute `lpRoot'` for `newShares`.
Empty slots (`shares = 0`) use canonical `Dg.zero` so brand-new LPs can claim empty or freed slots
while occupied slots (`oldShares > 0`) authenticate `holder`. -/
def lpMerkleUpdateM (zero one sibPtr depthW idx oldShares newShares : W .u64) (holder lpRoot : DW) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let oldZero ← eqW oldShares zero
  let oldHolder ← muxD oldZero z holder
  let oldLeaf ← hashD oldHolder ⟨oldShares, zero, zero, zero⟩
  let rootGotPtr ← callW one sibPtr depthW (oldLeaf.wires ++ [idx])
  let rootGot ← readD rootGotPtr
  sameD rootGot lpRoot
  let newZero ← eqW newShares zero
  let newHolder ← muxD newZero z holder
  let newLeaf ← hashD newHolder ⟨newShares, zero, zero, zero⟩
  let lpRoot'Ptr ← callW one sibPtr depthW (newLeaf.wires ++ [idx])
  readD lpRoot'Ptr

/-- Drain `(paySol, payTok)` from `pool` (taking fees/withheld first, then reserves). -/
def burnDrainM (paySol payTok : W .u64) (pool : DW) : SemM DW := do
  let takeFee ← minM paySol pool.c
  let fee' ← pool.c -w takeFee
  let remSolPay ← paySol -w takeFee
  let lam' ← pool.a -w remSolPay
  let takeWh ← minM payTok pool.d
  let wh' ← pool.d -w takeWh
  let remTokPay ← payTok -w takeWh
  let tok' ← pool.b -w remTokPay
  pure ⟨lam', tok', fee', wh'⟩

/-! ## Book 1: `cpmmLpBurnBook` (`StateAbi := ⟨4, 17⟩`, `ncarry = 8`) -/

/-- **LP burn book entry (`id = 0`, `ncarry = 8`, `StateAbi := ⟨4, 17⟩`)** for both live withdrawals
and frozen-vault exits via `BoundLegBook` + `EscapeProgram` (Modes 1 & 2).

Heap layout starting at cell `0`:
* `0..1`: `pool : DW` (`lamports, tokens, fees, withheld`)
* `2..3`: `lpRoot : DW`
* `4..5`: `holder : DW` (ledger account key — authorized via holder's leg live, or Mode 1/2 frozen)
* `6..7`: `account : DW` (pool ledger account address)
* `8..9`: `inst : DW` (vault address)
* `10..11`: `txSalt : DW`
* `12`: `(totalShares, idx)`
* `13`: `(oldShares, burnShares)`
* `14`: `(paySol, payTok)`
* `15`: `(nonce, slot)`
* `16..47`: 16 binary Merkle siblings (2 cells per digest, even-aligned for `readD`) -/
def burnEntryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let limW ← constW 0x4000000000000000#64
  let pool ← readD zero
  let p2 ← constW 2#64
  let lpRoot ← readD p2
  let p4 ← constW 4#64
  let holder ← readD p4
  let p6 ← constW 6#64
  let account ← readD p6
  let p8 ← constW 8#64
  let inst ← readD p8
  let p10 ← constW 10#64
  let txSalt ← readD p10
  let p12 ← constW 12#64
  let (totalShares, idx) ← consReadW p12.toConsPtr
  let p13 ← constW 13#64
  let (oldShares, burnShares) ← consReadW p13.toConsPtr
  let p14 ← constW 14#64
  let (paySol, payTok) ← consReadW p14.toConsPtr
  let p15 ← constW 15#64
  let (nonce, slot) ← consReadW p15.toConsPtr
  let p16 ← constW 16#64
  -- 1. Authenticate pre-state commitment `lpCommit(pool, lpRoot, totalShares)`.
  let tag ← constW poolLpTag
  let inner ← hashD pool lpRoot
  let cmPre ← hashD inner ⟨tag, totalShares, zero, zero⟩
  sameD cmPre pre
  -- 2. Bounds and strict LP share checks (`0 < burnShares ≤ oldShares ≤ totalShares < lim`).
  requireLtW pool.a limW
  requireLtW pool.b limW
  requireLtW pool.c limW
  requireLtW pool.d limW
  let totSol ← pool.a +w pool.c
  let totTok ← pool.b +w pool.d
  requireLtW totSol limW
  requireLtW totTok limW
  requireLtW totalShares limW
  let idxLim ← constW (BitVec.ofNat 64 (2 ^ lpTreeDepth))
  requireLtW idx idxLim
  requireW (← neZeroW burnShares)
  requireLeW burnShares oldShares
  requireLeW oldShares totalShares
  -- 3. Authenticate LP leaf `(holder, oldShares)` in `lpRoot`, update to `oldShares - burnShares`.
  let depthW ← constW (BitVec.ofNat 64 lpTreeDepth)
  let newShares ← oldShares -w burnShares
  let lpRoot' ← lpMerkleUpdateM zero one p16 depthW idx oldShares newShares holder lpRoot
  let totalShares' ← totalShares -w burnShares
  -- 4. Exact 128-bit floor-division pro-rata payouts (`pay = floor(burnShares * tot / totalShares)`).
  let _ ← restM paySol totalShares burnShares totSol totalShares
  let _ ← restM payTok totalShares burnShares totTok totalShares
  requireLeW paySol totSol
  requireLeW payTok totTok
  let paySum ← paySol +w payTok
  requireW (← neZeroW paySum)
  -- 5. Drain fees/withheld first, then reserves.
  let pool' ← burnDrainM paySol payTok pool
  -- 6. Bind `tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder]`
  --    so the holder commits to exact burned shares and exact payouts (preventing fee-shaving or
  --    share substitution by a batch maker).
  let burnTag ← constW burnSaltTag
  let salt' ← hashD txSalt ⟨burnTag, burnShares, paySol, payTok⟩
  let tx ← holderTxM zero salt' account holder
  -- 7. Commit post-state and emit 17 `Closing.boundProg` outputs.
  let inner' ← hashD pool' lpRoot'
  let cmPost ← hashD inner' ⟨tag, totalShares', zero, zero⟩
  let d0 ← zero -w paySol
  let d1 ← zero -w payTok
  boundOutputsM zero one d0 d1 nonce slot cmPost tx account inst

def burnEntrySrc : SemSrc := SemM.regionC 0 "cpmm_lp_burn" 1 8 burnEntryProg

def cpmmLpBurnBook : SemBook where
  name := "cpmm_lp_burn_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [burnEntrySrc, merkleStepSrc]

def cpmmLpAbi : StateAbi := ⟨4, 17⟩

def cpmmLpBurnStateBook : ByteArray := encodeStateBook cpmmLpBurnBook cpmmLpAbi

/-! ## Book 2: `cpmmLpMintBook` (`StateAbi := ⟨4, 17⟩`, `ncarry = 8`) -/

/-- **LP mint book entry (`id = 0`, `ncarry = 8`, `StateAbi := ⟨4, 17⟩`)**: admits new LPs and
top-ups into an active pool (`totalShares > 0`, `totSol > 0`, `totTok > 0`) without diluting
existing LPs (`mintShares = min(floor(addSol * totalShares / totSol), floor(addTok * totalShares / totTok))`),
binding `tx = txOf H (H txSalt ⟨mintSaltTag, mintShares, addSol, addTok⟩) [] [account, holder]`.

Heap layout starting at cell `0`:
* `0..1`: `pool : DW` (`lamports, tokens, fees, withheld`)
* `2..3`: `lpRoot : DW`
* `4..5`: `holder : DW` (ledger account key authorizing the deposit leg)
* `6..7`: `account : DW`
* `8..9`: `inst : DW`
* `10..11`: `txSalt : DW`
* `12`: `(totalShares, idx)`
* `13`: `(oldShares, mintShares)`
* `14`: `(addSol, addTok)`
* `15`: `(nonce, slot)`
* `16`: `(qSol, qTok)` (floor quotients witnessing non-dilution)
* `17`: padding `(0, 0)` (keeps siblings 2-cell even-aligned for `readD`)
* `18..49`: 16 binary Merkle siblings (2 cells per digest) -/
def mintEntryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let limW ← constW 0x4000000000000000#64
  let pool ← readD zero
  let p2 ← constW 2#64
  let lpRoot ← readD p2
  let p4 ← constW 4#64
  let holder ← readD p4
  let p6 ← constW 6#64
  let account ← readD p6
  let p8 ← constW 8#64
  let inst ← readD p8
  let p10 ← constW 10#64
  let txSalt ← readD p10
  let p12 ← constW 12#64
  let (totalShares, idx) ← consReadW p12.toConsPtr
  let p13 ← constW 13#64
  let (oldShares, mintShares) ← consReadW p13.toConsPtr
  let p14 ← constW 14#64
  let (addSol, addTok) ← consReadW p14.toConsPtr
  let p15 ← constW 15#64
  let (nonce, slot) ← consReadW p15.toConsPtr
  let p16 ← constW 16#64
  let (qSol, qTok) ← consReadW p16.toConsPtr
  let p18 ← constW 18#64
  -- 1. Authenticate pre-state commitment.
  let tag ← constW poolLpTag
  let inner ← hashD pool lpRoot
  let cmPre ← hashD inner ⟨tag, totalShares, zero, zero⟩
  sameD cmPre pre
  -- 2. Bounds and active-pool non-zero checks.
  requireLtW pool.a limW
  requireLtW pool.b limW
  requireLtW pool.c limW
  requireLtW pool.d limW
  let totSol ← pool.a +w pool.c
  let totTok ← pool.b +w pool.d
  requireLtW totSol limW
  requireLtW totTok limW
  requireW (← neZeroW totSol)
  requireW (← neZeroW totTok)
  requireW (← neZeroW totalShares)
  requireLtW totalShares limW
  requireLtW addSol limW
  requireLtW addTok limW
  let lam' ← pool.a +w addSol
  let tok' ← pool.b +w addTok
  let totSol' ← lam' +w pool.c
  let totTok' ← tok' +w pool.d
  requireLtW totSol' limW
  requireLtW totTok' limW
  requireW (← neZeroW mintShares)
  requireLeW oldShares totalShares
  let newShares ← oldShares +w mintShares
  let totalShares' ← totalShares +w mintShares
  requireLtW totalShares' limW
  let idxLim ← constW (BitVec.ofNat 64 (2 ^ lpTreeDepth))
  requireLtW idx idxLim
  -- 3. Exact fair non-dilutive mint: `mintShares = min(floor(addSol * totalShares / totSol),
  --    floor(addTok * totalShares / totTok))` so neither existing LPs are diluted nor can a batch
  --    maker under-mint shares for a holder's deposit.
  let _ ← restM qSol totSol addSol totalShares totSol
  let _ ← restM qTok totTok addTok totalShares totTok
  let minQ ← minM qSol qTok
  requireEqW mintShares minQ
  -- 4. Authenticate `(holder, oldShares)` in `lpRoot` and update to `(holder, newShares)`.
  let depthW ← constW (BitVec.ofNat 64 lpTreeDepth)
  let lpRoot' ← lpMerkleUpdateM zero one p18 depthW idx oldShares newShares holder lpRoot
  -- 5. Bind `tx = txOf H (H txSalt ⟨mintSaltTag, mintShares, addSol, addTok⟩) [] [account, holder]`
  --    and commit post-state.
  let mintTag ← constW mintSaltTag
  let salt' ← hashD txSalt ⟨mintTag, mintShares, addSol, addTok⟩
  let tx ← holderTxM zero salt' account holder
  let pool' : DW := ⟨lam', tok', pool.c, pool.d⟩
  let inner' ← hashD pool' lpRoot'
  let cmPost ← hashD inner' ⟨tag, totalShares', zero, zero⟩
  boundOutputsM zero one addSol addTok nonce slot cmPost tx account inst

def mintEntrySrc : SemSrc := SemM.regionC 0 "cpmm_lp_mint" 1 8 mintEntryProg

def cpmmLpMintBook : SemBook where
  name := "cpmm_lp_mint_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [mintEntrySrc, merkleStepSrc]

def cpmmLpMintStateBook : ByteArray := encodeStateBook cpmmLpMintBook cpmmLpAbi

/-! ## Book 3: `cpmmLpSwapBook` (`StateAbi := ⟨4, 17⟩`, `ncarry = 8`, entry region `3`) -/

/-- **Bound swap wrapper (`id = 3`, `ncarry = 8`, `StateAbi := ⟨4, 17⟩`)** around the already-proved
`ProofFission.Book.cpmmFissionBook` regions `0..2`.

Heap layout:
* `0..1`: `pool : DW` (read by both this wrapper and region `0` `entrySrc`)
* `2`: `(n, metaPtr)` (`entrySrc` ignores word 2; this wrapper reads `metaPtr` pointing past orders)
* `4 .. 4 + 4*n - 1`: swap orders (consumed by `entrySrc` / `laneSrc`)
* `metaPtr + 0..1`: `lpRoot : DW`
* `metaPtr + 2`: `(totalShares, _)`
* `metaPtr + 3`: `(nonce, slot)`
* `metaPtr + 4..5`: `market : DW`
* `metaPtr + 6..7`: `actor : DW`
* `metaPtr + 8..9`: `inst : DW`
* `metaPtr + 10..11`: `txSalt : DW`
* `metaPtr + 12..13`: `poolAfter : DW` -/
def swapBoundProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let terms : DW := dwAt 6
  let zero ← constW 0#64
  let pool ← readD zero
  let p2 ← constW 2#64
  let (_, metaPtr) ← consReadW p2.toConsPtr
  let lpRoot ← readD metaPtr
  let m2 ← addKW metaPtr 2#64
  let (totalShares, _) ← consReadW m2.toConsPtr
  let m3 ← addKW metaPtr 3#64
  let (nonce, slot) ← consReadW m3.toConsPtr
  let m4 ← addKW metaPtr 4#64
  let market ← readD m4
  let m6 ← addKW metaPtr 6#64
  let actor ← readD m6
  let m8 ← addKW metaPtr 8#64
  let inst ← readD m8
  let m10 ← addKW metaPtr 10#64
  let txSalt ← readD m10
  let m12 ← addKW metaPtr 12#64
  let poolAfter ← readD m12
  -- 1. Authenticate pre-state commitment `lpCommit(pool, lpRoot, totalShares)`.
  let tagLp ← constW poolLpTag
  let innerPre ← hashD pool lpRoot
  let cmPre ← hashD innerPre ⟨tagLp, totalShares, zero, zero⟩
  sameD cmPre pre
  -- 2. Call `ProofFission.Book.entrySrc` (region 0) on `(H pool poolTag, terms)`.
  let tagPool ← constW poolTag.a
  let poolPre ← hashD pool ⟨tagPool, zero, zero, zero⟩
  let inner ← callW zero zero zero (poolPre.wires ++ terms.wires)
  let head ← consReadW inner.toConsPtr
  let poolPostGot ← readD head.1
  let poolPostExp ← hashD poolAfter ⟨tagPool, zero, zero, zero⟩
  sameD poolPostExp poolPostGot
  let count ← consReadW head.2.toConsPtr
  let d0 ← consReadW count.2.toConsPtr
  let d1 ← consReadW d0.2.toConsPtr
  let a ← consReadW d1.2.toConsPtr
  let b ← consReadW a.2.toConsPtr
  let c ← consReadW b.2.toConsPtr
  let d ← consReadW c.2.toConsPtr
  let acc : DW := ⟨a.1, b.1, c.1, d.1⟩
  -- 3. Bind `tx = txOf H (H txSalt acc) [] [market, actor]` and re-commit with UNCHANGED `(lpRoot, totalShares)`.
  let saltAcc ← hashD txSalt acc
  let tx ← holderTxM zero saltAcc market actor
  let innerPost ← hashD poolAfter lpRoot
  let cmPost ← hashD innerPost ⟨tagLp, totalShares, zero, zero⟩
  boundOutputsM zero count.1 d0.1 d1.1 nonce slot cmPost tx market inst

def swapBoundSrc : SemSrc := SemM.regionC 3 "cpmm_lp_swap_bound" 1 8 swapBoundProg

def cpmmLpSwapBook : SemBook where
  name := "cpmm_lp_swap_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, laneSrc, endSrc, swapBoundSrc]

def cpmmLpSwapStateBook : ByteArray := encodeStateBook cpmmLpSwapBook cpmmLpAbi

/-! ## `SemBookWP` soundness for all three books (`cpmmLpBurnBook`, `cpmmLpMintBook`, `cpmmLpSwapBook`) -/

/-- Read `d` sibling digests sequentially from heap starting at `p` (2 cells per digest). -/
def sibsAt (mem : Heap) (p : Word) : Nat → List Dg
  | 0 => []
  | d + 1 => recAt mem p :: sibsAt mem (p + 2#64) d

/-- Region `1` contract shared by burn and mint books. -/
def Merklized (H : Comp) (mem : Heap) (sibPtr left : Word) (cur : Dg) (idx : Word) (ret : Word) : Prop :=
  recAt mem ret = merkleRoot H idx.toNat cur (sibsAt mem sibPtr left.toNat)

/-- Witness proved by an accepting run of `cpmmLpBurnBook`. -/
structure BurnWitness (H : Comp) (Q : Asked) (mem : Heap) (pre : Dg) (ret : Word)
    (pool pool' lpRoot lpRoot' holder account inst txSalt tx : Dg)
    (totalShares idx oldShares burnShares paySol payTok nonce slot : Word)
    (sibs : List Dg) : Prop where
  preEq : lpCommit H pool lpRoot totalShares = pre
  rootPre : merkleRoot H idx.toNat (lpLeaf H holder oldShares) sibs = lpRoot
  rootPost : merkleRoot H idx.toNat (lpLeaf H holder (oldShares - burnShares)) sibs = lpRoot'
  burnPos : 0 < burnShares.toNat
  burnLe : burnShares.toNat ≤ oldShares.toNat
  oldLe : oldShares.toNat ≤ totalShares.toNat
  totLt : totalShares.toNat < lim
  solPay : paySol.toNat = burnShares.toNat * (pool.a.toNat + pool.c.toNat) / totalShares.toNat
  tokPay : payTok.toNat = burnShares.toNat * (pool.b.toNat + pool.d.toNat) / totalShares.toNat
  progress : 0 < paySol.toNat + payTok.toNat
  drainedSol : (pool'.a.toNat, pool'.c.toNat) = drainPair pool.a.toNat pool.c.toNat paySol.toNat
  drainedTok : (pool'.b.toNat, pool'.d.toNat) = drainPair pool.b.toNat pool.d.toNat payTok.toNat
  txEq : tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder]
  postRoot : recAt mem (mem ret).1 = lpCommit H pool' lpRoot' (totalShares - burnShares)
  outs : (List.range 17).map (spineWord mem (mem ret).2) =
    [1#64, 0#64 - paySol, 0#64 - payTok, tx.a, tx.b, tx.c, tx.d, nonce, slot,
      account.a, account.b, account.c, account.d, inst.a, inst.b, inst.c, inst.d]

def BurnRun (H : Comp) (Q : Asked) (mem : Heap) (pre : Dg) (ret : Word) : Prop :=
  ∃ pool pool' lpRoot lpRoot' holder account inst txSalt tx
    totalShares idx oldShares burnShares paySol payTok nonce slot sibs,
    BurnWitness H Q mem pre ret pool pool' lpRoot lpRoot' holder account inst txSalt tx
      totalShares idx oldShares burnShares paySol payTok nonce slot sibs

def burnContracts (H : Comp) (Q : Asked) : BookContracts cpmmLpBurnBook
  | 0, mem, _, _, cs, ret => BurnRun H Q mem (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret => Merklized H mem a0 a1 (dgAt cs 0) (cs.getD 4 0#64) ret
  | _, _, _, _, _, _ => True

/-- Witness proved by an accepting run of `cpmmLpMintBook`. -/
structure MintWitness (H : Comp) (Q : Asked) (mem : Heap) (pre : Dg) (ret : Word)
    (pool pool' lpRoot lpRoot' holder account inst txSalt tx : Dg)
    (totalShares idx oldShares mintShares addSol addTok nonce slot : Word)
    (sibs : List Dg) : Prop where
  preEq : lpCommit H pool lpRoot totalShares = pre
  rootPre : merkleRoot H idx.toNat (lpLeaf H holder oldShares) sibs = lpRoot
  rootPost : merkleRoot H idx.toNat (lpLeaf H holder (oldShares + mintShares)) sibs = lpRoot'
  totSolPos : 0 < pool.a.toNat + pool.c.toNat
  totTokPos : 0 < pool.b.toNat + pool.d.toNat
  totPos : 0 < totalShares.toNat
  mintPos : 0 < mintShares.toNat
  nonDiluteSol : mintShares.toNat * (pool.a.toNat + pool.c.toNat) ≤ addSol.toNat * totalShares.toNat
  nonDiluteTok : mintShares.toNat * (pool.b.toNat + pool.d.toNat) ≤ addTok.toNat * totalShares.toNat
  mintExact : mintShares.toNat =
    min (addSol.toNat * totalShares.toNat / (pool.a.toNat + pool.c.toNat))
        (addTok.toNat * totalShares.toNat / (pool.b.toNat + pool.d.toNat))
  poolUpdated : pool' = ⟨pool.a + addSol, pool.b + addTok, pool.c, pool.d⟩
  txEq : tx = txOf H (H txSalt ⟨mintSaltTag, mintShares, addSol, addTok⟩) [] [account, holder]
  postRoot : recAt mem (mem ret).1 = lpCommit H pool' lpRoot' (totalShares + mintShares)
  outs : (List.range 17).map (spineWord mem (mem ret).2) =
    [1#64, addSol, addTok, tx.a, tx.b, tx.c, tx.d, nonce, slot,
      account.a, account.b, account.c, account.d, inst.a, inst.b, inst.c, inst.d]

def MintRun (H : Comp) (Q : Asked) (mem : Heap) (pre : Dg) (ret : Word) : Prop :=
  ∃ pool pool' lpRoot lpRoot' holder account inst txSalt tx
    totalShares idx oldShares mintShares addSol addTok nonce slot sibs,
    MintWitness H Q mem pre ret pool pool' lpRoot lpRoot' holder account inst txSalt tx
      totalShares idx oldShares mintShares addSol addTok nonce slot sibs

def mintContracts (H : Comp) (Q : Asked) : BookContracts cpmmLpMintBook
  | 0, mem, _, _, cs, ret => MintRun H Q mem (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret => Merklized H mem a0 a1 (dgAt cs 0) (cs.getD 4 0#64) ret
  | _, _, _, _, _, _ => True

/-- Witness proved by an accepting run of `cpmmLpSwapBook` (entry region `3`):
executes a valid `ProofFission.Book.Accepted` swap batch while preserving `(lpRoot, totalShares)`
identically, binding `tx = txOf H (H txSalt acc) [] [market, actor]`, and emitting all 17
`Closing.boundProg` outputs. -/
structure SwapBoundWitness (H : Comp) (Q : Asked) (mem : Heap) (pre terms : Dg) (ret : Word)
    (pool poolAfter lpRoot market actor inst txSalt acc tx : Dg)
    (totalShares count d0 d1 nonce slot : Word) : Prop where
  preEq : lpCommit H pool lpRoot totalShares = pre
  accepted : Accepted H Q (H pool poolTag) terms (H poolAfter poolTag) (count :: d0 :: d1 :: acc.words)
  txEq : tx = txOf H (H txSalt acc) [] [market, actor]
  postRoot : recAt mem (mem ret).1 = lpCommit H poolAfter lpRoot totalShares
  outs : (List.range 17).map (spineWord mem (mem ret).2) =
    [count, d0, d1, tx.a, tx.b, tx.c, tx.d, nonce, slot,
      market.a, market.b, market.c, market.d, inst.a, inst.b, inst.c, inst.d]

def SwapBoundRun (H : Comp) (Q : Asked) (mem : Heap) (pre terms : Dg) (ret : Word) : Prop :=
  ∃ pool poolAfter lpRoot market actor inst txSalt acc tx totalShares count d0 d1 nonce slot,
    SwapBoundWitness H Q mem pre terms ret pool poolAfter lpRoot market actor inst txSalt acc tx
      totalShares count d0 d1 nonce slot

def swapContracts (H : Comp) (Q : Asked) : BookContracts cpmmLpSwapBook :=
  fun i mem a b cs r =>
    if i = 3 then cs.length = 8 ∧ SwapBoundRun H Q mem (dgAt cs 0) (dgAt cs 4) r
    else cpmmContracts H Q i mem a b cs r

section Sound

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

private theorem euclid_div_unique {q d num r : Nat} (hpos : 0 < d)
    (heq : q * d + r = num) (hlt : r < d) : q = num / d := by
  rw [← heq, Nat.mul_comm q d, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem merkleStep_region_generic (hs : IsComp H Q sponge) {book : SemBook}
    {C : BookContracts book}
    (hC1 : ∀ mem a0 a1 cs ret, C 1 mem a0 a1 cs ret = Merklized H mem a0 a1 (dgAt cs 0) (cs.getD 4 0#64) ret) :
    RegionSatisfiesContract book sponge C merkleStepSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ ha0 ha1 hv
  have hcur : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have hidx : V 6 = cs.getD 4 0#64 := hv 4 (by decide)
  unfold merkleStepProg
  dsimp only [W.fromHashPtr]
  bstep sibPtr hsibPtr
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro left _ _ _ ⟨_, _, _, _, hleft⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, hidxW⟩
  bstep one hone
  bstep more hmore
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep bit hbit
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro sib _ _ _ ⟨_, lsib, hsibVal⟩
  obtain ⟨_, _, _, _⟩ := lsib
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ll, hl⟩
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro r _ _ _ ⟨_, lr, hr⟩
  obtain ⟨_, _, _, _⟩ := ll
  obtain ⟨_, _, _, _⟩ := lr
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro next _ _ _ ⟨_, lnext, hnext⟩
  bstep idx' hidx'
  bstep sibPtr' hsibPtr'
  bstep left' hleft'
  obtain ⟨_, _, _, _⟩ := lnext
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  intro recRes _ _ _ ⟨_, _, hrecCall, _⟩
  bstep done hdone
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (allocD_bwp (by dlt)).weaken ?_
  intro endRes _ _ _ ⟨_, _, hendRes⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  rw [hC1]
  rw [Merklized, ← hcur, ← hidx, ← hidxW, ← ha0, ← ha1, ← hsibPtr.2, ← hleft]
  have hmoreBit : (V more.id).getLsbD 0 = decide (V left.id ≠ 0#64) := by
    rw [hmore, maskOf_getLsbD_zero]
  by_cases hleftZ : V left.id = 0#64
  · have hmf : (V more.id).getLsbD 0 = false := by rw [hmoreBit]; simp [hleftZ]
    have hdt : (true && (V done.id).getLsbD 0) = true := by
      rw [hdone, BitVec.getLsbD_not, hmf]; rfl
    have hl0 : (V left.id).toNat = 0 := by rw [hleftZ]; rfl
    rw [hout, hmf, hl0, sibsAt, merkleRoot]
    exact hendRes hdt
  · have hmt : (V more.id).getLsbD 0 = true := by rw [hmoreBit]; simp [hleftZ]
    have hact : (true && (V more.id).getLsbD 0) = true := by rw [hmt]; rfl
    have hleftPos : 0 < (V left.id).toNat := by
      by_cases h0 : (V left.id).toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hleftZ
      · omega
    have hrec : recAt mem (V recRes.id) =
        merkleRoot H (V idx'.id).toNat (next.v V) (sibsAt mem (V sibPtr'.id) (V left'.id).toNat) := by
      have hc := hrecCall hact
      have hc1 := hc rfl
      rw [hone] at hc1
      change C 1 mem (V sibPtr'.id) (V left'.id) (List.map (fun w => V w.id) (next.wires ++ [idx'])) (V recRes.id) at hc1
      rw [hC1] at hc1
      simpa [Merklized, DW.wires, DW.v, dgAt, List.getD] using hc1
    have hdiv : (V idx'.id).toNat = (V idx.id).toNat / 2 := by
      rw [hidx']; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hmod : (V bit.id).getLsbD 0 = decide ((V idx.id).toNat % 2 = 1) := by
      rw [hbit, maskOf_getLsbD_zero]; simp [BitVec.getLsbD, Nat.testBit_zero]
    have hstep : next.v V =
        if (V idx.id).toNat % 2 = 1 then H (recAt mem (V sibPtr.id)) ((dwAt 2).v V)
        else H ((dwAt 2).v V) (recAt mem (V sibPtr.id)) := by
      rw [(hnext hact).1, hl, hr, hmod, hsibVal hact]
      by_cases hodd : (V idx.id).toNat % 2 = 1 <;> simp [hodd]
    have hsub : (V left'.id).toNat = (V left.id).toNat - 1 := by
      rw [hleft', hone]; exact sub_word hleftPos
    have hkn : (V left.id).toNat = (V left.id).toNat - 1 + 1 := by omega
    rw [hout, hmt, hkn, sibsAt, merkleRoot, ← hsibPtr', ← hstep, ← hdiv, ← hsub]
    exact hrec

theorem holderTxM_bwp (hs : IsComp H Q sponge) {CallOk : SRec → Prop} {mem : Heap} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {zero : W .u64} {salt account holder : DW}
    (h0v : V zero.id = 0#64) (h0 : zero.id < n)
    (hS : salt.Lt n) (hA : account.Lt n) (hH : holder.Lt n) :
    SemBWP mem sponge CallOk V g true n es (holderTxM zero salt account holder)
      (fun tx n' _ => n ≤ n' ∧ tx.Lt n' ∧
        tx.v V = txOf H (salt.v V) [] [account.v V, holder.v V]) := by
  unfold holderTxM
  obtain ⟨_, _, _, _⟩ := hS
  obtain ⟨_, _, _, _⟩ := hA
  obtain ⟨_, _, _, _⟩ := hH
  dsimp only
  bfrag hashD_bwp hs (by dlt) (by dlt) with inner hinner
  bfrag hashD_bwp hs (by dlt) (by dlt) with head hhead
  bfrag hashD_bwp hs (by dlt) (by dlt) with tx1 htx1
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro tx _ _ _ ⟨_, ltx, htx⟩
  have htx := htx rfl
  refine ⟨by omega, ltx, ?_⟩
  have hz : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := by
    simp only [DW.v, h0v]; rfl
  rw [htx.1, htx1.1, hhead.1, hinner.1, hz]
  rfl

theorem boundOutputsM_bwp {CallOk : SRec → Prop} {mem : Heap} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {zero cnt d0 d1 nonce slot : W .u64} {cmPost tx account inst : DW}
    (h0v : V zero.id = 0#64)
    (h0 : zero.id < n) (hc : cnt.id < n) (hd0 : d0.id < n) (hd1 : d1.id < n)
    (hno : nonce.id < n) (hsl : slot.id < n)
    (hC : cmPost.Lt n) (hT : tx.Lt n) (hA : account.Lt n) (hI : inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (boundOutputsM zero cnt d0 d1 nonce slot cmPost tx account inst)
      (fun ret _ _ =>
        recAt mem (mem (V ret.id)).1 = cmPost.v V ∧
        (List.range 17).map (spineWord mem (mem (V ret.id)).2) =
          [V cnt.id, V d0.id, V d1.id, (tx.v V).a, (tx.v V).b, (tx.v V).c, (tx.v V).d,
            V nonce.id, V slot.id, (account.v V).a, (account.v V).b, (account.v V).c, (account.v V).d,
            (inst.v V).a, (inst.v V).b, (inst.v V).c, (inst.v V).d]) := by
  unfold boundOutputsM
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  obtain ⟨_, _, _, _⟩ := hC
  obtain ⟨_, _, _, _⟩ := hT
  obtain ⟨_, _, _, _⟩ := hA
  obtain ⟨_, _, _, _⟩ := hI
  bfrag allocD_bwp (by dlt) with postPtr hpostPtr
  bstep w16 hw16; bstep w15 hw15; bstep w14 hw14; bstep w13 hw13
  bstep w12 hw12; bstep w11 hw11; bstep w10 hw10; bstep w9 hw9
  bstep w8 hw8; bstep w7 hw7; bstep w6 hw6; bstep w5 hw5
  bstep w4 hw4; bstep w3 hw3; bstep w2 hw2; bstep w1 hw1
  bstep w0 hw0; bstep ret hret
  refine .pure fun _ _ _ => ⟨by rw [hret, hpostPtr], ?_⟩
  rw [hret]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16,
    h0v, DW.v]

theorem lpMerkleUpdateM_bwp (hs : IsComp H Q sponge) {book : SemBook}
    {C : BookContracts book}
    (hC1 : ∀ mem a0 a1 cs ret, C 1 mem a0 a1 cs ret = Merklized H mem a0 a1 (dgAt cs 0) (cs.getD 4 0#64) ret)
    {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {zero one sibPtr depthW idx oldShares newShares : W .u64} {holder lpRoot : DW}
    (h0v : V zero.id = 0#64) (h1v : V one.id = 1#64)
    (hdepth : (V depthW.id).toNat = lpTreeDepth)
    (h0 : zero.id < n) (h1 : one.id < n) (hsib : sibPtr.id < n) (hdw : depthW.id < n)
    (hidx : idx.id < n) (hos : oldShares.id < n) (hns : newShares.id < n)
    (hH : holder.Lt n) (hL : lpRoot.Lt n) :
    SemBWP mem sponge (ContractCallOk C mem)
      V g true n es (lpMerkleUpdateM zero one sibPtr depthW idx oldShares newShares holder lpRoot)
      (fun lpRoot' n' _ => n ≤ n' ∧ lpRoot'.Lt n' ∧
        merkleRoot H (V idx.id).toNat (lpLeaf H (holder.v V) (V oldShares.id))
          (sibsAt mem (V sibPtr.id) lpTreeDepth) = lpRoot.v V ∧
        merkleRoot H (V idx.id).toNat (lpLeaf H (holder.v V) (V newShares.id))
          (sibsAt mem (V sibPtr.id) lpTreeDepth) = lpRoot'.v V) := by
  unfold lpMerkleUpdateM
  dsimp only
  obtain ⟨_, _, _, _⟩ := hH
  obtain ⟨_, _, _, _⟩ := hL
  bstep oldZero holdZero
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro oldHolder _ _ _ ⟨_, loldHolder, holdHolder⟩
  obtain ⟨_, _, _, _⟩ := loldHolder
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro oldLeaf _ _ _ ⟨_, loldLeaf, holdLeaf⟩
  have holdLeaf := holdLeaf rfl
  obtain ⟨_, _, _, _⟩ := loldLeaf
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  intro rootGotPtr _ _ _ ⟨_, _, hrootGotCall, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro rootGot _ _ _ ⟨_, lrootGot, hrootGotVal⟩
  have hrootGotVal := hrootGotVal rfl
  obtain ⟨_, _, _, _⟩ := lrootGot
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hrootEq⟩; have hrootEq := hrootEq rfl
  bstep newZero hnewZero
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro newHolder _ _ _ ⟨_, lnewHolder, hnewHolder⟩
  obtain ⟨_, _, _, _⟩ := lnewHolder
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro newLeaf _ _ _ ⟨_, lnewLeaf, hnewLeaf⟩
  have hnewLeaf := hnewLeaf rfl
  obtain ⟨_, _, _, _⟩ := lnewLeaf
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  intro lpRoot'Ptr _ _ _ ⟨_, _, hlpRoot'Call, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro lpRoot' _ _ _ ⟨_, llpRoot', hlpRoot'Val⟩
  have hlpRoot'Val := hlpRoot'Val rfl
  have hz : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := by
    simp only [DW.v, h0v]; rfl
  refine ⟨by omega, llpRoot', ?_, ?_⟩
  · have hc := hrootGotCall rfl rfl
    rw [h1v] at hc
    change C 1 mem (V sibPtr.id) (V depthW.id) (List.map (fun w => V w.id) (oldLeaf.wires ++ [idx])) (V rootGotPtr.id) at hc
    rw [hC1] at hc
    have hm : rootGot.v V = merkleRoot H (V idx.id).toNat (oldLeaf.v V) (sibsAt mem (V sibPtr.id) lpTreeDepth) := by
      rw [hrootGotVal, ← hdepth]
      simpa [Merklized, DW.wires, DW.v, dgAt, List.getD] using hc
    have hbit : (V oldZero.id).getLsbD 0 = decide (V oldShares.id = 0#64) := by
      rw [holdZero, h0v, maskOf_getLsbD_zero]
    have hl : oldLeaf.v V = lpLeaf H (holder.v V) (V oldShares.id) := by
      rw [holdLeaf.1, holdHolder, hz, hbit]
      simp only [lpLeaf, DW.v, h0v, decide_eq_true_eq]
    rw [← hl, ← hm]; exact hrootEq
  · have hc := hlpRoot'Call rfl rfl
    rw [h1v] at hc
    change C 1 mem (V sibPtr.id) (V depthW.id) (List.map (fun w => V w.id) (newLeaf.wires ++ [idx])) (V lpRoot'Ptr.id) at hc
    rw [hC1] at hc
    have hm : lpRoot'.v V = merkleRoot H (V idx.id).toNat (newLeaf.v V) (sibsAt mem (V sibPtr.id) lpTreeDepth) := by
      rw [hlpRoot'Val, ← hdepth]
      simpa [Merklized, DW.wires, DW.v, dgAt, List.getD] using hc
    have hbit : (V newZero.id).getLsbD 0 = decide (V newShares.id = 0#64) := by
      rw [hnewZero, h0v, maskOf_getLsbD_zero]
    have hl : newLeaf.v V = lpLeaf H (holder.v V) (V newShares.id) := by
      rw [hnewLeaf.1, hnewHolder, hz, hbit]
      simp only [lpLeaf, DW.v, h0v, decide_eq_true_eq]
    rw [← hl, ← hm]

theorem burnDrainM_bwp {CallOk : SRec → Prop} {mem : Heap} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {paySol payTok : W .u64} {pool : DW}
    (hps : paySol.id < n) (hpt : payTok.id < n) (hP : pool.Lt n)
    (hsolLe : (V paySol.id).toNat ≤ (V pool.a.id).toNat + (V pool.c.id).toNat)
    (htokLe : (V payTok.id).toNat ≤ (V pool.b.id).toNat + (V pool.d.id).toNat) :
    SemBWP mem sponge CallOk V g true n es (burnDrainM paySol payTok pool)
      (fun pool' n' _ => n ≤ n' ∧ pool'.Lt n' ∧
        ((pool'.v V).a.toNat, (pool'.v V).c.toNat) =
          drainPair (V pool.a.id).toNat (V pool.c.id).toNat (V paySol.id).toNat ∧
        ((pool'.v V).b.toNat, (pool'.v V).d.toNat) =
          drainPair (V pool.b.id).toNat (V pool.d.id).toNat (V payTok.id).toNat) := by
  unfold burnDrainM
  obtain ⟨_, _, _, _⟩ := hP
  refine SemBWP.step (minM_bwp (by wlt) (by wlt)) ?_
  intro takeFee _ _ _ ⟨_, _, htakeFee⟩
  bstep fee' hfee'; bstep remSolPay hremSolPay; bstep lam' hlam'
  refine SemBWP.step (minM_bwp (by wlt) (by wlt)) ?_
  intro takeWh _ _ _ ⟨_, _, htakeWh⟩
  bstep wh' hwh'; bstep remTokPay hremTokPay; bstep tok' htok'
  refine .pure fun _ _ _ => ⟨by omega, by dlt, ?_, ?_⟩
  · have htfLeFee : (V takeFee.id).toNat ≤ (V pool.c.id).toNat := by omega
    have htfLePay : (V takeFee.id).toNat ≤ (V paySol.id).toNat := by omega
    have hremEq : (V remSolPay.id).toNat = (V paySol.id).toNat - (V takeFee.id).toNat := by
      rw [hremSolPay]; exact sub_word htfLePay
    have hremLeLam : (V remSolPay.id).toNat ≤ (V pool.a.id).toNat := by omega
    have hlamEq : (V lam'.id).toNat = (V pool.a.id).toNat - (V remSolPay.id).toNat := by
      rw [hlam']; exact sub_word hremLeLam
    have hfeeEq : (V fee'.id).toNat = (V pool.c.id).toNat - (V takeFee.id).toNat := by
      rw [hfee']; exact sub_word htfLeFee
    simp only [DW.v, drainPair, hlamEq, hfeeEq, hremEq, htakeFee]
  · have htwLeWh : (V takeWh.id).toNat ≤ (V pool.d.id).toNat := by omega
    have htwLePay : (V takeWh.id).toNat ≤ (V payTok.id).toNat := by omega
    have hremEq : (V remTokPay.id).toNat = (V payTok.id).toNat - (V takeWh.id).toNat := by
      rw [hremTokPay]; exact sub_word htwLePay
    have hremLeTok : (V remTokPay.id).toNat ≤ (V pool.b.id).toNat := by omega
    have htokEq : (V tok'.id).toNat = (V pool.b.id).toNat - (V remTokPay.id).toNat := by
      rw [htok']; exact sub_word hremLeTok
    have hwhEq : (V wh'.id).toNat = (V pool.d.id).toNat - (V takeWh.id).toNat := by
      rw [hwh']; exact sub_word htwLeWh
    simp only [DW.v, drainPair, htokEq, hwhEq, hremEq, htakeWh]

/-! ### Soundness of `cpmmLpBurnBook` -/

set_option maxHeartbeats 1200000 in
theorem burnEntry_bwp (hs : IsComp H Q sponge) {mem : Heap} {V : Nat → Word} {es : ESt} :
    SemBWP mem sponge (ContractCallOk (burnContracts H Q) mem)
      V ⟨10⟩ true 11 es burnEntryProg
      (fun r _ _ => BurnRun H Q mem ((dwAt 2).v V) (V r.id)) := by
  unfold burnEntryProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0
  bstep one h1
  bstep limW hlimW
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro pool _ _ _ ⟨_, lpool, hpool⟩; have hpool := hpool rfl
  bstep p2 hp2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro lpRoot _ _ _ ⟨_, llpRoot, hlpRoot⟩; have hlpRoot := hlpRoot rfl
  bstep p4 hp4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro holder _ _ _ ⟨_, lholder, hholder⟩; have hholder := hholder rfl
  bstep p6 hp6
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro account _ _ _ ⟨_, laccount, haccount⟩; have haccount := haccount rfl
  bstep p8 hp8
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro inst _ _ _ ⟨_, linst, hinst⟩; have hinst := hinst rfl
  bstep p10 hp10
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro txSalt _ _ _ ⟨_, ltxSalt, htxSalt⟩; have htxSalt := htxSalt rfl
  bstep p12 hp12; bstep tsIdx htsIdx
  bstep p13 hp13; bstep shPair hshPair
  bstep p14 hp14; bstep payPair hpayPair
  bstep p15 hp15; bstep nsPair hnsPair
  bstep p16 hp16
  obtain ⟨_, _, _, _⟩ := lpool
  obtain ⟨_, _, _, _⟩ := llpRoot
  obtain ⟨_, _, _, _⟩ := lholder
  obtain ⟨_, _, _, _⟩ := laccount
  obtain ⟨_, _, _, _⟩ := linst
  obtain ⟨_, _, _, _⟩ := ltxSalt
  bstep tag htag
  bfrag hashD_bwp hs (by dlt) (by dlt) with inner hinner
  bfrag hashD_bwp hs (by dlt) (by dlt) with cmPre hcmPre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hpreEq⟩; have hpreEq := hpreEq rfl
  bstep uPa hpaLt; bstep uPb hpbLt; bstep uPc hpcLt; bstep uPd hpdLt
  bstep totSol htotSol; bstep totTok htotTok
  bstep uTs htotSolLt; bstep uTt htotTokLt; bstep uTsh htsLt
  bstep idxLim hidxLim; bstep uIdx hidxLt
  bstep burnNz hburnNz; bstep uBnz hburnNzReq
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hburnLe⟩; have hburnLe := hburnLe rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, holdLe⟩; have holdLe := holdLe rfl
  bstep depthW hdepthW
  have hdepth : (V depthW.id).toNat = lpTreeDepth := by rw [hdepthW]; decide
  bstep newShares hnewShares
  refine SemBWP.step (lpMerkleUpdateM_bwp hs (fun _ _ _ _ _ => rfl) h0 h1 hdepth
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro lpRoot' _ _ _ ⟨_, llpRoot', hrootPre, hrootPost⟩
  obtain ⟨_, _, _, _⟩ := llpRoot'
  bstep totalShares' htotalShares'
  refine SemBWP.step (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, rSol, hrSolEq, hrSolLt⟩
  refine SemBWP.step (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, rTok, hrTokEq, hrTokLt⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpaySolLe⟩; have hpaySolLe := hpaySolLe rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpayTokLe⟩; have hpayTokLe := hpayTokLe rfl
  bstep paySum hpaySum; bstep payPos hpayPos; bstep uPpos hpayPosReq
  have hlimVal : (V limW.id).toNat = lim := by rw [hlimW]; decide
  have hpa : (V pool.a.id).toNat < lim := by rw [← hlimVal]; exact hpaLt
  have hpb : (V pool.b.id).toNat < lim := by rw [← hlimVal]; exact hpbLt
  have hpc : (V pool.c.id).toNat < lim := by rw [← hlimVal]; exact hpcLt
  have hpd : (V pool.d.id).toNat < lim := by rw [← hlimVal]; exact hpdLt
  have hTotSolEq : (V totSol.id).toNat = (V pool.a.id).toNat + (V pool.c.id).toNat := by
    rw [htotSol]; exact add_word (by unfold lim at hpa hpc; omega)
  have hTotTokEq : (V totTok.id).toNat = (V pool.b.id).toNat + (V pool.d.id).toNat := by
    rw [htotTok]; exact add_word (by unfold lim at hpb hpd; omega)
  refine SemBWP.step (burnDrainM_bwp (by wlt) (by wlt) (by dlt)
      (by rw [← hTotSolEq]; exact hpaySolLe) (by rw [← hTotTokEq]; exact hpayTokLe)) ?_
  intro pool' _ _ _ ⟨_, lpool', hDrainSol, hDrainTok⟩
  obtain ⟨_, _, _, _⟩ := lpool'
  bstep burnTag hburnTag
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro salt' _ _ _ ⟨_, lsalt', hsalt'⟩; have hsalt' := hsalt' rfl
  obtain ⟨_, _, _, _⟩ := lsalt'
  refine SemBWP.step (holderTxM_bwp hs h0 (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro tx _ _ _ ⟨_, ltx, htxEq⟩
  obtain ⟨_, _, _, _⟩ := ltx
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro inner' _ _ _ ⟨_, linner', hinner'⟩; have hinner' := hinner' rfl; obtain ⟨_, _, _, _⟩ := linner'
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro cmPost _ _ _ ⟨_, lcmPost, hcmPost⟩; have hcmPost := hcmPost rfl; obtain ⟨_, _, _, _⟩ := lcmPost
  bstep d0 hd0; bstep d1 hd1
  refine (boundOutputsM_bwp h0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ ⟨hpostOut, houtsOut⟩
  have hts : (V tsIdx.1.id).toNat < lim := by rw [← hlimVal]; exact htsLt
  have hBurnPos : 0 < (V shPair.2.id).toNat := by
    have hnz : V shPair.2.id ≠ 0#64 := by
      have hp : (V burnNz.id).getLsbD 0 = true := hburnNzReq
      rw [hburnNz, maskOf_getLsbD_zero] at hp
      simpa using hp
    by_cases h0' : (V shPair.2.id).toNat = 0
    · exfalso; apply hnz; apply BitVec.eq_of_toNat_eq; exact h0'
    · omega
  have hTsPos : 0 < (V tsIdx.1.id).toNat := by omega
  have hSolPay : (V payPair.1.id).toNat =
      (V shPair.2.id).toNat * ((V pool.a.id).toNat + (V pool.c.id).toNat) / (V tsIdx.1.id).toNat := by
    rw [← hTotSolEq]; exact euclid_div_unique hTsPos hrSolEq hrSolLt
  have hTokPay : (V payPair.2.id).toNat =
      (V shPair.2.id).toNat * ((V pool.b.id).toNat + (V pool.d.id).toNat) / (V tsIdx.1.id).toNat := by
    rw [← hTotTokEq]; exact euclid_div_unique hTsPos hrTokEq hrTokLt
  have hPayProg : 0 < (V payPair.1.id).toNat + (V payPair.2.id).toNat := by
    have hnz : V paySum.id ≠ 0#64 := by
      have hp : (V payPos.id).getLsbD 0 = true := hpayPosReq
      rw [hpayPos, maskOf_getLsbD_zero] at hp
      simpa using hp
    have hle1 : (V payPair.1.id).toNat < lim := by
      have := hpaySolLe; rw [hlimVal] at htotSolLt; omega
    have hle2 : (V payPair.2.id).toNat < lim := by
      have := hpayTokLe; rw [hlimVal] at htotTokLt; omega
    have hsum : (V paySum.id).toNat = (V payPair.1.id).toNat + (V payPair.2.id).toNat := by
      rw [hpaySum]; exact add_word (by unfold lim at hle1 hle2; omega)
    by_cases h0' : (V payPair.1.id).toNat + (V payPair.2.id).toNat = 0
    · exfalso; apply hnz; apply BitVec.eq_of_toNat_eq; rw [hsum, h0']; rfl
    · omega
  refine ⟨pool.v V, pool'.v V, lpRoot.v V, lpRoot'.v V,
    holder.v V, account.v V, inst.v V, txSalt.v V, tx.v V,
    V tsIdx.1.id, V tsIdx.2.id, V shPair.1.id, V shPair.2.id,
    V payPair.1.id, V payPair.2.id, V nsPair.1.id, V nsPair.2.id,
    sibsAt mem (V p16.id) lpTreeDepth, ?_⟩
  refine {
    preEq := by
      have hc : cmPre.v V = lpCommit H (pool.v V) (lpRoot.v V) (V tsIdx.1.id) := by
        rw [hcmPre.1, hinner.1]; simp only [lpCommit, DW.v, htag, h0]
      exact hc.symm.trans hpreEq
    rootPre := hrootPre
    rootPost := by rw [← hnewShares]; exact hrootPost
    burnPos := hBurnPos
    burnLe := hburnLe
    oldLe := holdLe
    totLt := hts
    solPay := hSolPay
    tokPay := hTokPay
    progress := hPayProg
    drainedSol := hDrainSol
    drainedTok := hDrainTok
    txEq := by rw [htxEq, hsalt'.1]; simp only [DW.v, hburnTag]
    postRoot := by
      rw [hpostOut, hcmPost.1, hinner'.1]
      simp only [lpCommit, DW.v, htag, htotalShares', h0]
    outs := by rw [houtsOut, h1, hd0, hd1, h0]
  }

theorem burnEntry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract cpmmLpBurnBook sponge (burnContracts H Q) burnEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem _ _ cs _ V es₁ _ _ hv
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  change SemBWP mem sponge (ContractCallOk (burnContracts H Q) mem) V ⟨10⟩ true 11 es₁ burnEntryProg
    (fun retW _ _ => BurnRun H Q mem (dgAt cs 0) (V retW.id))
  rw [← hpre]
  exact burnEntry_bwp hs

/-- **Whole-book soundness for `cpmmLpBurnBook` (`StateAbi := ⟨4, 17⟩`, `ncarry = 8`)**: every
status-0 run of region `0` yields a `BurnRun` with exact Merkle LP proof/update, 128-bit pro-rata
floor payouts, reserve+fee conservation, holder-bound
`tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder]`,
and the 17 `Closing.boundProg` outputs. -/
theorem cpmmLpBurnBook_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem cpmmLpBurnBook mem sponge r) (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    BurnRun H Q mem (dgAt r.carry 0) r.ret := by
  have hsmall : ∀ src ∈ cpmmLpBurnBook.srcs, src.regionId < 2 ^ 64 := by
    intro src hsrc
    simp only [cpmmLpBurnBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
    rcases hsrc with rfl | rfl
    · dsimp only [burnEntrySrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
    · dsimp only [merkleStepSrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
  have h := PanZk.Zkvm.SolanaSquared.Closing.records_meet cpmmLpBurnBook hsmall (burnContracts H Q) mem
    (fun src hsrc a0 a1 fuelIn cs rs hcs hst' hlog => by
      simp only [cpmmLpBurnBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
      rcases hsrc with rfl | rfl
      · exact burnEntry_region hs mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩)
      · exact merkleStep_region_generic hs (fun _ _ _ _ _ => rfl) mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩))
    r hder hst
  rw [hreg] at h
  exact h

/-- Bridge from `BurnWitness` + any frozen-vault holder authorization (`ledgerSolana`, `ledgerSigner`,
or `ledgerOneTime`) directly to `FrozenProgram.BoundTx` (consumed by `BoundLegBook.boundLegWitness_yields_programStep`).
In a frozen vault, `EscapeProgram` receives `salt' = H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩`
as its `txSalt` parameter so `holder` commits to exact burned shares and payouts. -/
theorem burnWitness_yields_boundTx {M : Type} {N : PanZk.Zkvm.SolanaSquared.Book.Native M}
    {vault root mint to : Dg} {dec : Word} {signed : Dg → Prop}
    {mem : Heap} {pre : Dg} {ret : Word}
    {pool pool' lpRoot lpRoot' holder account inst txSalt tx : Dg}
    {totalShares idx oldShares burnShares paySol payTok nonce slot : Word} {sibs : List Dg}
    (w : BurnWitness H Q mem pre ret pool pool' lpRoot lpRoot' holder account inst txSalt tx
      totalShares idx oldShares burnShares paySol payTok nonce slot sibs)
    (hauth : BoundTx H Q N vault signed root account mint dec to paySol.toNat payTok.toNat
      (txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder])) :
    BoundTx H Q N vault signed root account mint dec to paySol.toNat payTok.toNat tx := by
  rw [w.txEq]
  exact hauth

/-! ### Soundness of `cpmmLpMintBook` -/

set_option maxHeartbeats 1200000 in
theorem mintEntry_bwp (hs : IsComp H Q sponge) {mem : Heap} {V : Nat → Word} {es : ESt} :
    SemBWP mem sponge (ContractCallOk (mintContracts H Q) mem)
      V ⟨10⟩ true 11 es mintEntryProg
      (fun r _ _ => MintRun H Q mem ((dwAt 2).v V) (V r.id)) := by
  unfold mintEntryProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0
  bstep one h1
  bstep limW hlimW
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro pool _ _ _ ⟨_, lpool, hpool⟩; have hpool := hpool rfl
  bstep p2 hp2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro lpRoot _ _ _ ⟨_, llpRoot, hlpRoot⟩; have hlpRoot := hlpRoot rfl
  bstep p4 hp4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro holder _ _ _ ⟨_, lholder, hholder⟩; have hholder := hholder rfl
  bstep p6 hp6
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro account _ _ _ ⟨_, laccount, haccount⟩; have haccount := haccount rfl
  bstep p8 hp8
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro inst _ _ _ ⟨_, linst, hinst⟩; have hinst := hinst rfl
  bstep p10 hp10
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro txSalt _ _ _ ⟨_, ltxSalt, htxSalt⟩; have htxSalt := htxSalt rfl
  bstep p12 hp12; bstep tsIdx htsIdx
  bstep p13 hp13; bstep shPair hshPair
  bstep p14 hp14; bstep addPair haddPair
  bstep p15 hp15; bstep nsPair hnsPair
  bstep p16 hp16; bstep qPair hqPair
  bstep p18 hp18
  obtain ⟨_, _, _, _⟩ := lpool
  obtain ⟨_, _, _, _⟩ := llpRoot
  obtain ⟨_, _, _, _⟩ := lholder
  obtain ⟨_, _, _, _⟩ := laccount
  obtain ⟨_, _, _, _⟩ := linst
  obtain ⟨_, _, _, _⟩ := ltxSalt
  bstep tag htag
  bfrag hashD_bwp hs (by dlt) (by dlt) with inner hinner
  bfrag hashD_bwp hs (by dlt) (by dlt) with cmPre hcmPre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hpreEq⟩; have hpreEq := hpreEq rfl
  bstep uPa hpaLt; bstep uPb hpbLt; bstep uPc hpcLt; bstep uPd hpdLt
  bstep totSol htotSol; bstep totTok htotTok
  bstep uTs htotSolLt; bstep uTt htotTokLt
  bstep tsNz htsNz; bstep uTsNz htsNzReq
  bstep ttNz httNz; bstep uTtNz httNzReq
  bstep shNz hshNz; bstep uShNz hshNzReq
  bstep uTsh htsLt
  bstep uAs haddSolLt; bstep uAt haddTokLt
  bstep lam' hlam'; bstep tok' htok'
  bstep totSol' htotSol'; bstep totTok' htotTok'
  bstep uTs' htotSol'Lt; bstep uTt' htotTok'Lt
  bstep mintNz hmintNz; bstep uMnz hmintNzReq
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep newShares hnewShares
  bstep totalShares' htotalShares'
  bstep uTsh' hts'Lt
  bstep idxLim hidxLim; bstep uIdx hidxLt
  refine SemBWP.step (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, rSol, hrSolEq, hrSolLt⟩
  refine SemBWP.step (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, _, rTok, hrTokEq, hrTokLt⟩
  refine SemBWP.step (minM_bwp (by wlt) (by wlt)) ?_
  intro minQ _ _ _ ⟨_, _, hminQ⟩
  bstep uMinEq hminEq
  bstep depthW hdepthW
  have hdepth : (V depthW.id).toNat = lpTreeDepth := by rw [hdepthW]; decide
  refine SemBWP.step (lpMerkleUpdateM_bwp hs (fun _ _ _ _ _ => rfl) h0 h1 hdepth
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro lpRoot' _ _ _ ⟨_, llpRoot', hrootPre, hrootPost⟩
  obtain ⟨_, _, _, _⟩ := llpRoot'
  bstep mintTag hmintTag
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro salt' _ _ _ ⟨_, lsalt', hsalt'⟩; have hsalt' := hsalt' rfl
  obtain ⟨_, _, _, _⟩ := lsalt'
  refine SemBWP.step (holderTxM_bwp hs h0 (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro tx _ _ _ ⟨_, ltx, htxEq⟩
  obtain ⟨_, _, _, _⟩ := ltx
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro inner' _ _ _ ⟨_, linner', hinner'⟩; have hinner' := hinner' rfl; obtain ⟨_, _, _, _⟩ := linner'
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro cmPost _ _ _ ⟨_, lcmPost, hcmPost⟩; have hcmPost := hcmPost rfl; obtain ⟨_, _, _, _⟩ := lcmPost
  refine (boundOutputsM_bwp h0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ ⟨hpostOut, houtsOut⟩
  have hlimVal : (V limW.id).toNat = lim := by rw [hlimW]; decide
  have hpa : (V pool.a.id).toNat < lim := by rw [← hlimVal]; exact hpaLt
  have hpb : (V pool.b.id).toNat < lim := by rw [← hlimVal]; exact hpbLt
  have hpc : (V pool.c.id).toNat < lim := by rw [← hlimVal]; exact hpcLt
  have hpd : (V pool.d.id).toNat < lim := by rw [← hlimVal]; exact hpdLt
  have hTotSolEq : (V totSol.id).toNat = (V pool.a.id).toNat + (V pool.c.id).toNat := by
    rw [htotSol]; exact add_word (by unfold lim at hpa hpc; omega)
  have hTotTokEq : (V totTok.id).toNat = (V pool.b.id).toNat + (V pool.d.id).toNat := by
    rw [htotTok]; exact add_word (by unfold lim at hpb hpd; omega)
  have nzPos : ∀ {w : W .u64} {m : W .mask}, V m.id = maskOf (decide (V w.id ≠ 0#64)) → (V m.id).getLsbD 0 = true → 0 < (V w.id).toNat := by
    intro w m hm hreq
    rw [hm, maskOf_getLsbD_zero] at hreq
    have hne : V w.id ≠ 0#64 := of_decide_eq_true hreq
    by_cases hz : (V w.id).toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq hz) hne
    · omega
  have hTotSolPos : 0 < (V pool.a.id).toNat + (V pool.c.id).toNat := by
    rw [← hTotSolEq]; exact nzPos htsNz htsNzReq
  have hTotTokPos : 0 < (V pool.b.id).toNat + (V pool.d.id).toNat := by
    rw [← hTotTokEq]; exact nzPos httNz httNzReq
  have hTotPos : 0 < (V tsIdx.1.id).toNat := nzPos hshNz hshNzReq
  have hMintPos : 0 < (V shPair.2.id).toNat := nzPos hmintNz hmintNzReq
  have hMintEqMin : (V shPair.2.id).toNat = min (V qPair.1.id).toNat (V qPair.2.id).toNat := by
    rw [hminEq, hminQ]
  have hmLeQSol : (V shPair.2.id).toNat ≤ (V qPair.1.id).toNat := by omega
  have hmLeQTok : (V shPair.2.id).toNat ≤ (V qPair.2.id).toNat := by omega
  have hQSolEq : (V qPair.1.id).toNat =
      (V addPair.1.id).toNat * (V tsIdx.1.id).toNat / ((V pool.a.id).toNat + (V pool.c.id).toNat) := by
    rw [← hTotSolEq]; exact euclid_div_unique (by rw [hTotSolEq]; exact hTotSolPos) hrSolEq hrSolLt
  have hQTokEq : (V qPair.2.id).toNat =
      (V addPair.2.id).toNat * (V tsIdx.1.id).toNat / ((V pool.b.id).toNat + (V pool.d.id).toNat) := by
    rw [← hTotTokEq]; exact euclid_div_unique (by rw [hTotTokEq]; exact hTotTokPos) hrTokEq hrTokLt
  have hMintExact : (V shPair.2.id).toNat =
      min ((V addPair.1.id).toNat * (V tsIdx.1.id).toNat / ((V pool.a.id).toNat + (V pool.c.id).toNat))
          ((V addPair.2.id).toNat * (V tsIdx.1.id).toNat / ((V pool.b.id).toNat + (V pool.d.id).toNat)) := by
    rw [hMintEqMin, hQSolEq, hQTokEq]
  have hNdSol : (V shPair.2.id).toNat * ((V pool.a.id).toNat + (V pool.c.id).toNat) ≤
      (V addPair.1.id).toNat * (V tsIdx.1.id).toNat := by
    rw [← hTotSolEq]
    calc (V shPair.2.id).toNat * (V totSol.id).toNat
        ≤ (V qPair.1.id).toNat * (V totSol.id).toNat := Nat.mul_le_mul_right _ hmLeQSol
      _ ≤ (V qPair.1.id).toNat * (V totSol.id).toNat + rSol := Nat.le_add_right _ _
      _ = (V addPair.1.id).toNat * (V tsIdx.1.id).toNat := hrSolEq
  have hNdTok : (V shPair.2.id).toNat * ((V pool.b.id).toNat + (V pool.d.id).toNat) ≤
      (V addPair.2.id).toNat * (V tsIdx.1.id).toNat := by
    rw [← hTotTokEq]
    calc (V shPair.2.id).toNat * (V totTok.id).toNat
        ≤ (V qPair.2.id).toNat * (V totTok.id).toNat := Nat.mul_le_mul_right _ hmLeQTok
      _ ≤ (V qPair.2.id).toNat * (V totTok.id).toNat + rTok := Nat.le_add_right _ _
      _ = (V addPair.2.id).toNat * (V tsIdx.1.id).toNat := hrTokEq
  refine ⟨pool.v V, (⟨lam', tok', pool.c, pool.d⟩ : DW).v V, lpRoot.v V, lpRoot'.v V,
    holder.v V, account.v V, inst.v V, txSalt.v V, tx.v V,
    V tsIdx.1.id, V tsIdx.2.id, V shPair.1.id, V shPair.2.id,
    V addPair.1.id, V addPair.2.id, V nsPair.1.id, V nsPair.2.id,
    sibsAt mem (V p18.id) lpTreeDepth, ?_⟩
  refine {
    preEq := by
      have hc : cmPre.v V = lpCommit H (pool.v V) (lpRoot.v V) (V tsIdx.1.id) := by
        rw [hcmPre.1, hinner.1]; simp only [lpCommit, DW.v, htag, h0]
      exact hc.symm.trans hpreEq
    rootPre := hrootPre
    rootPost := by rw [← hnewShares]; exact hrootPost
    totSolPos := hTotSolPos
    totTokPos := hTotTokPos
    totPos := hTotPos
    mintPos := hMintPos
    nonDiluteSol := hNdSol
    nonDiluteTok := hNdTok
    mintExact := hMintExact
    poolUpdated := by simp only [DW.v, hlam', htok']
    txEq := by rw [htxEq, hsalt'.1]; simp only [DW.v, hmintTag]
    postRoot := by
      rw [hpostOut, hcmPost.1, hinner'.1]
      simp only [lpCommit, DW.v, htag, htotalShares', h0]
    outs := by rw [houtsOut, h1]
  }

theorem mintEntry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract cpmmLpMintBook sponge (mintContracts H Q) mintEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem _ _ cs _ V es₁ _ _ hv
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  change SemBWP mem sponge (ContractCallOk (mintContracts H Q) mem) V ⟨10⟩ true 11 es₁ mintEntryProg
    (fun retW _ _ => MintRun H Q mem (dgAt cs 0) (V retW.id))
  rw [← hpre]
  exact mintEntry_bwp hs

/-- **Whole-book soundness for `cpmmLpMintBook` (`StateAbi := ⟨4, 17⟩`, `ncarry = 8`)**. -/
theorem cpmmLpMintBook_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem cpmmLpMintBook mem sponge r) (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    MintRun H Q mem (dgAt r.carry 0) r.ret := by
  have hsmall : ∀ src ∈ cpmmLpMintBook.srcs, src.regionId < 2 ^ 64 := by
    intro src hsrc
    simp only [cpmmLpMintBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
    rcases hsrc with rfl | rfl
    · dsimp only [mintEntrySrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
    · dsimp only [merkleStepSrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
  have h := PanZk.Zkvm.SolanaSquared.Closing.records_meet cpmmLpMintBook hsmall (mintContracts H Q) mem
    (fun src hsrc a0 a1 fuelIn cs rs hcs hst' hlog => by
      simp only [cpmmLpMintBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
      rcases hsrc with rfl | rfl
      · exact mintEntry_region hs mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩)
      · exact merkleStep_region_generic hs (fun _ _ _ _ _ => rfl) mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩))
    r hder hst
  rw [hreg] at h
  exact h

/-! ### Soundness of `cpmmLpSwapBook` (`StateAbi := ⟨4, 17⟩`, entry region `3`) -/

/-- Calls in `ProofFission.Book.cpmmFissionBook` pass 15 or 11 carry wires, never 8, so they can
never invoke the 8-wire `swapBoundSrc` wrapper (region 3). -/
private theorem swapOld_region (hs : IsComp H Q sponge) {s : SemSrc} (m : s ∈ cpmmFissionBook.srcs)
    (ne : s.regionId ≠ 3) (calls : s.ops.all (callsOf (· != 8)) = true) :
    RegionSatisfiesContract cpmmLpSwapBook sponge (swapContracts H Q) s := by
  intro mem a b fuel cs rs hc st log
  rw [swapContracts, ite_eq_right ne]
  apply cpmmFissionBook_regions hs s m mem a b fuel cs rs hc st
  intro qr h
  refine ⟨(log qr h).1, fun c e ok => ?_⟩
  have ne8 : (c.carry.length != 8) = true := by simpa using evalSrc_calls s calls a b fuel cs rs qr h c e
  have v := (log qr h).2 c e ok
  unfold swapContracts at v
  split at v
  · have := v.1; simp at ne8; omega
  · exact v

private theorem unpackBatch {mem : Heap} {before t : Dg} {ret : Word}
    (batch : Batch H Q mem before t ret) :
    Accepted H Q before t (recAt mem (mem ret).1) ((List.range 7).map (spineWord mem (mem ret).2)) := by
  obtain ⟨p, ks, q, qp, hp, okp, okt, hne, took, hin, qq, hq, hout⟩ := batch
  exact ⟨p, ks, q, qp, hp, okp, okt, hne, took, hin, qq, hq.symm, hout⟩

set_option maxHeartbeats 1200000 in
theorem swapBound_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract cpmmLpSwapBook sponge (swapContracts H Q) swapBoundSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem _ _ cs hcs V es₁ _ _ hv
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have hterms : DW.v V (dwAt 6) = dgAt cs 4 :=
    Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  change SemBWP mem sponge (ContractCallOk (swapContracts H Q) mem) V ⟨10⟩ true 11 es₁ swapBoundProg
    (fun retW _ _ => cs.length = 8 ∧ SwapBoundRun H Q mem (dgAt cs 0) (dgAt cs 4) (V retW.id))
  rw [← hpre, ← hterms]
  unfold swapBoundProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro pool _ _ _ ⟨_, lpool, hpool⟩; have hpool := hpool rfl
  bstep p2 hp2; bstep nMeta hnMeta
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro lpRoot _ _ _ ⟨_, llpRoot, hlpRoot⟩; have hlpRoot := hlpRoot rfl
  bstep m2 hm2; bstep tsPair htsPair
  bstep m3 hm3; bstep nsPair hnsPair
  bstep m4 hm4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro market _ _ _ ⟨_, lmarket, hmarket⟩; have hmarket := hmarket rfl
  bstep m6 hm6
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro actor _ _ _ ⟨_, lactor, hactor⟩; have hactor := hactor rfl
  bstep m8 hm8
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro inst _ _ _ ⟨_, linst, hinst⟩; have hinst := hinst rfl
  bstep m10 hm10
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro txSalt _ _ _ ⟨_, ltxSalt, htxSalt⟩; have htxSalt := htxSalt rfl
  bstep m12 hm12
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro poolAfter _ _ _ ⟨_, lpoolAfter, hpoolAfter⟩; have hpoolAfter := hpoolAfter rfl
  obtain ⟨_, _, _, _⟩ := lpool
  obtain ⟨_, _, _, _⟩ := llpRoot
  obtain ⟨_, _, _, _⟩ := lmarket
  obtain ⟨_, _, _, _⟩ := lactor
  obtain ⟨_, _, _, _⟩ := linst
  obtain ⟨_, _, _, _⟩ := ltxSalt
  obtain ⟨_, _, _, _⟩ := lpoolAfter
  bstep tagLp htagLp
  bfrag hashD_bwp hs (by dlt) (by dlt) with innerPre hinnerPre
  bfrag hashD_bwp hs (by dlt) (by dlt) with cmPre hcmPre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hpreEq⟩; have hpreEq := hpreEq rfl
  bstep tagPool htagPool
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro poolPre _ _ _ ⟨_, lpoolPre, hpoolPre⟩; have hpoolPre := hpoolPre rfl
  obtain ⟨_, _, _, _⟩ := lpoolPre
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | (dsimp only; omega)
  intro inner _ _ _ ⟨_, _, hinnerCall, _⟩
  bstep head hhead
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro poolPostGot _ _ _ ⟨_, lpoolPostGot, hpoolPostGot⟩; have hpoolPostGot := hpoolPostGot rfl
  obtain ⟨_, _, _, _⟩ := lpoolPostGot
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro poolPostExp _ _ _ ⟨_, lpoolPostExp, hpoolPostExp⟩; have hpoolPostExp := hpoolPostExp rfl
  obtain ⟨_, _, _, _⟩ := lpoolPostExp
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hpostEq⟩; have hpostEq := hpostEq rfl
  bstep count hcount; bstep d0 hd0; bstep d1 hd1
  bstep a ha; bstep b hb; bstep c hc; bstep d hd
  bfrag hashD_bwp hs (by dlt) (by dlt) with saltAcc hsaltAcc
  refine SemBWP.step (holderTxM_bwp hs h0 (by wlt) (by dlt) (by dlt) (by dlt)) ?_
  intro tx _ _ _ ⟨_, ltx, htxEq⟩
  obtain ⟨_, _, _, _⟩ := ltx
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro innerPost _ _ _ ⟨_, linnerPost, hinnerPost⟩; have hinnerPost := hinnerPost rfl
  obtain ⟨_, _, _, _⟩ := linnerPost
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro cmPost _ _ _ ⟨_, lcmPost, hcmPost⟩; have hcmPost := hcmPost rfl
  obtain ⟨_, _, _, _⟩ := lcmPost
  refine (boundOutputsM_bwp h0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
      (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ ⟨hpostOut, houtsOut⟩
  have hpoolTagEq : (⟨tagPool, zero, zero, zero⟩ : DW).v V = poolTag := by
    simp only [DW.v, htagPool, h0, poolTag]
  have hbatch : Batch H Q mem (H (pool.v V) poolTag) ((dwAt 6).v V) (V inner.id) := by
    have hc0 := hinnerCall rfl rfl
    rw [h0] at hc0
    have hb : Batch H Q mem (poolPre.v V) ((dwAt 6).v V) (V inner.id) := by
      simpa [swapContracts, cpmmContracts, DW.wires, DW.v, dwAt, dgAt, List.getD] using hc0
    rw [hpoolPre.1, hpoolTagEq] at hb
    exact hb
  have hacc := unpackBatch hbatch
  have hpostPoolEq : recAt mem (mem (V inner.id)).1 = H (poolAfter.v V) poolTag := by
    rw [← hhead.1, ← hpoolPostGot, ← hpostEq, hpoolPostExp.1, hpoolTagEq]
  have houts7 : (List.range 7).map (spineWord mem (mem (V inner.id)).2) =
      (V count.1.id :: V d0.1.id :: V d1.1.id :: ((⟨a.1, b.1, c.1, d.1⟩ : DW).v V).words) := by
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
      ← hhead.2, ← hcount.1, ← hcount.2, ← hd0.1, ← hd0.2, ← hd1.1, ← hd1.2,
      ← ha.1, ← ha.2, ← hb.1, ← hb.2, ← hc.1, ← hc.2, ← hd.1, DW.v, Dg.words]
  rw [hpostPoolEq, houts7] at hacc
  refine ⟨hcs, pool.v V, poolAfter.v V, lpRoot.v V, market.v V, actor.v V, inst.v V,
    txSalt.v V, (⟨a.1, b.1, c.1, d.1⟩ : DW).v V, tx.v V,
    V tsPair.1.id, V count.1.id, V d0.1.id, V d1.1.id, V nsPair.1.id, V nsPair.2.id, ?_⟩
  refine {
    preEq := by
      have h1 : cmPre.v V = lpCommit H (pool.v V) (lpRoot.v V) (V tsPair.1.id) := by
        rw [hcmPre.1, hinnerPre.1]; simp only [lpCommit, DW.v, htagLp, h0]
      exact h1.symm.trans hpreEq
    accepted := hacc
    txEq := by rw [htxEq, hsaltAcc.1]
    postRoot := by
      rw [hpostOut, hcmPost.1, hinnerPost.1]
      simp only [lpCommit, DW.v, htagLp, h0]
    outs := houtsOut
  }

/-- **Whole-book soundness for `cpmmLpSwapBook` (`StateAbi := ⟨4, 17⟩`, entry region `3`)**:
every accepting swap run satisfies `ProofFission.Book.Accepted` (feeding directly into
`batch_fills`), binds `tx = txOf H (H txSalt acc) [] [market, actor]`, preserves `(lpRoot, totalShares)`
untouched, and emits the 17 `Closing.boundProg` outputs. -/
theorem cpmmLpSwapBook_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem cpmmLpSwapBook mem sponge r) (hreg : r.region = 3#64) (hst : r.status = 0#64) :
    SwapBoundRun H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have hsmall : ∀ src ∈ cpmmLpSwapBook.srcs, src.regionId < 2 ^ 64 := by
    intro src hsrc
    simp only [cpmmLpSwapBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
    rcases hsrc with rfl | rfl | rfl | rfl
    · dsimp only [entrySrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
    · dsimp only [laneSrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
    · dsimp only [endSrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
    · dsimp only [swapBoundSrc]; rw [PanZk.Zkvm.SolanaSquared.Closing.regionC_id]; decide
  have h := PanZk.Zkvm.SolanaSquared.Closing.records_meet cpmmLpSwapBook hsmall (swapContracts H Q) mem
    (fun src hsrc a0 a1 fuelIn cs rs hcs hst' hlog => by
      simp only [cpmmLpSwapBook, List.mem_cons, List.mem_nil_iff, or_false] at hsrc
      rcases hsrc with rfl | rfl | rfl | rfl
      · exact swapOld_region hs (by simp [cpmmFissionBook]) (by decide) (by decide +kernel)
          mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩)
      · exact swapOld_region hs (by simp [cpmmFissionBook]) (by decide) (by decide +kernel)
          mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩)
      · exact swapOld_region hs (by simp [cpmmFissionBook]) (by decide) (by decide +kernel)
          mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩)
      · exact swapBound_region hs mem a0 a1 fuelIn cs rs hcs hst' (fun qr m => ⟨(hlog qr m).1, fun c ec => ((hlog qr m).2 c ec).2⟩))
    r hder hst
  rw [hreg] at h
  exact h.2

end Sound

/-! ## Book-level `#tooth` regression checks -/

/-- No accepting burn run can burn zero shares or more shares than the holder's leaf holds. -/
#tooth tooth_cpmm_lp_burn_rejects_zero_or_overburn :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {pre : Dg} {ret : Word},
      BurnRun H Q mem pre ret →
      ∃ oldShares burnShares totalShares : Word,
        0 < burnShares.toNat ∧ burnShares.toNat ≤ oldShares.toNat ∧ oldShares.toNat ≤ totalShares.toNat := by
  intro H Q mem pre ret run
  obtain ⟨_, _, _, _, _, _, _, _, _, totalShares, _, oldShares, burnShares, _, _, _, _, _, w⟩ := run
  exact ⟨oldShares, burnShares, totalShares, w.burnPos, w.burnLe, w.oldLe⟩

/-- Every accepting burn run binds `tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder]`,
committing the holder to the exact share count and exact SOL/token payouts. -/
#tooth tooth_cpmm_lp_burn_binds_holder_in_tx :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {pre : Dg} {ret : Word},
      BurnRun H Q mem pre ret →
      ∃ holder account txSalt tx : Dg, ∃ burnShares paySol payTok : Word,
        tx = txOf H (H txSalt ⟨burnSaltTag, burnShares, paySol, payTok⟩) [] [account, holder] := by
  intro H Q mem pre ret run
  obtain ⟨_, _, _, _, holder, account, _, txSalt, tx, _, _, _, burnShares, paySol, payTok, _, _, _, w⟩ := run
  exact ⟨holder, account, txSalt, tx, burnShares, paySol, payTok, w.txEq⟩

/-- Every accepting swap run leaves `(lpRoot, totalShares)` identical between pre- and post-commitments. -/
#tooth tooth_cpmm_lp_swap_preserves_lp_shares :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {pre terms : Dg} {ret : Word},
      SwapBoundRun H Q mem pre terms ret →
      ∃ pool poolAfter lpRoot : Dg, ∃ totalShares : Word,
        lpCommit H pool lpRoot totalShares = pre ∧
        recAt mem (mem ret).1 = lpCommit H poolAfter lpRoot totalShares := by
  intro H Q mem pre terms ret run
  obtain ⟨pool, poolAfter, lpRoot, _, _, _, _, _, _, totalShares, _, _, _, _, _, w⟩ := run
  exact ⟨pool, poolAfter, lpRoot, totalShares, w.preEq, w.postRoot⟩

/-- Every accepting mint run enforces exact fair non-dilutive shares `min(qSol, qTok)` and commits
`(mintSaltTag, mintShares, addSol, addTok)` into the holder-authorized transaction digest. -/
#tooth tooth_cpmm_lp_mint_non_dilutive :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {pre : Dg} {ret : Word},
      MintRun H Q mem pre ret →
      ∃ pool holder account txSalt tx : Dg, ∃ totalShares mintShares addSol addTok : Word,
        0 < totalShares.toNat ∧
        mintShares.toNat * (pool.a.toNat + pool.c.toNat) ≤ addSol.toNat * totalShares.toNat ∧
        mintShares.toNat * (pool.b.toNat + pool.d.toNat) ≤ addTok.toNat * totalShares.toNat ∧
        mintShares.toNat =
          min (addSol.toNat * totalShares.toNat / (pool.a.toNat + pool.c.toNat))
              (addTok.toNat * totalShares.toNat / (pool.b.toNat + pool.d.toNat)) ∧
        tx = txOf H (H txSalt ⟨mintSaltTag, mintShares, addSol, addTok⟩) [] [account, holder] := by
  intro H Q mem pre ret run
  obtain ⟨pool, _, _, _, holder, account, _, txSalt, tx, totalShares, _, _, mintShares, addSol, addTok, _, _, _, w⟩ := run
  exact ⟨pool, holder, account, txSalt, tx, totalShares, mintShares, addSol, addTok,
    w.totPos, w.nonDiluteSol, w.nonDiluteTok, w.mintExact, w.txEq⟩

#assert_std_axioms merkleRoot_merkleSibs merkleRoot_update merkleRoot_preserves_other
  drainPair_sum drainPair_all burn_payout_le burn_preserves_totals burn_last_lp_zero_dust
  burn_preserves_other_lp_entitlement mint_preserves_existing_lp_entitlement
  genesis_sumInv burn_preserves_sumInv mint_preserves_sumInv sumInv_last_lp_clears_all
  cpmmLpBurnBook cpmmLpMintBook cpmmLpSwapBook cpmmLpAbi
  cpmmLpBurnStateBook cpmmLpMintStateBook cpmmLpSwapStateBook
  holderTxM_bwp boundOutputsM_bwp lpMerkleUpdateM_bwp burnDrainM_bwp
  burnEntry_bwp cpmmLpBurnBook_run burnWitness_yields_boundTx
  mintEntry_bwp cpmmLpMintBook_run swapBound_region cpmmLpSwapBook_run
  tooth_cpmm_lp_burn_rejects_zero_or_overburn tooth_cpmm_lp_burn_binds_holder_in_tx
  tooth_cpmm_lp_swap_preserves_lp_shares tooth_cpmm_lp_mint_non_dilutive

end PanZk.Zkvm.ProofFission.CpmmLp
