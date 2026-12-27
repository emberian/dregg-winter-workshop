-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPortfolioKvLeg
import PanZk.Zkvm.SolanaSquaredKvLegSound
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound
import PanZk.Zkvm.SolanaSquaredClosingBound

/-!
# Whole-book soundness and multi-asset RightsTx composition for `ssq_rvcfg_portfolio_kv_leg_v1`

Proves directly from `BookSem` on the emitted 6-region `ssq_rvcfg_portfolio_kv_leg_v1` SemVM book
(`RvCfgLeg.entryProg` + `PortfolioKvLeg.check` + `RvCfgLeg.merkleProg`):

1. `rowsStep64_updates` & `rowsStep64_distinct_keys_isolated`: under `¬ Book.Broken H Q` and a
   depth-64 sparse tree `TreeIn H Q 64 f` with `pre = treeRoot H 64 f`, every active row's old
   value matches `f` under its full 256-bit key, `post = treeRoot H 64 (applyRows64 H f rows)`,
   every untouched slot is unchanged, and no two distinct 256-bit keys can open or overwrite each
   other's nonempty leaf (even if their 64-bit path indices `k₁.a = k₂.a` collide).
2. `rightsTxBound_agrees_with_rightsBook`: **Multi-asset composition theorem** linking Mode 1
   (`Portfolio` / `RightsTx`) of `PortfolioKvLeg` with `SignedRightsSound.Rights` (established on
   `ClosingBook` lane 19 via `ClosingBound.last_leg_is_of_rights`): under `¬ Book.Broken H Q`,
   the contract's `portfolio_deltas` list is bit-for-bit equal to `Book.rightsOf myIdx rs`,
   `callArg` equals the signed `RightsTx.number`, `caller` is the authenticated counterparty owner
   `os[callerIdx].key`, and every `(home, kind)` bearer asset sums to zero (`Book.sumOf = 0`).
3. `portfolioKvBook_sound`, `portfolioKvBook_updates_store`, `portfolioKvBook_distinct_keys_isolated`,
   and `portfolioKvBook_composes_with_rightsBook`: whole-book `BookSem` soundness of the emitted
   book covering both Mode 0 (`Bundle`, `"SSQPKTX1"`) and Mode 1 (`Portfolio`, `RightsTx`).
-/

namespace PanZk.Zkvm.SolanaSquared.PortfolioKvLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp)
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire commitGo packOuts packOutsGo mosaicStateRoot)
open PanZk.Zkvm.SolanaSquared.RvCfgLeg (ParsedKey merkleId entryId readWords merkleProg entryProg
  buildBook PathIn climbPath)
open PanZk.Zkvm.SolanaSquared.KvLeg (wordAt dgWordAt siblingsAt siblingsAt_length vkOf
  rvcfg_merkle_sound equal leaf)
open PanZk.Zkvm.FrozenProgram (txOf TxOfIn)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## Concrete specification definitions -/

/-- The exact 6-region `SemBook` emitted by `--rvcfg-portfolio-kv-leg`. -/
abbrev portfolioKvBook (pk : ParsedKey) (slots deltas : Nat) (asset : UInt64) : SemBook :=
  buildBook pk (rowWords * slots) (some asset) (some (check slots deltas asset)) (some bookName)

/-- One authenticated depth-64 `(ns, rawKey)` KV row touched by a guest call, with explicit presence. -/
structure PortfolioKvRow where
  ns : Word
  rawKey : Dg
  oldVal : Dg
  oldPresent : Bool
  newVal : Dg
  newPresent : Bool
  sibs : List Dg

/-- One active multi-asset `OwingPort` bearer delta seen by the guest in Portfolio mode. -/
structure PortfolioDelta where
  home : Dg
  kind : Word
  delta : Word

/-- Flat digest encoding matching `SignedRights.rightsOf`. -/
def deltaBlocks (ds : List PortfolioDelta) : List Dg :=
  ds.flatMap fun d => [d.home, ⟨d.kind, d.delta, 0#64, 0#64⟩]

/-- Sequential depth-64 sparse-tree update across all active KV rows. -/
def applyRows64 (H : Comp) (f : Nat → Dg) : List PortfolioKvRow → (Nat → Dg)
  | [] => f
  | r :: rs =>
    applyRows64 H (set f (derivedKey H r.ns r.rawKey).a.toNat (kvLeaf2 H r.ns r.rawKey r.newVal r.newPresent)) rs

/-- Rolling chain of depth-64 sparse Merkle openings and updates across all active rows. -/
inductive RowsStep64 (H : Comp) (Q : Asked) : Dg → Dg → List PortfolioKvRow → Prop
  | nil {r : Dg} : RowsStep64 H Q r r []
  | cons {r mid post : Dg} {row : PortfolioKvRow} {rest : List PortfolioKvRow} :
      row.sibs.length = kvDepth →
      (row.oldPresent = false → row.oldVal = Dg.zero) →
      (row.newPresent = false → row.newVal = Dg.zero) →
      Q ⟨portfolioKeyTag, row.ns, 0#64, 0#64⟩ row.rawKey →
      Q (derivedKey H row.ns row.rawKey) row.oldVal →
      Q (derivedKey H row.ns row.rawKey) row.newVal →
      PathIn H Q (kvLeaf2 H row.ns row.rawKey row.oldVal row.oldPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs →
      climbPath H (kvLeaf2 H row.ns row.rawKey row.oldVal row.oldPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs = r →
      PathIn H Q (kvLeaf2 H row.ns row.rawKey row.newVal row.newPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs →
      climbPath H (kvLeaf2 H row.ns row.rawKey row.newVal row.newPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs = mid →
      RowsStep64 H Q mid post rest →
      RowsStep64 H Q r post (row :: rest)

/-- Mode 0 (`Bundle`, `"SSQPKTX1"`) manifest digest. -/
def bundleManifestDigest (H : Comp) (salt : Dg) (triples : List (Dg × Dg × Dg)) : Dg :=
  chain H (⟨portfolioBundleTag, w64 triples.length, 0#64, 0#64⟩ :: salt ::
    triples.map fun (w, a, act) => H (H w a) act)

/-- Mode 0 (`Bundle`) transaction binding established by `checkBundleTx`. -/
structure BundleTxBoundAt (H : Comp) (Q : Asked) (tx caller account action : Dg)
    (salt : Dg) (triples : List (Dg × Dg × Dg)) (idx : Nat) : Prop where
  len_pos : 1 ≤ triples.length
  len_le : triples.length ≤ 3
  idx_lt : idx < triples.length
  at_idx : triples[idx]? = some (caller, account, action)
  caller_ne_account : caller ≠ account
  unique_roles : ∀ j, j < triples.length →
    ∀ w a act, triples[j]? = some (w, a, act) →
      w ≠ a ∧ w ≠ account ∧ a ≠ caller ∧
      (w = caller ↔ j = idx) ∧ (a = account ↔ j = idx)
  tx_eq : tx = txOf H (bundleManifestDigest H salt triples) []
    (triples.flatMap fun (w, a, _) => [w, a])
  tx_in : TxOfIn H Q (bundleManifestDigest H salt triples) []
    (triples.flatMap fun (w, a, _) => [w, a])
  manifest_in : ChainIn H Q Dg.zero
    (⟨portfolioBundleTag, w64 triples.length, 0#64, 0#64⟩ :: salt ::
      triples.map fun (w, a, act) => H (H w a) act)

def BundleTxBound (H : Comp) (Q : Asked) (tx caller account action : Dg) : Prop :=
  ∃ salt triples idx, BundleTxBoundAt H Q tx caller account action salt triples idx

/-- Mode 1 (`Portfolio` / `RightsTx`) manifest data established by `checkRightsTx`. -/
structure RightsTxBoundAt (H : Comp) (Q : Asked) (tx caller account : Dg) (callArg : Word)
    (activeDeltas : List PortfolioDelta)
    (owners : List (Dg × Dg)) (cells : List Dg) (myIdx callerIdx : Nat) : Prop where
  owners_ge : 2 ≤ owners.length
  owners_le : owners.length ≤ maxRightsOwners
  my_lt : myIdx < owners.length
  caller_lt : callerIdx < owners.length
  idx_ne : callerIdx ≠ myIdx
  cells_pos : 1 ≤ cells.length
  cells_le : cells.length ≤ maxRightsCells
  caller_ne_account : caller ≠ account
  at_my : owners[myIdx]? = some (account, chain H (deltaBlocks activeDeltas))
  at_caller : (owners[callerIdx]?).map Prod.fst = some caller
  deltas_in : ChainIn H Q Dg.zero (deltaBlocks activeDeltas)
  salt_in : ChainIn H Q Dg.zero
    (recordHead callArg :: owners.flatMap fun (k, rd) => [k, rd])
  salt_zero_asked : Q (chain H (recordHead callArg :: owners.flatMap fun (k, rd) => [k, rd])) Dg.zero
  tx_blocks_in : ChainIn H Q Dg.zero
    (H (chain H (recordHead callArg :: owners.flatMap fun (k, rd) => [k, rd])) Dg.zero ::
      (owners.map Prod.fst ++ cells ++ [rightsHome H]))
  tx_eq : tx = chain H
    (H (chain H (recordHead callArg :: owners.flatMap fun (k, rd) => [k, rd])) Dg.zero ::
      (owners.map Prod.fst ++ cells ++ [rightsHome H]))

def RightsTxBound (H : Comp) (Q : Asked) (tx caller account : Dg) (callArg : Word)
    (activeDeltas : List PortfolioDelta) : Prop :=
  ∃ owners cells myIdx callerIdx,
    RightsTxBoundAt H Q tx caller account callArg activeDeltas owners cells myIdx callerIdx

/-- Concrete data extracted from an accepted entry run of `portfolioKvBook`. -/
structure PortfolioKvLegData where
  post : Dg
  cash : Word
  amount : Word
  tx : Dg
  nonce : Word
  slot : Word
  account : Dg
  inst : Dg
  caller : Dg
  callArg : Word
  txMode : Word
  activeDeltas : List PortfolioDelta
  rows : List PortfolioKvRow

/-- Full properties established by an accepted entry run of `portfolioKvBook`. -/
structure PortfolioKvLegValid (H : Comp) (Q : Asked) (mem : Heap)
    (pk : ParsedKey) (slots maxD : Nat) (asset : UInt64)
    (pre terms : Dg) (ret : Word) (d : PortfolioKvLegData) : Prop where
  terms_eq : terms = vkOf pk
  post_eq : recAt mem (mem ret).1 = d.post
  cash_small : Small d.cash
  amount_small : Small d.amount
  native_zero : asset = 0 → d.amount = 0#64
  outs_eq : (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64, d.cash, d.amount] ++ d.tx.words ++ [d.nonce, d.slot] ++ d.account.words ++ d.inst.words
  rows_pos : 1 ≤ d.rows.length
  rows_le : d.rows.length ≤ slots
  keys_strict : ∀ i j, i < j → (hi : i < d.rows.length) → (hj : j < d.rows.length) →
    (derivedKey H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey).a.toNat <
    (derivedKey H (d.rows[j]'hj).ns (d.rows[j]'hj).rawKey).a.toNat
  rows_chain : RowsStep64 H Q pre d.post d.rows
  deltas_small : ∀ x ∈ d.activeDeltas, x.delta ≠ 0#64 ∧ Small x.delta
  mode_bound :
    (d.txMode = 0#64 ∧ d.activeDeltas = [] ∧
      ∃ allKeyWords : List Word,
        allKeyWords.length = 5 * slots ∧
        Q ⟨asset.toBitVec, d.cash, d.amount, d.callArg⟩ (mosaicStateRoot H allKeyWords) ∧
        BundleTxBound H Q d.tx d.caller d.account
          (H ⟨asset.toBitVec, d.cash, d.amount, d.callArg⟩ (mosaicStateRoot H allKeyWords))) ∨
    (d.txMode = 1#64 ∧ 1 ≤ d.activeDeltas.length ∧ d.activeDeltas.length ≤ maxD ∧
      RightsTxBound H Q d.tx d.caller d.account d.callArg d.activeDeltas)
  inLen_eq : (mem 3#64).1 = w64 (8 * (rowWords * slots + RvCfgLeg.placeWords + 12 + 6 * maxD))
  outLen_eq : (mem 4#64).1 = w64 (8 * (rowWords * slots + 2))
  rows_match_io : ∀ i (hi : i < d.rows.length),
    let inPtr := (mem 3#64).2
    let outPtr := (mem 4#64).2
    let r := d.rows[i]'hi
    r.ns = wordAt mem inPtr (rowWords * i) ∧
    r.ns = wordAt mem outPtr (rowWords * i) ∧
    r.rawKey = dgWordAt mem inPtr (rowWords * i + 1) ∧
    r.rawKey = dgWordAt mem outPtr (rowWords * i + 1) ∧
    r.oldVal = dgWordAt mem inPtr (rowWords * i + 5) ∧
    r.oldPresent = decide (wordAt mem inPtr (rowWords * i + 9) = 1#64) ∧
    r.newVal = dgWordAt mem outPtr (rowWords * i + 5) ∧
    r.newPresent = decide (wordAt mem outPtr (rowWords * i + 9) = 1#64)

def PortfolioKvLegRun (H : Comp) (Q : Asked) (mem : Heap)
    (pk : ParsedKey) (slots maxD : Nat) (asset : UInt64)
    (pre terms : Dg) (ret : Word) : Prop :=
  ∃ d : PortfolioKvLegData, PortfolioKvLegValid H Q mem pk slots maxD asset pre terms ret d

/-! ## Depth-64 sparse tree update, frame, and 256-bit key isolation theorems -/

private theorem applyRows64_else {H : Comp} {f : Nat → Dg} :
    ∀ {rows : List PortfolioKvRow} {k : Nat},
      (∀ r ∈ rows, (derivedKey H r.ns r.rawKey).a.toNat ≠ k) → applyRows64 H f rows k = f k
  | [], _, _ => rfl
  | r :: rs, k, hne => by
    simp only [applyRows64]
    rw [applyRows64_else (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
    exact set_else (Ne.symm (hne r List.mem_cons_self))

/-- **Depth-64 sparse store update & frame theorem**: every active row opens against `f`,
updates `post = treeRoot H 64 (applyRows64 H f rows)`, preserves `TreeIn H Q 64`, and leaves
every untouched path index unchanged. -/
theorem rowsStep64_updates {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) :
    ∀ {rows : List PortfolioKvRow} {pre post : Dg} {f : Nat → Dg},
      TreeIn H Q 64 f →
      pre = treeRoot H 64 f →
      (∀ i j, i < j → (hi : i < rows.length) → (hj : j < rows.length) →
        (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat <
        (derivedKey H (rows[j]'hj).ns (rows[j]'hj).rawKey).a.toNat) →
      RowsStep64 H Q pre post rows →
      (∀ i (hi : i < rows.length),
        kvLeaf2 H (rows[i]'hi).ns (rows[i]'hi).rawKey (rows[i]'hi).oldVal (rows[i]'hi).oldPresent =
          f (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat) ∧
      post = treeRoot H 64 (applyRows64 H f rows) ∧
      TreeIn H Q 64 (applyRows64 H f rows) ∧
      (∀ i (hi : i < rows.length),
        applyRows64 H f rows (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat =
          kvLeaf2 H (rows[i]'hi).ns (rows[i]'hi).rawKey (rows[i]'hi).newVal (rows[i]'hi).newPresent) ∧
      (∀ k, (∀ r ∈ rows, (derivedKey H r.ns r.rawKey).a.toNat ≠ k) → applyRows64 H f rows k = f k) := by
  intro rows
  induction rows with
  | nil =>
    intro pre post f ht hpre _ hstep
    cases hstep
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), hpre, ht,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
  | cons row rest ih =>
    intro pre post f ht hpre hstrict hstep
    cases hstep with
    | cons hsib _ _ _ _ _ hold hc_old hnew hc_new hrest =>
      have hupd := update64 nb hsib (derivedKey H row.ns row.rawKey).a.isLt ht hold hnew (hc_old.trans hpre)
      obtain ⟨hv_eq, hmid_eq, ht', _⟩ := hupd
      have hstrict' : ∀ i j, i < j → (hi : i < rest.length) → (hj : j < rest.length) →
          (derivedKey H (rest[i]'hi).ns (rest[i]'hi).rawKey).a.toNat <
          (derivedKey H (rest[j]'hj).ns (rest[j]'hj).rawKey).a.toNat := by
        intro i j hij hi hj
        exact hstrict (i + 1) (j + 1) (Nat.add_lt_add_right hij 1)
          (Nat.add_lt_add_right hi 1) (Nat.add_lt_add_right hj 1)
      have hrest_gt : ∀ r ∈ rest, (derivedKey H row.ns row.rawKey).a.toNat < (derivedKey H r.ns r.rawKey).a.toNat := by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        exact hstrict 0 (j + 1) (Nat.zero_lt_succ j) (Nat.zero_lt_succ _) (Nat.add_lt_add_right hj 1)
      obtain ⟨h_old_rest, hpost, ht_post, h_new_rest, h_frame_rest⟩ :=
        ih ht' (hc_new.symm.trans hmid_eq) hstrict' hrest
      refine ⟨?_, hpost, ht_post, ?_, fun k hne => applyRows64_else hne⟩
      · intro i hi
        cases i with
        | zero => exact hv_eq
        | succ i =>
          have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
          have h0 := h_old_rest i hi'
          have hne : (derivedKey H (rest[i]'hi').ns (rest[i]'hi').rawKey).a.toNat ≠ (derivedKey H row.ns row.rawKey).a.toNat :=
            Nat.ne_of_gt (hrest_gt _ (List.getElem_mem hi'))
          simpa [set_else hne] using h0
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, applyRows64]
          rw [h_frame_rest (derivedKey H row.ns row.rawKey).a.toNat (fun r hr => Nat.ne_of_gt (hrest_gt r hr))]
          exact set_self
        | succ i =>
          have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
          exact h_new_rest i hi'

/-- **256-bit key & namespace isolation**: no touched row in an accepted `RowsStep64` can open or
overwrite a slot occupied (`present = true`, even with `v = Dg.zero`) by another `(otherNs, otherKey) ≠ (row.ns, row.rawKey)`,
even if their 64-bit path indices collide. -/
theorem rowsStep64_distinct_keys_isolated {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {rows : List PortfolioKvRow} {pre post : Dg} {f : Nat → Dg}
    (ht : TreeIn H Q 64 f) (hpre : pre = treeRoot H 64 f)
    (hstrict : ∀ i j, i < j → (hi : i < rows.length) → (hj : j < rows.length) →
      (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat <
      (derivedKey H (rows[j]'hj).ns (rows[j]'hj).rawKey).a.toNat)
    (hstep : RowsStep64 H Q pre post rows)
    (i : Nat) (hi : i < rows.length) {otherNs : Word} {otherKey v : Dg}
    (hne : (otherNs, otherKey) ≠ ((rows[i]'hi).ns, (rows[i]'hi).rawKey))
    (hq1 : Q ⟨portfolioKeyTag, otherNs, 0#64, 0#64⟩ otherKey)
    (hq2 : Q (derivedKey H otherNs otherKey) v)
    (hocc : f (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat = kvLeaf2 H otherNs otherKey v true) : False := by
  have hupd := rowsStep64_updates nb ht hpre hstrict hstep
  have hmatch : kvLeaf2 H (rows[i]'hi).ns (rows[i]'hi).rawKey (rows[i]'hi).oldVal (rows[i]'hi).oldPresent =
      kvLeaf2 H otherNs otherKey v true :=
    (hupd.1 i hi).trans hocc
  have hq_row : ∀ {rs : List PortfolioKvRow} {a b : Dg} (j : Nat) (hj : j < rs.length),
      RowsStep64 H Q a b rs →
      Q ⟨portfolioKeyTag, (rs[j]'hj).ns, 0#64, 0#64⟩ (rs[j]'hj).rawKey ∧
      Q (derivedKey H (rs[j]'hj).ns (rs[j]'hj).rawKey) (rs[j]'hj).oldVal := by
    intro rs
    induction rs with
    | nil => intro _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro a b j hj hst
      cases hst with
      | cons _ _ _ hqk hqo _ _ _ _ _ hrest =>
        cases j with
        | zero => exact ⟨hqk, hqo⟩
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj) hrest
  obtain ⟨hqk, hqo⟩ := hq_row i hi hstep
  simp only [kvLeaf2, ↓reduceIte] at hmatch
  cases hp : (rows[i]'hi).oldPresent
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hmatch
    exact tooth_pkv_nonempty_not_zero nb hq2 hmatch.symm
  · simp only [hp, ↓reduceIte] at hmatch
    exact tooth_pkv_distinct_keys nb hne hq1 hqk hq2 hqo hmatch.symm

/-! ## Multi-asset RightsTx composition theorem (`PortfolioKvLeg` × `SignedRights` / lane 19) -/

private theorem pairsOf_eq_flatMap {H : Comp} {rs : List Row} :
    ∀ (os : List RightOwner) (start : Word) (owners : List (Dg × Dg)),
      pairsOf H rs start os = owners.flatMap (fun p => [p.1, p.2]) →
      os.length = owners.length ∧
      ∀ j (hjo : j < os.length) (hjp : j < owners.length),
        (os[j]'hjo).key = (owners[j]'hjp).1 ∧
        chain H (rightsOf (start + BitVec.ofNat 64 j) rs) = (owners[j]'hjp).2
  | [], _, [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | [], _, _ :: _, h => by simp [pairsOf] at h
  | _ :: _, _, [], h => by simp [pairsOf] at h
  | o :: os, start, (k, rd) :: owners, h => by
    simp only [pairsOf, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨hk, hrd, hrest⟩ := h
    obtain ⟨hlen, hrec⟩ := pairsOf_eq_flatMap os (start + 1#64) owners hrest
    refine ⟨by simp [hlen], fun j hjo hjp => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, BitVec.add_zero]
      exact ⟨hk, hrd⟩
    | succ j =>
      have hj1 : j < os.length := Nat.lt_of_succ_lt_succ hjo
      have hj2 : j < owners.length := Nat.lt_of_succ_lt_succ hjp
      have hr := hrec j hj1 hj2
      have hadd : start + BitVec.ofNat 64 (j + 1) = start + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1
        rw [BitVec.ofNat_add, BitVec.add_comm]
      simpa only [List.getElem_cons_succ, hadd] using hr

private theorem ownsGood_get {H : Comp} {Q : Asked} {tx inst : Dg} {slot : Word} {rs : List Row} :
    ∀ {os : List RightOwner} {start : Word},
      OwnsGood H Q tx inst slot rs start os →
      ∀ j (hj : j < os.length),
        (os[j]'hj).Good H Q tx inst slot rs (start + BitVec.ofNat 64 j)
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | o :: os, start, ⟨hg, hrest⟩, 0, _ => by simpa using hg
  | _ :: os, start, ⟨_, hrest⟩, j + 1, hj => by
    have hj' : j < os.length := Nat.lt_of_succ_lt_succ hj
    have hadd : start + BitVec.ofNat 64 (j + 1) = start + 1#64 + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc]; congr 1
      rw [BitVec.ofNat_add, BitVec.add_comm]
    simpa only [List.getElem_cons_succ, hadd] using ownsGood_get hrest j hj'

/-- **Multi-asset RightsTx composition theorem**: whenever an accepted `PortfolioKvLeg` run
establishes `RightsTxBound` on `tx` (lane 18) AND `rightsBook` establishes `Book.Rights` on the
same `tx` (lane 19, forced by `ClosingBound.last_leg_is_of_rights` because `tx` ends in
`rightsHome`), under `¬ Book.Broken H Q`:
1. `account` and `caller` are distinct owners `os[myIdx]` and `os[callerIdx]` of the `RightsTx`;
2. `callArg` is the exact `RightsTx` number signed by every owner;
3. the contract's `activeDeltas` list (`deltaBlocks activeDeltas`) is **bit-for-bit equal** to
   `Book.rightsOf (BitVec.ofNat 64 myIdx) rs` (its exact multi-asset `OwingPort` movements);
4. every `(home, kind)` bearer asset in the transaction conserves to zero (`Book.sumOf = 0`). -/
theorem rightsTxBound_agrees_with_rightsBook {H : Comp} {Q : Asked} {P : Permutation}
    (nb : ¬ Book.Broken H Q) {tx caller account inst : Dg} {callArg slot : Word}
    {activeDeltas : List PortfolioDelta} {os : List RightOwner} {rs : List Row}
    (hkv : RightsTxBound H Q tx caller account callArg activeDeltas)
    (hrights : Rights H Q P tx inst slot os rs) :
    ∃ (myIdx callerIdx : Nat) (hmy : myIdx < os.length) (hcal : callerIdx < os.length),
      callerIdx ≠ myIdx ∧
      (os[myIdx]'hmy).key = account ∧
      (os[callerIdx]'hcal).key = caller ∧
      deltaBlocks activeDeltas = rightsOf (BitVec.ofNat 64 myIdx) rs ∧
      (∀ home kind, sumOf home kind rs = 0) ∧
      (∃ number, number = callArg ∧
        tx = chain H (H (chain H (saltBlocks H number os rs)) Dg.zero ::
          (os.map RightOwner.key ++ rs.map (fun r => r.key H P (ownerOf os r.who)) ++ [rightsHome H]))) := by
  obtain ⟨owners, cells, myIdx, callerIdx, tb⟩ := hkv
  obtain ⟨number, up, htx_r, hq_r, hsalt_in_r, htx_in_r⟩ := hrights.opened
  -- Step 1: `chain_eq` on `tx` equates the transaction salt headers and confirms `up = Dg.zero`.
  have htx_list := chain_eq nb tb.tx_blocks_in htx_in_r (tb.tx_eq.symm.trans htx_r)
  have hhead_eq : H (chain H (recordHead callArg :: owners.flatMap fun (k, rd) => [k, rd])) Dg.zero =
      H (chain H (saltBlocks H number os rs)) up := (List.cons.inj htx_list).1
  obtain ⟨hsalt_eq, hup_zero⟩ := block_inj nb tb.salt_zero_asked hq_r hhead_eq
  -- Step 2: `chain_eq` on `saltBlocks` equates `callArg = number` and every `(owner, rightsDigest)`.
  have hsalt_list := chain_eq nb tb.salt_in hsalt_in_r hsalt_eq
  simp only [saltBlocks, List.cons.injEq] at hsalt_list
  have hnum_eq : callArg = number := by
    have hrec := hsalt_list.1
    simp only [recordHead, Dg.mk.injEq] at hrec
    exact hrec.2.1
  obtain ⟨hlen_eq, hpair_eq⟩ := pairsOf_eq_flatMap os 0#64 owners hsalt_list.2.symm
  have hmy_os : myIdx < os.length := by rw [hlen_eq]; exact tb.my_lt
  have hcal_os : callerIdx < os.length := by rw [hlen_eq]; exact tb.caller_lt
  obtain ⟨hmy_key, hmy_rd⟩ := hpair_eq myIdx hmy_os tb.my_lt
  obtain ⟨hcal_key, _⟩ := hpair_eq callerIdx hcal_os tb.caller_lt
  have hat_my : owners[myIdx]'tb.my_lt = (account, chain H (deltaBlocks activeDeltas)) := by
    have h := tb.at_my
    rw [List.getElem?_eq_getElem tb.my_lt] at h
    exact Option.some.inj h
  have hat_cal : (owners[callerIdx]'tb.caller_lt).1 = caller := by
    have h := tb.at_caller
    rw [List.getElem?_eq_getElem tb.caller_lt] at h
    simpa using h
  rw [hat_my] at hmy_key hmy_rd
  rw [hat_cal] at hcal_key
  simp only [BitVec.zero_add] at hmy_rd
  -- Step 3: `chain_eq` on `rightsOf myIdx rs` equates `deltaBlocks activeDeltas` bit-for-bit!
  have hgood_my := ownsGood_get hrights.owners myIdx hmy_os
  simp only [BitVec.zero_add] at hgood_my
  have hdeltas_eq : deltaBlocks activeDeltas = rightsOf (BitVec.ofNat 64 myIdx) rs :=
    chain_eq nb tb.deltas_in hgood_my.rights hmy_rd.symm
  refine ⟨myIdx, callerIdx, hmy_os, hcal_os, tb.idx_ne, hmy_key, hcal_key, hdeltas_eq,
    fun home kind => runs_zero hrights.sums home kind,
    number, hnum_eq.symm, by rw [hup_zero]; exact htx_r⟩

/-! ## Generic `SemBWP` helpers (including 1-line false-guard discharge) -/

section BwpHelpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- Any `SemM` preserves monotonicity of wire indices, discharging inactive `whenW` branches cleanly. -/
private theorem bwp_mono_any {α : Type} (m : SemM α) :
    SemBWP mem sponge CallOk V g gVal n es m (fun _ n' _ => n ≤ n') := ⟨by
  intro _ _ _ _ _ _
  exact ((m g).wf n 0 []).2.2.2.2.1⟩

/-- Discharge an ignored `whenW` block while retaining wire-index monotonicity cleanly. -/
private theorem bwp_whenW_ignore {cond : W .mask} {body : SemM Unit} (hcond : cond.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (whenW cond body) (fun _ m _ => n ≤ m) :=
  bwp_whenW_tail hcond fun _ _ _ hn _ =>
    (bwp_mono_any body).weaken fun _ _ _ _ hm => Nat.le_trans (Nat.le_of_lt hn) hm

private theorem chainIn_append {H : Comp} {Q : Asked} :
    ∀ {l₁ l₂ : List Dg} {x : Dg},
      ChainIn H Q x l₁ → ChainIn H Q (chainFrom H x l₁) l₂ → ChainIn H Q x (l₁ ++ l₂)
  | [], _, _, _, h2 => h2
  | _ :: _, _, _, ⟨hq, h1⟩, h2 => ⟨hq, chainIn_append h1 h2⟩

private theorem bwp_forIn_range' {α : Type} (a k : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < a + k → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn (List.range' a k 1) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (a + k) acc' n') := by
  induction k generalizing a init n es with
  | zero =>
    rw [List.range'_zero, List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simpa using hinit⟩
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    refine (hbody a init n es (Nat.le_refl _) (by omega) hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (a + 1) acc₁ hs (fun i acc n' es' h1 h2 hI =>
        hbody i acc n' es' (by omega) (by omega) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hI'⟩

private theorem bwp_forIn_range {α : Type} (a b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([a:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (max a b) acc' n') := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hst : ([a:b] : Std.Legacy.Range).start = a := rfl
  have hsp : ([a:b] : Std.Legacy.Range).step = 1 := rfl
  have hsz : ([a:b] : Std.Legacy.Range).size = b - a := by simp [Std.Legacy.Range.size]
  rw [hst, hsp, hsz]
  refine (bwp_forIn_range' a (b - a) init f I hinit
    (fun i acc n' es' h1 h2 hI => hbody i acc n' es' h1 (by omega) hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  have hmax : a + (b - a) = max a b := by omega
  rw [hmax] at hI
  exact ⟨l, hI⟩

private theorem bwp_forIn_range0 {α : Type} (b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I 0 init n)
    (hbody : ∀ i acc n' es', i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I b acc' n') := by
  refine (bwp_forIn_range 0 b init f I hinit (fun i acc n' es' _ hilt hI => hbody i acc n' es' hilt hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  simpa using ⟨l, hI⟩

private theorem bwp_forIn_list {α β : Type} (l : List α) (f : α → β → SemM (ForInStep β))
    (I : List α → β → Nat → Prop) (done : List α) (init : β)
    (hinit : I done init n)
    (hbody : ∀ pre x post acc n' es', done ++ l = pre ++ x :: post → I pre acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f x acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (pre ++ [x]) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn l init f)
      (fun acc' n' _ => n ≤ n' ∧ I (done ++ l) acc' n') := by
  induction l generalizing done init n es with
  | nil =>
    rw [List.forIn_nil, List.append_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hinit⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hbody done x xs init n es rfl hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (done ++ [x]) acc₁ hs (fun pre y post acc n' es' heq hI =>
        hbody pre y post acc n' es' (by simpa [List.append_assoc] using heq) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [List.append_assoc] using hI'⟩

private theorem array_push_two {α : Type} (arr : Array α) (x y : α) {t : Nat}
    (ht : t < ((arr.push x).push y).size) :
    ((arr.push x).push y)[t]'ht =
      if h1 : t < arr.size then arr[t]'h1
      else if t = arr.size then x else y := by
  by_cases h1 : t < arr.size
  · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt h1, dite_eq_left h1]
  · by_cases h2 : t = arr.size
    · subst h2
      rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq, dite_eq_right h1, ite_eq_left rfl]
    · simp only [Array.size_push] at ht
      have h3 : t = arr.size + 1 := by omega
      subst h3
      simp only [dite_eq_right h1, ite_eq_right h2]
      have h := Array.getElem_push_eq (xs := arr.push x) (x := y)
      simpa only [Array.size_push] using h

private theorem array_push_one {α : Type} (arr : Array α) (x : α) {t : Nat}
    (ht : t < (arr.push x).size) :
    (arr.push x)[t]'ht = if h1 : t < arr.size then arr[t]'h1 else x := by
  by_cases h1 : t < arr.size
  · simp [Array.getElem_push, h1]
  · simp only [Array.size_push] at ht
    have h2 : t = arr.size := by omega
    subst h2; simp [Array.getElem_push]

private theorem bwp_readWords_loop {ptr : Wire} (count : Nat) (hptr : ptr.id < n) :
    SemBWP mem sponge CallOk V g true n es (readWords ptr count) (fun ws n' _ =>
      n ≤ n' ∧ ws.length = count ∧
      (∀ w ∈ ws, w.id < n') ∧
      (∀ j (hj : j < ws.length), V (ws[j]'hj).id = wordAt mem (V ptr.id) j)) := by
  unfold readWords
  let m := (count + 1) / 2
  let I : Nat → Array Wire → Nat → Prop := fun i arr k =>
    n ≤ k ∧ arr.size = min (2 * i) count ∧
    (∀ t (ht : t < arr.size), (arr[t]'ht).id < k ∧ V (arr[t]'ht).id = wordAt mem (V ptr.id) t)
  refine (bwp_forIn_range 0 m (#[] : Array Wire) _ I
    ⟨Nat.le_refl _, by simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i arr n₁ es₁ _ hilt ⟨hn₁, hsz, harr⟩
    have h2i : 2 * i < count := by omega
    have hsz_eq : arr.size = 2 * i := by omega
    dsimp only
    bstep p hp
    bstep lh hlh
    by_cases hodd : 2 * i + 1 < count
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_two arr lh.1 lh.2 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · by_cases ht2 : t = arr.size
          · rw [dite_eq_right ht1, ite_eq_left ht2]
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht2, hsz_eq, show (2 * i) % 2 = 0 by omega,
              show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
          · rw [dite_eq_right ht1, ite_eq_right ht2]
            have ht3 : t = 2 * i + 1 := by simp [Array.size_push, hsz_eq] at ht; omega
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht3, show (2 * i + 1) % 2 = 1 by omega,
              show (2 * i + 1) / 2 = i by omega, show (1 = 0) ↔ False by decide,
              ↓reduceIte, hlh.2, W.toConsPtr, hp]
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_one arr lh.1 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · rw [dite_eq_right ht1]
          have ht2 : t = 2 * i := by simp [Array.size_push, hsz_eq] at ht; omega
          refine ⟨by wlt, ?_⟩
          simp only [wordAt, ht2, show (2 * i) % 2 = 0 by omega,
            show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
  · intro arr n₁ _ l₁ ⟨_, _, hsz, harr⟩
    have hm : min (2 * max 0 m) count = count := by omega
    rw [hm] at hsz
    refine .pure fun _ _ _ => ⟨l₁, ?_, ?_, ?_⟩
    · simp [List.length_take, hsz]
    · intro w hw
      have hw' : w ∈ arr.toList := List.mem_of_mem_take hw
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (harr t (by simpa using ht)).1
    · intro j hj
      have hj' : j < arr.size := by simp [List.length_take, hsz] at hj; omega
      have heq : (arr.toList.take count)[j]'hj = arr[j]'hj' := by simp [List.getElem_take]
      rw [heq]; exact (harr j hj').2

private theorem commitGo_bwp (hs : IsComp H Q sponge) {w : Nat → Wire}
    (hw : ∀ j, (w j).id < n) :
    ∀ (is : List Nat) {d : DW} {n' : Nat} {es' : ESt}, n ≤ n' → d.Lt n' →
      SemBWP mem sponge CallOk V g true n' es' (commitGo w d is) (fun o m _ =>
        n' ≤ m ∧ o.Lt m ∧
        o.v V = chainFrom H (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩) ∧
        ChainIn H Q (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩))
  | [], d, n', es', _, hd => .pure fun _ _ _ => ⟨Nat.le_refl _, hd, rfl, trivial⟩
  | i :: is, d, n', es', hle, hd => by
    unfold commitGo
    have hblk : (⟨w (4 * i), w (4 * i + 1), w (4 * i + 2), w (4 * i + 3)⟩ : DW).Lt n' :=
      ⟨Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle,
       Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle⟩
    bfrag hashD_bwp hs hd hblk with d' hd'
    refine (commitGo_bwp hs hw is (by omega) (by dlt)).weaken ?_
    intro o m _ _ ⟨_, ho, heq, hin⟩
    have hstep_eq : H (d.v V) ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id,
        V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩ = d'.v V := hd'.1.symm
    refine ⟨by omega, ho, ?_, ?_⟩
    · simp only [List.map_cons, chainFrom, List.foldl_cons] at heq ⊢
      rw [hstep_eq]; exact heq
    · simp only [List.map_cons, ChainIn] at hin ⊢
      exact ⟨hd'.2, by rw [hstep_eq]; exact hin⟩

private theorem commit_bwp (hs : IsComp H Q sponge) {words : List Wire} {zero : Wire}
    (hw : ∀ x ∈ words, x.id < n) (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (MosaicLeg.commit words zero) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = mosaicStateRoot H (words.map fun x => V x.id)) := by
  unfold MosaicLeg.commit
  bstep len hlen
  let a := words.toArray
  let wf : Nat → Wire := fun i => a[i]?.getD zero
  have ha_get : ∀ j : Nat, a[j]? = words[j]? := fun j => by simp [a]
  have hwf_lt : ∀ j, (wf j).id < n := by
    intro j; dsimp only [wf]; rw [ha_get]
    cases h : words[j]? with
    | none => exact hz
    | some x => exact hw x (List.mem_of_getElem? h)
  have hwf_val : ∀ j, V (wf j).id = (words.map fun x => V x.id).getD j 0#64 := by
    intro j; dsimp only [wf]; rw [ha_get, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases words[j]? with | none => exact hz0 | some x => rfl
  refine (commitGo_bwp hs hwf_lt (List.range ((words.length + 3) / 4))
    (d := ⟨len, zero, zero, zero⟩) (by omega) ⟨by wlt, by wlt, by wlt, by wlt⟩).weaken ?_
  intro o m _ _ ⟨_, ho, heq, _⟩
  have hd_eq : DW.v V ⟨len, zero, zero, zero⟩ = ⟨w64 words.length, 0#64, 0#64, 0#64⟩ := by
    simp [DW.v, hlen, hz0, w64]
  have hmap : ((List.range ((words.length + 3) / 4)).map fun i =>
      (⟨V (wf (4 * i)).id, V (wf (4 * i + 1)).id, V (wf (4 * i + 2)).id, V (wf (4 * i + 3)).id⟩ : Dg)) =
      ((List.range ((words.length + 3) / 4)).map fun i =>
        let f := fun k => (words.map fun x => V x.id).getD k 0#64
        ⟨f (4 * i), f (4 * i + 1), f (4 * i + 2), f (4 * i + 3)⟩) := by
    apply List.map_congr_left; intro i _; simp only [hwf_val]
  rw [hd_eq, hmap] at heq
  refine ⟨by omega, ho, ?_⟩
  simpa [mosaicStateRoot, List.length_map] using heq

private theorem packOutsGo_bwp : ∀ (xs : List Wire) (acc : List Word) {tail : Wire} {n' : Nat} {es' : ESt},
    tail.id < n' → (∀ x ∈ xs, x.id < n') →
    (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
    SemBWP mem sponge CallOk V g true n' es' (packOutsGo tail xs) (fun o m _ =>
      n' ≤ m ∧ o.id < m ∧
      (List.range (xs.length + acc.length)).map (spineWord mem (V o.id)) =
        xs.reverse.map (fun x => V x.id) ++ acc)
  | [], acc, tail, n', es', ht, _, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, ht, by simpa using hacc⟩
  | x :: xs, acc, tail, n', es', ht, hxs, hacc => by
    unfold packOutsGo
    refine (bwp_consAllocW (hxs x List.mem_cons_self) ht).step ?_
    intro c _ _ _ ⟨_, _, hc, _⟩; replace hc := hc rfl
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) =
        V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [spineWord, spinePtr, W.fromConsPtr, hc]
      · rw [← hacc]
        simp only [List.length_map, List.length_range]
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, spineWord]
        have hstep : spinePtr mem (V c.fromConsPtr.id) (j + 1) = spinePtr mem (V tail.id) j := by
          have : ∀ k p, spinePtr mem p (k + 1) = spinePtr mem (mem p).2 k := by
            intro k; induction k with
            | zero => intro p; rfl
            | succ k ih => intro p; exact congrArg (fun q => (mem q).2) (ih p)
          rw [this, W.fromConsPtr, hc]
        rw [hstep]
    refine (packOutsGo_bwp xs (V x.id :: acc) (by wlt)
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (by omega)) hacc').weaken ?_
    intro o m _ _ ⟨_, ho, hmap⟩
    refine ⟨by omega, ho, ?_⟩
    have hlen : xs.length + (V x.id :: acc).length = (x :: xs).length + acc.length := by simp; omega
    rw [hlen] at hmap
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hmap

private theorem packOuts_bwp {post : DW} {outs : List Wire} {zero : Wire}
    (hp : post.Lt n) (ho : ∀ x ∈ outs, x.id < n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (packOuts post outs zero) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧
      recAt mem (mem (V r.id)).1 = post.v V ∧
      (List.range outs.length).map (spineWord mem (mem (V r.id)).2) = outs.map (fun x => V x.id)) := by
  unfold packOuts
  bfrag allocD_bwp hp with root hroot
  have hrev : ∀ x ∈ outs.reverse, x.id < _ := fun x hx =>
    Nat.lt_of_lt_of_le (ho x (List.mem_reverse.mp hx)) (by omega)
  refine (packOutsGo_bwp outs.reverse [] (tail := zero) (by omega) hrev rfl).step ?_
  intro tail _ _ _ ⟨_, _, hmap⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_, ?_⟩
  · simp only [W.fromConsPtr, hret, W.fromHashPtr]; exact hroot
  · simp only [W.fromConsPtr, hret]
    simpa [List.length_reverse, List.reverse_reverse] using hmap

private theorem equal_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (equal a b) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ V o.id = maskOf (decide (a.v V = b.v V))) := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := hb
  unfold equal
  bstep e0 h0; bstep e1 h1; bstep ab hab; bstep e2 h2; bstep e3 h3; bstep cd hcd
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o m _ _ ⟨_, ho, _, hv⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hv, hab, hcd, h0, h1, h2, h3]
  have hand : ∀ p q : Bool, maskOf p &&& maskOf q = maskOf (p && q) := by
    intro p q; cases p <;> cases q <;> rfl
  have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q], (decide p && decide q) = decide (p ∧ q) := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hand, hand, hand, hdec, hdec, hdec]
  congr 1; simp only [DW.v, Dg.mk.injEq, and_assoc]

private theorem leafPresent_bwp (hs : IsComp H Q sponge) {domain value z : DW} {present : W .mask}
    {ns : Word} {rawKey : Dg} {pVal : Bool}
    (hd : domain.Lt n) (hv : value.Lt n) (hz : z.Lt n) (hp : present.id < n)
    (hdom : domain.v V = derivedKey H ns rawKey) (hz0 : z.v V = Dg.zero)
    (hpv : (V present.id).getLsbD 0 = pVal) :
    SemBWP mem sponge CallOk V g true n es (leafPresent domain value z present) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = kvLeaf2 H ns rawKey (value.v V) pVal ∧
      Q (derivedKey H ns rawKey) (value.v V)) := by
  unfold leafPresent
  bfrag hashD_bwp hs hd hv with h hh
  refine (muxD_bwp (Nat.lt_of_lt_of_le hp (by omega)) (by dlt) (hz.mono (by omega))).weaken ?_
  intro o m _ _ ⟨_, ho, hmux⟩
  refine ⟨by omega, ho, ?_, by rw [← hdom]; exact hh.2⟩
  rw [hmux, hpv, hz0, hh.1, hdom]
  unfold kvLeaf2
  cases pVal <;> rfl

end BwpHelpers

/-! ## `SemBWP` proofs for `checkBundleTx`, `checkRightsTx`, `check`, and `portfolioKvBook` -/

section PortfolioBwp
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private def bundleEntryAt (mem : Heap) (m : Word) (i : Nat) : Dg × Dg × Dg :=
  let b := m + BitVec.ofNat 64 (4 + 6 * i)
  (recAt mem b, recAt mem (b + 2#64), recAt mem (b + 4#64))

private theorem checkBundleTx_bwp (hs : IsComp H Q sponge)
    {manifest : Wire} {tx caller account action z : DW}
    (hm : manifest.id < n) (htx : tx.Lt n) (hcal : caller.Lt n)
    (hacc : account.Lt n) (hact : action.Lt n) (hz : z.Lt n) (hz0 : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (checkBundleTx manifest tx caller account action z)
      (fun _ m _ => n ≤ m ∧ BundleTxBound H Q (tx.v V) (caller.v V) (account.v V) (action.v V)) := by
  unfold checkBundleTx
  bstep ci hci
  bstep u_ic hlt_ic
  bstep four h4
  bstep u_c4 hlt_c4
  bstep tag htag
  bstep psalt hpsalt
  refine (readD_bwp (by wlt)).step ?_
  intro salt _ _ _ ⟨_, hsalt_lt, hsalt⟩; replace hsalt := hsalt rfl
  refine (chainM_bwp hs [⟨tag, ci.1, z.a, z.a⟩, salt] (x := z) (hz.mono (by omega)) (by
    refine List.forall_mem_cons.2 ⟨⟨by wlt, by wlt, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩,
      List.forall_mem_cons.2 ⟨hsalt_lt, fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
  intro d0 n_d0 _ _ ⟨_, hd0_lt, hd0⟩
  obtain ⟨hd0_eq, hd0_in⟩ := hd0 rfl
  let mBase := V manifest.id
  let cnt := (V ci.1.id).toNat
  let idx := (V ci.2.id).toNat
  let e := bundleEntryAt mem mBase
  let ITx : Nat → DW × Array (DW × DW × W .mask) → Nat → Prop := fun i st k =>
    n_d0 ≤ k ∧ st.1.Lt k ∧ st.2.size = i ∧
    (∀ t (ht : t < st.2.size),
      let p := st.2[t]'ht
      p.1.Lt k ∧ p.2.1.Lt k ∧ p.2.2.id < k ∧
      p.1.v V = (e t).1 ∧ p.2.1.v V = (e t).2.1 ∧
      V p.2.2.id = maskOf (decide (t < cnt))) ∧
    st.1.v V = chainFrom H (d0.v V) (((List.range (min i cnt)).map e).map fun (w, a, r) => H (H w a) r) ∧
    ChainIn H Q (d0.v V) (((List.range (min i cnt)).map e).map fun (w, a, r) => H (H w a) r) ∧
    (∀ j < i, j < cnt →
      (e j).1 ≠ (e j).2.1 ∧ (e j).1 ≠ account.v V ∧ (e j).2.1 ≠ caller.v V ∧
      ((e j).2.1 = account.v V ↔ j = idx) ∧ ((e j).1 = caller.v V ↔ j = idx)) ∧
    (∀ j < i, j = idx → (e j).2.2 = action.v V)
  refine (bwp_forIn_range0 3 (d0, (#[] : Array (DW × DW × W .mask))) _ ITx
    ⟨Nat.le_refl _, hd0_lt, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
     rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i st n₁ es₁ hilt ⟨hn₁, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
    rcases st with ⟨dig, pairs⟩
    dsimp only at hdig_lt hsz hpairs hdig_eq hdig_in ⊢
    bstep j hj; bstep active hact_v; bstep chosen hcho_v; bstep p hp
    refine (readD_bwp (by wlt)).step ?_
    intro who _ _ _ ⟨_, hwho_lt, hwho⟩; replace hwho := hwho rfl
    bstep p2 hp2
    refine (readD_bwp (by wlt)).step ?_
    intro acct _ _ _ ⟨_, hacct_lt, hacct⟩; replace hacct := hacct rfl
    bstep p4 hp4
    refine (readD_bwp (by wlt)).step ?_
    intro args n_args _ hl_args ⟨_, hargs_lt, hargs⟩; replace hargs := hargs rfl
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_args ≤ m ∧
      ((true && (V active.id).getLsbD 0) = true →
        who.v V ≠ acct.v V ∧ who.v V ≠ account.v V ∧ acct.v V ≠ caller.v V ∧
        maskOf (decide (acct.v V = account.v V)) = V chosen.id ∧
        maskOf (decide (who.v V = caller.v V)) = V chosen.id)) (by wlt) (fun g' n_c es_c hn_c _ => by
      refine (equal_bwp (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
      intro e1 _ _ _ ⟨_, _, he1⟩; bstep ne1 hne1; bstep r1 hr1
      refine (equal_bwp (hwho_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
      intro e2 _ _ _ ⟨_, _, he2⟩; bstep ne2 hne2; bstep r2 hr2
      refine (equal_bwp (hacct_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
      intro e3 _ _ _ ⟨_, _, he3⟩; bstep ne3 hne3; bstep r3 hr3
      refine (equal_bwp (hacct_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
      intro e4 _ _ _ ⟨_, _, he4⟩; bstep r4 hr4
      refine (equal_bwp (hwho_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
      intro e5 _ _ hl_e5 ⟨_, _, he5⟩
      refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by omega))).weaken ?_
      intro _ _ _ _ ⟨_, _, hr5⟩
      exact ⟨by omega, fun (hgt : (true && (V active.id).getLsbD 0) = true) =>
        ⟨by have := hr1 hgt; rw [hne1, he1, maskOf_not_eq, maskOf_getLsbD_zero] at this; simpa using this,
         by have := hr2 hgt; rw [hne2, he2, maskOf_not_eq, maskOf_getLsbD_zero] at this; simpa using this,
         by have := hr3 hgt; rw [hne3, he3, maskOf_not_eq, maskOf_getLsbD_zero] at this; simpa using this,
         by have h := hr4 hgt; rw [he4] at h; exact h,
         by have h := hr5 hgt; rw [he5] at h; exact h⟩⟩)).step ?_
    intro _ _ _ hl_ac ⟨_, hactChecks⟩
    refine (bwp_whenW_tail (Goal := fun _ m _ => n₁ ≤ m ∧
      ((true && (V chosen.id).getLsbD 0) = true → args.v V = action.v V)) (by wlt) (fun _ _ _ hn_ch _ =>
      (sameD_bwp (hargs_lt.mono (by omega)) (hact.mono (by omega))).weaken fun _ _ _ _ ⟨h1, h2⟩ =>
        ⟨by omega, h2⟩)).step ?_
    intro _ _ _ hl_ch ⟨_, hsame⟩
    refine (hashD_bwp hs (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
    intro hwa _ _ _ ⟨_, hhwa_lt, hhwa⟩; replace hhwa := hhwa rfl
    refine (hashD_bwp hs hhwa_lt (hargs_lt.mono (by omega))).step ?_
    intro item _ _ _ ⟨_, hitem_lt, hitem⟩; replace hitem := hitem rfl
    refine (hashD_bwp hs (hdig_lt.mono (by omega)) hitem_lt).step ?_
    intro dig1 _ _ _ ⟨_, hdig1_lt, hdig1⟩; replace hdig1 := hdig1 rfl
    refine (muxD_bwp (by wlt) hdig1_lt (hdig_lt.mono (by omega))).step ?_
    intro dig' _ _ _ ⟨_, hdig'_lt, hdig'⟩
    have hj_nat : (V j.id).toNat = i := by rw [hj, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (i < cnt)) := by rw [hact_v, hj_nat]
    have hcho_m : V chosen.id = maskOf (decide (i = idx)) := by
      have : decide (V j.id = V ci.2.id) = decide (i = idx) := by
        by_cases he : i = idx
        · simp [he, show V j.id = V ci.2.id from BitVec.eq_of_toNat_eq (by rw [hj_nat, he])]
        · simp [he, show V j.id ≠ V ci.2.id from fun h => he (by rw [← hj_nat, h])]
      rw [hcho_v, this]
    have hwho_e : who.v V = (e i).1 := by simpa [e, bundleEntryAt, mBase, hp] using hwho
    have hacct_e : acct.v V = (e i).2.1 := by simpa [e, bundleEntryAt, mBase, hp, hp2] using hacct
    have hargs_e : args.v V = (e i).2.2 := by simpa [e, bundleEntryAt, mBase, hp, hp4] using hargs
    refine .pure fun _ _ _ => ⟨by omega, by omega, hdig'_lt, by simp [Array.size_push, hsz], ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [array_push_one pairs (who, acct, active) ht]
      by_cases ht1 : t < pairs.size
      · rw [dite_eq_left ht1]
        have hp_t := hpairs t ht1
        exact ⟨hp_t.1.mono (by omega), hp_t.2.1.mono (by omega), Nat.lt_of_lt_of_le hp_t.2.2.1 (by omega),
          hp_t.2.2.2.1, hp_t.2.2.2.2.1, hp_t.2.2.2.2.2⟩
      · rw [dite_eq_right ht1]
        have hti : t = i := by simp [Array.size_push, hsz] at ht; omega
        subst hti
        exact ⟨hwho_lt.mono (by omega), hacct_lt.mono (by omega), by wlt, hwho_e, hacct_e, hact_m⟩
    · rw [hdig', hact_m, maskOf_getLsbD_zero]
      by_cases hic : i < cnt
      · rw [decide_eq_true hic, ite_eq_left rfl, show min (i + 1) cnt = min i cnt + 1 by omega,
          List.range_succ, List.map_append, List.map_append, chainFrom_append]
        simpa [chainFrom, show min i cnt = i by omega, hdig_eq, hdig1.1, hitem.1, hhwa.1, hwho_e, hacct_e, hargs_e]
      · rw [decide_eq_false hic, ite_eq_right (by decide), show min (i + 1) cnt = min i cnt by omega]
        exact hdig_eq
    · by_cases hic : i < cnt
      · rw [show min (i + 1) cnt = min i cnt + 1 by omega, List.range_succ, List.map_append, List.map_append]
        refine chainIn_append hdig_in ?_
        simp only [show min i cnt = i by omega, List.map_cons, List.map_nil]
        rw [← hdig_eq, ← hwho_e, ← hacct_e, ← hargs_e, ← hhwa.1, ← hitem.1]
        exact ⟨hdig1.2, trivial⟩
      · rw [show min (i + 1) cnt = min i cnt by omega]; exact hdig_in
    · intro k hk1 hk2
      by_cases hki : k < i
      · exact hroles k hki hk2
      · have hki' : k = i := by omega
        subst k
        have hgt : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hk2]
        obtain ⟨hne_wa, hne_wacc, hne_acal, h4eq, h5eq⟩ := hactChecks hgt
        have heq_acc : acct.v V = account.v V ↔ i = idx := by
          rw [hcho_m] at h4eq
          have hb := congrArg (fun x => x.getLsbD 0) h4eq
          simp only [maskOf_getLsbD_zero] at hb; simpa using hb
        have heq_cal : who.v V = caller.v V ↔ i = idx := by
          rw [hcho_m] at h5eq
          have hb := congrArg (fun x => x.getLsbD 0) h5eq
          simp only [maskOf_getLsbD_zero] at hb; simpa using hb
        rw [← hwho_e, ← hacct_e]; exact ⟨hne_wa, hne_wacc, hne_acal, heq_acc, heq_cal⟩
    · intro k hk1 hkeq
      by_cases hki : k < i
      · exact hact_eq k hki hkeq
      · have hki' : k = i := by omega
        subst k
        have hgt : (true && (V chosen.id).getLsbD 0) = true := by simp [hcho_m, hkeq]
        exact hargs_e.symm.trans (hsame hgt)
  intro st1 n_l1 _ _ ⟨_, _, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
  rcases st1 with ⟨dig, pairs⟩
  dsimp only at hdig_lt hsz hpairs hdig_eq hdig_in ⊢
  refine (hashD_bwp hs hdig_lt (hz.mono (by omega))).step ?_
  intro hdz _ _ _ ⟨_, hhdz_lt, hhdz⟩; replace hhdz := hhdz rfl
  refine (hashD_bwp hs (hz.mono (by omega)) hhdz_lt).step ?_
  intro name0 n_nm0 _ _ ⟨_, hname0_lt, hname0⟩; replace hname0 := hname0 rfl
  rw [← Array.forIn_toList]
  let IName : List (DW × DW × W .mask) → DW → Nat → Prop := fun done nm k =>
    n_nm0 ≤ k ∧ nm.Lt k ∧
    let accs := (done.filter fun p => (V p.2.2.id).getLsbD 0).flatMap fun p => [p.1.v V, p.2.1.v V]
    nm.v V = chainFrom H (name0.v V) accs ∧ ChainIn H Q (name0.v V) accs
  refine (bwp_forIn_list pairs.toList _ IName [] name0 ⟨Nat.le_refl _, hname0_lt, rfl, trivial⟩ ?_).step ?_
  · intro pre x post nm n₂ es₂ heq ⟨_, hnm_lt, hnm_v, hnm_in⟩
    rcases x with ⟨who, acct, active⟩
    have hx_mem : (who, acct, active) ∈ pairs.toList := by
      have : (who, acct, active) ∈ [] ++ pairs.toList := by rw [heq]; simp
      simpa using this
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hx_mem
    have hp_t := hpairs t (by simpa using ht)
    have hpx : pairs[t]'(by simpa using ht) = (who, acct, active) := by simpa using hxt
    rw [hpx] at hp_t
    dsimp only
    refine (chainM_bwp hs [who, acct] hnm_lt
      (List.forall_mem_cons.2 ⟨hp_t.1.mono (by omega),
        List.forall_mem_cons.2 ⟨hp_t.2.1.mono (by omega), fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
    intro nmc _ _ _ ⟨_, hnmc_lt, hnmc⟩; replace hnmc := hnmc rfl
    refine (muxD_bwp (Nat.lt_of_lt_of_le hp_t.2.2.1 (by omega)) hnmc_lt (hnm_lt.mono (by omega))).step ?_
    intro nm' _ _ _ ⟨_, hnm'_lt, hnm'⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, hnm'_lt, ?_, ?_⟩
    · rw [hnm']
      by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, chainFrom_append]
        simpa [hnm_v] using hnmc.1
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons,
          List.filter_nil, List.append_nil]
        exact hnm_v
    · by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine chainIn_append hnm_in ?_
        rw [← hnm_v]; exact hnmc.2
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons,
          List.filter_nil, List.append_nil]
        exact hnm_in
  intro nameF _ _ _ ⟨_, _, hnmF_lt, hnmF_v, hnmF_in⟩
  refine (sameD_bwp (htx.mono (by omega)) hnmF_lt).weaken ?_
  intro _ m _ _ ⟨_, hsame⟩
  have htx_eq_nmF := hsame rfl
  rw [h4] at hlt_c4
  have hcnt_lt4 : cnt < 4 := by simpa [cnt] using hlt_c4
  have hidx_lt : idx < cnt := hlt_ic
  have hmin3 : min 3 cnt = cnt := by omega
  let ts : List (Dg × Dg × Dg) := (List.range cnt).map e
  have hza : V z.a.id = 0#64 := congrArg Dg.a hz0
  have hci1 : V ci.1.id = w64 cnt := by simp [cnt, w64]
  have hblk0 : DW.v V ⟨tag, ci.1, z.a, z.a⟩ = ⟨portfolioBundleTag, w64 cnt, 0#64, 0#64⟩ :=
    Dg.ext htag hci1 hza hza
  have hsalt' : salt.v V = recAt mem (mBase + 2#64) := by simpa [mBase, hpsalt] using hsalt
  have hd0_val : d0.v V = H (H Dg.zero ⟨portfolioBundleTag, w64 cnt, 0#64, 0#64⟩)
      (recAt mem (mBase + 2#64)) := by
    simp only [List.map_cons, List.map_nil, chainFrom, List.foldl_cons, List.foldl_nil,
      hz0, hblk0, hsalt'] at hd0_eq; exact hd0_eq
  have hd0_in' : Q Dg.zero ⟨portfolioBundleTag, w64 cnt, 0#64, 0#64⟩ ∧
      Q (H Dg.zero ⟨portfolioBundleTag, w64 cnt, 0#64, 0#64⟩) (recAt mem (mBase + 2#64)) := by
    simp only [List.map_cons, List.map_nil, ChainIn, hz0, hblk0, hsalt'] at hd0_in
    exact ⟨hd0_in.1, hd0_in.2.1⟩
  have hdig_ts : dig.v V = bundleManifestDigest H (recAt mem (mBase + 2#64)) ts := by
    rw [hdig_eq, hmin3, hd0_val]
    simp [bundleManifestDigest, chain, chainFrom, ts, List.length_map, List.length_range]
  have hfilt_eq : (([] ++ pairs.toList).filter fun (p : DW × DW × W .mask) => (V p.2.2.id).getLsbD 0).flatMap
      (fun (p : DW × DW × W .mask) => [p.1.v V, p.2.1.v V]) = ts.flatMap (fun (w, a, _) => [w, a]) := by
    have hp_list : pairs.toList = [pairs[0]'(by omega), pairs[1]'(by omega), pairs[2]'(by omega)] := by
      apply List.ext_getElem; · simp [hsz]
      · intro t ht1 _; have : t = 0 ∨ t = 1 ∨ t = 2 := by simp [hsz] at ht1; omega
        rcases this with rfl | rfl | rfl <;> rfl
    have h0 := (hpairs 0 (by omega)).2.2.2
    have h1 := (hpairs 1 (by omega)).2.2.2
    have h2 := (hpairs 2 (by omega)).2.2.2
    have hcnt_cases : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 := by omega
    rw [List.nil_append, hp_list]
    rcases hcnt_cases with hc | hc | hc <;> simp [ts, hc, List.range_succ, h0, h1, h2]
  refine ⟨by omega, recAt mem (mBase + 2#64), ts, idx, {
    len_pos := by simp [ts]; omega
    len_le := by simp [ts]; omega
    idx_lt := by simp [ts]; omega
    at_idx := by
      have hr := hroles idx (by omega) hidx_lt
      have ha := hact_eq idx (by omega) rfl
      simp only [ts, List.getElem?_map, List.getElem?_range hidx_lt, Option.map_some]
      congr 1; exact Prod.ext (hr.2.2.2.2.mpr rfl) (Prod.ext (hr.2.2.2.1.mpr rfl) ha)
    caller_ne_account := by
      have hr := hroles idx (by omega) hidx_lt
      rw [← hr.2.2.2.2.mpr rfl, ← hr.2.2.2.1.mpr rfl]; exact hr.1
    unique_roles := by
      intro j hj w a act hget
      simp only [ts, List.length_map, List.length_range] at hj
      simp only [ts, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
      have hr := hroles j (by omega) hj; rw [hget] at hr
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1⟩
    tx_eq := by rw [htx_eq_nmF, hnmF_v, hfilt_eq, hname0.1, hhdz.1, hz0, hdig_ts]; rfl
    tx_in := by
      have hq0 : Q (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero := by
        rw [← hdig_ts, ← hz0]; exact hhdz.2
      have hq1 : Q Dg.zero (H (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero) := by
        rw [← hdig_ts, ← hz0, ← hhdz.1]; exact hname0.2
      have hq2 : ChainIn H Q (H Dg.zero (H (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero))
          (ts.flatMap fun (w, a, _) => [w, a]) := by
        rw [← hfilt_eq, ← hdig_ts, ← hz0, ← hhdz.1, ← hname0.1]; exact hnmF_in
      exact ⟨trivial, hq0, hq1, hq2⟩
    manifest_in := by
      rw [hmin3] at hdig_in
      have hlen_ts : ts.length = cnt := by simp [ts]
      rw [hlen_ts]; exact ⟨hd0_in'.1, hd0_in'.2, by simpa [hd0_val, ts] using hdig_in⟩
  }⟩

private def rightsOwnerAt (mem : Heap) (m : Word) (i : Nat) : Dg × Dg :=
  let b := m + BitVec.ofNat 64 (4 + 4 * i)
  (recAt mem b, recAt mem (b + 2#64))

private theorem checkRightsTx_bwp (hs : IsComp H Q sponge)
    {manifest callArg : Wire} {tx caller account myRights z : DW}
    {activeDeltas : List PortfolioDelta}
    (hm : manifest.id < n) (htx : tx.Lt n) (hcal : caller.Lt n)
    (hacc : account.Lt n) (hmr : myRights.Lt n) (hz : z.Lt n) (harg : callArg.id < n)
    (hz0 : z.v V = Dg.zero)
    (hmr_eq : myRights.v V = chain H (deltaBlocks activeDeltas))
    (hdeltas_in : ChainIn H Q Dg.zero (deltaBlocks activeDeltas)) :
    SemBWP mem sponge CallOk V g true n es
      (checkRightsTx manifest tx caller account myRights z callArg)
      (fun _ m _ => n ≤ m ∧
        RightsTxBound H Q (tx.v V) (caller.v V) (account.v V) (V callArg.id) activeDeltas) := by
  unfold checkRightsTx
  bstep o0 ho0
  bstep p1 hp1; bstep o1 ho1
  bstep p2 hp2; bstep o2 ho2
  bstep two h2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ hl_ge2 ⟨_, _, hge2⟩; replace hge2 := hge2 rfl
  bstep five h5; bstep u_lt5 hlt5
  bstep u_my hmy_lt
  bstep u_cal hcal_lt
  bstep eqIdx heqIdx; bstep neIdx hneIdx; bstep u_neIdx hidx_ne
  bstep nzCells hnzCells; bstep u_nzCells hcells_pos
  bstep c33 h33; bstep u_lt33 hcells_lt33
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (Nat.lt_of_lt_of_le harg (by omega)))).step ?_
  intro _ _ _ hl_num ⟨_, _, hnum_eq⟩; replace hnum_eq := hnum_eq rfl
  bfrag equal_bwp (hcal.mono (by omega)) (hacc.mono (by omega)) with eqCA heqCA
  bstep neCA hneCA; bstep u_neCA hcal_ne_acc
  bstep recTag hrecTag
  have hza : V z.a.id = 0#64 := congrArg Dg.a hz0
  refine (hashD_bwp hs (hz.mono (by omega)) ⟨by wlt, by wlt, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩).step ?_
  intro salt0 n_s0 _ hl_s0 ⟨_, hs0_lt, hs0⟩; replace hs0 := hs0 rfl
  let mBase := V manifest.id
  let nOwn := (V o0.1.id).toNat
  let myI := (V o0.2.id).toNat
  let calI := (V o1.1.id).toNat
  let nCell := (V o1.2.id).toNat
  let cPtr := V o2.2.id
  let oe := rightsOwnerAt mem mBase
  let IOwn : Nat → DW × Array (DW × W .mask) → Nat → Prop := fun i st k =>
    n_s0 ≤ k ∧ st.1.Lt k ∧ st.2.size = i ∧
    (∀ t (ht : t < st.2.size),
      let p := st.2[t]'ht
      p.1.Lt k ∧ p.2.id < k ∧ p.1.v V = (oe t).1 ∧ V p.2.id = maskOf (decide (t < nOwn))) ∧
    st.1.v V = chainFrom H (salt0.v V) (((List.range (min i nOwn)).map oe).flatMap fun p => [p.1, p.2]) ∧
    ChainIn H Q (salt0.v V) (((List.range (min i nOwn)).map oe).flatMap fun p => [p.1, p.2]) ∧
    (∀ j < i, j = myI → (oe j).1 = account.v V ∧ (oe j).2 = myRights.v V) ∧
    (∀ j < i, j = calI → (oe j).1 = caller.v V)
  refine (bwp_forIn_range0 4 (salt0, (#[] : Array (DW × W .mask))) _ IOwn
    ⟨Nat.le_refl _, hs0_lt, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
     rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i st n₁ es₁ hilt ⟨hn₁, hs_lt, hsz, hpairs, hs_eq, hs_in, hme_r, hcal_r⟩
    rcases st with ⟨salt, owners⟩
    dsimp only at hs_lt hsz hpairs hs_eq hs_in ⊢
    bstep j hj; bstep active hact_v; bstep isMe hme_v; bstep isCal hcal_v; bstep p hp
    refine (readD_bwp (by wlt)).step ?_
    intro oKey _ _ _ ⟨_, hoKey_lt, hoKey⟩; replace hoKey := hoKey rfl
    bstep p2 hp2
    refine (readD_bwp (by wlt)).step ?_
    intro oRights n_oR _ hl_oR ⟨_, hoR_lt, hoR⟩; replace hoR := hoR rfl
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_oR ≤ m ∧
      ((true && (V isMe.id).getLsbD 0) = true → oKey.v V = account.v V ∧ oRights.v V = myRights.v V))
      (by wlt) (fun _ _ _ hn_me _ => by
      refine (sameD_bwp (hoKey_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
      intro _ _ _ hl_sk ⟨_, hsameK⟩
      refine (sameD_bwp (hoR_lt.mono (by omega)) (hmr.mono (by omega))).weaken ?_
      intro _ _ _ _ ⟨_, hsameR⟩
      exact ⟨by omega, fun hgt => ⟨hsameK hgt, hsameR hgt⟩⟩)).step ?_
    intro _ n_afterMe _ hl_me ⟨_, hsameMe⟩
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_afterMe ≤ m ∧
      ((true && (V isCal.id).getLsbD 0) = true → oKey.v V = caller.v V))
      (by wlt) (fun _ _ _ hn_cal _ =>
      (sameD_bwp (hoKey_lt.mono (by omega)) (hcal.mono (by omega))).weaken fun _ _ _ _ ⟨_, hsameC⟩ =>
        ⟨by omega, hsameC⟩)).step ?_
    intro _ _ _ hl_cal ⟨_, hsameC⟩
    refine (chainM_bwp hs [oKey, oRights] (hs_lt.mono (by omega))
      (List.forall_mem_cons.2 ⟨hoKey_lt.mono (by omega),
        List.forall_mem_cons.2 ⟨hoR_lt.mono (by omega), fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
    intro nextS _ _ _ ⟨_, hns_lt, hns⟩; replace hns := hns rfl
    refine (muxD_bwp (by wlt) hns_lt (hs_lt.mono (by omega))).step ?_
    intro salt' _ _ _ ⟨_, hs'_lt, hs'⟩
    have hj_nat : (V j.id).toNat = i := by rw [hj, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (i < nOwn)) := by rw [hact_v, hj_nat]
    have hme_m : V isMe.id = maskOf (decide (i = myI)) := by
      have : decide (V j.id = V o0.2.id) = decide (i = myI) := by
        by_cases he : i = myI
        · simp [he, show V j.id = V o0.2.id from BitVec.eq_of_toNat_eq (by rw [hj_nat, he])]
        · simp [he, show V j.id ≠ V o0.2.id from fun h => he (by rw [← hj_nat, h])]
      rw [hme_v, this]
    have hcal_m : V isCal.id = maskOf (decide (i = calI)) := by
      have : decide (V j.id = V o1.1.id) = decide (i = calI) := by
        by_cases he : i = calI
        · simp [he, show V j.id = V o1.1.id from BitVec.eq_of_toNat_eq (by rw [hj_nat, he])]
        · simp [he, show V j.id ≠ V o1.1.id from fun h => he (by rw [← hj_nat, h])]
      rw [hcal_v, this]
    have hoK_e : oKey.v V = (oe i).1 := by simpa [oe, rightsOwnerAt, mBase, hp] using hoKey
    have hoR_e : oRights.v V = (oe i).2 := by simpa [oe, rightsOwnerAt, mBase, hp, hp2] using hoR
    refine .pure fun _ _ _ => ⟨by omega, by omega, hs'_lt, by simp [Array.size_push, hsz], ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [array_push_one owners (oKey, active) ht]
      by_cases ht1 : t < owners.size
      · rw [dite_eq_left ht1]
        have hp_t := hpairs t ht1
        exact ⟨hp_t.1.mono (by omega), Nat.lt_of_lt_of_le hp_t.2.1 (by omega), hp_t.2.2.1, hp_t.2.2.2⟩
      · rw [dite_eq_right ht1]
        have hti : t = i := by simp [Array.size_push, hsz] at ht; omega
        subst hti
        exact ⟨hoKey_lt.mono (by omega), by wlt, hoK_e, hact_m⟩
    · rw [hs', hact_m, maskOf_getLsbD_zero]
      by_cases hic : i < nOwn
      · rw [decide_eq_true hic, ite_eq_left rfl, show min (i + 1) nOwn = min i nOwn + 1 by omega,
          List.range_succ, List.map_append, List.flatMap_append, chainFrom_append]
        simpa [show min i nOwn = i by omega, hs_eq, hoK_e, hoR_e] using hns.1
      · rw [decide_eq_false hic, ite_eq_right (by decide), show min (i + 1) nOwn = min i nOwn by omega]
        exact hs_eq
    · by_cases hic : i < nOwn
      · rw [show min (i + 1) nOwn = min i nOwn + 1 by omega, List.range_succ, List.map_append, List.flatMap_append]
        refine chainIn_append hs_in ?_
        rw [← hs_eq]
        simpa [show min i nOwn = i by omega, hoK_e, hoR_e] using hns.2
      · rw [show min (i + 1) nOwn = min i nOwn by omega]; exact hs_in
    · intro k hk1 hkeq
      by_cases hki : k < i
      · exact hme_r k hki hkeq
      · have hki' : k = i := by omega
        subst hki'
        have hgt : (true && (V isMe.id).getLsbD 0) = true := by simp [hme_m, hkeq]
        obtain ⟨hsameK, hsameR⟩ := hsameMe hgt
        exact ⟨hoK_e.symm.trans hsameK, hoR_e.symm.trans hsameR⟩
    · intro k hk1 hkeq
      by_cases hki : k < i
      · exact hcal_r k hki hkeq
      · have hki' : k = i := by omega
        subst hki'
        have hgt : (true && (V isCal.id).getLsbD 0) = true := by simp [hcal_m, hkeq]
        exact hoK_e.symm.trans (hsameC hgt)
  intro st1 n_st1 _ hl_st1 ⟨_, _, hsF_lt, hsz, hpairs, hsF_eq, hsF_in, hme_r, hcal_r⟩
  rcases st1 with ⟨saltF, owners⟩
  dsimp only at hsF_lt hsz hpairs hsF_eq hsF_in ⊢
  refine (hashD_bwp hs hsF_lt (hz.mono (by omega))).step ?_
  intro hsz0 _ _ hl_hsz ⟨_, hhsz_lt, hhsz⟩; replace hhsz := hhsz rfl
  refine (hashD_bwp hs (hz.mono (by omega)) hhsz_lt).step ?_
  intro names0 n_nm0 _ hl_nm0 ⟨_, hnm0_lt, hnm0⟩; replace hnm0 := hnm0 rfl
  rw [← Array.forIn_toList]
  let INmOwn : List (DW × W .mask) → DW → Nat → Prop := fun done nm k =>
    n_nm0 ≤ k ∧ nm.Lt k ∧
    let ks := (done.filter fun p => (V p.2.id).getLsbD 0).map fun p => p.1.v V
    nm.v V = chainFrom H (names0.v V) ks ∧ ChainIn H Q (names0.v V) ks
  refine (bwp_forIn_list owners.toList _ INmOwn [] names0 ⟨Nat.le_refl _, hnm0_lt, rfl, trivial⟩ ?_).step ?_
  · intro pre x post nm n₂ es₂ heq ⟨hn₂, hnm_lt, hnm_v, hnm_in⟩
    rcases x with ⟨oKey, active⟩
    have hx_mem : (oKey, active) ∈ owners.toList := by
      have : (oKey, active) ∈ [] ++ owners.toList := by rw [heq]; simp
      simpa using this
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hx_mem
    have hp_t := hpairs t (by simpa using ht)
    have hpx : owners[t]'(by simpa using ht) = (oKey, active) := by simpa using hxt
    rw [hpx] at hp_t
    dsimp only
    refine (hashD_bwp hs hnm_lt (hp_t.1.mono (by omega))).step ?_
    intro nextN _ _ hl_nn ⟨_, hnn_lt, hnn⟩; replace hnn := hnn rfl
    refine (muxD_bwp (Nat.lt_of_lt_of_le hp_t.2.1 (by omega)) hnn_lt (hnm_lt.mono (by omega))).step ?_
    intro nm' _ _ hl_nm' ⟨_, hnm'_lt, hnm'⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, hnm'_lt, ?_, ?_⟩
    · rw [hnm']
      by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.map_append, List.map_cons, List.map_nil, chainFrom_append]
        simpa [chainFrom, hnm_v] using hnn.1
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil, List.append_nil]
        exact hnm_v
    · by_cases ha : (V active.id).getLsbD 0 = true
      · simp only [ha, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
          List.map_append, List.map_cons, List.map_nil]
        refine chainIn_append hnm_in ?_
        rw [← hnm_v]; exact ⟨hnn.2, trivial⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil, List.append_nil]
        exact hnm_in
  intro names1 n_nm1 _ hl_nm1 ⟨_, _, hnm1_lt, hnm1_v, hnm1_in⟩
  let cellAt : Nat → Dg := fun k => recAt mem (cPtr + BitVec.ofNat 64 (2 * k))
  let INmCell : Nat → DW → Nat → Prop := fun k nm w =>
    n_nm1 ≤ w ∧ nm.Lt w ∧
    let cs := (List.range (min k nCell)).map cellAt
    nm.v V = chainFrom H (names1.v V) cs ∧ ChainIn H Q (names1.v V) cs
  refine (bwp_forIn_range0 32 names1 _ INmCell ⟨Nat.le_refl _, hnm1_lt, rfl, trivial⟩ ?_).step ?_
  · intro k nm n₂ es₂ hklt ⟨hn₂, hnm_lt, hnm_v, hnm_in⟩
    bstep j hj; bstep active hact_v; bstep cp hcp
    refine (readD_bwp (by wlt)).step ?_
    intro cKey _ _ hl_ck ⟨_, hcK_lt, hcK⟩; replace hcK := hcK rfl
    refine (hashD_bwp hs (hnm_lt.mono (by omega)) hcK_lt).step ?_
    intro nextN _ _ hl_nn ⟨_, hnn_lt, hnn⟩; replace hnn := hnn rfl
    refine (muxD_bwp (by wlt) hnn_lt (hnm_lt.mono (by omega))).step ?_
    intro nm' _ _ hl_nm' ⟨_, hnm'_lt, hnm'⟩
    have hj_nat : (V j.id).toNat = k := by rw [hj, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (k < nCell)) := by rw [hact_v, hj_nat]
    have hcK_e : cKey.v V = cellAt k := by simpa [cellAt, cPtr, hcp] using hcK
    refine .pure fun _ _ _ => ⟨by omega, by omega, hnm'_lt, ?_, ?_⟩
    · rw [hnm', hact_m, maskOf_getLsbD_zero]
      by_cases hkc : k < nCell
      · rw [decide_eq_true hkc, ite_eq_left rfl, show min (k + 1) nCell = min k nCell + 1 by omega,
          List.range_succ, List.map_append, chainFrom_append]
        simpa [chainFrom, show min k nCell = k by omega, hnm_v, hcK_e] using hnn.1
      · rw [decide_eq_false hkc, ite_eq_right (by decide), show min (k + 1) nCell = min k nCell by omega]
        exact hnm_v
    · by_cases hkc : k < nCell
      · rw [show min (k + 1) nCell = min k nCell + 1 by omega, List.range_succ, List.map_append]
        refine chainIn_append hnm_in ?_
        simp only [show min k nCell = k by omega, List.map_cons, List.map_nil]
        rw [← hnm_v, ← hcK_e]; exact ⟨hnn.2, trivial⟩
      · rw [show min (k + 1) nCell = min k nCell by omega]; exact hnm_in
  intro names2 n_nm2 _ hl_nm2 ⟨_, _, hnm2_lt, hnm2_v, hnm2_in⟩
  bstep rkTag hrkTag; bstep plainTag hplainTag
  refine (chainM_bwp hs [⟨rkTag, z.a, z.a, z.a⟩, z, z, ⟨plainTag, z.a, z.a, z.a⟩] (x := z)
    (hz.mono (by omega)) (by
      refine List.forall_mem_cons.2 ⟨⟨by wlt, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩,
        List.forall_mem_cons.2 ⟨hz.mono (by omega), List.forall_mem_cons.2 ⟨hz.mono (by omega),
        List.forall_mem_cons.2 ⟨⟨by wlt, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩,
        fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)).step ?_
  intro rHome _ _ hl_rH ⟨_, hrH_lt, hrH⟩; replace hrH := hrH rfl
  refine (hashD_bwp hs (hnm2_lt.mono (by omega)) hrH_lt).step ?_
  intro finalTx _ _ hl_fTx ⟨_, hfTx_lt, hfTx⟩; replace hfTx := hfTx rfl
  refine (sameD_bwp hfTx_lt (htx.mono (by omega))).weaken ?_
  intro _ m _ hl_sm ⟨_, hsame⟩
  have hftx_eq := hsame rfl
  rw [h2] at hge2; rw [h5] at hlt5; rw [h33] at hcells_lt33
  have hnOwn_ge : 2 ≤ nOwn := hge2
  have hnOwn_le : nOwn ≤ 4 := by omega
  have hnCell_pos : 1 ≤ nCell := by
    have hnz : V o1.2.id ≠ 0#64 := by
      rw [hnzCells, maskOf_getLsbD_zero] at hcells_pos; simpa using hcells_pos
    have : nCell ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa [nCell] using h0))
    omega
  have hnCell_le : nCell ≤ 32 := by omega
  have hcal_ne_my : calI ≠ myI := by
    rw [hneIdx, heqIdx, maskOf_not_eq, maskOf_getLsbD_zero] at hidx_ne
    intro h; exact (by simpa using hidx_ne : V o1.1.id ≠ V o0.2.id) (BitVec.eq_of_toNat_eq h)
  have hca_ne : caller.v V ≠ account.v V := by
    rw [hneCA, heqCA, maskOf_not_eq, maskOf_getLsbD_zero] at hcal_ne_acc; simpa using hcal_ne_acc
  let ownList : List (Dg × Dg) := (List.range nOwn).map oe
  let cellList : List Dg := (List.range nCell).map cellAt
  have hmin4 : min 4 nOwn = nOwn := by omega
  have hmin32 : min 32 nCell = nCell := by omega
  have hs0_dg : salt0.v V = H Dg.zero (recordHead (V callArg.id)) := by
    rw [hs0.1, hz0]; congr 1
    exact Dg.ext hrecTag hnum_eq hza hza
  have hs0_q : Q Dg.zero (recordHead (V callArg.id)) := by
    have : DW.v V ⟨recTag, o2.1, z.a, z.a⟩ = recordHead (V callArg.id) :=
      Dg.ext hrecTag hnum_eq hza hza
    rw [← hz0, ← this]; exact hs0.2
  have hsF_val : saltF.v V = chain H (recordHead (V callArg.id) :: ownList.flatMap fun (k, rd) => [k, rd]) := by
    rw [hsF_eq, hmin4, hs0_dg]; rfl
  have hsF_chainIn : ChainIn H Q Dg.zero (recordHead (V callArg.id) :: ownList.flatMap fun (k, rd) => [k, rd]) := by
    rw [hmin4] at hsF_in
    exact ⟨hs0_q, by simpa [hs0_dg, ownList] using hsF_in⟩
  have hown_filt : (([] ++ owners.toList).filter fun (p : DW × W .mask) => (V p.2.id).getLsbD 0).map
      (fun (p : DW × W .mask) => p.1.v V) = ownList.map Prod.fst := by
    have hp_list : owners.toList = [owners[0]'(by omega), owners[1]'(by omega),
        owners[2]'(by omega), owners[3]'(by omega)] := by
      apply List.ext_getElem; · simp [hsz]
      · intro t ht1 _; have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by simp [hsz] at ht1; omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
    have h0 := (hpairs 0 (by omega)).2.2
    have h1 := (hpairs 1 (by omega)).2.2
    have h2' := (hpairs 2 (by omega)).2.2
    have h3' := (hpairs 3 (by omega)).2.2
    have hc : nOwn = 2 ∨ nOwn = 3 ∨ nOwn = 4 := by omega
    rw [List.nil_append, hp_list]
    rcases hc with h | h | h <;> simp [ownList, h, List.range_succ, h0, h1, h2', h3']
  have hrHome_eq : rHome.v V = rightsHome H := by
    have h1' : DW.v V ⟨rkTag, z.a, z.a, z.a⟩ = rightsKeyOf := Dg.ext hrkTag hza hza hza
    have h2' : DW.v V ⟨plainTag, z.a, z.a, z.a⟩ = ⟨tagPlain, 0#64, 0#64, 0#64⟩ := Dg.ext hplainTag hza hza hza
    simpa [rightsHome, homeOf, hz0, h1', h2', chain] using hrH.1
  refine ⟨by omega, ownList, cellList, myI, calI, {
    owners_ge := by simp [ownList]; exact hnOwn_ge
    owners_le := by simp [ownList]; exact hnOwn_le
    my_lt := by simp [ownList]; exact hmy_lt
    caller_lt := by simp [ownList]; exact hcal_lt
    idx_ne := hcal_ne_my
    cells_pos := by simp [cellList]; exact hnCell_pos
    cells_le := by simp [cellList]; exact hnCell_le
    caller_ne_account := hca_ne
    at_my := by
      have hm := hme_r myI (by omega) rfl
      have hlen : myI < ownList.length := by simp [ownList]; exact hmy_lt
      rw [List.getElem?_eq_getElem hlen]
      simp only [ownList, List.getElem_map, List.getElem_range]
      exact congrArg some (Prod.ext hm.1 (hm.2.trans hmr_eq))
    at_caller := by
      have hc := hcal_r calI (by omega) rfl
      have hlen : calI < ownList.length := by simp [ownList]; exact hcal_lt
      rw [List.getElem?_eq_getElem hlen]
      simp only [ownList, List.getElem_map, List.getElem_range, Option.map_some]
      exact congrArg some hc
    deltas_in := hdeltas_in
    salt_in := hsF_chainIn
    salt_zero_asked := by rw [← hsF_val, ← hz0]; exact hhsz.2
    tx_blocks_in := by
      rw [hmin32] at hnm2_in hnm2_v
      rw [hown_filt] at hnm1_in hnm1_v
      have hq0 : Q Dg.zero (H (saltF.v V) Dg.zero) := by rw [← hz0, ← hhsz.1]; exact hnm0.2
      have hnm0_val : names0.v V = H Dg.zero (H (saltF.v V) Dg.zero) := by rw [hnm0.1, hhsz.1, hz0]
      have hci12 : ChainIn H Q (names0.v V) (ownList.map Prod.fst ++ cellList) :=
        chainIn_append hnm1_in (by rw [← hnm1_v]; exact hnm2_in)
      have hci123 : ChainIn H Q (names0.v V) (ownList.map Prod.fst ++ cellList ++ [rightsHome H]) := by
        refine chainIn_append hci12 ?_
        rw [chainFrom_append, ← hnm1_v, ← hnm2_v, ← hrHome_eq]
        exact ⟨hfTx.2, trivial⟩
      rw [← hsF_val]
      exact ⟨hq0, by rw [← hnm0_val]; exact hci123⟩
    tx_eq := by
      rw [hmin32] at hnm2_v; rw [hown_filt] at hnm1_v
      rw [← hftx_eq, hfTx.1, hnm2_v, hnm1_v, hnm0.1, hhsz.1, hz0, hrHome_eq, ← hsF_val]
      simp only [chain, chainFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  }⟩

private theorem rowsStep64_snoc {H : Comp} {Q : Asked} {r mid post : Dg}
    {rows : List PortfolioKvRow} {row : PortfolioKvRow}
    (h1 : RowsStep64 H Q r mid rows)
    (hsib : row.sibs.length = kvDepth)
    (hio0 : row.oldPresent = false → row.oldVal = Dg.zero)
    (hno0 : row.newPresent = false → row.newVal = Dg.zero)
    (hqk : Q ⟨portfolioKeyTag, row.ns, 0#64, 0#64⟩ row.rawKey)
    (hqo : Q (derivedKey H row.ns row.rawKey) row.oldVal)
    (hqn : Q (derivedKey H row.ns row.rawKey) row.newVal)
    (ho : PathIn H Q (kvLeaf2 H row.ns row.rawKey row.oldVal row.oldPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs)
    (hco : climbPath H (kvLeaf2 H row.ns row.rawKey row.oldVal row.oldPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs = mid)
    (hn : PathIn H Q (kvLeaf2 H row.ns row.rawKey row.newVal row.newPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs)
    (hcn : climbPath H (kvLeaf2 H row.ns row.rawKey row.newVal row.newPresent) (derivedKey H row.ns row.rawKey).a.toNat row.sibs = post) :
    RowsStep64 H Q r post (rows ++ [row]) := by
  induction h1 with
  | nil => exact RowsStep64.cons hsib hio0 hno0 hqk hqo hqn ho hco hn hcn RowsStep64.nil
  | cons a b0 b1 b c d e f g h _ ih => exact RowsStep64.cons a b0 b1 b c d e f g h (ih hco)

/-- `SemBWP` contract for `PortfolioKvLeg.foldDeltas`. -/
private theorem foldDeltas_bwp (hs : IsComp H Q sponge)
    (maxD : Nat) (hmaxD : maxD < 2 ^ 64)
    {suffix : List Wire} {zero numDeltas : Wire} {sufBase : Word}
    (hzero : zero.id < n) (hnum : numDeltas.id < n) (hz0 : V zero.id = 0#64)
    (hsuf_lt : ∀ j, (suffix.getD j zero).id < n)
    (hsuf_val : ∀ j < 12 + 6 * maxD, V (suffix.getD j zero).id = wordAt mem sufBase j) :
    SemBWP mem sponge CallOk V g true n es (foldDeltas maxD suffix zero numDeltas) (fun mr m _ =>
      n ≤ m ∧ mr.Lt m ∧
      let nDel := (V numDeltas.id).toNat
      let deltaAt : Nat → PortfolioDelta := fun j =>
        ⟨dgWordAt mem sufBase (12 + 6 * j), wordAt mem sufBase (12 + 6 * j + 4),
         wordAt mem sufBase (12 + 6 * j + 5)⟩
      let ds := (List.range (min maxD nDel)).map deltaAt
      mr.v V = chain H (deltaBlocks ds) ∧ ChainIn H Q Dg.zero (deltaBlocks ds) ∧
      ∀ x ∈ ds, x.delta ≠ 0#64 ∧ Small x.delta) := by
  unfold foldDeltas
  let nDel := (V numDeltas.id).toNat
  let deltaAt : Nat → PortfolioDelta := fun j =>
    ⟨dgWordAt mem sufBase (12 + 6 * j), wordAt mem sufBase (12 + 6 * j + 4),
     wordAt mem sufBase (12 + 6 * j + 5)⟩
  let IDel : Nat → DW → Nat → Prop := fun j mr k =>
    n ≤ k ∧ mr.Lt k ∧
    let ds := (List.range (min j nDel)).map deltaAt
    mr.v V = chain H (deltaBlocks ds) ∧ ChainIn H Q Dg.zero (deltaBlocks ds) ∧
    ∀ x ∈ ds, x.delta ≠ 0#64 ∧ Small x.delta
  refine (bwp_forIn_range0 maxD (⟨zero, zero, zero, zero⟩ : DW) _ IDel
    ⟨Nat.le_refl _, ⟨hzero, hzero, hzero, hzero⟩,
     by simp [DW.v, hz0, Dg.zero, deltaBlocks, chain, chainFrom], trivial,
     fun _ h => absurd h List.not_mem_nil⟩ ?_).step ?_
  · intro j mr n₁ es₁ hjlt ⟨hn₁, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩
    dsimp only
    bstep jW hjW
    refine (SemBWP.of_semWP (wp_ltW (by wlt) (Nat.lt_of_lt_of_le hnum (by omega)))).step ?_
    intro active _ _ hl_act ⟨_, _, _, hact_v⟩
    bstep inactive hinact_v
    have hdHome_lt : (⟨suffix.getD (12 + 6 * j) zero, suffix.getD (12 + 6 * j + 1) zero,
        suffix.getD (12 + 6 * j + 2) zero, suffix.getD (12 + 6 * j + 3) zero⟩ : DW).Lt _ :=
      ⟨Nat.lt_of_lt_of_le (hsuf_lt _) (by omega), Nat.lt_of_lt_of_le (hsuf_lt _) (by omega),
       Nat.lt_of_lt_of_le (hsuf_lt _) (by omega), Nat.lt_of_lt_of_le (hsuf_lt _) (by omega)⟩
    refine (bwp_whenW_tail (Goal := fun _ m _ => n₁ ≤ m ∧
      ((true && (V active.id).getLsbD 0) = true →
        V (suffix.getD (12 + 6 * j + 5) zero).id ≠ 0#64 ∧
        Small (V (suffix.getD (12 + 6 * j + 5) zero).id))) (by wlt) (fun _ _ _ hn_c _ => by
      refine (SemBWP.of_semWP (wp_neZeroW (Nat.lt_of_lt_of_le (hsuf_lt (12 + 6 * j + 5)) (by omega)))).step ?_
      intro nzAmt _ _ hl_nz ⟨_, _, _, hnzAmt⟩
      refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
      intro _ _ _ hl_rq ⟨_, _, hnz_req⟩
      refine (smallM_bwp (Nat.lt_of_lt_of_le (hsuf_lt (12 + 6 * j + 5)) (by omega))).weaken ?_
      intro _ _ _ _ ⟨_, hsm_req⟩
      exact ⟨by omega, fun hgt =>
        ⟨by have := hnz_req hgt; rw [hnzAmt, maskOf_getLsbD_zero] at this; simpa using this,
         hsm_req hgt⟩⟩)).step ?_
    intro _ _ _ hl_ad ⟨_, hactDelta⟩
    refine (bwp_whenW_ignore (by wlt)).step ?_
    intro _ _ _ hl_in _
    refine (chainM_bwp hs [⟨suffix.getD (12 + 6 * j) zero, suffix.getD (12 + 6 * j + 1) zero,
        suffix.getD (12 + 6 * j + 2) zero, suffix.getD (12 + 6 * j + 3) zero⟩,
        ⟨suffix.getD (12 + 6 * j + 4) zero, suffix.getD (12 + 6 * j + 5) zero, zero, zero⟩]
      (hmr_lt.mono (by omega)) (by
        refine List.forall_mem_cons.2 ⟨hdHome_lt.mono (by omega), List.forall_mem_cons.2
          ⟨⟨Nat.lt_of_lt_of_le (hsuf_lt _) (by omega), Nat.lt_of_lt_of_le (hsuf_lt _) (by omega),
            by omega, by omega⟩, fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
    intro nextMR _ _ hl_nmr ⟨_, hnmr_lt, hnmr⟩; replace hnmr := hnmr rfl
    refine (muxD_bwp (by wlt) hnmr_lt (hmr_lt.mono (by omega))).step ?_
    intro mr' _ _ hl_mr' ⟨_, hmr'_lt, hmr'⟩
    have hj_nat : (V jW.id).toNat = j := by rw [hjW, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (j < nDel)) := by rw [hact_v, hj_nat]
    have hdHome_e : DW.v V ⟨suffix.getD (12 + 6 * j) zero, suffix.getD (12 + 6 * j + 1) zero,
        suffix.getD (12 + 6 * j + 2) zero, suffix.getD (12 + 6 * j + 3) zero⟩ = (deltaAt j).home :=
      Dg.ext (hsuf_val (12 + 6 * j) (by omega)) (hsuf_val (12 + 6 * j + 1) (by omega))
             (hsuf_val (12 + 6 * j + 2) (by omega)) (hsuf_val (12 + 6 * j + 3) (by omega))
    have hdKind_e : V (suffix.getD (12 + 6 * j + 4) zero).id = (deltaAt j).kind :=
      hsuf_val (12 + 6 * j + 4) (by omega)
    have hdAmt_e : V (suffix.getD (12 + 6 * j + 5) zero).id = (deltaAt j).delta :=
      hsuf_val (12 + 6 * j + 5) (by omega)
    have hbl_map : ([⟨suffix.getD (12 + 6 * j) zero, suffix.getD (12 + 6 * j + 1) zero,
        suffix.getD (12 + 6 * j + 2) zero, suffix.getD (12 + 6 * j + 3) zero⟩,
        ⟨suffix.getD (12 + 6 * j + 4) zero, suffix.getD (12 + 6 * j + 5) zero, zero, zero⟩] : List DW).map (DW.v V) =
        [(deltaAt j).home, ⟨(deltaAt j).kind, (deltaAt j).delta, 0#64, 0#64⟩] := by
      simp [DW.v, hdHome_e, hdKind_e, hdAmt_e, hz0]
    refine .pure fun _ _ _ => ⟨by omega, by omega, hmr'_lt, ?_, ?_, ?_⟩
    · rw [hmr', hact_m, maskOf_getLsbD_zero]
      by_cases hjc : j < nDel
      · rw [decide_eq_true hjc, ite_eq_left rfl, show min (j + 1) nDel = min j nDel + 1 by omega,
          List.range_succ, List.map_append]
        simp only [deltaBlocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, chain, chainFrom_append]
        rw [show min j nDel = j by omega, ← hmr_eq, ← hbl_map]; exact hnmr.1
      · rw [decide_eq_false hjc, ite_eq_right (by decide), show min (j + 1) nDel = min j nDel by omega]
        exact hmr_eq
    · by_cases hjc : j < nDel
      · rw [show min (j + 1) nDel = min j nDel + 1 by omega, List.range_succ, List.map_append]
        simp only [deltaBlocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine chainIn_append hmr_in ?_
        rw [show min j nDel = j by omega, ← hmr_eq, ← hbl_map]; exact hnmr.2
      · rw [show min (j + 1) nDel = min j nDel by omega]; exact hmr_in
    · intro x hx
      by_cases hjc : j < nDel
      · rw [show min (j + 1) nDel = min j nDel + 1 by omega, List.range_succ, List.map_append,
          List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨k, hk, rfl⟩
        · exact hmr_sm x hx
        · have hk' : k = j := by simpa [show min j nDel = j by omega] using hk
          subst hk'
          have hgt : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hjc]
          obtain ⟨hnz, hsm⟩ := hactDelta hgt
          rw [hdAmt_e] at hnz hsm
          exact ⟨hnz, hsm⟩
      · rw [show min (j + 1) nDel = min j nDel by omega] at hx; exact hmr_sm x hx
  · intro mr m _ hl ⟨_, _, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩
    exact .pure fun _ _ _ => ⟨by omega, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩

/-- `SemBWP` contract for one active KV row (`PortfolioKvLeg.verifyActiveRow`) under active guard. -/
private theorem verifyActiveRow_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (i : Nat) {inNs : Wire} {inKey inVal : DW} {inPresW outNs : Wire}
    {outKey outVal : DW} {outPresW zero one region depth prevPath p : Wire}
    {root next dKey : DW}
    (hinNs : inNs.id < n) (hinK : inKey.Lt n) (hinV : inVal.Lt n) (hinP : inPresW.id < n)
    (houtNs : outNs.id < n) (houtK : outKey.Lt n) (houtV : outVal.Lt n) (houtP : outPresW.id < n)
    (hzero : zero.id < n) (hone : one.id < n) (hreg : region.id < n) (hdep : depth.id < n)
    (hpp : prevPath.id < n) (hp : p.id < n) (hrt : root.Lt n) (hnx : next.Lt n) (hdk : dKey.Lt n)
    (hz0 : V zero.id = 0#64) (h1 : V one.id = 1#64)
    (hregW : V region.id = BitVec.ofNat 64 merkleId) (hdepW : V depth.id = BitVec.ofNat 64 kvDepth)
    (hdom : dKey.v V = derivedKey H (V inNs.id) (inKey.v V)) :
    SemBWP mem sponge CallOk V g true n es
      (verifyActiveRow i inNs inKey inVal inPresW outNs outKey outVal outPresW
        zero one region depth prevPath p root next dKey)
      (fun _ m _ => n ≤ m ∧
        let inP := decide (V inPresW.id = 1#64)
        let outP := decide (V outPresW.id = 1#64)
        let sibs := siblingsAt mem (V p.id + 2#64) kvDepth
        (i > 0 → (V prevPath.id).toNat < (derivedKey H (V inNs.id) (inKey.v V)).a.toNat) ∧
        V outNs.id = V inNs.id ∧
        outKey.v V = inKey.v V ∧
        (inP = false → inVal.v V = Dg.zero) ∧
        (outP = false → outVal.v V = Dg.zero) ∧
        Q (derivedKey H (V inNs.id) (inKey.v V)) (inVal.v V) ∧
        Q (derivedKey H (V inNs.id) (inKey.v V)) (outVal.v V) ∧
        PathIn H Q (kvLeaf2 H (V inNs.id) (inKey.v V) (inVal.v V) inP)
          (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs ∧
        climbPath H (kvLeaf2 H (V inNs.id) (inKey.v V) (inVal.v V) inP)
          (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs = root.v V ∧
        PathIn H Q (kvLeaf2 H (V inNs.id) (inKey.v V) (outVal.v V) outP)
          (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs ∧
        climbPath H (kvLeaf2 H (V inNs.id) (inKey.v V) (outVal.v V) outP)
          (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs = next.v V) := by
  unfold verifyActiveRow
  dsimp only
  have hdka_e : V dKey.a.id = (derivedKey H (V inNs.id) (inKey.v V)).a := congrArg Dg.a hdom
  have htail : ∀ {n₀ : Nat} {es₀ : ESt}, n ≤ n₀ →
      SemBWP mem sponge CallOk V g true n₀ es₀
        (do
          requireEqW outNs inNs
          sameD outKey inKey
          let inPres0 ← eqW inPresW zero
          let inPres1 ← eqW inPresW one
          requireW (← inPres0 ||w inPres1)
          whenW inPres0 (sameD inVal ⟨zero, zero, zero, zero⟩)
          let outPres0 ← eqW outPresW zero
          let outPres1 ← eqW outPresW one
          requireW (← outPres0 ||w outPres1)
          whenW outPres0 (sameD outVal ⟨zero, zero, zero, zero⟩)
          let siblings ← addKW p 2#64
          let oldL ← leafPresent dKey inVal ⟨zero, zero, zero, zero⟩ inPres1
          let newL ← leafPresent dKey outVal ⟨zero, zero, zero, zero⟩ outPres1
          let _ ← callW region siblings depth (oldL.wires ++ [dKey.a] ++ root.wires)
          let _ ← callW region siblings depth (newL.wires ++ [dKey.a] ++ next.wires)
          pure ())
        (fun _ m _ => n₀ ≤ m ∧
          let inP := decide (V inPresW.id = 1#64)
          let outP := decide (V outPresW.id = 1#64)
          let sibs := siblingsAt mem (V p.id + 2#64) kvDepth
          V outNs.id = V inNs.id ∧
          outKey.v V = inKey.v V ∧
          (inP = false → inVal.v V = Dg.zero) ∧
          (outP = false → outVal.v V = Dg.zero) ∧
          Q (derivedKey H (V inNs.id) (inKey.v V)) (inVal.v V) ∧
          Q (derivedKey H (V inNs.id) (inKey.v V)) (outVal.v V) ∧
          PathIn H Q (kvLeaf2 H (V inNs.id) (inKey.v V) (inVal.v V) inP)
            (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs ∧
          climbPath H (kvLeaf2 H (V inNs.id) (inKey.v V) (inVal.v V) inP)
            (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs = root.v V ∧
          PathIn H Q (kvLeaf2 H (V inNs.id) (inKey.v V) (outVal.v V) outP)
            (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs ∧
          climbPath H (kvLeaf2 H (V inNs.id) (inKey.v V) (outVal.v V) outP)
            (derivedKey H (V inNs.id) (inKey.v V)).a.toNat sibs = next.v V) := by
    intro n₀ es₀ hn₀
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ _ _ hl_ns ⟨_, _, hns_eq⟩; replace hns_eq := hns_eq rfl
    refine (sameD_bwp (houtK.mono (by omega)) (hinK.mono (by omega))).step ?_
    intro _ _ _ hl_ke ⟨_, hkey_eq⟩; replace hkey_eq := hkey_eq rfl
    refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
    intro inP0 _ _ hl_ip0 ⟨_, _, _, hinP0⟩
    refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
    intro inP1 _ _ hl_ip1 ⟨_, _, _, hinP1⟩
    bstep inPOk hinPOk
    refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
    intro _ n_inP _ hl_ipr ⟨_, _, hinP_req⟩; replace hinP_req := hinP_req rfl
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_inP ≤ m ∧
      ((true && (V inP0.id).getLsbD 0) = true → inVal.v V = DW.v V ⟨zero, zero, zero, zero⟩))
      (by wlt) (fun _ _ _ hn_c _ =>
        (sameD_bwp (hinV.mono (by omega)) ⟨by omega, by omega, by omega, by omega⟩).weaken
          fun _ _ _ _ ⟨_, h⟩ => ⟨by omega, h⟩)).step ?_
    intro _ _ _ hl_iv0 ⟨_, hinV_zero⟩
    refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
    intro outP0 _ _ hl_op0 ⟨_, _, _, houtP0⟩
    refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
    intro outP1 _ _ hl_op1 ⟨_, _, _, houtP1⟩
    bstep outPOk houtPOk
    refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
    intro _ n_outP _ hl_opr ⟨_, _, houtP_req⟩; replace houtP_req := houtP_req rfl
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_outP ≤ m ∧
      ((true && (V outP0.id).getLsbD 0) = true → outVal.v V = DW.v V ⟨zero, zero, zero, zero⟩))
      (by wlt) (fun _ _ _ hn_c _ =>
        (sameD_bwp (houtV.mono (by omega)) ⟨by omega, by omega, by omega, by omega⟩).weaken
          fun _ _ _ _ ⟨_, h⟩ => ⟨by omega, h⟩)).step ?_
    intro _ _ _ hl_ov0 ⟨_, houtV_zero⟩
    bstep sibs hsibs
    have hinP1_bit : (V inP1.id).getLsbD 0 = decide (V inPresW.id = 1#64) := by
      rw [hinP1, h1, maskOf_getLsbD_zero]
    have houtP1_bit : (V outP1.id).getLsbD 0 = decide (V outPresW.id = 1#64) := by
      rw [houtP1, h1, maskOf_getLsbD_zero]
    refine (leafPresent_bwp hs (hdk.mono (by omega)) (hinV.mono (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (by wlt) hdom (Dg.ext hz0 hz0 hz0 hz0) hinP1_bit).step ?_
    intro oldL _ _ hl_ol ⟨_, holdL_lt, holdL_v, holdL_q⟩
    refine (leafPresent_bwp hs (hdk.mono (by omega)) (houtV.mono (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (by wlt) hdom (Dg.ext hz0 hz0 hz0 hz0) houtP1_bit).step ?_
    intro newL _ _ hl_nl ⟨_, hnewL_lt, hnewL_v, hnewL_q⟩
    have hc1_lt : ∀ w ∈ oldL.wires ++ [dKey.a] ++ root.wires, w.id < _ := by
      intro w hw
      simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (((rfl | rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl | rfl))
      · exact Nat.lt_of_lt_of_le holdL_lt.a (by omega)
      · exact Nat.lt_of_lt_of_le holdL_lt.b (by omega)
      · exact Nat.lt_of_lt_of_le holdL_lt.c (by omega)
      · exact Nat.lt_of_lt_of_le holdL_lt.d (by omega)
      · exact Nat.lt_of_lt_of_le hdk.a (by omega)
      · exact Nat.lt_of_lt_of_le hrt.a (by omega)
      · exact Nat.lt_of_lt_of_le hrt.b (by omega)
      · exact Nat.lt_of_lt_of_le hrt.c (by omega)
      · exact Nat.lt_of_lt_of_le hrt.d (by omega)
    refine (bwp_callW (by omega) (by wlt) (by omega) hc1_lt).step ?_
    intro _ _ _ hl_c1 ⟨_, _, hc1, _⟩; replace hc1 := hc1 rfl
    have hc2_lt : ∀ w ∈ newL.wires ++ [dKey.a] ++ next.wires, w.id < _ := by
      intro w hw
      simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (((rfl | rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl | rfl))
      · exact Nat.lt_of_lt_of_le hnewL_lt.a (by omega)
      · exact Nat.lt_of_lt_of_le hnewL_lt.b (by omega)
      · exact Nat.lt_of_lt_of_le hnewL_lt.c (by omega)
      · exact Nat.lt_of_lt_of_le hnewL_lt.d (by omega)
      · exact Nat.lt_of_lt_of_le hdk.a (by omega)
      · exact Nat.lt_of_lt_of_le hnx.a (by omega)
      · exact Nat.lt_of_lt_of_le hnx.b (by omega)
      · exact Nat.lt_of_lt_of_le hnx.c (by omega)
      · exact Nat.lt_of_lt_of_le hnx.d (by omega)
    refine (bwp_callW (by omega) (by wlt) (by omega) hc2_lt).step ?_
    intro _ _ _ hl_c2 ⟨_, _, hc2, _⟩; replace hc2 := hc2 rfl
    refine .pure fun _ _ _ => ⟨by omega, ?_⟩
    have hm1 := hmerkle _ hc1 hregW rfl
    have hm2 := hmerkle _ hc2 hregW rfl
    have hdp_nat : (V depth.id).toNat = kvDepth := by rw [hdepW]; decide
    rw [hsibs, hdp_nat] at hm1 hm2
    simp only [dgAt, DW.wires, List.map_append, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD, List.cons_append, List.nil_append] at hm1 hm2
    have hm1' : PathIn H Q (oldL.v V) (derivedKey H (V inNs.id) (inKey.v V)).a.toNat
        (siblingsAt mem (V p.id + 2#64) kvDepth) ∧
        climbPath H (oldL.v V) (derivedKey H (V inNs.id) (inKey.v V)).a.toNat
        (siblingsAt mem (V p.id + 2#64) kvDepth) = root.v V := by
      simpa [DW.v, hdka_e] using hm1
    have hm2' : PathIn H Q (newL.v V) (derivedKey H (V inNs.id) (inKey.v V)).a.toNat
        (siblingsAt mem (V p.id + 2#64) kvDepth) ∧
        climbPath H (newL.v V) (derivedKey H (V inNs.id) (inKey.v V)).a.toNat
        (siblingsAt mem (V p.id + 2#64) kvDepth) = next.v V := by
      simpa [DW.v, hdka_e] using hm2
    rw [holdL_v] at hm1'; rw [hnewL_v] at hm2'
    have hor : ∀ a b : Bool, (maskOf a ||| maskOf b).getLsbD 0 = (a || b) := by
      intro a b; cases a <;> cases b <;> rfl
    have hin_zero_if : decide (V inPresW.id = 1#64) = false → inVal.v V = Dg.zero := by
      intro hnf
      rw [hinPOk, hinP0, hinP1, hz0, h1, hor] at hinP_req
      have h0 : V inPresW.id = 0#64 := by
        simp only [hnf, Bool.or_false, decide_eq_true_eq] at hinP_req; exact hinP_req
      have hgt : (true && (V inP0.id).getLsbD 0) = true := by
        rw [hinP0, hz0, maskOf_getLsbD_zero]; simp [h0]
      simpa [DW.v, hz0, Dg.zero] using hinV_zero hgt
    have hout_zero_if : decide (V outPresW.id = 1#64) = false → outVal.v V = Dg.zero := by
      intro hnf
      rw [houtPOk, houtP0, houtP1, hz0, h1, hor] at houtP_req
      have h0 : V outPresW.id = 0#64 := by
        simp only [hnf, Bool.or_false, decide_eq_true_eq] at houtP_req; exact houtP_req
      have hgt : (true && (V outP0.id).getLsbD 0) = true := by
        rw [houtP0, hz0, maskOf_getLsbD_zero]; simp [h0]
      simpa [DW.v, hz0, Dg.zero] using houtV_zero hgt
    exact ⟨hns_eq, hkey_eq, hin_zero_if, hout_zero_if, holdL_q, hnewL_q,
      hm1'.1, hm1'.2, hm2'.1, hm2'.2⟩
  by_cases hipos : i > 0
  · simp only [hipos, ↓reduceIte]
    refine (SemBWP.of_semWP (wp_requireLtW hpp hdk.a)).step ?_
    intro _ n₁ es₁ hl ⟨_, _, hlt⟩
    refine (htail hl).weaken fun _ m _ _ h => ⟨by omega, fun _ => ?_, h.2⟩
    have hlt' := hlt rfl; rwa [hdka_e] at hlt'
  · simp only [hipos, ↓reduceIte]
    exact (htail (Nat.le_refl n)).weaken fun _ m _ _ h => ⟨h.1, fun hi => absurd hi hipos, h.2⟩

/-- `SemBWP` contract for `PortfolioKvLeg.verifyKvRows`. -/
private theorem verifyKvRows_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (slots : Nat) (hslots : slots < 2 ^ 64)
    {input output : List Wire} {zero one activeRows paths : Wire} {initRoot : DW}
    {inBase outBase : Word}
    (hzero : zero.id < n) (hone : one.id < n) (hact : activeRows.id < n)
    (hpaths : paths.id < n) (hinit : initRoot.Lt n)
    (hz0 : V zero.id = 0#64) (h1 : V one.id = 1#64)
    (hatW_lt : ∀ j, (input.getD j zero).id < n)
    (houtW_lt : ∀ j, (output.getD j zero).id < n)
    (hatW_val : ∀ j < rowWords * slots, V (input.getD j zero).id = wordAt mem inBase j)
    (houtW_val : ∀ j < rowWords * slots, V (output.getD j zero).id = wordAt mem outBase j) :
    SemBWP mem sponge CallOk V g true n es
      (verifyKvRows slots input output zero one activeRows paths initRoot)
      (fun post m _ =>
        n ≤ m ∧ post.Lt m ∧
        let nAct := (V activeRows.id).toNat
        ∃ rows : List PortfolioKvRow,
          rows.length = min slots nAct ∧
          (∀ a b, a < b → (ha : a < rows.length) → (hb : b < rows.length) →
            (derivedKey H (rows[a]'ha).ns (rows[a]'ha).rawKey).a.toNat <
            (derivedKey H (rows[b]'hb).ns (rows[b]'hb).rawKey).a.toNat) ∧
          RowsStep64 H Q (initRoot.v V) (post.v V) rows ∧
          (∀ t (ht : t < rows.length),
            let r := rows[t]'ht
            r.ns = wordAt mem inBase (rowWords * t) ∧
            r.ns = wordAt mem outBase (rowWords * t) ∧
            r.rawKey = dgWordAt mem inBase (rowWords * t + 1) ∧
            r.rawKey = dgWordAt mem outBase (rowWords * t + 1) ∧
            r.oldVal = dgWordAt mem inBase (rowWords * t + 5) ∧
            r.oldPresent = decide (wordAt mem inBase (rowWords * t + 9) = 1#64) ∧
            r.newVal = dgWordAt mem outBase (rowWords * t + 5) ∧
            r.newPresent = decide (wordAt mem outBase (rowWords * t + 9) = 1#64))) := by
  unfold verifyKvRows
  bstep ktag hktag
  bstep regionW hregW
  bstep depthW hdepW
  let nAct := (V activeRows.id).toNat
  let IRow : Nat → DW × Wire → Nat → Prop := fun i st k =>
    n ≤ k ∧ st.1.Lt k ∧ st.2.id < k ∧ ktag.id < k ∧ regionW.id < k ∧ depthW.id < k ∧
    ∃ rows : List PortfolioKvRow,
      rows.length = min i nAct ∧
      (∀ (hi : 0 < rows.length), V st.2.id =
        (derivedKey H (rows[rows.length - 1]'(by omega)).ns (rows[rows.length - 1]'(by omega)).rawKey).a) ∧
      (∀ a b, a < b → (ha : a < rows.length) → (hb : b < rows.length) →
        (derivedKey H (rows[a]'ha).ns (rows[a]'ha).rawKey).a.toNat <
        (derivedKey H (rows[b]'hb).ns (rows[b]'hb).rawKey).a.toNat) ∧
      RowsStep64 H Q (initRoot.v V) (st.1.v V) rows ∧
      (∀ t (ht : t < rows.length),
        let r := rows[t]'ht
        r.ns = wordAt mem inBase (rowWords * t) ∧
        r.ns = wordAt mem outBase (rowWords * t) ∧
        r.rawKey = dgWordAt mem inBase (rowWords * t + 1) ∧
        r.rawKey = dgWordAt mem outBase (rowWords * t + 1) ∧
        r.oldVal = dgWordAt mem inBase (rowWords * t + 5) ∧
        r.oldPresent = decide (wordAt mem inBase (rowWords * t + 9) = 1#64) ∧
        r.newVal = dgWordAt mem outBase (rowWords * t + 5) ∧
        r.newPresent = decide (wordAt mem outBase (rowWords * t + 9) = 1#64))
  refine (bwp_forIn_range0 slots (initRoot, zero) _ IRow
    ⟨by omega, hinit.mono (by omega), by omega, by wlt, by wlt, by wlt,
     [], by simp, fun h => absurd h (Nat.not_lt_zero _),
     fun _ _ _ ha => absurd ha (Nat.not_lt_zero _),
     RowsStep64.nil, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩ ?_).step ?_
  · intro i st n₁ es₁ hilt ⟨hn₁, hrt_lt, hpp_lt, hktag_lt, hrg_lt, hdp_lt,
      rows, hrows_len, hprev_eq, hstrict, hchain, hio⟩
    rcases st with ⟨root, prevPath⟩
    dsimp only at hrt_lt hpp_lt hprev_eq hchain ⊢
    bstep iW hiW
    refine (SemBWP.of_semWP (wp_ltW (by wlt) (Nat.lt_of_lt_of_le hact (by omega)))).step ?_
    intro active _ _ hl_act ⟨_, _, _, hact_v⟩
    bstep inactive hinact_v
    bstep p hp
    have hi_nat : (V iW.id).toNat = i := by rw [hiW, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (i < nAct)) := by rw [hact_v, hi_nat]
    refine (bwp_withGuard_tail (Goal := fun o m _ => n₁ ≤ m ∧ o.Lt m ∧
      (i < nAct → o.v V = recAt mem (V p.id))) (by wlt) (fun _ _ _ hn_nx _ =>
      (readD_bwp (by wlt)).weaken fun o m _ _ ⟨_, ho, hv⟩ =>
        ⟨by omega, ho, fun h => hv (by simpa [hact_m, h] : (true && (V active.id).getLsbD 0) = true)⟩)).step ?_
    intro next n_nx _ hl_nx ⟨_, hnx_lt, hnx_v⟩
    have hinK_lt0 : (blockW (fun j => input.getD j zero) (rowWords * i + 1)).Lt n_nx :=
      ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
       Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
    refine (bwp_withGuard_tail (Goal := fun o m _ => n_nx ≤ m ∧ o.Lt m ∧
      (i < nAct →
        o.v V = H (DW.v V ⟨ktag, input.getD (rowWords * i) zero, zero, zero⟩)
          (DW.v V (blockW (fun j => input.getD j zero) (rowWords * i + 1))) ∧
        Q (DW.v V ⟨ktag, input.getD (rowWords * i) zero, zero, zero⟩)
          (DW.v V (blockW (fun j => input.getD j zero) (rowWords * i + 1)))))
      (by wlt) (fun _ _ _ hn_dk _ =>
      (hashD_bwp hs ⟨by omega, Nat.lt_of_lt_of_le (hatW_lt _) (by omega), by omega, by omega⟩
        (hinK_lt0.mono (by omega))).weaken fun o m _ _ ⟨_, ho, hv⟩ =>
        ⟨by omega, ho, fun h => hv (by simpa [hact_m, h] : (true && (V active.id).getLsbD 0) = true)⟩)).step ?_
    intro dKey n_dk _ hl_dk ⟨_, hdk_lt, hdk_v⟩
    have hinNs_e : V (input.getD (rowWords * i) zero).id = wordAt mem inBase (rowWords * i) :=
      hatW_val (rowWords * i) (by omega)
    have houtNs_e : V (output.getD (rowWords * i) zero).id = wordAt mem outBase (rowWords * i) :=
      houtW_val (rowWords * i) (by omega)
    have hinK_e : (blockW (fun j => input.getD j zero) (rowWords * i + 1)).v V =
        dgWordAt mem inBase (rowWords * i + 1) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
    have hinV_e : (blockW (fun j => input.getD j zero) (rowWords * i + 5)).v V =
        dgWordAt mem inBase (rowWords * i + 5) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
    have houtK_e : (blockW (fun j => output.getD j zero) (rowWords * i + 1)).v V =
        dgWordAt mem outBase (rowWords * i + 1) :=
      Dg.ext (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega))
    have houtV_e : (blockW (fun j => output.getD j zero) (rowWords * i + 5)).v V =
        dgWordAt mem outBase (rowWords * i + 5) :=
      Dg.ext (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega))
    have hinP_e : V (input.getD (rowWords * i + 9) zero).id = wordAt mem inBase (rowWords * i + 9) :=
      hatW_val (rowWords * i + 9) (by omega)
    have houtP_e : V (output.getD (rowWords * i + 9) zero).id = wordAt mem outBase (rowWords * i + 9) :=
      houtW_val (rowWords * i + 9) (by omega)
    refine (bwp_whenW_tail (Goal := fun _ m _ => n_dk ≤ m ∧
      (i < nAct →
        let inNs := wordAt mem inBase (rowWords * i)
        let inK := dgWordAt mem inBase (rowWords * i + 1)
        let inV := dgWordAt mem inBase (rowWords * i + 5)
        let inP := decide (wordAt mem inBase (rowWords * i + 9) = 1#64)
        let outNs := wordAt mem outBase (rowWords * i)
        let outK := dgWordAt mem outBase (rowWords * i + 1)
        let outV := dgWordAt mem outBase (rowWords * i + 5)
        let outP := decide (wordAt mem outBase (rowWords * i + 9) = 1#64)
        let sibs := siblingsAt mem (V p.id + 2#64) kvDepth
        (i > 0 → (V prevPath.id).toNat < (derivedKey H inNs inK).a.toNat) ∧
        outNs = inNs ∧ outK = inK ∧
        (inP = false → inV = Dg.zero) ∧ (outP = false → outV = Dg.zero) ∧
        Q ⟨portfolioKeyTag, inNs, 0#64, 0#64⟩ inK ∧
        Q (derivedKey H inNs inK) inV ∧ Q (derivedKey H inNs inK) outV ∧
        PathIn H Q (kvLeaf2 H inNs inK inV inP) (derivedKey H inNs inK).a.toNat sibs ∧
        climbPath H (kvLeaf2 H inNs inK inV inP) (derivedKey H inNs inK).a.toNat sibs = root.v V ∧
        PathIn H Q (kvLeaf2 H inNs inK outV outP) (derivedKey H inNs inK).a.toNat sibs ∧
        climbPath H (kvLeaf2 H inNs inK outV outP) (derivedKey H inNs inK).a.toNat sibs = next.v V))
      (by wlt) (fun g' n_a es_a hn_a _ => by
      by_cases hia : i < nAct
      · have hbit : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hia]
        rw [hbit]
        obtain ⟨hdk_eq_raw, hdk_q_raw⟩ := hdk_v hia
        have hdom_v : dKey.v V = derivedKey H (V (input.getD (rowWords * i) zero).id)
            ((blockW (fun j => input.getD j zero) (rowWords * i + 1)).v V) := by
          rw [hdk_eq_raw]; congr 1; exact Dg.ext hktag rfl hz0 hz0
        have hdom_q : Q ⟨portfolioKeyTag, wordAt mem inBase (rowWords * i), 0#64, 0#64⟩
            (dgWordAt mem inBase (rowWords * i + 1)) := by
          have htD : DW.v V ⟨ktag, input.getD (rowWords * i) zero, zero, zero⟩ =
              ⟨portfolioKeyTag, wordAt mem inBase (rowWords * i), 0#64, 0#64⟩ :=
            Dg.ext hktag hinNs_e hz0 hz0
          rw [← htD, ← hinK_e]; exact hdk_q_raw
        refine (verifyActiveRow_bwp hs hmerkle i
          (Nat.lt_of_lt_of_le (hatW_lt _) (by omega))
          (hinK_lt0.mono (by omega))
          ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
           Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
          (Nat.lt_of_lt_of_le (hatW_lt _) (by omega))
          (Nat.lt_of_lt_of_le (houtW_lt _) (by omega))
          ⟨Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega),
           Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega)⟩
          ⟨Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega),
           Nat.lt_of_lt_of_le (houtW_lt _) (by omega), Nat.lt_of_lt_of_le (houtW_lt _) (by omega)⟩
          (Nat.lt_of_lt_of_le (houtW_lt _) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hrt_lt.mono (by omega)) (hnx_lt.mono (by omega)) (hdk_lt.mono (by omega))
          hz0 h1 hregW hdepW hdom_v).weaken ?_
        intro _ m _ _ ⟨_, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'⟩
        rw [hinNs_e, houtNs_e, hinK_e, hinV_e, houtK_e, houtV_e, hinP_e, houtP_e] at
          h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11'
        exact ⟨by omega, fun _ => ⟨h1', h2', h3', h4', h5', hdom_q, h6', h7', h8', h9', h10', h11'⟩⟩
      · refine (bwp_mono_any _).weaken ?_
        intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hia⟩)).step ?_
    intro _ _ _ hl_ap ⟨_, hActPost⟩
    refine (bwp_whenW_ignore (by wlt)).step ?_
    intro _ _ _ hl_in _
    refine (muxD_bwp (by wlt) (hnx_lt.mono (by omega)) (hrt_lt.mono (by omega))).step ?_
    intro root' _ _ hl_rt' ⟨_, hrt'_lt, hrt'⟩
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (Nat.lt_of_lt_of_le hdk_lt.a (by omega))
      (Nat.lt_of_lt_of_le hpp_lt (by omega)))).step ?_
    intro prevPath' _ _ hl_pp' ⟨_, _, _, hpp'⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, hrt'_lt, by wlt, by omega, by omega, by omega, ?_⟩
    rw [hrt', hpp', hact_m, maskOf_getLsbD_zero]
    by_cases hia : i < nAct
    · rw [decide_eq_true hia, ite_eq_left rfl]
      obtain ⟨hord, hns_eq, hkey_eq, hin_z, hout_z, hdom_q, hold_q, hnew_q, hpo, hco, hpn, hcn⟩ := hActPost hia
      obtain ⟨hdk_eq_raw, _⟩ := hdk_v hia
      have hdka_e : V dKey.a.id = (derivedKey H (wordAt mem inBase (rowWords * i))
          (dgWordAt mem inBase (rowWords * i + 1))).a := by
        have hdom_v : dKey.v V = derivedKey H (wordAt mem inBase (rowWords * i))
            (dgWordAt mem inBase (rowWords * i + 1)) := by
          rw [hdk_eq_raw, hinK_e]; congr 1; exact Dg.ext hktag hinNs_e hz0 hz0
        exact congrArg Dg.a hdom_v
      let newRow : PortfolioKvRow := {
        ns := wordAt mem inBase (rowWords * i)
        rawKey := dgWordAt mem inBase (rowWords * i + 1)
        oldVal := dgWordAt mem inBase (rowWords * i + 5)
        oldPresent := decide (wordAt mem inBase (rowWords * i + 9) = 1#64)
        newVal := dgWordAt mem outBase (rowWords * i + 5)
        newPresent := decide (wordAt mem outBase (rowWords * i + 9) = 1#64)
        sibs := siblingsAt mem (V p.id + 2#64) kvDepth
      }
      have hlen' : (rows ++ [newRow]).length = min (i + 1) nAct := by
        simp [hrows_len]; omega
      refine ⟨rows ++ [newRow], hlen', ?_, ?_,
        rowsStep64_snoc hchain (siblingsAt_length _ _ _) hin_z hout_z hdom_q hold_q hnew_q hpo hco hpn hcn, ?_⟩
      · intro _
        have hlast : (rows ++ [newRow])[(rows ++ [newRow]).length - 1]'(by simp) = newRow := by
          rw [List.getElem_append_right (by simp)]; simp
        rw [hlast]; exact hdka_e
      · intro a b hab ha hb
        have hlen_i : rows.length = i := by omega
        by_cases hbi : b < rows.length
        · have hai : a < rows.length := by omega
          simpa [List.getElem_append_left hai, List.getElem_append_left hbi] using hstrict a b hab hai hbi
        · have hbe : b = i := by simp [List.length_append, hlen_i] at hb; omega
          have hai : a < i := by omega
          have hi_pos : i > 0 := by omega
          have hord_i := hord hi_pos
          have ha_le : (derivedKey H (rows[a]'(by omega)).ns (rows[a]'(by omega)).rawKey).a.toNat ≤
              (derivedKey H (rows[i - 1]'(by omega)).ns (rows[i - 1]'(by omega)).rawKey).a.toNat := by
            by_cases hae : a = i - 1
            · subst hae; exact Nat.le_refl _
            · exact Nat.le_of_lt (hstrict a (i - 1) (by omega) (by omega) (by omega))
          have hpp_v := hprev_eq (by omega)
          have hget_a : (rows ++ [newRow])[a]'ha = rows[a]'(by omega) := List.getElem_append_left (by omega)
          have hget_b : (rows ++ [newRow])[b]'hb = newRow := by
            subst hbe; rw [List.getElem_append_right (by omega)]; simp [hlen_i]
          rw [hget_a, hget_b]; rw [hpp_v] at hord_i; simp only [hlen_i] at hord_i; omega
      · intro t ht
        have hlen_i : rows.length = i := by omega
        by_cases hti : t < rows.length
        · rw [List.getElem_append_left hti]; exact hio t hti
        · have hte : t = i := by simp [List.length_append, hlen_i] at ht; omega
          subst hte; rw [List.getElem_append_right (by omega)]
          simp [hlen_i, newRow, hns_eq, hkey_eq]
    · rw [decide_eq_false hia, ite_eq_right (by decide)]
      refine ⟨rows, by omega, hprev_eq, hstrict, hchain, hio⟩
  · intro stF m _ hl ⟨_, _, hpost_lt, _, _, _, _, rows, hrows_len, _, hstrict, hchain, hio⟩
    rcases stF with ⟨post, _prev⟩
    dsimp only at hpost_lt hchain ⊢
    exact .pure fun _ _ _ => ⟨by omega, hpost_lt, rows, hrows_len, hstrict, hchain, hio⟩

/-- `SemBWP` contract for `PortfolioKvLeg.check`, assuming `CallOk` establishes `merkleId` soundness. -/
private theorem portfolio_check_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64) (asset : UInt64)
    {ptr len : Wire} {input output : List Wire}
    (hn11 : 11 ≤ n)
    (hptr : ptr.id < n) (hlen : len.id < n)
    (hin_len : input.length = rowWords * slots + RvCfgLeg.placeWords)
    (hout_len : output.length = rowWords * slots + 2)
    (hin_lt : ∀ w ∈ input, w.id < n)
    (hout_lt : ∀ w ∈ output, w.id < n)
    (hin_val : ∀ j (hj : j < input.length), V (input[j]'hj).id = wordAt mem (V ptr.id) j)
    {outBase : Word}
    (hout_val : ∀ j (hj : j < output.length), V (output[j]'hj).id = wordAt mem outBase j) :
    SemBWP mem sponge CallOk V g true n es (check slots maxD asset ptr len input output) (fun post m _ =>
      n ≤ m ∧ post.Lt m ∧
      V len.id = w64 (8 * (rowWords * slots + RvCfgLeg.placeWords + 12 + 6 * maxD)) ∧
      let inBase := V ptr.id
      let cash := wordAt mem outBase (rowWords * slots)
      let amount := wordAt mem outBase (rowWords * slots + 1)
      let tx := dgWordAt mem inBase (rowWords * slots)
      let account := dgWordAt mem inBase (rowWords * slots + 6)
      let sufBase := inBase + BitVec.ofNat 64 (5 * slots + 7)
      let caller := dgWordAt mem sufBase 0
      let callArg := wordAt mem sufBase 7
      let txMode := wordAt mem sufBase 8
      ∃ (activeDeltas : List PortfolioDelta) (rows : List PortfolioKvRow),
        1 ≤ rows.length ∧ rows.length ≤ slots ∧
        (∀ i j, i < j → (hi : i < rows.length) → (hj : j < rows.length) →
          (derivedKey H (rows[i]'hi).ns (rows[i]'hi).rawKey).a.toNat <
          (derivedKey H (rows[j]'hj).ns (rows[j]'hj).rawKey).a.toNat) ∧
        RowsStep64 H Q ((dwAt 2).v V) (post.v V) rows ∧
        (∀ x ∈ activeDeltas, x.delta ≠ 0#64 ∧ Small x.delta) ∧
        ((txMode = 0#64 ∧ activeDeltas = [] ∧
          ∃ allKeyWords : List Word,
            allKeyWords.length = 5 * slots ∧
            Q ⟨asset.toBitVec, cash, amount, callArg⟩ (mosaicStateRoot H allKeyWords) ∧
            BundleTxBound H Q tx caller account
              (H ⟨asset.toBitVec, cash, amount, callArg⟩ (mosaicStateRoot H allKeyWords))) ∨
         (txMode = 1#64 ∧ 1 ≤ activeDeltas.length ∧ activeDeltas.length ≤ maxD ∧
          RightsTxBound H Q tx caller account callArg activeDeltas)) ∧
        (∀ i (hi : i < rows.length),
          let r := rows[i]'hi
          r.ns = wordAt mem inBase (rowWords * i) ∧
          r.ns = wordAt mem outBase (rowWords * i) ∧
          r.rawKey = dgWordAt mem inBase (rowWords * i + 1) ∧
          r.rawKey = dgWordAt mem outBase (rowWords * i + 1) ∧
          r.oldVal = dgWordAt mem inBase (rowWords * i + 5) ∧
          r.oldPresent = decide (wordAt mem inBase (rowWords * i + 9) = 1#64) ∧
          r.newVal = dgWordAt mem outBase (rowWords * i + 5) ∧
          r.newPresent = decide (wordAt mem outBase (rowWords * i + 9) = 1#64))) := by
  unfold check
  bstep zero hz0
  bstep one h1
  bstep wantLen hwant
  bstep u_len hlen_eq
  bstep sufPtr hsufPtr
  refine (bwp_readWords_loop (12 + 6 * maxD) (by wlt)).step ?_
  intro suffix n_suf _ hl_suf ⟨_, hsuf_len, hsuf_lt, hsuf_val⟩
  have hsuf_get_lt : ∀ j, (suffix.getD j zero).id < n_suf := by
    intro j; rw [List.getD_eq_getElem?_getD]
    cases h : suffix[j]? with
    | none => omega
    | some x => exact hsuf_lt x (List.mem_of_getElem? h)
  have hsuf_get_val : ∀ j < 12 + 6 * maxD,
      V (suffix.getD j zero).id = wordAt mem (V ptr.id + BitVec.ofNat 64 (5 * slots + 7)) j := by
    intro j hj
    have hj' : j < suffix.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simpa [hsufPtr] using hsuf_val j hj'
  have hatW_lt : ∀ j, (input.getD j zero).id < n_suf := by
    intro j; rw [List.getD_eq_getElem?_getD]
    cases h : input[j]? with
    | none => omega
    | some x => exact Nat.lt_of_lt_of_le (hin_lt x (List.mem_of_getElem? h)) (by omega)
  have houtW_lt : ∀ j, (output.getD j zero).id < n_suf := by
    intro j; rw [List.getD_eq_getElem?_getD]
    cases h : output[j]? with
    | none => omega
    | some x => exact Nat.lt_of_lt_of_le (hout_lt x (List.mem_of_getElem? h)) (by omega)
  have hatW_val : ∀ j < rowWords * slots + RvCfgLeg.placeWords,
      V (input.getD j zero).id = wordAt mem (V ptr.id) j := by
    intro j hj; have hj' : j < input.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact hin_val j hj'
  have houtW_val : ∀ j < rowWords * slots + 2, V (output.getD j zero).id = wordAt mem outBase j := by
    intro j hj; have hj' : j < output.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact hout_val j hj'
  bstep assetW hassetW
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 4) (by omega)) (by wlt))).step ?_
  intro _ _ _ hl_pa ⟨_, _, hpa⟩; replace hpa := hpa rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 5) (by omega))
    (Nat.lt_of_lt_of_le (houtW_lt (rowWords * slots)) (by omega)))).step ?_
  intro _ _ _ hl_pb ⟨_, _, hpb⟩; replace hpb := hpb rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 6) (by omega))
    (Nat.lt_of_lt_of_le (houtW_lt (rowWords * slots + 1)) (by omega)))).step ?_
  intro _ _ _ hl_pc ⟨_, _, hpc⟩; replace hpc := hpc rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 11) (by omega)) (by omega))).step ?_
  intro _ _ _ hl_res ⟨_, _, hres⟩; replace hres := hres rfl
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (hsuf_get_lt 8) (by omega)) (by omega))).step ?_
  intro isBM _ _ hl_bm ⟨_, _, _, hisBM⟩
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (hsuf_get_lt 8) (by omega)) (by omega))).step ?_
  intro isPM _ _ hl_pm ⟨_, _, _, hisPM⟩
  bstep modeOk hmodeOk
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ hl_mrq ⟨_, _, hmode_req⟩; replace hmode_req := hmode_req rfl
  refine (SemBWP.of_semWP (wp_neZeroW (Nat.lt_of_lt_of_le (hsuf_get_lt 10) (by omega)))).step ?_
  intro nzRows _ _ hl_nzr ⟨_, _, _, hnzRows⟩
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ hl_rnz ⟨_, _, hrows_nz⟩; replace hrows_nz := hrows_nz rfl
  bstep slotsW hslotsW
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hsuf_get_lt 10) (by omega)) (by wlt))).step ?_
  intro _ n_preD _ hl_rle ⟨_, _, hrows_le⟩; replace hrows_le := hrows_le rfl
  let sufBase := V ptr.id + BitVec.ofNat 64 (5 * slots + 7)
  let nDel := (V (suffix.getD 9 zero).id).toNat
  let nAct := (V (suffix.getD 10 zero).id).toNat
  let deltaAt : Nat → PortfolioDelta := fun j =>
    ⟨dgWordAt mem sufBase (12 + 6 * j), wordAt mem sufBase (12 + 6 * j + 4),
     wordAt mem sufBase (12 + 6 * j + 5)⟩
  refine (foldDeltas_bwp hs maxD hmaxD (by omega) (Nat.lt_of_lt_of_le (hsuf_get_lt 9) (by omega)) hz0
    (fun j => Nat.lt_of_lt_of_le (hsuf_get_lt j) (by omega)) hsuf_get_val).step ?_
  intro myRights n_mr _ hl_mr ⟨_, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩
  bstep six h6
  bstep pm hpm
  let allKeysW : List Wire := (List.range slots).flatMap fun i =>
    [input.getD (rowWords * i) zero, input.getD (rowWords * i + 1) zero,
     input.getD (rowWords * i + 2) zero, input.getD (rowWords * i + 3) zero,
     input.getD (rowWords * i + 4) zero]
  refine (commit_bwp hs (words := allKeysW) (fun w hw => by
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (hatW_lt _) (by omega))
    (by omega) hz0).step ?_
  intro keysC _ _ hl_kc ⟨_, hkeysC_lt, hkeysC⟩
  have hparams_lt : (blockW (fun j => suffix.getD j zero) 4).Lt _ :=
    ⟨Nat.lt_of_lt_of_le (hsuf_get_lt 4) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 5) (by omega),
     Nat.lt_of_lt_of_le (hsuf_get_lt 6) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 7) (by omega)⟩
  refine (hashD_bwp hs hparams_lt hkeysC_lt).step ?_
  intro action n_act _ hl_act ⟨_, hact_lt, hact_res⟩; replace hact_res := hact_res rfl
  have hcaller_lt : (blockW (fun j => suffix.getD j zero) 0).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hsuf_get_lt 0) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 1) (by omega),
     Nat.lt_of_lt_of_le (hsuf_get_lt 2) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 3) (by omega)⟩
  have htx_lt : (blockW (fun j => input.getD j zero) (rowWords * slots)).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  have haccount_lt : (blockW (fun j => input.getD j zero) (rowWords * slots + 6)).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  have htx_e : (blockW (fun j => input.getD j zero) (rowWords * slots)).v V =
      dgWordAt mem (V ptr.id) (rowWords * slots) :=
    Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
  have hacc_e : (blockW (fun j => input.getD j zero) (rowWords * slots + 6)).v V =
      dgWordAt mem (V ptr.id) (rowWords * slots + 6) :=
    Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
  have hcal_e : (blockW (fun j => suffix.getD j zero) 0).v V = dgWordAt mem sufBase 0 :=
    Dg.ext (hsuf_get_val 0 (by omega)) (hsuf_get_val 1 (by omega))
           (hsuf_get_val 2 (by omega)) (hsuf_get_val 3 (by omega))
  have hmode_cases : V (suffix.getD 8 zero).id = 0#64 ∨ V (suffix.getD 8 zero).id = 1#64 := by
    rw [hmodeOk, hisBM, hisPM, hz0, h1] at hmode_req
    have hor : ∀ a b : Bool, (maskOf a ||| maskOf b).getLsbD 0 = (a || b) := by
      intro a b; cases a <;> cases b <;> rfl
    rw [hor] at hmode_req; simpa using hmode_req
  -- Mode 0 guarded check (`whenW isBundleMode`)
  refine (bwp_whenW_tail (Goal := fun _ m _ => n_act ≤ m ∧
    (V (suffix.getD 8 zero).id = 0#64 →
      nDel = 0 ∧ BundleTxBound H Q
        (dgWordAt mem (V ptr.id) (rowWords * slots))
        (dgWordAt mem sufBase 0)
        (dgWordAt mem (V ptr.id) (rowWords * slots + 6))
        (action.v V))) (by omega) (fun _ _ _ hn_b _ => by
    by_cases hbm : V (suffix.getD 8 zero).id = 0#64
    · have hbit : (true && (V isBM.id).getLsbD 0) = true := by
        rw [hisBM, hz0, maskOf_getLsbD_zero]; simp [hbm]
      rw [hbit]
      refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 9) (by omega)) (by omega))).step ?_
      intro _ _ _ hl_nd0 ⟨_, _, hnd0⟩; replace hnd0 := hnd0 rfl
      refine (checkBundleTx_bwp hs (z := ⟨zero, zero, zero, zero⟩) (by omega)
        (htx_lt.mono (by omega)) (hcaller_lt.mono (by omega)) (haccount_lt.mono (by omega))
        (hact_lt.mono (by omega)) ⟨by omega, by omega, by omega, by omega⟩ (Dg.ext hz0 hz0 hz0 hz0)).weaken ?_
      intro _ m _ _ ⟨_, hbt⟩
      rw [htx_e, hacc_e, hcal_e] at hbt
      refine ⟨by omega, fun _ => ⟨?_, hbt⟩⟩
      simpa [nDel, hz0] using congrArg BitVec.toNat hnd0
    · refine (bwp_mono_any _).weaken ?_
      intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hbm⟩)).step ?_
  intro _ n_afterB _ hl_aB ⟨_, hBundlePost⟩
  -- Mode 1 guarded check (`whenW isPortMode`)
  refine (bwp_whenW_tail (Goal := fun _ m _ => n_afterB ≤ m ∧
    (V (suffix.getD 8 zero).id = 1#64 →
      1 ≤ nDel ∧ nDel ≤ maxD ∧
      RightsTxBound H Q
        (dgWordAt mem (V ptr.id) (rowWords * slots))
        (dgWordAt mem sufBase 0)
        (dgWordAt mem (V ptr.id) (rowWords * slots + 6))
        (wordAt mem sufBase 7)
        ((List.range (min maxD nDel)).map deltaAt))) (by omega) (fun _ _ _ hn_p _ => by
    by_cases hpm1 : V (suffix.getD 8 zero).id = 1#64
    · have hbit : (true && (V isPM.id).getLsbD 0) = true := by
        rw [hisPM, h1, maskOf_getLsbD_zero]; simp [hpm1]
      rw [hbit]
      refine (SemBWP.of_semWP (wp_neZeroW (Nat.lt_of_lt_of_le (hsuf_get_lt 9) (by omega)))).step ?_
      intro nzD _ _ hl_nzd ⟨_, _, _, hnzD⟩
      refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
      intro _ _ _ hl_ndn ⟨_, _, hnd_nz⟩; replace hnd_nz := hnd_nz rfl
      bstep maxDW hmaxDW
      refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hsuf_get_lt 9) (by omega)) (by wlt))).step ?_
      intro _ _ _ hl_ndl ⟨_, _, hnd_le⟩; replace hnd_le := hnd_le rfl
      refine (checkRightsTx_bwp hs (z := ⟨zero, zero, zero, zero⟩) (by omega)
        (htx_lt.mono (by omega)) (hcaller_lt.mono (by omega)) (haccount_lt.mono (by omega))
        (hmr_lt.mono (by omega)) ⟨by omega, by omega, by omega, by omega⟩
        (Nat.lt_of_lt_of_le (hsuf_get_lt 7) (by omega))
        (Dg.ext hz0 hz0 hz0 hz0) hmr_eq hmr_in).weaken ?_
      intro _ m _ _ ⟨_, hrt⟩
      have harg_e : V (suffix.getD 7 zero).id = wordAt mem sufBase 7 := hsuf_get_val 7 (by omega)
      rw [htx_e, hacc_e, hcal_e, harg_e] at hrt
      have hnd_pos : 1 ≤ nDel := by
        rw [hnzD, maskOf_getLsbD_zero] at hnd_nz
        have hnz : V (suffix.getD 9 zero).id ≠ 0#64 := by simpa using hnd_nz
        have : nDel ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa [nDel] using h0))
        omega
      have hnd_le' : nDel ≤ maxD := by
        rw [hmaxDW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxD] at hnd_le
        exact hnd_le
      exact ⟨by omega, fun _ => ⟨hnd_pos, hnd_le', hrt⟩⟩
    · refine (bwp_mono_any _).weaken ?_
      intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hpm1⟩)).step ?_
  intro _ n_afterP _ hl_aP ⟨_, hPortPost⟩
  -- Depth-64 sparse Merkle KV rows verification
  refine (verifyKvRows_bwp hs hmerkle slots hslots (inBase := V ptr.id) (outBase := outBase)
    (by omega) (by omega) (Nat.lt_of_lt_of_le (hsuf_get_lt 10) (by omega))
    (by omega) ⟨by omega, by omega, by omega, by omega⟩ hz0 h1
    (fun j => Nat.lt_of_lt_of_le (hatW_lt j) (by omega))
    (fun j => Nat.lt_of_lt_of_le (houtW_lt j) (by omega))
    (fun j hj => hatW_val j (by omega))
    (fun j hj => houtW_val j (by omega))).weaken ?_
  intro post m _ _ ⟨_, hpost_lt, rows, hrows_len, hstrict, hchain, hio⟩
  refine ⟨by omega, hpost_lt, hlen_eq.trans hwant, ?_⟩
  have hnAct_pos : 1 ≤ nAct := by
    rw [hnzRows, maskOf_getLsbD_zero] at hrows_nz
    have hnz : V (suffix.getD 10 zero).id ≠ 0#64 := by simpa using hrows_nz
    have : nAct ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa [nAct] using h0))
    omega
  have hnAct_le : nAct ≤ slots := by
    rw [hslotsW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslots] at hrows_le
    exact hrows_le
  have hmin_sl : min slots nAct = nAct := by omega
  rw [hmin_sl] at hrows_len
  refine ⟨(List.range (min maxD nDel)).map deltaAt, rows, by omega, by omega, hstrict, hchain, hmr_sm, ?_, hio⟩
  rcases hmode_cases with h0 | h1'
  · left
    obtain ⟨hnd0, hbt⟩ := hBundlePost h0
    have hpa_e : V (suffix.getD 4 zero).id = asset.toBitVec := hpa.trans hassetW
    have hpb_e : V (suffix.getD 5 zero).id = wordAt mem outBase (rowWords * slots) :=
      hpb.trans (houtW_val (rowWords * slots) (by omega))
    have hpc_e : V (suffix.getD 6 zero).id = wordAt mem outBase (rowWords * slots + 1) :=
      hpc.trans (houtW_val (rowWords * slots + 1) (by omega))
    have hpd_e : V (suffix.getD 7 zero).id = wordAt mem sufBase 7 := hsuf_get_val 7 (by omega)
    have hparams_e : (blockW (fun j => suffix.getD j zero) 4).v V =
        ⟨asset.toBitVec, wordAt mem outBase (rowWords * slots),
         wordAt mem outBase (rowWords * slots + 1), wordAt mem sufBase 7⟩ :=
      Dg.ext hpa_e hpb_e hpc_e hpd_e
    have hact_eq : action.v V = H ⟨asset.toBitVec, wordAt mem outBase (rowWords * slots),
        wordAt mem outBase (rowWords * slots + 1), wordAt mem sufBase 7⟩
        (mosaicStateRoot H (allKeysW.map fun x => V x.id)) := by
      rw [hact_res.1, hparams_e, hkeysC]
    have hact_q : Q ⟨asset.toBitVec, wordAt mem outBase (rowWords * slots),
        wordAt mem outBase (rowWords * slots + 1), wordAt mem sufBase 7⟩
        (mosaicStateRoot H (allKeysW.map fun x => V x.id)) := by
      rw [← hparams_e, ← hkeysC]; exact hact_res.2
    rw [hact_eq] at hbt
    have hmode_e : wordAt mem sufBase 8 = 0#64 := (hsuf_get_val 8 (by omega)).symm.trans h0
    refine ⟨hmode_e, by simp [hnd0], allKeysW.map (fun x => V x.id), ?_, hact_q, hbt⟩
    simp [allKeysW, List.length_flatMap]
  · right
    obtain ⟨hnd_pos, hnd_le, hrt⟩ := hPortPost h1'
    have hmode_e : wordAt mem sufBase 8 = 1#64 := (hsuf_get_val 8 (by omega)).symm.trans h1'
    have hmin_d : min maxD nDel = nDel := by omega
    refine ⟨hmode_e, by simp [hmin_d]; exact hnd_pos, by simp [hmin_d]; exact hnd_le, hrt⟩

/-- `SemBWP` proof of `RvCfgLeg.entryProg` instantiated with `PortfolioKvLeg.check`. -/
private theorem entryProg_portfolio_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (pk : ParsedKey) (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64) (asset : UInt64) :
    SemBWP mem sponge CallOk V ⟨10⟩ true 11 es
      (entryProg pk (rowWords * slots) (some asset) (some (check slots maxD asset)))
      (fun ret _ _ => PortfolioKvLegRun H Q mem pk slots maxD asset ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id)) := by
  unfold entryProg
  bstep zero hz0; bstep one h1
  bstep p0 hp0; bstep p8 hp8; bstep p16 hp16; bstep p24 hp24
  refine (sameD_bwp (x := dwAt 6) (y := ⟨p0, p8, p16, p24⟩) (by dlt) (by dlt)).step ?_
  intro _ _ _ hl_trm ⟨_, hterms⟩
  bstep c0 hc0; bstep f0 hf0; bstep c1 hc1; bstep f1 hf1; bstep c2 hc2; bstep f2 hf2
  bstep c3 hc3; bstep f3 hf3; bstep c4 hc4; bstep f4 hf4; bstep c5 hc5; bstep f5 hf5
  bstep nzF hnzF; bstep u_nzF _
  bstep minIn hminIn
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro leIn _ _ hl_leIn ⟨_, _, _, _⟩
  bstep u_leIn _
  bstep exOut hexOut; bstep u_exOut houtLen_eq
  refine (bwp_readWords_loop (rowWords * slots + RvCfgLeg.placeWords) (by wlt)).step ?_
  intro inHead _ _ hl_inH ⟨_, hin_len, hin_lt, hin_val⟩
  dsimp only [Option.isNone, Bool.false_eq_true, ↓reduceIte]
  refine (bwp_readWords_loop (rowWords * slots + 2) (by omega)).step ?_
  intro outHead _ _ hl_outH ⟨_, hout_len, hout_lt, hout_val⟩
  refine (portfolio_check_bwp hs hmerkle slots maxD hslots hmaxD asset (by omega) (by omega) (by omega)
    hin_len hout_len (fun w hw => Nat.lt_of_lt_of_le (hin_lt w hw) (by omega)) hout_lt
    hin_val hout_val).step ?_
  intro postRoot _ _ hl_chk ⟨_, hpost_lt, hinLen_eq, activeDeltas, rows,
    hr_pos, hr_le, hstrict, hchain, hdel_sm, hmode, hio⟩
  bstep hasOps hhasOps
  refine (bwp_whenW_ignore (by wlt)).step ?_
  intro _ _ _ hl_ho _
  bstep w0p _
  dsimp only
  refine (bwp_mono_any (forIn ([0:20] : Std.Legacy.Range) (#[] : Array Wire) _)).step ?_
  intro w0 _ _ hl_m1 _
  refine (bwp_mono_any (forIn ([0:39] : Std.Legacy.Range) PUnit.unit _)).step ?_
  intro _ _ _ hl_m2 _
  bstep flId _
  refine (bwp_mono_any (callW flId zero f0.1 [f0.2, f1.1, f1.2, f3.1, f3.2, f4.1, f4.2])).step ?_
  intro _ _ _ hl_m3 _
  dsimp only
  let place := inHead.drop (rowWords * slots)
  let cashW := (outHead.drop (rowWords * slots)).getD 0 zero
  let amountW := (outHead.drop (rowWords * slots)).getD 1 zero
  have hcash_lt : cashW.id < _ := by
    change ((outHead.drop (rowWords * slots)).getD 0 zero).id < _
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_lt_of_le (hout_lt _ (List.getElem_mem _)) (by omega)
  have hamt_lt : amountW.id < _ := by
    change ((outHead.drop (rowWords * slots)).getD 1 zero).id < _
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_lt_of_le (hout_lt _ (List.getElem_mem _)) (by omega)
  refine (smallM_bwp hcash_lt).step ?_
  intro _ _ _ hl_csm ⟨_, hcash_sm⟩
  refine (smallM_bwp (Nat.lt_of_lt_of_le hamt_lt (by omega))).step ?_
  intro _ n_sm _ hl_asm ⟨_, hamt_sm⟩
  have hpack : ∀ {n_p : Nat} {es_p : ESt}, n_sm ≤ n_p → (asset = 0 → V amountW.id = 0#64) →
      SemBWP mem sponge CallOk V ⟨10⟩ true n_p es_p (packOuts postRoot ([zero, cashW, amountW] ++ place) zero)
        (fun ret _ _ => PortfolioKvLegRun H Q mem pk slots maxD asset ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id)) := by
    intro n_p es_p hnp hnat0
    refine (packOuts_bwp (hpost_lt.mono (by omega)) (fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | hpl
      · omega
      · exact Nat.lt_of_lt_of_le hcash_lt (by omega)
      · exact Nat.lt_of_lt_of_le hamt_lt (by omega)
      · exact Nat.lt_of_lt_of_le (hin_lt w (List.mem_of_mem_drop hpl)) (by omega)) (by omega)).weaken ?_
    intro ret _ _ _ ⟨_, _, hpost_rec, hspine⟩
    have hf3_eq : V f3.1.id = (mem 3#64).1 ∧ V f3.2.id = (mem 3#64).2 := by
      simpa only [W.toConsPtr, hc3] using hf3
    have hf4_eq : V f4.1.id = (mem 4#64).1 ∧ V f4.2.id = (mem 4#64).2 := by
      simpa only [W.toConsPtr, hc4] using hf4
    have hcash_eq : V cashW.id = wordAt mem (mem 4#64).2 (rowWords * slots) := by
      change V ((outHead.drop (rowWords * slots)).getD 0 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (rowWords * slots) (by omega)
    have hamt_eq : V amountW.id = wordAt mem (mem 4#64).2 (rowWords * slots + 1) := by
      change V ((outHead.drop (rowWords * slots)).getD 1 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (rowWords * slots + 1) (by omega)
    have hplace_len : ([zero, cashW, amountW] ++ place).length = 17 := by simp [place, hin_len]
    rw [hplace_len] at hspine
    have hplace_map : place.map (fun x => V x.id) =
        (dgWordAt mem (mem 3#64).2 (rowWords * slots)).words ++
        [wordAt mem (mem 3#64).2 (rowWords * slots + 4), wordAt mem (mem 3#64).2 (rowWords * slots + 5)] ++
        (dgWordAt mem (mem 3#64).2 (rowWords * slots + 6)).words ++
        (dgWordAt mem (mem 3#64).2 (rowWords * slots + 10)).words := by
      have hidx : ∀ k (hk : k < 14),
          (place.map (fun x => V x.id))[k]'(by simp [place, hin_len]; omega) =
            wordAt mem (mem 3#64).2 (rowWords * slots + k) := by
        intro k hk; simp only [List.getElem_map, place, List.getElem_drop]
        simpa [hf3_eq.2] using hin_val (rowWords * slots + k) (by omega)
      apply List.ext_getElem
      · simp [place, hin_len, Dg.words]
      · intro k hk1 _
        have hk14 : k < 14 := by simp [place, hin_len] at hk1; exact hk1
        rw [hidx k hk14]
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
               k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dgWordAt, Dg.words, Nat.add_assoc]
    rw [hf3_eq.2, hf4_eq.2] at hmode hio
    let sufB := (mem 3#64).2 + BitVec.ofNat 64 (5 * slots + 7)
    refine ⟨{
      post := postRoot.v V
      cash := wordAt mem (mem 4#64).2 (rowWords * slots)
      amount := wordAt mem (mem 4#64).2 (rowWords * slots + 1)
      tx := dgWordAt mem (mem 3#64).2 (rowWords * slots)
      nonce := wordAt mem (mem 3#64).2 (rowWords * slots + 4)
      slot := wordAt mem (mem 3#64).2 (rowWords * slots + 5)
      account := dgWordAt mem (mem 3#64).2 (rowWords * slots + 6)
      inst := dgWordAt mem (mem 3#64).2 (rowWords * slots + 10)
      caller := dgWordAt mem sufB 0
      callArg := wordAt mem sufB 7
      txMode := wordAt mem sufB 8
      activeDeltas := activeDeltas
      rows := rows
    }, {
      terms_eq := by simpa [DW.v, hp0, hp8, hp16, hp24, vkOf] using hterms rfl
      post_eq := hpost_rec
      cash_small := by rw [← hcash_eq]; exact hcash_sm rfl
      amount_small := by rw [← hamt_eq]; exact hamt_sm rfl
      native_zero := fun ha0 => by rw [← hamt_eq]; exact hnat0 ha0
      outs_eq := by
        rw [hspine]
        simp only [List.cons_append, List.nil_append, List.map_cons, hz0, hcash_eq, hamt_eq, hplace_map]
      rows_pos := hr_pos
      rows_le := hr_le
      keys_strict := hstrict
      rows_chain := hchain
      deltas_small := hdel_sm
      mode_bound := hmode
      inLen_eq := by rw [← hf3_eq.1]; exact hinLen_eq
      outLen_eq := by rw [← hf4_eq.1]; simpa [hexOut, w64] using houtLen_eq
      rows_match_io := hio
    }⟩
  by_cases ha0 : asset = 0
  · have hbeq : (asset == 0) = true := beq_iff_eq.mpr ha0
    simp only [hbeq, ↓reduceIte]
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hamt_lt (by omega)) (by omega))).step ?_
    intro _ _ _ hl_eq0 ⟨_, _, heq⟩
    exact hpack (by omega) (fun _ => (heq rfl).trans hz0)
  · have hbeq : (asset == 0) = false := beq_eq_false_iff_ne.mpr ha0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hpack (by omega) (fun h => absurd h ha0)

private theorem buildBook_src_unique_named (pk : ParsedKey) (states : Nat) (asset : Option UInt64)
    (chk : Option RvCfgLeg.StateCheck) (bn : Option String) (id : Nat) (hid : id < 6) {src : SemSrc}
    (hsrc : src ∈ (buildBook pk states asset chk bn).srcs)
    (hreg : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 id) :
    src = (buildBook pk states asset chk bn).srcs[id]'(by simp [buildBook]; omega) := by
  have hrid : ∀ (k : Nat) (nm : String) (c nc : Nat) (p : SemM (W .u64)),
      (SemM.regionC k nm c nc p).regionId = k :=
    fun k nm c nc p => by rw [(semRegionC_no_slots k nm c nc p).1]
  have hid_eq : ∀ k < 6, BitVec.ofNat 64 k = BitVec.ofNat 64 id → k = id := by
    intro k hk h; have e := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at e; omega
  simp only [buildBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : 0 = id := hid_eq 0 (by decide) (by simpa [hrid, entryId] using hreg); subst h; rfl
  · have h : 1 = id := hid_eq 1 (by decide) (by simpa [hrid, RvCfgLeg.frameLoopId] using hreg); subst h; rfl
  · have h : 2 = id := hid_eq 2 (by decide) (by simpa [hrid, RvCfgLeg.memPermId] using hreg); subst h; rfl
  · have h : 3 = id := hid_eq 3 (by decide) (by simpa [hrid, RvCfgLeg.memSortedId] using hreg); subst h; rfl
  · have h : 4 = id := hid_eq 4 (by decide) (by simpa [hrid, merkleId] using hreg); subst h; rfl
  · have h : 5 = id := hid_eq 5 (by decide) (by simpa [hrid, RvCfgLeg.rstepId] using hreg); subst h; rfl

/-- Region `4` (`RvCfgLeg.merkleProg`) soundness for `buildBook` with any `bookName`. -/
theorem portfolio_merkle_sound (hs : IsComp H Q sponge) (pk : ParsedKey) (slots maxD : Nat) (asset : UInt64) :
    ∀ (d : Nat) (r : SRec),
      BookSem (portfolioKvBook pk slots maxD asset) mem sponge r →
      r.region = BitVec.ofNat 64 merkleId →
      r.status = 0#64 →
      r.arg1.toNat = d →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 d) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 d) =
        dgAt r.carry 5 := by
  -- Notice `portfolioKvBook` differs from `buildBook pk (rowWords * slots) (some asset) (some (check slots maxD asset)) none`
  -- ONLY in the `SemBook.name` metadata string; `BookSem` depends strictly on `.srcs`, which are definitionally identical!
  intro d r hrun hreg hst hd
  have hsrcs : (portfolioKvBook pk slots maxD asset).srcs =
      (buildBook pk (rowWords * slots) (some asset) (some (check slots maxD asset)) none).srcs := rfl
  have hrun' : BookSem (buildBook pk (rowWords * slots) (some asset) (some (check slots maxD asset)) none) mem sponge r := by
    clear hreg hst hd
    induction hrun with
    | mk _ calls hruns hcalls ih =>
      obtain ⟨src, hsrc, rest⟩ := hruns
      exact .mk _ calls ⟨src, hsrcs ▸ hsrc, rest⟩ (fun c hc => ih c hc)
  exact rvcfg_merkle_sound hs pk (rowWords * slots) (some asset) (some (check slots maxD asset)) d r hrun' hreg hst hd

/-- **Whole-book soundness of `ssq_rvcfg_portfolio_kv_leg_v1`**: an accepted entry run (`region = 0`,
`status = 0`) establishes `PortfolioKvLegRun`. -/
theorem portfolioKvBook_sound (hs : IsComp H Q sponge) (pk : ParsedKey) (slots maxD : Nat)
    (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64) (asset : UInt64)
    (s : SRec) (run : BookSem (portfolioKvBook pk slots maxD asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64) :
    PortfolioKvLegRun H Q mem pk slots maxD asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hsrc' := buildBook_src_unique_named pk (rowWords * slots) (some asset)
      (some (check slots maxD asset)) (some bookName) entryId (by decide) hsrc (hid.trans hreg)
    change src = SemM.regionC entryId "rvcfg_entry" 1 8
      (entryProg pk (rowWords * slots) (some asset) (some (check slots maxD asset))) at hsrc'
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entryId "rvcfg_entry" 1 8
        (entryProg pk (rowWords * slots) (some asset) (some (check slots maxD asset))))
        s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem (portfolioKvBook pk slots maxD asset) mem sponge) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc =>
        hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have hmerkle : ∀ r, BookSem (portfolioKvBook pk slots maxD asset) mem sponge r →
        r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
        PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
        climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
          dgAt r.carry 5 :=
      fun r hr hm hst => portfolio_merkle_sound hs pk slots maxD asset r.arg1.toNat r hr hm hst rfl
    have key := meets_of_bwp
      (P := fun _ _ cs ret => PortfolioKvLegRun H Q mem pk slots maxD asset (dgAt cs 0) (dgAt cs 4) ret)
      entryId "rvcfg_entry" 1 8
      (entryProg pk (rowWords * slots) (some asset) (some (check slots maxD asset)))
      (fun _ _ cs _ V _ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 :=
          Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have htrm : (dwAt 6).v V = dgAt cs 4 :=
          Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        rw [← hpre, ← htrm]
        exact entryProg_portfolio_bwp hs hmerkle pk slots maxD hslots hmaxD asset)
      s.arg0 s.arg1 s.fuelIn s.carry rs hclen (hstatus.trans hok) hlog
    rwa [← hret]

/-- **End-to-end depth-64 sparse store update & frame corollary** of `portfolioKvBook_sound`. -/
theorem portfolioKvBook_updates_store (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (pk : ParsedKey) (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64)
    (asset : UInt64) (s : SRec)
    (run : BookSem (portfolioKvBook pk slots maxD asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64)
    {f : Nat → Dg} (ht : TreeIn H Q 64 f) (hpre : dgAt s.carry 0 = treeRoot H 64 f) :
    ∃ d : PortfolioKvLegData,
      PortfolioKvLegValid H Q mem pk slots maxD asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret d ∧
      (∀ i (hi : i < d.rows.length),
        kvLeaf2 H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey (d.rows[i]'hi).oldVal (d.rows[i]'hi).oldPresent =
          f (derivedKey H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey).a.toNat) ∧
      d.post = treeRoot H 64 (applyRows64 H f d.rows) ∧
      TreeIn H Q 64 (applyRows64 H f d.rows) ∧
      (∀ i (hi : i < d.rows.length),
        applyRows64 H f d.rows (derivedKey H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey).a.toNat =
          kvLeaf2 H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey (d.rows[i]'hi).newVal (d.rows[i]'hi).newPresent) ∧
      (∀ k, (∀ row ∈ d.rows, (derivedKey H row.ns row.rawKey).a.toNat ≠ k) → applyRows64 H f d.rows k = f k) := by
  obtain ⟨d, hd⟩ := portfolioKvBook_sound hs pk slots maxD hslots hmaxD asset s run hreg hok
  exact ⟨d, hd, rowsStep64_updates nb ht hpre hd.keys_strict hd.rows_chain⟩

/-- **Book-level 256-bit key & namespace isolation**: no accepted run of
`ssq_rvcfg_portfolio_kv_leg_v1` can open or overwrite a slot occupied (`present = true`, even with
`v = Dg.zero`) by another `(otherNs, otherKey)`. -/
theorem portfolioKvBook_distinct_keys_isolated (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (pk : ParsedKey) (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64)
    (asset : UInt64) (s : SRec)
    (run : BookSem (portfolioKvBook pk slots maxD asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64)
    {f : Nat → Dg} (ht : TreeIn H Q 64 f) (hpre : dgAt s.carry 0 = treeRoot H 64 f) :
    ∃ d : PortfolioKvLegData,
      PortfolioKvLegValid H Q mem pk slots maxD asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret d ∧
      ∀ (i : Nat) (hi : i < d.rows.length) (otherNs : Word) (otherKey v : Dg),
        (otherNs, otherKey) ≠ ((d.rows[i]'hi).ns, (d.rows[i]'hi).rawKey) →
        Q ⟨portfolioKeyTag, otherNs, 0#64, 0#64⟩ otherKey →
        Q (derivedKey H otherNs otherKey) v →
        f (derivedKey H (d.rows[i]'hi).ns (d.rows[i]'hi).rawKey).a.toNat ≠ kvLeaf2 H otherNs otherKey v true := by
  obtain ⟨d, hd⟩ := portfolioKvBook_sound hs pk slots maxD hslots hmaxD asset s run hreg hok
  exact ⟨d, hd, fun i hi otherNs otherKey v hne hq1 hq2 hocc =>
    rowsStep64_distinct_keys_isolated nb ht hpre hd.keys_strict hd.rows_chain i hi hne hq1 hq2 hocc⟩

/-- **Book-level multi-asset settlement composition**: any accepted Mode-1 (`txMode = 1`) run of
`ssq_rvcfg_portfolio_kv_leg_v1` paired with `Book.Rights` on the same transaction guarantees that
the guest's `activeDeltas` match the settled multi-asset `OwingPort` movements bit-for-bit and
every asset conserves to zero. -/
theorem portfolioKvBook_composes_with_rightsBook {P : Permutation}
    (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (pk : ParsedKey) (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64)
    (asset : UInt64) (s : SRec)
    (run : BookSem (portfolioKvBook pk slots maxD asset) mem sponge s)
    (hreg : s.region = BitVec.ofNat 64 entryId) (hok : s.status = 0#64)
    {os : List RightOwner} {rs : List Row} :
    ∃ d : PortfolioKvLegData,
      PortfolioKvLegValid H Q mem pk slots maxD asset (dgAt s.carry 0) (dgAt s.carry 4) s.ret d ∧
      (d.txMode = 1#64 → Rights H Q P d.tx d.inst d.slot os rs →
        ∃ (myIdx callerIdx : Nat) (hmy : myIdx < os.length) (hcal : callerIdx < os.length),
          callerIdx ≠ myIdx ∧
          (os[myIdx]'hmy).key = d.account ∧
          (os[callerIdx]'hcal).key = d.caller ∧
          deltaBlocks d.activeDeltas = rightsOf (BitVec.ofNat 64 myIdx) rs ∧
          ∀ home kind, sumOf home kind rs = 0) := by
  obtain ⟨d, hd⟩ := portfolioKvBook_sound hs pk slots maxD hslots hmaxD asset s run hreg hok
  refine ⟨d, hd, fun hmode hrights => ?_⟩
  rcases hd.mode_bound with ⟨h0, _⟩ | ⟨_, _, _, hrt⟩
  · exact absurd (h0.symm.trans hmode) (by decide)
  · obtain ⟨myIdx, callerIdx, hmy, hcal, hne, hacc, hcalK, hdel, hsum, _⟩ :=
      rightsTxBound_agrees_with_rightsBook nb hrt hrights
    exact ⟨myIdx, callerIdx, hmy, hcal, hne, hacc, hcalK, hdel, hsum⟩

end PortfolioBwp

#assert_std_axioms rowsStep64_updates rowsStep64_distinct_keys_isolated
  rightsTxBound_agrees_with_rightsBook portfolio_merkle_sound
  portfolioKvBook_sound portfolioKvBook_updates_store
  portfolioKvBook_distinct_keys_isolated portfolioKvBook_composes_with_rightsBook

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg
