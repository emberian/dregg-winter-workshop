-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPortfolioKvLeg
import PanZk.Zkvm.SolanaSquaredKvLegSound
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound

/-!
# What the portfolio KV book establishes

The rows, the two transaction bindings and the bearer deltas of an accepted run of `ssq_rvcfg_portfolio_kv_leg_v1`
as data, with the consequences that need no program: the store after the rows, the isolation of full keys, and the
agreement of a contract's deltas with the signed rights transaction (`rightsTxBound_agrees_with_rightsBook`).
`SolanaSquaredPortfolioKvLegSound` proves that an accepted run establishes them.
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
  rvcfg_merkle_sound equal equal_bwp chainIn_append bwp_mono_any bwp_whenW_ignore bwp_forIn_range0
  bwp_forIn_list array_push_one bwp_readWords_loop commit_bwp packOuts_bwp)
open PanZk.Zkvm.FrozenProgram (txOf TxOfIn)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## Concrete specification definitions -/

/-- The exact 6-region `SemBook` emitted by `--rvcfg-portfolio-kv-leg`. -/
abbrev portfolioKvBook (pk : ParsedKey) (slots deltas : Nat) (asset : UInt64) : SemBook :=
  buildBook pk (10 * slots) (some asset) (some (check slots deltas asset)) (some bookName)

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

theorem deltaBlocks_append (a b : List PortfolioDelta) :
    deltaBlocks (a ++ b) = deltaBlocks a ++ deltaBlocks b := by
  simp [deltaBlocks]

theorem deltaBlocks_singleton (d : PortfolioDelta) :
    deltaBlocks [d] = [d.home, ⟨d.kind, d.delta, 0#64, 0#64⟩] := by
  simp [deltaBlocks]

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

/-- The `(ns, rawKey)` words of all `slots` rows at `base`, five a row, as a bundle call's action commits to them.
The program also requires the rows past the active ones to be zero; the contracts here do not state it. -/
def keyWordsAt (mem : Heap) (base : Word) (slots : Nat) : List Word :=
  (List.range slots).flatMap fun i =>
    [wordAt mem base (10 * i), wordAt mem base (10 * i + 1), wordAt mem base (10 * i + 2),
     wordAt mem base (10 * i + 3), wordAt mem base (10 * i + 4)]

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
      Q ⟨asset.toBitVec, d.cash, d.amount, d.callArg⟩ (mosaicStateRoot H (keyWordsAt mem (mem 3#64).2 slots)) ∧
      BundleTxBound H Q d.tx d.caller d.account
        (H ⟨asset.toBitVec, d.cash, d.amount, d.callArg⟩
          (mosaicStateRoot H (keyWordsAt mem (mem 3#64).2 slots)))) ∨
    (d.txMode = 1#64 ∧ 1 ≤ d.activeDeltas.length ∧ d.activeDeltas.length ≤ maxD ∧
      RightsTxBound H Q d.tx d.caller d.account d.callArg d.activeDeltas)
  inLen_eq : (mem 3#64).1 = w64 (8 * (10 * slots + 14 + 12 + 6 * maxD))
  outLen_eq : (mem 4#64).1 = w64 (8 * (10 * slots + 2))
  rows_match_io : ∀ i (hi : i < d.rows.length),
    let inPtr := (mem 3#64).2
    let outPtr := (mem 4#64).2
    let r := d.rows[i]'hi
    r.ns = wordAt mem inPtr (10 * i) ∧
    r.ns = wordAt mem outPtr (10 * i) ∧
    r.rawKey = dgWordAt mem inPtr (10 * i + 1) ∧
    r.rawKey = dgWordAt mem outPtr (10 * i + 1) ∧
    r.oldVal = dgWordAt mem inPtr (10 * i + 5) ∧
    r.oldPresent = decide (wordAt mem inPtr (10 * i + 9) = 1#64) ∧
    r.newVal = dgWordAt mem outPtr (10 * i + 5) ∧
    r.newPresent = decide (wordAt mem outPtr (10 * i + 9) = 1#64)

/-- A run in portfolio mode (`txMode = 1`) binds its transaction, caller, account and deltas as a `RightsTx`. -/
theorem PortfolioKvLegValid.rights_bound {H : Comp} {Q : Asked} {mem : Heap} {pk : ParsedKey}
    {slots maxD : Nat} {asset : UInt64} {pre terms : Dg} {ret : Word} {d : PortfolioKvLegData}
    (h : PortfolioKvLegValid H Q mem pk slots maxD asset pre terms ret d) (mode : d.txMode = 1#64) :
    RightsTxBound H Q d.tx d.caller d.account d.callArg d.activeDeltas := by
  rcases h.mode_bound with ⟨h0, _⟩ | ⟨_, _, _, hrt⟩
  · exact absurd (h0.symm.trans mode) (by decide)
  · exact hrt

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

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg
