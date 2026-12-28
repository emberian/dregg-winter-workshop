-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPortfolioKvLegTx
import PanZk.Zkvm.SolanaSquaredPortfolioKvLegRows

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
  rvcfg_merkle_sound equal equal_bwp chainIn_append bwp_mono_any bwp_whenW_ignore bwp_forIn_range0
  bwp_forIn_list array_push_one bwp_readWords_loop commit_bwp packOuts_bwp)
open PanZk.Zkvm.FrozenProgram (txOf TxOfIn)

set_option autoImplicit false
set_option maxHeartbeats 1200000

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem flatMap_congr_range {α : Type} {k : Nat} {f h : Nat → List α}
    (e : ∀ i < k, f i = h i) : (List.range k).flatMap f = (List.range k).flatMap h := by
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun i hi => e i (List.mem_range.mp hi))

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
    (hin_len : input.length = 10 * slots + 14)
    (hout_len : output.length = 10 * slots + 2)
    (hin_lt : ∀ w ∈ input, w.id < n)
    (hout_lt : ∀ w ∈ output, w.id < n)
    (hin_val : ∀ j (hj : j < input.length), V (input[j]'hj).id = wordAt mem (V ptr.id) j)
    {outBase : Word}
    (hout_val : ∀ j (hj : j < output.length), V (output[j]'hj).id = wordAt mem outBase j) :
    SemBWP mem sponge CallOk V g true n es (check slots maxD asset ptr len input output) (fun post m _ =>
      n ≤ m ∧ post.Lt m ∧
      V len.id = w64 (8 * (10 * slots + 14 + 12 + 6 * maxD)) ∧
      let inBase := V ptr.id
      let cash := wordAt mem outBase (10 * slots)
      let amount := wordAt mem outBase (10 * slots + 1)
      let tx := dgWordAt mem inBase (10 * slots)
      let account := dgWordAt mem inBase (10 * slots + 6)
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
          Q ⟨asset.toBitVec, cash, amount, callArg⟩ (mosaicStateRoot H (keyWordsAt mem inBase slots)) ∧
          BundleTxBound H Q tx caller account
            (H ⟨asset.toBitVec, cash, amount, callArg⟩ (mosaicStateRoot H (keyWordsAt mem inBase slots)))) ∨
         (txMode = 1#64 ∧ 1 ≤ activeDeltas.length ∧ activeDeltas.length ≤ maxD ∧
          RightsTxBound H Q tx caller account callArg activeDeltas)) ∧
        (∀ i (hi : i < rows.length),
          let r := rows[i]'hi
          r.ns = wordAt mem inBase (10 * i) ∧
          r.ns = wordAt mem outBase (10 * i) ∧
          r.rawKey = dgWordAt mem inBase (10 * i + 1) ∧
          r.rawKey = dgWordAt mem outBase (10 * i + 1) ∧
          r.oldVal = dgWordAt mem inBase (10 * i + 5) ∧
          r.oldPresent = decide (wordAt mem inBase (10 * i + 9) = 1#64) ∧
          r.newVal = dgWordAt mem outBase (10 * i + 5) ∧
          r.newPresent = decide (wordAt mem outBase (10 * i + 9) = 1#64))) := by
  unfold check
  dsimp only [rowWords, RvCfgLeg.placeWords]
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
    | none => show zero.id < n_suf; omega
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
    | none => show zero.id < n_suf; omega
    | some x => exact Nat.lt_of_lt_of_le (hin_lt x (List.mem_of_getElem? h)) (by omega)
  have houtW_lt : ∀ j, (output.getD j zero).id < n_suf := by
    intro j; rw [List.getD_eq_getElem?_getD]
    cases h : output[j]? with
    | none => show zero.id < n_suf; omega
    | some x => exact Nat.lt_of_lt_of_le (hout_lt x (List.mem_of_getElem? h)) (by omega)
  have hatW_val : ∀ j < 10 * slots + 14,
      V (input.getD j zero).id = wordAt mem (V ptr.id) j := by
    intro j hj; have hj' : j < input.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact hin_val j hj'
  have houtW_val : ∀ j < 10 * slots + 2, V (output.getD j zero).id = wordAt mem outBase j := by
    intro j hj; have hj' : j < output.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact hout_val j hj'
  bstep assetW hassetW
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 4) (by omega)) (by wlt))).step ?_
  intro _ _ _ hl_pa ⟨_, _, hpa⟩; replace hpa := hpa rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 5) (by omega))
    (Nat.lt_of_lt_of_le (houtW_lt (10 * slots)) (by omega)))).step ?_
  intro _ _ _ hl_pb ⟨_, _, hpb⟩; replace hpb := hpb rfl
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 6) (by omega))
    (Nat.lt_of_lt_of_le (houtW_lt (10 * slots + 1)) (by omega)))).step ?_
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
    [input.getD (10 * i) zero, input.getD (10 * i + 1) zero,
     input.getD (10 * i + 2) zero, input.getD (10 * i + 3) zero,
     input.getD (10 * i + 4) zero]
  refine (commit_bwp hs (words := allKeysW) (fun w hw => by
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (hatW_lt _) (by omega))
    (by omega) hz0).step ?_
  intro keysC n_kc _ hl_kc ⟨_, hkeysC_lt, hkeysC, _⟩
  have hkeys_e : allKeysW.map (fun x => V x.id) = keyWordsAt mem (V ptr.id) slots := by
    simp only [allKeysW, keyWordsAt, List.map_flatMap, List.map_cons, List.map_nil]
    refine flatMap_congr_range fun i hi => ?_
    rw [hatW_val _ (by omega), hatW_val _ (by omega), hatW_val _ (by omega), hatW_val _ (by omega),
      hatW_val _ (by omega)]
  rw [hkeys_e] at hkeysC
  have hparams_lt : (blockW (fun j => suffix.getD j zero) 4).Lt n_kc :=
    ⟨Nat.lt_of_lt_of_le (hsuf_get_lt 4) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 5) (by omega),
     Nat.lt_of_lt_of_le (hsuf_get_lt 6) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 7) (by omega)⟩
  refine (hashD_bwp hs hparams_lt hkeysC_lt).step ?_
  intro action n_act _ hl_act ⟨_, hact_lt, hact_res⟩; replace hact_res := hact_res rfl
  have hcaller_lt : (blockW (fun j => suffix.getD j zero) 0).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hsuf_get_lt 0) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 1) (by omega),
     Nat.lt_of_lt_of_le (hsuf_get_lt 2) (by omega), Nat.lt_of_lt_of_le (hsuf_get_lt 3) (by omega)⟩
  have htx_lt : (blockW (fun j => input.getD j zero) (10 * slots)).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  have haccount_lt : (blockW (fun j => input.getD j zero) (10 * slots + 6)).Lt n_act :=
    ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
     Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
  have htx_e : (blockW (fun j => input.getD j zero) (10 * slots)).v V =
      dgWordAt mem (V ptr.id) (10 * slots) :=
    Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
  have hacc_e : (blockW (fun j => input.getD j zero) (10 * slots + 6)).v V =
      dgWordAt mem (V ptr.id) (10 * slots + 6) :=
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
  refine SemBWP.step (bwp_whenW_tail (mem := mem) (sponge := sponge) (CallOk := CallOk) (V := V) (gVal := true)
    (Goal := fun _ m _ => n_act ≤ m ∧
    (V (suffix.getD 8 zero).id = 0#64 →
      nDel = 0 ∧ BundleTxBound H Q
        (dgWordAt mem (V ptr.id) (10 * slots))
        (dgWordAt mem sufBase 0)
        (dgWordAt mem (V ptr.id) (10 * slots + 6))
        (action.v V))) (by omega) (fun _ _ _ hn_b _ => by
    by_cases hbm : V (suffix.getD 8 zero).id = 0#64
    · have hbit : (true && (V isBM.id).getLsbD 0) = true := by
        rw [hisBM, hz0, maskOf_getLsbD_zero]; simp only [hbm, decide_true, Bool.and_self]
      rw [hbit]
      refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hsuf_get_lt 9) (by omega)) (by omega))).step ?_
      intro _ _ _ hl_nd0 ⟨_, _, hnd0⟩; replace hnd0 := hnd0 rfl
      refine (checkBundleTx_bwp hs (z := ⟨zero, zero, zero, zero⟩) (by omega)
        (htx_lt.mono (by omega)) (hcaller_lt.mono (by omega)) (haccount_lt.mono (by omega))
        (hact_lt.mono (by omega)) ⟨by wlt, by wlt, by wlt, by wlt⟩ (Dg.ext hz0 hz0 hz0 hz0)).weaken ?_
      intro _ m _ _ ⟨_, hbt⟩
      rw [htx_e, hacc_e, hcal_e] at hbt
      refine ⟨by omega, fun _ => ⟨?_, hbt⟩⟩
      simpa [nDel, hz0] using congrArg BitVec.toNat hnd0
    · refine (bwp_mono_any _).weaken ?_
      intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hbm⟩)) ?_
  intro _ n_afterB _ hl_aB ⟨_, hBundlePost⟩
  -- Mode 1 guarded check (`whenW isPortMode`)
  refine SemBWP.step (bwp_whenW_tail (mem := mem) (sponge := sponge) (CallOk := CallOk) (V := V) (gVal := true)
    (Goal := fun _ m _ => n_afterB ≤ m ∧
    (V (suffix.getD 8 zero).id = 1#64 →
      1 ≤ nDel ∧ nDel ≤ maxD ∧
      RightsTxBound H Q
        (dgWordAt mem (V ptr.id) (10 * slots))
        (dgWordAt mem sufBase 0)
        (dgWordAt mem (V ptr.id) (10 * slots + 6))
        (wordAt mem sufBase 7)
        ((List.range (min maxD nDel)).map deltaAt))) (by omega) (fun _ _ _ hn_p _ => by
    by_cases hpm1 : V (suffix.getD 8 zero).id = 1#64
    · have hbit : (true && (V isPM.id).getLsbD 0) = true := by
        rw [hisPM, h1, maskOf_getLsbD_zero]; simp only [hpm1, decide_true, Bool.and_self]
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
        (hmr_lt.mono (by omega)) ⟨by wlt, by wlt, by wlt, by wlt⟩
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
      intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hpm1⟩)) ?_
  intro _ n_afterP _ hl_aP ⟨_, hPortPost⟩
  -- Depth-64 sparse Merkle KV rows verification
  refine (verifyKvRows_bwp hs hmerkle slots hslots (inBase := V ptr.id) (outBase := outBase)
    (by omega) (by omega) (Nat.lt_of_lt_of_le (hsuf_get_lt 10) (by omega))
    (by omega) ⟨by wlt, by wlt, by wlt, by wlt⟩ hz0 h1
    (fun j => Nat.lt_of_lt_of_le (hatW_lt j) (by omega))
    (fun j => Nat.lt_of_lt_of_le (houtW_lt j) (by omega))
    (fun j hj => hatW_val j (by omega))
    (fun j hj => houtW_val j (by omega))).weaken ?_
  intro post m _ _ ⟨_, hpost_lt, rows, hrows_len, hstrict, hchain, hio⟩
  refine ⟨by omega, hpost_lt, ?_, ?_⟩
  · rw [hlen_eq, hwant]
    exact congrArg (BitVec.ofNat 64) (by omega)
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
    have hpb_e : V (suffix.getD 5 zero).id = wordAt mem outBase (10 * slots) :=
      hpb.trans (houtW_val (10 * slots) (by omega))
    have hpc_e : V (suffix.getD 6 zero).id = wordAt mem outBase (10 * slots + 1) :=
      hpc.trans (houtW_val (10 * slots + 1) (by omega))
    have hpd_e : V (suffix.getD 7 zero).id = wordAt mem sufBase 7 := hsuf_get_val 7 (by omega)
    have hparams_e : (blockW (fun j => suffix.getD j zero) 4).v V =
        ⟨asset.toBitVec, wordAt mem outBase (10 * slots),
         wordAt mem outBase (10 * slots + 1), wordAt mem sufBase 7⟩ :=
      Dg.ext hpa_e hpb_e hpc_e hpd_e
    have hact_eq : action.v V = H ⟨asset.toBitVec, wordAt mem outBase (10 * slots),
        wordAt mem outBase (10 * slots + 1), wordAt mem sufBase 7⟩
        (mosaicStateRoot H (keyWordsAt mem (V ptr.id) slots)) := by
      rw [hact_res.1, hparams_e, hkeysC]
    have hact_q : Q ⟨asset.toBitVec, wordAt mem outBase (10 * slots),
        wordAt mem outBase (10 * slots + 1), wordAt mem sufBase 7⟩
        (mosaicStateRoot H (keyWordsAt mem (V ptr.id) slots)) := by
      rw [← hparams_e, ← hkeysC]; exact hact_res.2
    rw [hact_eq] at hbt
    have hmode_e : wordAt mem sufBase 8 = 0#64 := (hsuf_get_val 8 (by omega)).symm.trans h0
    exact ⟨hmode_e, by simp [hnd0], hact_q, hbt⟩
  · right
    obtain ⟨hnd_pos, hnd_le, hrt⟩ := hPortPost h1'
    have hmode_e : wordAt mem sufBase 8 = 1#64 := (hsuf_get_val 8 (by omega)).symm.trans h1'
    have hmin_d : min maxD nDel = nDel := by omega
    refine ⟨hmode_e, by simp [hmin_d]; exact hnd_pos, by simp [hmin_d]; exact hnd_le, hrt⟩

-- The entry region uses the check by its contract alone.
attribute [local irreducible] check

/-- `SemBWP` proof of `RvCfgLeg.entryProg` instantiated with `PortfolioKvLeg.check`. -/
private theorem entryProg_portfolio_bwp (hs : IsComp H Q sponge)
    (hmerkle : ∀ r, CallOk r → r.region = BitVec.ofNat 64 merkleId → r.status = 0#64 →
      PathIn H Q (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) ∧
      climbPath H (dgAt r.carry 0) (r.carry.getD 4 0#64).toNat (siblingsAt mem r.arg0 r.arg1.toNat) =
        dgAt r.carry 5)
    (pk : ParsedKey) (slots maxD : Nat) (hslots : slots < 2 ^ 64) (hmaxD : maxD < 2 ^ 64) (asset : UInt64) :
    SemBWP mem sponge CallOk V ⟨10⟩ true 11 es
      (entryProg pk (10 * slots) (some asset) (some (check slots maxD asset)))
      (fun ret _ _ => PortfolioKvLegRun H Q mem pk slots maxD asset ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id)) := by
  unfold RvCfgLeg.entryProg
  bstep zero hz0; bstep one h1
  bstep p0 hp0; bstep p8 hp8; bstep p16 hp16; bstep p24 hp24
  refine (sameD_bwp (x := dwAt 6) (y := ⟨p0, p8, p16, p24⟩) (by dlt) (by dlt)).step ?_
  intro _ _ _ hl_trm ⟨_, hterms⟩
  bstep c0 hc0; bstep f0 hf0; bstep c1 hc1; bstep f1 hf1; bstep c2 hc2; bstep f2 hf2
  bstep c3 hc3; bstep f3 hf3; bstep c4 hc4; bstep f4 hf4; bstep c5 hc5; bstep f5 hf5
  bstep nzF hnzF; bstep u_nzF h_u_nzF
  bstep minIn hminIn
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro leIn _ _ hl_leIn ⟨_, _, _, _⟩
  bstep u_leIn h_u_leIn
  bstep exOut hexOut; bstep u_exOut houtLen_eq
  refine (bwp_readWords_loop (10 * slots + 14) (by wlt)).step ?_
  intro inHead _ _ hl_inH ⟨_, hin_len, hin_lt, hin_val⟩
  dsimp only [Option.isNone, Bool.false_eq_true, ↓reduceIte]
  refine (bwp_readWords_loop (10 * slots + 2) (by wlt)).step ?_
  intro outHead _ _ hl_outH ⟨_, hout_len, hout_lt, hout_val⟩
  refine (portfolio_check_bwp hs hmerkle slots maxD hslots hmaxD asset (by omega) (by wlt) (by wlt)
    hin_len hout_len (fun w hw => Nat.lt_of_lt_of_le (hin_lt w hw) (by omega)) hout_lt
    hin_val hout_val).step ?_
  intro postRoot _ _ hl_chk ⟨_, hpost_lt, hinLen_eq, activeDeltas, rows,
    hr_pos, hr_le, hstrict, hchain, hdel_sm, hmode, hio⟩
  bstep hasOps hhasOps
  refine (bwp_whenW_ignore (by wlt)).step ?_
  intro _ _ _ hl_ho _
  bstep w0p h_w0p
  try dsimp only
  refine SemBWP.step (bwp_mono_any _) ?_
  intro w0 _ _ hl_m1 _
  refine SemBWP.step (bwp_mono_any _) ?_
  intro _ _ _ hl_m2 _
  bstep flId h_flId
  refine SemBWP.step (bwp_mono_any _) ?_
  intro _ n_m3 _ hl_m3 _
  try dsimp only
  let place := inHead.drop (10 * slots)
  let cashW := (outHead.drop (10 * slots)).getD 0 zero
  let amountW := (outHead.drop (10 * slots)).getD 1 zero
  have hcash_lt : cashW.id < n_m3 := by
    change ((outHead.drop (10 * slots)).getD 0 zero).id < n_m3
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_lt_of_le (hout_lt _ (List.getElem_mem _)) (by omega)
  have hamt_lt : amountW.id < n_m3 := by
    change ((outHead.drop (10 * slots)).getD 1 zero).id < n_m3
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
    have hcash_eq : V cashW.id = wordAt mem (mem 4#64).2 (10 * slots) := by
      change V ((outHead.drop (10 * slots)).getD 0 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (10 * slots) (by omega)
    have hamt_eq : V amountW.id = wordAt mem (mem 4#64).2 (10 * slots + 1) := by
      change V ((outHead.drop (10 * slots)).getD 1 zero).id = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      simpa [hf4_eq.2] using hout_val (10 * slots + 1) (by omega)
    have hplace_len : ([zero, cashW, amountW] ++ place).length = 17 := by simp [place, hin_len]
    rw [hplace_len] at hspine
    have hplace_map : place.map (fun x => V x.id) =
        (dgWordAt mem (mem 3#64).2 (10 * slots)).words ++
        [wordAt mem (mem 3#64).2 (10 * slots + 4), wordAt mem (mem 3#64).2 (10 * slots + 5)] ++
        (dgWordAt mem (mem 3#64).2 (10 * slots + 6)).words ++
        (dgWordAt mem (mem 3#64).2 (10 * slots + 10)).words := by
      have hidx : ∀ k (hk : k < 14),
          (place.map (fun x => V x.id))[k]'(by simp [place, hin_len]; omega) =
            wordAt mem (mem 3#64).2 (10 * slots + k) := by
        intro k hk; simp only [List.getElem_map, place, List.getElem_drop]
        simpa [hf3_eq.2] using hin_val (10 * slots + k) (by omega)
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
      cash := wordAt mem (mem 4#64).2 (10 * slots)
      amount := wordAt mem (mem 4#64).2 (10 * slots + 1)
      tx := dgWordAt mem (mem 3#64).2 (10 * slots)
      nonce := wordAt mem (mem 3#64).2 (10 * slots + 4)
      slot := wordAt mem (mem 3#64).2 (10 * slots + 5)
      account := dgWordAt mem (mem 3#64).2 (10 * slots + 6)
      inst := dgWordAt mem (mem 3#64).2 (10 * slots + 10)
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
  -- Notice `portfolioKvBook` differs from `buildBook pk (10 * slots) (some asset) (some (check slots maxD asset)) none`
  -- ONLY in the `SemBook.name` metadata string; `BookSem` depends strictly on `.srcs`, which are definitionally identical!
  intro d r hrun hreg hst hd
  have hsrcs : (portfolioKvBook pk slots maxD asset).srcs =
      (buildBook pk (10 * slots) (some asset) (some (check slots maxD asset)) none).srcs := rfl
  have hrun' : BookSem (buildBook pk (10 * slots) (some asset) (some (check slots maxD asset)) none) mem sponge r := by
    clear hreg hst hd
    induction hrun with
    | mk _ calls hruns hcalls ih =>
      obtain ⟨src, hsrc, rest⟩ := hruns
      exact .mk _ calls ⟨src, hsrcs ▸ hsrc, rest⟩ (fun c hc => ih c hc)
  exact rvcfg_merkle_sound hs pk (10 * slots) (some asset) (some (check slots maxD asset)) d r hrun' hreg hst hd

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
    have hsrc' := buildBook_src_unique_named pk (10 * slots) (some asset)
      (some (check slots maxD asset)) (some bookName) entryId (by decide) hsrc (hid.trans hreg)
    change src = SemM.regionC entryId "rvcfg_entry" 1 8
      (entryProg pk (10 * slots) (some asset) (some (check slots maxD asset))) at hsrc'
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entryId "rvcfg_entry" 1 8
        (entryProg pk (10 * slots) (some asset) (some (check slots maxD asset))))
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
      (entryProg pk (10 * slots) (some asset) (some (check slots maxD asset)))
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
  obtain ⟨myIdx, callerIdx, hmy, hcal, hne, hacc, hcalK, hdel, hsum, _⟩ :=
    rightsTxBound_agrees_with_rightsBook nb (hd.rights_bound hmode) hrights
  exact ⟨myIdx, callerIdx, hmy, hcal, hne, hacc, hcalK, hdel, hsum⟩

end

#assert_std_axioms rowsStep64_updates rowsStep64_distinct_keys_isolated
  rightsTxBound_agrees_with_rightsBook portfolio_merkle_sound
  portfolioKvBook_sound portfolioKvBook_updates_store
  portfolioKvBook_distinct_keys_isolated portfolioKvBook_composes_with_rightsBook

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg
