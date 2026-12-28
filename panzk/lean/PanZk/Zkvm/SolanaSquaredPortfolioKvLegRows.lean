-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPortfolioKvLegSpec

/-!
# The deltas and the KV rows of the portfolio KV book

`foldDeltas` commits the active deltas; `verifyKvRows` establishes `RowsStep64` over the active rows.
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
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem leafPresent_bwp (hs : IsComp H Q sponge) {domain value z : DW} {present : W .mask}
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

theorem rowsStep64_snoc {H : Comp} {Q : Asked} {r mid post : Dg}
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
theorem foldDeltas_bwp (hs : IsComp H Q sponge)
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
            Nat.lt_of_lt_of_le hzero (by omega), Nat.lt_of_lt_of_le hzero (by omega)⟩,
            fun _ h => absurd h List.not_mem_nil⟩⟩)).step ?_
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
      have hkd : DW.v V ⟨suffix.getD (12 + 6 * j + 4) zero, suffix.getD (12 + 6 * j + 5) zero, zero, zero⟩ =
          ⟨(deltaAt j).kind, (deltaAt j).delta, 0#64, 0#64⟩ := Dg.ext hdKind_e hdAmt_e hz0 hz0
      rw [List.map_cons, List.map_cons, List.map_nil, hdHome_e, hkd]
    refine .pure fun _ _ _ => ⟨by omega, by omega, hmr'_lt, ?_, ?_, ?_⟩
    · rw [hmr', hact_m, maskOf_getLsbD_zero]
      by_cases hjc : j < nDel
      · rw [show min j nDel = j by omega] at hmr_eq
        rw [decide_eq_true hjc, ite_eq_left rfl, show min (j + 1) nDel = j + 1 by omega,
          List.range_succ, List.map_append, deltaBlocks_append, List.map_cons, List.map_nil,
          deltaBlocks_singleton]
        show _ = chainFrom H Dg.zero (_ ++ _)
        rw [chainFrom_append]
        have h := hnmr.1
        rw [hbl_map, hmr_eq] at h
        exact h
      · rw [decide_eq_false hjc, ite_eq_right (by decide), show min (j + 1) nDel = min j nDel by omega]
        exact hmr_eq
    · by_cases hjc : j < nDel
      · rw [show min j nDel = j by omega] at hmr_eq hmr_in
        rw [show min (j + 1) nDel = j + 1 by omega, List.range_succ, List.map_append,
          deltaBlocks_append, List.map_cons, List.map_nil, deltaBlocks_singleton]
        refine chainIn_append hmr_in ?_
        have h := hnmr.2
        rw [hbl_map, hmr_eq] at h
        exact h
      · rw [show min (j + 1) nDel = min j nDel by omega]; exact hmr_in
    · intro x hx
      by_cases hjc : j < nDel
      · rw [show min (j + 1) nDel = j + 1 by omega, List.range_succ, List.map_append,
          List.mem_append] at hx
        rcases hx with hx | hx
        · exact hmr_sm x (by rw [show min j nDel = j by omega]; exact hx)
        · have hxe : x = deltaAt j := by simpa using hx
          have hgt : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hjc]
          obtain ⟨hnz, hsm⟩ := hactDelta hgt
          rw [hdAmt_e] at hnz hsm
          rw [hxe]
          exact ⟨hnz, hsm⟩
      · rw [show min (j + 1) nDel = min j nDel by omega] at hx; exact hmr_sm x hx
  · intro mr m _ hl ⟨_, _, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩
    exact .pure fun _ _ _ => ⟨by omega, hmr_lt, hmr_eq, hmr_in, hmr_sm⟩

/-- `SemBWP` contract for one active KV row (`PortfolioKvLeg.verifyActiveRow`) under active guard. -/
theorem verifyActiveRow_bwp (hs : IsComp H Q sponge)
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
  have hzL : ∀ {m : Nat}, n ≤ m → (⟨zero, zero, zero, zero⟩ : DW).Lt m := fun h =>
    ⟨Nat.lt_of_lt_of_le hzero h, Nat.lt_of_lt_of_le hzero h,
     Nat.lt_of_lt_of_le hzero h, Nat.lt_of_lt_of_le hzero h⟩
  have hzv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := Dg.ext hz0 hz0 hz0 hz0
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
        (sameD_bwp (hinV.mono (by omega)) (hzL (by omega))).weaken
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
        (sameD_bwp (houtV.mono (by omega)) (hzL (by omega))).weaken
          fun _ _ _ _ ⟨_, h⟩ => ⟨by omega, h⟩)).step ?_
    intro _ _ _ hl_ov0 ⟨_, houtV_zero⟩
    bstep sibs hsibs
    have hinP1_bit : (V inP1.id).getLsbD 0 = decide (V inPresW.id = 1#64) := by
      rw [hinP1, h1, maskOf_getLsbD_zero]
    have houtP1_bit : (V outP1.id).getLsbD 0 = decide (V outPresW.id = 1#64) := by
      rw [houtP1, h1, maskOf_getLsbD_zero]
    refine (leafPresent_bwp hs (hdk.mono (by omega)) (hinV.mono (by omega))
      (hzL (by omega)) (by wlt) hdom hzv hinP1_bit).step ?_
    intro oldL _ _ hl_ol ⟨_, holdL_lt, holdL_v, holdL_q⟩
    refine (leafPresent_bwp hs (hdk.mono (by omega)) (houtV.mono (by omega))
      (hzL (by omega)) (by wlt) hdom hzv houtP1_bit).step ?_
    intro newL n_nl _ hl_nl ⟨_, hnewL_lt, hnewL_v, hnewL_q⟩
    have hc1_lt : ∀ w ∈ oldL.wires ++ [dKey.a] ++ root.wires, w.id < n_nl := by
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
    intro _ n_c1 _ hl_c1 ⟨_, _, hc1, _⟩; replace hc1 := hc1 rfl
    have hc2_lt : ∀ w ∈ newL.wires ++ [dKey.a] ++ next.wires, w.id < n_c1 := by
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
      exact (hinV_zero hgt).trans hzv
    have hout_zero_if : decide (V outPresW.id = 1#64) = false → outVal.v V = Dg.zero := by
      intro hnf
      rw [houtPOk, houtP0, houtP1, hz0, h1, hor] at houtP_req
      have h0 : V outPresW.id = 0#64 := by
        simp only [hnf, Bool.or_false, decide_eq_true_eq] at houtP_req; exact houtP_req
      have hgt : (true && (V outP0.id).getLsbD 0) = true := by
        rw [houtP0, hz0, maskOf_getLsbD_zero]; simp [h0]
      exact (houtV_zero hgt).trans hzv
    exact ⟨hns_eq, hkey_eq, hin_zero_if, hout_zero_if, holdL_q, hnewL_q,
      hm1'.1, hm1'.2, hm2'.1, hm2'.2⟩
  by_cases hipos : i > 0
  · simp only [hipos, ↓reduceIte]
    refine (SemBWP.of_semWP (wp_requireLtW hpp hdk.a)).step ?_
    intro _ n₁ es₁ hl ⟨_, _, hlt⟩
    refine (htail hl).weaken fun _ m _ _ h => ⟨by omega, fun _ => ?_, h.2⟩
    have hlt' := hlt rfl; rwa [hdka_e] at hlt'
  · simp only [hipos, ↓reduceIte]
    exact (htail (Nat.le_refl n)).weaken fun _ m _ _ h => ⟨h.1, fun hi => hi.elim, h.2⟩

/-- `SemBWP` contract for `PortfolioKvLeg.verifyKvRows`. -/
theorem verifyKvRows_bwp (hs : IsComp H Q sponge)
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
    (hatW_val : ∀ j < 10 * slots, V (input.getD j zero).id = wordAt mem inBase j)
    (houtW_val : ∀ j < 10 * slots, V (output.getD j zero).id = wordAt mem outBase j) :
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
            r.ns = wordAt mem inBase (10 * t) ∧
            r.ns = wordAt mem outBase (10 * t) ∧
            r.rawKey = dgWordAt mem inBase (10 * t + 1) ∧
            r.rawKey = dgWordAt mem outBase (10 * t + 1) ∧
            r.oldVal = dgWordAt mem inBase (10 * t + 5) ∧
            r.oldPresent = decide (wordAt mem inBase (10 * t + 9) = 1#64) ∧
            r.newVal = dgWordAt mem outBase (10 * t + 5) ∧
            r.newPresent = decide (wordAt mem outBase (10 * t + 9) = 1#64))) := by
  unfold verifyKvRows
  dsimp only [rowWords]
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
        r.ns = wordAt mem inBase (10 * t) ∧
        r.ns = wordAt mem outBase (10 * t) ∧
        r.rawKey = dgWordAt mem inBase (10 * t + 1) ∧
        r.rawKey = dgWordAt mem outBase (10 * t + 1) ∧
        r.oldVal = dgWordAt mem inBase (10 * t + 5) ∧
        r.oldPresent = decide (wordAt mem inBase (10 * t + 9) = 1#64) ∧
        r.newVal = dgWordAt mem outBase (10 * t + 5) ∧
        r.newPresent = decide (wordAt mem outBase (10 * t + 9) = 1#64))
  refine (bwp_forIn_range0 slots (initRoot, zero) _ IRow
    ⟨by omega, hinit.mono (by omega), by wlt, by wlt, by wlt, by wlt,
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
        ⟨by omega, ho, fun h => hv (by simp [hact_m, h] : (true && (V active.id).getLsbD 0) = true)⟩)).step ?_
    intro next n_nx _ hl_nx ⟨_, hnx_lt, hnx_v⟩
    have hinK_lt0 : (blockW (fun j => input.getD j zero) (10 * i + 1)).Lt n_nx :=
      ⟨Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega),
       Nat.lt_of_lt_of_le (hatW_lt _) (by omega), Nat.lt_of_lt_of_le (hatW_lt _) (by omega)⟩
    refine (bwp_withGuard_tail (Goal := fun o m _ => n_nx ≤ m ∧ o.Lt m ∧
      (i < nAct →
        o.v V = H (DW.v V ⟨ktag, input.getD (10 * i) zero, zero, zero⟩)
          (DW.v V (blockW (fun j => input.getD j zero) (10 * i + 1))) ∧
        Q (DW.v V ⟨ktag, input.getD (10 * i) zero, zero, zero⟩)
          (DW.v V (blockW (fun j => input.getD j zero) (10 * i + 1)))))
      (by wlt) (fun _ _ _ hn_dk _ =>
      (hashD_bwp hs ⟨by wlt, Nat.lt_of_lt_of_le (hatW_lt _) (by omega), by wlt, by wlt⟩
        (hinK_lt0.mono (by omega))).weaken fun o m _ _ ⟨_, ho, hv⟩ =>
        ⟨by omega, ho, fun h => hv (by simp [hact_m, h] : (true && (V active.id).getLsbD 0) = true)⟩)).step ?_
    intro dKey n_dk _ hl_dk ⟨_, hdk_lt, hdk_v⟩
    have hinNs_e : V (input.getD (10 * i) zero).id = wordAt mem inBase (10 * i) :=
      hatW_val (10 * i) (by omega)
    have houtNs_e : V (output.getD (10 * i) zero).id = wordAt mem outBase (10 * i) :=
      houtW_val (10 * i) (by omega)
    have hinK_e : (blockW (fun j => input.getD j zero) (10 * i + 1)).v V =
        dgWordAt mem inBase (10 * i + 1) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
    have hinV_e : (blockW (fun j => input.getD j zero) (10 * i + 5)).v V =
        dgWordAt mem inBase (10 * i + 5) :=
      Dg.ext (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega)) (hatW_val _ (by omega))
    have houtK_e : (blockW (fun j => output.getD j zero) (10 * i + 1)).v V =
        dgWordAt mem outBase (10 * i + 1) :=
      Dg.ext (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega))
    have houtV_e : (blockW (fun j => output.getD j zero) (10 * i + 5)).v V =
        dgWordAt mem outBase (10 * i + 5) :=
      Dg.ext (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega)) (houtW_val _ (by omega))
    have hinP_e : V (input.getD (10 * i + 9) zero).id = wordAt mem inBase (10 * i + 9) :=
      hatW_val (10 * i + 9) (by omega)
    have houtP_e : V (output.getD (10 * i + 9) zero).id = wordAt mem outBase (10 * i + 9) :=
      houtW_val (10 * i + 9) (by omega)
    refine SemBWP.step (bwp_whenW_tail (mem := mem) (sponge := sponge) (CallOk := CallOk) (V := V) (gVal := true)
      (Goal := fun _ m _ => n_dk ≤ m ∧
      (i < nAct →
        let inNs := wordAt mem inBase (10 * i)
        let inK := dgWordAt mem inBase (10 * i + 1)
        let inV := dgWordAt mem inBase (10 * i + 5)
        let inP := decide (wordAt mem inBase (10 * i + 9) = 1#64)
        let outNs := wordAt mem outBase (10 * i)
        let outK := dgWordAt mem outBase (10 * i + 1)
        let outV := dgWordAt mem outBase (10 * i + 5)
        let outP := decide (wordAt mem outBase (10 * i + 9) = 1#64)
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
        have hdom_v : dKey.v V = derivedKey H (V (input.getD (10 * i) zero).id)
            ((blockW (fun j => input.getD j zero) (10 * i + 1)).v V) := by
          rw [hdk_eq_raw]; congr 1; exact Dg.ext hktag rfl hz0 hz0
        have hdom_q : Q ⟨portfolioKeyTag, wordAt mem inBase (10 * i), 0#64, 0#64⟩
            (dgWordAt mem inBase (10 * i + 1)) := by
          have htD : DW.v V ⟨ktag, input.getD (10 * i) zero, zero, zero⟩ =
              ⟨portfolioKeyTag, wordAt mem inBase (10 * i), 0#64, 0#64⟩ :=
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
        simp only [hinNs_e, houtNs_e, hinK_e, hinV_e, houtK_e, houtV_e, hinP_e, houtP_e] at h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11'
        exact ⟨by omega, fun _ => ⟨h1', h2', h3', h4', h5', hdom_q, h6', h7', h8', h9', h10', h11'⟩⟩
      · refine (bwp_mono_any _).weaken ?_
        intro _ m _ _ hle; exact ⟨by omega, fun h => absurd h hia⟩)) ?_
    intro _ _ _ hl_ap ⟨_, hActPost⟩
    refine (bwp_whenW_ignore (by wlt)).step ?_
    intro _ _ _ hl_in _
    refine (muxD_bwp (by wlt) (hnx_lt.mono (by omega)) (hrt_lt.mono (by omega))).step ?_
    intro root' _ _ hl_rt' ⟨_, hrt'_lt, hrt'⟩
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (Nat.lt_of_lt_of_le hdk_lt.a (by omega))
      (Nat.lt_of_lt_of_le hpp_lt (by omega)))).step ?_
    intro prevPath' _ _ hl_pp' ⟨_, _, _, hpp'⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, hrt'_lt.mono (by omega), by wlt, by omega, by omega, by omega, ?_⟩
    rw [hrt', hpp', hact_m, maskOf_getLsbD_zero]
    by_cases hia : i < nAct
    · rw [decide_eq_true hia, ite_eq_left rfl]
      obtain ⟨hord, hns_eq, hkey_eq, hin_z, hout_z, hdom_q, hold_q, hnew_q, hpo, hco, hpn, hcn⟩ := hActPost hia
      obtain ⟨hdk_eq_raw, _⟩ := hdk_v hia
      have hdka_e : V dKey.a.id = (derivedKey H (wordAt mem inBase (10 * i))
          (dgWordAt mem inBase (10 * i + 1))).a := by
        have hdom_v : dKey.v V = derivedKey H (wordAt mem inBase (10 * i))
            (dgWordAt mem inBase (10 * i + 1)) := by
          rw [hdk_eq_raw, hinK_e]; congr 1; exact Dg.ext hktag hinNs_e hz0 hz0
        exact congrArg Dg.a hdom_v
      let newRow : PortfolioKvRow := {
        ns := wordAt mem inBase (10 * i)
        rawKey := dgWordAt mem inBase (10 * i + 1)
        oldVal := dgWordAt mem inBase (10 * i + 5)
        oldPresent := decide (wordAt mem inBase (10 * i + 9) = 1#64)
        newVal := dgWordAt mem outBase (10 * i + 5)
        newPresent := decide (wordAt mem outBase (10 * i + 9) = 1#64)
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
          rw [hget_a, hget_b]; rw [hpp_v] at hord_i; simp only [hlen_i] at hord_i
          exact Nat.lt_of_le_of_lt ha_le hord_i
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

end

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg
