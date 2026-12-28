-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPortfolioKvLegSpec

/-!
# The transaction checks of the portfolio KV book

`checkBundleTx` establishes `BundleTxBound`; `checkRightsTx` establishes `RightsTxBound`.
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

def bundleEntryAt (mem : Heap) (m : Word) (i : Nat) : Dg × Dg × Dg :=
  let b := m + BitVec.ofNat 64 (4 + 6 * i)
  (recAt mem b, recAt mem (b + 2#64), recAt mem (b + 4#64))

theorem checkBundleTx_bwp (hs : IsComp H Q sponge)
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
  have hITx0 : ITx 0 (d0, #[]) n_d0 :=
    ⟨Nat.le_refl _, hd0_lt, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
     rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine (bwp_forIn_range0 3 (d0, (#[] : Array (DW × DW × W .mask))) _ ITx hITx0 ?_).step ?_
  · intro i st n₁ es₁ hilt ⟨hn₁, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
    rcases st with ⟨dig, pairs⟩
    dsimp only at hdig_lt hsz hpairs hdig_eq hdig_in ⊢
    bstep j hj
    bstep active hact_v
    bstep chosen hcho_v
    bstep p hp
    refine (readD_bwp (by wlt)).step ?_
    intro who _ _ _ ⟨_, hwho_lt, hwho⟩; replace hwho := hwho rfl
    bstep p2 hp2
    refine (readD_bwp (by wlt)).step ?_
    intro acct _ _ _ ⟨_, hacct_lt, hacct⟩; replace hacct := hacct rfl
    bstep p4 hp4
    refine (readD_bwp (by wlt)).step ?_
    intro args _ _ _ ⟨_, hargs_lt, hargs⟩; replace hargs := hargs rfl
    refine bwp_whenW_bind (by wlt) (fun _ _ _ _ _ => ?_)
    refine (equal_bwp (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
    intro e1 _ _ _ ⟨_, _, he1⟩
    bstep ne1 hne1
    bstep r1 hr1
    refine (equal_bwp (hwho_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
    intro e2 _ _ _ ⟨_, _, he2⟩
    bstep ne2 hne2
    bstep r2 hr2
    refine (equal_bwp (hacct_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
    intro e3 _ _ _ ⟨_, _, he3⟩
    bstep ne3 hne3
    bstep r3 hr3
    refine (equal_bwp (hacct_lt.mono (by omega)) (hacc.mono (by omega))).step ?_
    intro e4 _ _ _ ⟨_, _, he4⟩
    bstep r4 hr4
    refine (equal_bwp (hwho_lt.mono (by omega)) (hcal.mono (by omega))).step ?_
    intro e5 _ _ _ ⟨_, _, he5⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_, _, hr5⟩
    refine bwp_whenW_bind (by wlt) (fun _ _ _ _ _ => ?_)
    refine (sameD_bwp (hargs_lt.mono (by omega)) (hact.mono (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, hsame⟩
    refine (hashD_bwp hs (hwho_lt.mono (by omega)) (hacct_lt.mono (by omega))).step ?_
    intro hwa _ _ _ ⟨_, hhwa_lt, hhwa⟩; replace hhwa := hhwa rfl
    refine (hashD_bwp hs hhwa_lt (hargs_lt.mono (by omega))).step ?_
    intro item _ _ _ ⟨_, hitem_lt, hitem⟩; replace hitem := hitem rfl
    refine (hashD_bwp hs (hdig_lt.mono (by omega)) hitem_lt).step ?_
    intro dh _ _ _ ⟨_, hdh_lt, hdh⟩; replace hdh := hdh rfl
    refine (muxD_bwp (by wlt) hdh_lt (hdig_lt.mono (by omega))).step ?_
    intro dig' _ _ _ ⟨_, hdig'_lt, hdig'⟩
    refine .pure fun _ _ _ => ?_
    have hj_nat : (V j.id).toNat = i := by rw [hj, BitVec.toNat_ofNat]; omega
    have hact_m : V active.id = maskOf (decide (i < cnt)) := by rw [hact_v, hj_nat]
    have hcho_m : V chosen.id = maskOf (decide (i = idx)) := by
      rw [hcho_v, hj]; congr 1
      by_cases h : i = idx
      · have hb : BitVec.ofNat 64 i = V ci.2.id := BitVec.eq_of_toNat_eq (by simp; omega)
        rw [hb, h]; simp
      · have hb : BitVec.ofNat 64 i ≠ V ci.2.id := fun e => h (by
          have := congrArg BitVec.toNat e; simp at this; omega)
        simp [h, hb]
    have hwho_e : who.v V = (e i).1 := by simpa [e, bundleEntryAt, mBase, hp] using hwho
    have hacct_e : acct.v V = (e i).2.1 := by simpa [e, bundleEntryAt, mBase, hp2, hp] using hacct
    have hargs_e : args.v V = (e i).2.2 := by simpa [e, bundleEntryAt, mBase, hp4, hp] using hargs
    have hmask_inj : ∀ p q : Bool, maskOf p = maskOf q → p = q := by
      intro p q h; cases p <;> cases q <;> first | rfl | exact absurd h (by decide)
    refine ⟨by omega, by omega, hdig'_lt, by simp [Array.size_push, hsz], ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [array_push_one pairs (who, acct, active) ht]
      by_cases ht1 : t < pairs.size
      · rw [dite_eq_left ht1]
        have hp_t := hpairs t ht1
        exact ⟨hp_t.1.mono (by omega), hp_t.2.1.mono (by omega),
          Nat.lt_of_lt_of_le hp_t.2.2.1 (by omega), hp_t.2.2.2⟩
      · rw [dite_eq_right ht1]
        have hti : t = i := by simp [Array.size_push, hsz] at ht; omega
        subst hti
        exact ⟨hwho_lt.mono (by omega), hacct_lt.mono (by omega), by wlt, hwho_e, hacct_e, hact_m⟩
    · rw [hdig', hact_m, maskOf_getLsbD_zero, hdh.1, hitem.1, hhwa.1, hwho_e, hacct_e, hargs_e, hdig_eq]
      by_cases hic : i < cnt
      · have hmin : min (i + 1) cnt = min i cnt + 1 := by omega
        have hmin_i : min i cnt = i := by omega
        rw [ite_eq_left (decide_eq_true hic), hmin, List.range_succ, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, chainFrom_append, hmin_i]
        rfl
      · have hmin : min (i + 1) cnt = min i cnt := by omega
        rw [ite_eq_right (by simp [hic]), hmin]
    · by_cases hic : i < cnt
      · have hmin : min (i + 1) cnt = min i cnt + 1 := by omega
        have hmin_i : min i cnt = i := by omega
        rw [hmin, List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
        refine chainIn_append hdig_in ?_
        rw [← hdig_eq, hmin_i]
        exact ⟨by simpa [hitem.1, hhwa.1, hwho_e, hacct_e, hargs_e] using hdh.2, trivial⟩
      · have hmin : min (i + 1) cnt = min i cnt := by omega
        rw [hmin]; exact hdig_in
    · intro j hj hjc
      by_cases hji : j < i
      · exact hroles j hji hjc
      · have hjeq : j = i := by omega
        subst hjeq
        have hgt : (true && (V active.id).getLsbD 0) = true := by simp [hact_m, hjc]
        have h1 := hr1 hgt; rw [hne1, he1, BitVec.getLsbD_not, maskOf_getLsbD_zero, hwho_e, hacct_e] at h1
        have h2 := hr2 hgt; rw [hne2, he2, BitVec.getLsbD_not, maskOf_getLsbD_zero, hwho_e] at h2
        have h3 := hr3 hgt; rw [hne3, he3, BitVec.getLsbD_not, maskOf_getLsbD_zero, hacct_e] at h3
        have h4 := hmask_inj _ _ (he4.symm.trans ((hr4 hgt).trans hcho_m))
        have h5 := hmask_inj _ _ (he5.symm.trans ((hr5 hgt).trans hcho_m))
        rw [hacct_e] at h4; rw [hwho_e] at h5
        refine ⟨fun q => by simp [q] at h1, fun q => by simp [q] at h2, fun q => by simp [q] at h3,
          by simpa [decide_eq_decide] using h4, by simpa [decide_eq_decide] using h5⟩
    · intro j hj hjeq
      by_cases hji : j < i
      · exact hact_eq j hji hjeq
      · have hji' : j = i := by omega
        subst hji'
        have hgt : (true && (V chosen.id).getLsbD 0) = true := by simp [hcho_m, hjeq]
        exact hargs_e.symm.trans (hsame hgt)
  -- Loop 1 done; compute `name0 = H z (H digest z)` and run Loop 2 over `pairs`.
  intro st1 n_l1 _ _ ⟨_, hn_l1, hdig_lt, hsz, hpairs, hdig_eq, hdig_in, hroles, hact_eq⟩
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
  have hIName0 : IName [] name0 n_nm0 := ⟨Nat.le_refl _, hname0_lt, rfl, trivial⟩
  refine (bwp_forIn_list pairs.toList _ IName [] name0 hIName0 ?_).step ?_
  · intro pre x post nm n₂ es₂ heq ⟨hn₂, hnm_lt, hnm_v, hnm_in⟩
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
        rw [← hnm_v]
        exact hnmc.2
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
      hz0, hblk0, hsalt'] at hd0_eq
    exact hd0_eq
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
      apply List.ext_getElem
      · simp [hsz]
      · intro t ht1 _
        have : t = 0 ∨ t = 1 ∨ t = 2 := by simp [hsz] at ht1; omega
        rcases this with rfl | rfl | rfl <;> rfl
    have h0 := (hpairs 0 (by omega)).2.2.2
    have h1 := (hpairs 1 (by omega)).2.2.2
    have h2 := (hpairs 2 (by omega)).2.2.2
    have hcnt_cases : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 := by omega
    rw [List.nil_append, hp_list]
    rcases hcnt_cases with hc | hc | hc <;>
      simp [ts, hc, List.range_succ, h0, h1, h2]
  refine ⟨by omega, recAt mem (mBase + 2#64), ts, idx, {
    len_pos := by simp [ts]; omega
    len_le := by simp [ts]; omega
    idx_lt := by simp [ts]; omega
    at_idx := by
      have hr := hroles idx (by omega) hidx_lt
      have ha := hact_eq idx (by omega) rfl
      have hw : (e idx).1 = caller.v V := hr.2.2.2.2.mpr rfl
      have hacc_i : (e idx).2.1 = account.v V := hr.2.2.2.1.mpr rfl
      simp only [ts, List.getElem?_map, List.getElem?_range hidx_lt, Option.map_some]
      congr 1
      exact Prod.ext hw (Prod.ext hacc_i ha)
    caller_ne_account := by
      have hr := hroles idx (by omega) hidx_lt
      rw [← hr.2.2.2.2.mpr rfl, ← hr.2.2.2.1.mpr rfl]
      exact hr.1
    unique_roles := by
      intro j hj w a act hget
      simp only [ts, List.length_map, List.length_range] at hj
      simp only [ts, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
      have hr := hroles j (by omega) hj
      rw [hget] at hr
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1⟩
    tx_eq := by
      rw [htx_eq_nmF, hnmF_v, hfilt_eq, hname0.1, hhdz.1, hz0, hdig_ts]
      rfl
    tx_in := by
      have hq0 : Q (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero := by
        rw [← hdig_ts, ← hz0]; exact hhdz.2
      have hq1 : Q Dg.zero (H (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero) := by
        rw [← hdig_ts, ← hz0, ← hhdz.1]; exact hname0.2
      have hq2 : ChainIn H Q (H Dg.zero (H (bundleManifestDigest H (recAt mem (mBase + 2#64)) ts) Dg.zero))
          (ts.flatMap fun (w, a, _) => [w, a]) := by
        rw [← hfilt_eq, ← hdig_ts, ← hz0, ← hhdz.1, ← hname0.1]
        exact hnmF_in
      exact ⟨trivial, hq0, hq1, hq2⟩
    manifest_in := by
      rw [hmin3] at hdig_in
      have hlen_ts : ts.length = cnt := by simp [ts]
      rw [hlen_ts]
      exact ⟨hd0_in'.1, hd0_in'.2, by simpa [hd0_val, ts] using hdig_in⟩
  }⟩

def rightsOwnerAt (mem : Heap) (m : Word) (i : Nat) : Dg × Dg :=
  let b := m + BitVec.ofNat 64 (4 + 4 * i)
  (recAt mem b, recAt mem (b + 2#64))

theorem checkRightsTx_bwp (hs : IsComp H Q sponge)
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
        rw [← hnm_v, show min k nCell = k by omega, List.map_singleton, ← hcK_e]
        exact ⟨hnn.2, trivial⟩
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
  have hnOwn_lt5 : nOwn < 5 := by simpa [nOwn] using hlt5
  have hnOwn_le : nOwn ≤ 4 := by omega
  have hnCell_pos : 1 ≤ nCell := by
    have hnz : V o1.2.id ≠ 0#64 := by
      rw [hnzCells, maskOf_getLsbD_zero] at hcells_pos; simpa using hcells_pos
    have : nCell ≠ 0 := fun h0 => hnz (BitVec.eq_of_toNat_eq (by simpa [nCell] using h0))
    omega
  have hnCell_lt33 : nCell < 33 := by simpa [nCell] using hcells_lt33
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

end

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg
