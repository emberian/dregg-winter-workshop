-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Contracts
import PanZk.Zkvm.SovereignBook.Moves
import PanZk.Zkvm.SovereignBook.Episode

/-!
# Semantic refinement of `SovereignBrainBook` moves to `Sovereign.step`

Proves that every move contract `brainMoveC` (`12..18`) implies the exact existing
`Sovereign.step (brainHost H T (wide me) (drawOf H Q T) V) T slot s m = some t` from
`PanZk.Zkvm.SovereignAgent`, preserving `IsAgent`, `PartsIn`, `FitsBrain`, `Good`, and
`GoodAssets`, with exact `gain` and `InTx`.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords dgS)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi (brainHost)

set_option autoImplicit false
set_option maxRecDepth 4096

theorem asked_pair {Q : Asked} {a b : Dg} (h : Q a b) : PairIn Q a b := fun _ => h

/-! ## Algebraic lemmas matching `Terms.boundsAt`, `assocGet`, `resetVaultEpoch`, and `debitVaults` -/

theorem capsStep_eq_boundsAt (T : Terms) (a : Asset) (hne : a ≠ native) :
    capsStep a false 0#64 0#64 (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0) =
      (w64 (T.boundsAt a).1, w64 (T.boundsAt a).2) := by
  unfold Terms.boundsAt
  rw [ite_eq_right hne]
  suffices ∀ cs : List AssetCap,
      capsStep a false 0#64 0#64 (cs.map fun c => numD c.asset.toNat c.reserve c.epochCap 0) =
        match cs.find? (·.asset == a) with
        | some c => (w64 c.epochCap, w64 c.reserve)
        | none => (0#64, 0#64) by
    have h := this T.assetCaps
    cases hf : T.assetCaps.find? (·.asset == a) with
    | none => rw [hf] at h; exact h
    | some c => rw [hf] at h; exact h
  intro cs
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have ha : (numD c.asset.toNat c.reserve c.epochCap 0).a = c.asset := w64_of_toNat c.asset
    simp only [List.map_cons, List.find?_cons]
    rw [capsStep_cons, ha]
    by_cases e : c.asset = a
    · rw [show (c.asset == a) = true from by simpa using e]
      rw [ite_eq_left ⟨e, rfl⟩, ite_eq_left ⟨e, rfl⟩, ite_eq_left ⟨e, rfl⟩, capsStep_true]
      rfl
    · rw [show (c.asset == a) = false from by simpa using e]
      rw [ite_eq_right (fun h => e h.1), ite_eq_right (fun h => e h.1), ite_eq_right (fun h => e h.1)]
      exact ih

theorem amountsStep_eq_assocGet (xs : List (Asset × Nat)) (a : Asset) :
    amountsStep a false 0#64 (xs.map fun x => numD x.1.toNat x.2 0 0) = w64 (assocGet xs a) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, v⟩ := x
    have ha : (numD k.toNat v 0 0).a = k := w64_of_toNat k
    simp only [List.map_cons]
    rw [amountsStep_cons, ha]
    unfold assocGet at ih ⊢
    simp only [List.find?_cons]
    by_cases e : k = a
    · rw [show (k == a) = true from by simpa using e]
      rw [ite_eq_left ⟨e, by trivial⟩, ite_eq_left ⟨e, by trivial⟩, amountsStep_true]
      rfl
    · rw [show (k == a) = false from by simpa using e]
      rw [ite_eq_right (fun h => e h.1), ite_eq_right (fun h => e h.1)]
      exact ih

theorem boundsAt_fits {T : Terms} (ft : FitsTermsBrain T) (a : Asset) (hne : a ≠ native) :
    (T.boundsAt a).1 < lim ∧ (T.boundsAt a).2 < lim := by
  unfold Terms.boundsAt
  rw [ite_eq_right hne]
  cases hf : T.assetCaps.find? (·.asset == a) with
  | none => exact ⟨by decide, by decide⟩
  | some c =>
    have hc := ft.caps c (List.mem_of_find?_eq_some hf)
    exact ⟨hc.cap, hc.reserve⟩

theorem assocGet_lt {xs : List (Asset × Nat)} (h : ∀ x ∈ xs, x.2 < lim) (a : Asset) :
    assocGet xs a < lim := by
  unfold assocGet
  cases hf : xs.find? (·.1 == a) with
  | none => decide
  | some p => exact h p (List.mem_of_find?_eq_some hf)

/-- The block of a vault. -/
def vaultBlock (v : AssetVault) : Dg := numD v.asset.toNat v.treasury v.spent 0

/-- The rows that a cut makes of the vaults: the vaults of the epoch, what of each is spent, and what is there. -/
theorem vaultsCut_blocks (vs : List AssetVault) (sameEp : Bool) :
    ((vs.map vaultBlock).map fun v => (⟨v.a, v.b, if sameEp = true then v.c else 0#64, 0#64⟩ : Dg)) =
      (resetVaultEpoch sameEp vs).map vaultBlock ∧
    ((vs.map vaultBlock).map fun v => (⟨v.a, if sameEp = true then v.c else 0#64, 0#64, 0#64⟩ : Dg)) =
      ((resetVaultEpoch sameEp vs).map fun v => (v.asset, v.spent)).map (fun x => numD x.1.toNat x.2 0 0) ∧
    ((vs.map vaultBlock).map fun v => (⟨v.a, v.b, 0#64, 0#64⟩ : Dg)) =
      ((resetVaultEpoch sameEp vs).map fun v => (v.asset, v.treasury)).map (fun x => numD x.1.toNat x.2 0 0) := by
  unfold resetVaultEpoch
  cases sameEp <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [List.map_map, ite_true, Bool.false_eq_true, ite_false] <;> exact List.map_congr_left fun _ _ => rfl

theorem debitVaults_hit {v : AssetVault} {a : Asset} (h : v.asset = a) (n : Nat) (vs : List AssetVault) :
    debitVaults (v :: vs) [(a, n)] = ⟨v.asset, v.treasury - n, v.spent + n⟩ :: vs := by
  subst h; simp [debitVaults, vaultGet, vaultSet]

theorem debitVaults_miss {v : AssetVault} {a : Asset} (h : v.asset ≠ a) (n : Nat) (vs : List AssetVault) :
    debitVaults (v :: vs) [(a, n)] = v :: debitVaults vs [(a, n)] := by
  have e : (v.asset == a) = false := by simpa using h
  simp only [debitVaults, vaultGet, vaultSet, List.find?_cons, e, Bool.false_eq_true, ite_false]

/-- One leg's walk over the vaults: `done` says that the leg has found its vault. -/
def legWalk (done : Bool) (a : Asset) (n : Nat) (vs : List AssetVault) : List AssetVault :=
  if done then vs else debitVaults vs [(a, n)]

theorem legWalk_cons {c : Prop} [Decidable c] {done : Bool} {a : Asset} {v : AssetVault} (hc : c ↔ v.asset = a ∧ done = false)
    (n : Nat) (vs : List AssetVault) :
    legWalk done a n (v :: vs) = (if c then ⟨v.asset, v.treasury - n, v.spent + n⟩ else v) :: legWalk (if c then true else done) a n vs := by
  unfold legWalk
  cases done with
  | true => rw [ite_eq_right (fun h => Bool.noConfusion (hc.1 h).2), ite_eq_left rfl]; simp
  | false =>
    by_cases e : v.asset = a
    · have t : c := hc.2 ⟨e, rfl⟩
      simp only [t, ite_true, Bool.false_eq_true, ite_false]
      exact debitVaults_hit e n vs
    · have t : ¬ c := fun h => e (hc.1 h).1
      simp only [t, Bool.false_eq_true, ite_false]
      exact debitVaults_miss e n vs

/-- The words of a vault's row after a leg, and that its numbers still fit. -/
theorem row_leg {v : AssetVault} (fv : FitsAssetVault v) (n : Word) (c : Prop) [Decidable c]
    (h : c → n.toNat ≤ (w64 v.treasury).toNat ∧ (w64 v.spent + n).toNat < lim) :
    w64 (if c then (⟨v.asset, v.treasury - n.toNat, v.spent + n.toNat⟩ : AssetVault) else v).treasury =
        (if c then w64 v.treasury - n else w64 v.treasury) ∧
      w64 (if c then (⟨v.asset, v.treasury - n.toNat, v.spent + n.toNat⟩ : AssetVault) else v).spent =
        (if c then w64 v.spent + n else w64 v.spent) ∧
      (if c then (⟨v.asset, v.treasury - n.toNat, v.spent + n.toNat⟩ : AssetVault) else v).asset = v.asset ∧
      FitsAssetVault (if c then ⟨v.asset, v.treasury - n.toNat, v.spent + n.toNat⟩ else v) := by
  by_cases t : c
  · obtain ⟨le, sp⟩ := h t
    have f1 := fv.treasury; have f2 := fv.spent
    rw [w64_toNat (lt_word f1)] at le
    have add : w64 v.spent + n = w64 (v.spent + n.toNat) := by rw [← w64_add, w64_of_toNat]
    have sub : w64 v.treasury - n = w64 (v.treasury - n.toNat) := by rw [← w64_sub le (lt_word f1), w64_of_toNat]
    unfold lim at f1 f2 sp
    rw [add, w64_toNat (by omega)] at sp
    rw [ite_eq_left t, ite_eq_left t, ite_eq_left t]
    exact ⟨sub.symm, add.symm, rfl, by unfold lim; dsimp only; omega, sp⟩
  · rw [ite_eq_right t, ite_eq_right t, ite_eq_right t]
    exact ⟨rfl, rfl, rfl, fv⟩

/-- The number of legs, as the region is told it. -/
def legCount (two : Bool) : Word := if two then 2#64 else 1#64

/-- The walk of both legs, or of the first alone. -/
def legWalks (two : Bool) (a0 n0 a1 n1 : Word) (f0 f1 : Bool) (vs : List AssetVault) : List AssetVault :=
  if two then legWalk f1 a1 n1.toNat (legWalk f0 a0 n0.toNat vs) else legWalk f0 a0 n0.toNat vs

/-- **The region's walk over the vaults is `debitVaults`**, one leg after the other, and every vault's numbers still fit. -/
theorem debitRows_eq (two : Bool) (a0 n0 a1 n1 : Word) :
    ∀ (vs : List AssetVault) (f0 f1 : Bool), (∀ v ∈ vs, FitsAssetVault v) →
      (debitRows (legCount two) a0 n0 a1 n1 f0 f1 (vs.map vaultBlock)).2.2.2 →
      (debitRows (legCount two) a0 n0 a1 n1 f0 f1 (vs.map vaultBlock)).2.2.1 = (legWalks two a0 n0 a1 n1 f0 f1 vs).map vaultBlock ∧
      ∀ v ∈ legWalks two a0 n0 a1 n1 f0 f1 vs, FitsAssetVault v
  | [], f0, f1, _, h => by
    obtain ⟨h0, h1⟩ := h
    cases two with
    | false => obtain rfl := h0 (by decide); exact ⟨rfl, fun _ m => nomatch m⟩
    | true => obtain rfl := h0 (by decide); obtain rfl := h1 rfl; exact ⟨rfl, fun _ m => nomatch m⟩
  | v :: vs, f0, f1, hf, h => by
    have fv : FitsAssetVault v := hf v List.mem_cons_self
    have fvs : ∀ u ∈ vs, FitsAssetVault u := fun u hu => hf u (List.mem_cons_of_mem _ hu)
    have hva : (vaultBlock v).a = v.asset := w64_of_toNat v.asset
    obtain ⟨h0, h1, hr⟩ := h
    have i0 : (legCount two ≠ 0#64 ∧ (vaultBlock v).a = a0 ∧ f0 = false) ↔ v.asset = a0 ∧ f0 = false := by
      rw [hva]; cases two <;> simp [legCount]
    obtain ⟨t0, s0, as0, ft0⟩ := row_leg fv n0 (legCount two ≠ 0#64 ∧ (vaultBlock v).a = a0 ∧ f0 = false) h0
    have cons0 := legWalk_cons i0 n0.toNat vs
    generalize hv0 : (if legCount two ≠ 0#64 ∧ (vaultBlock v).a = a0 ∧ f0 = false then
      (⟨v.asset, v.treasury - n0.toNat, v.spent + n0.toNat⟩ : AssetVault) else v) = v0 at t0 s0 as0 ft0 cons0
    obtain ⟨t1, s1, as1, ft1⟩ := row_leg ft0 n1 (legCount two = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false)
      (fun c => by rw [t0, s0]; exact h1 c)
    have cons1 : legWalks two a0 n0 a1 n1 f0 f1 (v :: vs) =
        (if legCount two = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false then
          (⟨v0.asset, v0.treasury - n1.toNat, v0.spent + n1.toNat⟩ : AssetVault) else v0) ::
        legWalks two a0 n0 a1 n1 (if legCount two ≠ 0#64 ∧ (vaultBlock v).a = a0 ∧ f0 = false then true else f0)
          (if legCount two = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false then true else f1) vs := by
      cases two with
      | false =>
        have no : ¬ (legCount false = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false) := fun c => absurd c.1 (by decide)
        rw [ite_eq_right no]
        exact cons0
      | true =>
        have i1 : (legCount true = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false) ↔ v0.asset = a1 ∧ f1 = false := by
          rw [hva, as0]; simp [legCount]
        show legWalk f1 a1 n1.toNat (legWalk f0 a0 n0.toNat (v :: vs)) = _
        rw [cons0]
        exact legWalk_cons i1 n1.toNat _
    obtain ⟨ih1, ih2⟩ := debitRows_eq two a0 n0 a1 n1 vs _ _ fvs hr
    rw [cons1]
    generalize (if legCount two = 2#64 ∧ (vaultBlock v).a = a1 ∧ f1 = false then
      (⟨v0.asset, v0.treasury - n1.toNat, v0.spent + n1.toNat⟩ : AssetVault) else v0) = v1 at t1 s1 as1 ft1 ⊢
    refine ⟨?_, fun u hu => ?_⟩
    · refine Eq.trans ?_ (congrArg (vaultBlock v1 :: ·) ih1)
      refine List.cons_eq_cons.2 ⟨?_, rfl⟩
      refine Dg.ext ?_ ?_ ?_ rfl
      · show (vaultBlock v).a = w64 v1.asset.toNat
        rw [as1, as0]; rfl
      · show _ = w64 v1.treasury
        rw [t1, t0]; rfl
      · show _ = w64 v1.spent
        rw [s1, s0]; rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ft1
      · exact ih2 u hu

theorem debitRows_one_eq (a0 n0 a1 n1 : Word) (vs : List AssetVault) (hf : ∀ v ∈ vs, FitsAssetVault v)
    (h : (debitRows 1#64 a0 n0 a1 n1 false false (vs.map vaultBlock)).2.2.2) :
    (debitRows 1#64 a0 n0 a1 n1 false false (vs.map vaultBlock)).2.2.1 = (debitVaults vs [(a0, n0.toNat)]).map vaultBlock ∧
      ∀ v ∈ debitVaults vs [(a0, n0.toNat)], FitsAssetVault v :=
  debitRows_eq false a0 n0 a1 n1 vs false false hf h

theorem debitRows_two_eq (a0 n0 a1 n1 : Word) (vs : List AssetVault) (hf : ∀ v ∈ vs, FitsAssetVault v)
    (h : (debitRows 2#64 a0 n0 a1 n1 false false (vs.map vaultBlock)).2.2.2) :
    (debitRows 2#64 a0 n0 a1 n1 false false (vs.map vaultBlock)).2.2.1 =
        (debitVaults vs [(a0, n0.toNat), (a1, n1.toNat)]).map vaultBlock ∧
      ∀ v ∈ debitVaults vs [(a0, n0.toNat), (a1, n1.toNat)], FitsAssetVault v := by
  have e : debitVaults vs [(a0, n0.toNat), (a1, n1.toNat)] = debitVaults (debitVaults vs [(a0, n0.toNat)]) [(a1, n1.toNat)] := by
    simp only [debitVaults]
  rw [e]
  exact debitRows_eq true a0 n0 a1 n1 vs false false hf h

/-! ## What a brain's words come to -/

theorem admitted_cons (T : Terms) (p : Purse) (a : Act) (l : List Act) :
    admitted T p (a :: l) = if p.admits T a = true then a :: admitted T (p.after T a) l else admitted T p l := by
  simp only [admitted]

theorem admitted_one (T : Terms) (p : Purse) (a : Act) : admitted T p [a] = if p.admits T a = true then [a] else [] := by
  rw [admitted_cons]; rfl

/-- The act of lamports that the words ask for: `k` is its kind, `n` its number and `to` whom it names. -/
theorem readNative_eq {out : List Word} {k n : Word} {to : Dg} (hk : out.getD 3 0#64 = k) (hn : out.getD 8 0#64 = n) (ht : BrainAbi.dgOf out 4 = to) :
    BrainAbi.readNativeAct out =
      if k = 1#64 then some (.pay (wide to) n.toNat)
      else if k = 2#64 then some (.send (wide to) n.toNat)
      else if k = 4#64 then some (.wake n.toNat)
      else if k = 5#64 then some (.become (wide to))
      else if k = 7#64 then some (.ask (wide to) n.toNat)
      else none := by
  unfold BrainAbi.readNativeAct
  rw [hk, hn, ht]
  dsimp only
  clear hk
  by_cases h1 : k = 1#64
  · subst h1; rfl
  by_cases h2 : k = 2#64
  · subst h2; rfl
  by_cases h4 : k = 4#64
  · subst h4; rfl
  by_cases h5 : k = 5#64
  · subst h5; rfl
  by_cases h7 : k = 7#64
  · subst h7; rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_right h7]
  split
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 1#64) e) h1
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 2#64) e) h2
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 4#64) e) h4
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 5#64) e) h5
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 7#64) e) h7
  · rfl

/-- The payment of assets that the words ask for. -/
theorem readPayVec_eq {out : List Word} {k a0 n0 a1 n1 : Word} {to : Dg} (hk : out.getD 13 0#64 = k) (ht : BrainAbi.dgOf out 9 = to)
    (h0 : out.getD 14 0#64 = a0) (h0' : out.getD 15 0#64 = n0) (h1 : out.getD 16 0#64 = a1) (h1' : out.getD 17 0#64 = n1) :
    BrainAbi.readPayVecAct out =
      if k = 1#64 then some (.payVec (wide to) [(a0, n0.toNat)])
      else if k = 2#64 then some (.payVec (wide to) [(a0, n0.toNat), (a1, n1.toNat)])
      else none := by
  unfold BrainAbi.readPayVecAct
  rw [hk, ht, h0, h0', h1, h1']
  dsimp only
  clear hk
  by_cases k1 : k = 1#64
  · subst k1; rfl
  by_cases k2 : k = 2#64
  · subst k2; rfl
  rw [ite_eq_right k1, ite_eq_right k2]
  split
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 1#64) e) k1
  · rename_i e; exact absurd (BitVec.eq_of_toNat_eq (y := 2#64) e) k2
  · rfl

theorem native_not_payVec {out : List Word} {a : Act} (h : BrainAbi.readNativeAct out = some a) (to : Key) (ds : List (Asset × Nat)) : a ≠ .payVec to ds := by
  rw [readNative_eq rfl rfl rfl] at h
  intro e
  subst e
  repeat' split at h
  all_goals cases h

theorem payVec_is {out : List Word} {a : Act} (h : BrainAbi.readPayVecAct out = some a) : ∃ to ds, a = .payVec to ds := by
  rw [readPayVec_eq rfl rfl rfl rfl rfl rfl] at h
  split at h
  · exact ⟨_, _, (Option.some.inj h).symm⟩
  · split at h
    · exact ⟨_, _, (Option.some.inj h).symm⟩
    · cases h

/-- An act that is no payment of assets leaves what is there of the assets. -/
theorem after_other (T : Terms) (p : Purse) {a : Act} (h : ∀ to ds, a ≠ .payVec to ds) :
    (p.after T a).assetSpent = p.assetSpent ∧ (p.after T a).assetBudget = p.assetBudget ∧ (p.after T a).assetPlaces = p.assetPlaces := by
  cases a with
  | payVec to ds => exact absurd rfl (h to ds)
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- The two acts are judged apart: one spends lamports and the other assets. -/
theorem acts_split (T : Terms) (p : Purse) (out : List Word) :
    admitted T p (BrainAbi.readThought out).acts = admitted T p (BrainAbi.readNativeAct out).toList ++ admitted T p (BrainAbi.readPayVecAct out).toList := by
  show admitted T p ((BrainAbi.readNativeAct out).toList ++ (BrainAbi.readPayVecAct out).toList) = _
  have same : ∀ q : Purse, q.assetSpent = p.assetSpent → q.assetBudget = p.assetBudget → q.assetPlaces = p.assetPlaces →
      admitted T q (BrainAbi.readPayVecAct out).toList = admitted T p (BrainAbi.readPayVecAct out).toList := by
    intro q h1 h2 h3
    cases hp : BrainAbi.readPayVecAct out with
    | none => rfl
    | some a =>
      obtain ⟨to, ds, rfl⟩ := payVec_is hp
      show admitted T q [_] = admitted T p [_]
      rw [admitted_one, admitted_one]
      simp only [Purse.admits, h1, h2, h3]
      rfl
  cases hn : BrainAbi.readNativeAct out with
  | none => rfl
  | some a =>
    show admitted T p (a :: (BrainAbi.readPayVecAct out).toList) = admitted T p [a] ++ _
    rw [admitted_one, admitted_cons]
    by_cases h : p.admits T a = true
    · obtain ⟨h1, h2, h3⟩ := after_other T p (native_not_payVec hn)
      rw [ite_eq_left h, ite_eq_left h, same _ h1 h2 h3]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- What the act of lamports does, before the acts `B` of assets: `ok` is the test of its amount. -/
theorem native_comes {T : Terms} {p : Purse} {out : List Word} {k n : Word} {to : Dg} (hk : out.getD 3 0#64 = k) (hn : out.getD 8 0#64 = n)
    (ht : BrainAbi.dgOf out 4 = to) {ok : Prop} [Decidable ok]
    (hok : ok ↔ (k = 1#64 ∨ k = 2#64 ∨ k = 7#64) ∧ 0 < n.toNat ∧ SpendOk p.spent n.toNat T.epochCap p.budget T.reserve ∧ 0 < p.places)
    {B : List Act} (hB : B = [] ∨ ∃ to ds, B = [.payVec to ds]) (mem : List Nat) :
    let as := admitted T p (BrainAbi.readNativeAct out).toList ++ B
    paid as = (if ok then n.toNat else 0) ∧
      (∀ last e, duesOf last e 0 as =
        if ok then [⟨wide to, n.toNat, if k = 1#64 then .here else if k = 2#64 then .above else .call ⟨e, 0⟩, last⟩] else []) ∧
      (∀ c, (⟨mem, as⟩ : Outcome).wakes c = if k = 4#64 then some (c.slot + min n.toNat horizon) else none) ∧
      (⟨mem, as⟩ : Outcome).becomes = (if k = 5#64 then some (wide to) else none) ∧
      paidAssets as = paidAssets B ∧ ∀ last, assetDuesOf last as = assetDuesOf last B := by
  intro as
  have has : as = admitted T p (BrainAbi.readNativeAct out).toList ++ B := rfl
  clear_value as
  -- The acts are one, or none.
  have key : (ok ∧ (as = .pay (wide to) n.toNat :: B ∧ k = 1#64 ∨ as = .send (wide to) n.toNat :: B ∧ k = 2#64 ∨ as = .ask (wide to) n.toNat :: B ∧ k = 7#64)) ∨
      (¬ ok ∧ (as = .wake n.toNat :: B ∧ k = 4#64 ∨ as = .become (wide to) :: B ∧ k = 5#64 ∨ as = B ∧ k ≠ 4#64 ∧ k ≠ 5#64)) := by
    rw [readNative_eq hk hn ht] at has
    have spends : ∀ a : Act, a.cost = some n.toNat → (k = 1#64 ∨ k = 2#64 ∨ k = 7#64) → (p.admits T a = true ↔ ok) := by
      intro a hc hk
      have e : p.admits T a = decide (0 < n.toNat ∧ SpendOk p.spent n.toNat T.epochCap p.budget T.reserve ∧ 0 < p.places) := by
        cases a with
        | pay _ m | send _ m | write _ _ m | ask _ m => obtain rfl : m = n.toNat := Option.some.inj hc; rfl
        | wake _ | become _ | soon _ | payVec _ _ => cases hc
      rw [e, decide_eq_true_eq, hok]
      exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
    by_cases h1 : k = 1#64
    · rw [ite_eq_left h1] at has
      replace has : as = admitted T p [Act.pay (wide to) n.toNat] ++ B := has
      rw [admitted_one] at has
      by_cases h : ok
      · rw [ite_eq_left ((spends _ rfl (.inl h1)).2 h)] at has; exact .inl ⟨h, .inl ⟨has, h1⟩⟩
      · rw [ite_eq_right (fun a => h ((spends _ rfl (.inl h1)).1 a))] at has
        exact .inr ⟨h, .inr (.inr ⟨has, by rw [h1]; decide, by rw [h1]; decide⟩)⟩
    rw [ite_eq_right h1] at has
    by_cases h2 : k = 2#64
    · rw [ite_eq_left h2] at has
      replace has : as = admitted T p [Act.send (wide to) n.toNat] ++ B := has
      rw [admitted_one] at has
      by_cases h : ok
      · rw [ite_eq_left ((spends _ rfl (.inr (.inl h2))).2 h)] at has; exact .inl ⟨h, .inr (.inl ⟨has, h2⟩)⟩
      · rw [ite_eq_right (fun a => h ((spends _ rfl (.inr (.inl h2))).1 a))] at has
        exact .inr ⟨h, .inr (.inr ⟨has, by rw [h2]; decide, by rw [h2]; decide⟩)⟩
    rw [ite_eq_right h2] at has
    by_cases h4 : k = 4#64
    · have no : ¬ ok := fun h => by rcases (hok.1 h).1 with e | e | e <;> (rw [h4] at e; exact absurd e (by decide))
      rw [ite_eq_left h4] at has
      exact .inr ⟨no, .inl ⟨has, h4⟩⟩
    rw [ite_eq_right h4] at has
    by_cases h5 : k = 5#64
    · have no : ¬ ok := fun h => by rcases (hok.1 h).1 with e | e | e <;> (rw [h5] at e; exact absurd e (by decide))
      rw [ite_eq_left h5] at has
      exact .inr ⟨no, .inr (.inl ⟨has, h5⟩)⟩
    rw [ite_eq_right h5] at has
    by_cases h7 : k = 7#64
    · rw [ite_eq_left h7] at has
      replace has : as = admitted T p [Act.ask (wide to) n.toNat] ++ B := has
      rw [admitted_one] at has
      by_cases h : ok
      · rw [ite_eq_left ((spends _ rfl (.inr (.inr h7))).2 h)] at has; exact .inl ⟨h, .inr (.inr ⟨has, h7⟩)⟩
      · rw [ite_eq_right (fun a => h ((spends _ rfl (.inr (.inr h7))).1 a))] at has
        exact .inr ⟨h, .inr (.inr ⟨has, h4, h5⟩)⟩
    rw [ite_eq_right h7] at has
    exact .inr ⟨fun h => by rcases (hok.1 h).1 with e | e | e <;> contradiction, .inr (.inr ⟨has, h4, h5⟩)⟩
  clear has
  rcases key with ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h4, h5⟩⟩ <;>
    rcases hB with rfl | ⟨to', ds, rfl⟩ <;> simp only [h, ite_true, ite_false]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first | trivial | rfl | (rw [ite_eq_right h5]; rfl) | (rw [ite_eq_right h4]; rfl)

/-! ## A payment of assets -/

/-- One leg of a payment of assets, of which `s` is spent and `b` there. -/
def LegOk (T : Terms) (a : Asset) (n s b : Nat) : Prop :=
  a ≠ native ∧ 0 < n ∧ SpendOk s n (T.boundsAt a).1 b (T.boundsAt a).2

theorem trySpend_cons (T : Terms) (sp bg : List (Asset × Nat)) (a : Asset) (n : Nat) (rest : List (Asset × Nat)) :
    (trySpendAssetDeltas T sp bg ((a, n) :: rest)).isSome = true ↔ LegOk T a n (assocGet sp a) (assocGet bg a) ∧
      (trySpendAssetDeltas T (assocSet sp a (assocGet sp a + n)) (assocSet bg a (assocGet bg a - n)) rest).isSome = true := by
  unfold LegOk
  have e : trySpendAssetDeltas T sp bg ((a, n) :: rest) =
      if (a != native && decide (0 < n ∧ SpendOk (assocGet sp a) n (T.boundsAt a).1 (assocGet bg a) (T.boundsAt a).2)) = true then
        trySpendAssetDeltas T (assocSet sp a (assocGet sp a + n)) (assocSet bg a (assocGet bg a - n)) rest else none := rfl
  rw [e]
  by_cases h : (a != native && decide (0 < n ∧ SpendOk (assocGet sp a) n (T.boundsAt a).1 (assocGet bg a) (T.boundsAt a).2)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    exact ⟨fun t => ⟨h, t⟩, fun t => t.2⟩
  · rw [ite_eq_right h]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    exact ⟨fun t => (nomatch t), fun t => absurd t.1 h⟩

theorem totals_one (a : Asset) (n : Nat) : assetTotals [(a, n)] = [(a, n)] := by
  simp [assetTotals, deltaSumAt, List.eraseDups_cons]

theorem totals_two (a b : Asset) (n m : Nat) : assetTotals [(a, n), (b, m)] = if b = a then [(a, n + m)] else [(a, n), (b, m)] := by
  by_cases h : b = a
  · subst h; simp [assetTotals, deltaSumAt, List.eraseDups_cons]
  · have h' : a ≠ b := fun e => h e.symm
    simp [assetTotals, deltaSumAt, List.eraseDups_cons, h, h']

theorem admits_one (T : Terms) (p : Purse) (to : Key) (a : Asset) (n : Nat) :
    p.admits T (.payVec to [(a, n)]) = true ↔
      LegOk T a n (assocGet p.assetSpent a) (assocGet p.assetBudget a) ∧ n < 2 ^ 62 ∧ 1 ≤ p.assetPlaces := by
  have e : p.admits T (.payVec to [(a, n)]) =
      (decide ((assetTotals [(a, n)]).length ≤ p.assetPlaces) && (assetTotals [(a, n)]).all (fun d => decide (d.2 < 2 ^ 62)) &&
        (trySpendAssetDeltas T p.assetSpent p.assetBudget [(a, n)]).isSome) := rfl
  rw [e, totals_one, Bool.and_eq_true, trySpend_cons]
  simp only [List.length_singleton, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1, rfl⟩⟩

theorem admits_two (T : Terms) (p : Purse) (to : Key) (a b : Asset) (n m : Nat) :
    p.admits T (.payVec to [(a, n), (b, m)]) = true ↔
      LegOk T a n (assocGet p.assetSpent a) (assocGet p.assetBudget a) ∧
      LegOk T b m (if b = a then assocGet p.assetSpent a + n else assocGet p.assetSpent b)
        (if b = a then assocGet p.assetBudget a - n else assocGet p.assetBudget b) ∧
      (if b = a then n + m < 2 ^ 62 else n < 2 ^ 62 ∧ m < 2 ^ 62) ∧ (if b = a then 1 else 2) ≤ p.assetPlaces := by
  have e : p.admits T (.payVec to [(a, n), (b, m)]) =
      (decide ((assetTotals [(a, n), (b, m)]).length ≤ p.assetPlaces) && (assetTotals [(a, n), (b, m)]).all (fun d => decide (d.2 < 2 ^ 62)) &&
        (trySpendAssetDeltas T p.assetSpent p.assetBudget [(a, n), (b, m)]).isSome) := rfl
  rw [e, totals_two, Bool.and_eq_true, trySpend_cons, trySpend_cons, assocGet_set, assocGet_set]
  by_cases h : b = a
  · subst h
    simp only [ite_true, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2.2, h.2.2.1⟩, h.1, h.2.1, rfl⟩⟩
  · have h' : ¬ a = b := fun e => h e.symm
    simp only [h, h', ite_false, List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2.2, h.2.2.1⟩, h.1, h.2.1, rfl⟩⟩

/-- **The region's test of a leg is the agent's rule**, for amounts that a word holds. -/
theorem legWords_iff {T : Terms} (ft : FitsTermsBrain T) (a n : Word) {s b : Nat} (hs : s < 2 ^ 63) (hb : b < 2 ^ 63) :
    LegWords (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0) a n (w64 s) (w64 b) ↔
      n.toNat < lim ∧ LegOk T a n.toNat s b := by
  unfold LegWords LegOk
  by_cases ha : a = 0#64
  · exact ⟨fun h => absurd ha h.1, fun h => absurd ha h.2.1⟩
  have ha' : a ≠ native := ha
  rw [capsStep_eq_boundsAt T a ha']
  obtain ⟨hc, hr⟩ := boundsAt_fits ft a ha'
  dsimp only
  generalize (T.boundsAt a).1 = cap at *
  generalize (T.boundsAt a).2 = res at *
  unfold SpendOk
  unfold lim at *
  rw [w64_toNat (show b < 2 ^ 64 by omega), w64_toNat (show cap < 2 ^ 64 by omega), w64_toNat (show res < 2 ^ 64 by omega),
    show (n ≠ 0#64) ↔ n.toNat ≠ 0 from not_zero_iff]
  have add : n.toNat < 4611686018427387904 → (w64 s + n).toNat = s + n.toNat := fun h => by
    rw [show w64 s + n = w64 (s + n.toNat) by rw [← w64_add, w64_of_toNat], w64_toNat (by omega)]
  have sub : n.toNat ≤ b → (w64 b - n).toNat = b - n.toNat := fun h => by
    rw [show w64 b - n = w64 (b - n.toNat) by rw [← w64_sub h (by omega), w64_of_toNat], w64_toNat (by omega)]
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5⟩
    rw [add h2] at h4; rw [sub h3] at h5
    exact ⟨h2, ha', by omega, h4, h3, h5⟩
  · rintro ⟨h2, _, h1, h4, h3, h5⟩
    rw [add h2, sub h3]
    exact ⟨ha, by omega, h2, h3, h4, h5⟩

/-- **The region's test of a payment of assets is the purse's.** -/
theorem payWords_iff {T : Terms} (ft : FitsTermsBrain T) {p : Purse} (hs : ∀ x ∈ p.assetSpent, x.2 < lim) (hb : ∀ x ∈ p.assetBudget, x.2 < lim)
    {places : Word} (hp : places.toNat = p.assetPlaces) {k a0 n0 a1 n1 : Word} {to : Key} {act : Act}
    (hact : (if k = 1#64 then some (.payVec to [(a0, n0.toNat)]) else if k = 2#64 then some (.payVec to [(a0, n0.toNat), (a1, n1.toNat)]) else none) = some act) :
    PayWords (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0) (p.assetSpent.map fun x => numD x.1.toNat x.2 0 0)
      (p.assetBudget.map fun x => numD x.1.toNat x.2 0 0) k a0 n0 a1 n1 places ↔ p.admits T act = true := by
  have s0 := assocGet_lt hs a0; have b0 := assocGet_lt hb a0; have s1 := assocGet_lt hs a1; have b1 := assocGet_lt hb a1
  unfold PayWords
  rw [amountsStep_eq_assocGet, amountsStep_eq_assocGet, amountsStep_eq_assocGet, amountsStep_eq_assocGet, hp,
    legWords_iff ft a0 n0 (by unfold lim at s0; omega) (by unfold lim at b0; omega)]
  by_cases k1 : k = 1#64
  · rw [ite_eq_left k1] at hact
    obtain rfl := Option.some.inj hact
    subst k1
    have n1 : ¬ ((1#64 : Word) = 2#64 ∧ a1 = a0) := fun h => absurd h.1 (by decide)
    have n2 : ¬ ((1#64 : Word) = 2#64 ∧ ¬ a1 = a0) := fun h => absurd h.1 (by decide)
    rw [admits_one, ite_eq_right n1, ite_eq_right n2]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2.2.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, .inl rfl, h.2.1, h.2.2⟩⟩
  rw [ite_eq_right k1] at hact
  by_cases k2 : ¬ k = 2#64
  · rw [ite_eq_right k2] at hact; cases hact
  replace k2 := Classical.not_not.1 k2
  rw [ite_eq_left k2] at hact
  obtain rfl := Option.some.inj hact
  subst k2
  rw [admits_two]
  simp only [true_and, k1, false_or]
  by_cases h : a1 = a0
  · subst h
    simp only [ite_true, not_true_eq_false, ite_false]
    unfold lim at s0 b0
    -- The numbers of the second leg are what the first left.
    have add : w64 (assocGet p.assetSpent a1) + n0 = w64 (assocGet p.assetSpent a1 + n0.toNat) := by
      rw [← w64_add, w64_of_toNat]
    constructor
    · rintro ⟨⟨l0, g0⟩, r1, tot, pl⟩
      unfold lim at l0 tot
      have sub : w64 (assocGet p.assetBudget a1) - n0 = w64 (assocGet p.assetBudget a1 - n0.toNat) := by
        rw [← w64_sub g0.2.2.2.1 (by omega), w64_of_toNat]
      rw [add, sub, legWords_iff ft a1 n1 (by omega) (by omega)] at r1
      obtain ⟨l1, g1⟩ := r1
      unfold lim at l1
      have sum : (n0 + n1).toNat = n0.toNat + n1.toNat := by rw [BitVec.toNat_add]; omega
      rw [sum] at tot
      exact ⟨g0, g1, by omega, pl⟩
    · rintro ⟨g0, g1, tot, pl⟩
      have sub : w64 (assocGet p.assetBudget a1) - n0 = w64 (assocGet p.assetBudget a1 - n0.toNat) := by
        rw [← w64_sub g0.2.2.2.1 (by omega), w64_of_toNat]
      have sum : (n0 + n1).toNat = n0.toNat + n1.toNat := by rw [BitVec.toNat_add]; omega
      rw [add, sub, legWords_iff ft a1 n1 (by omega) (by omega), sum]
      unfold lim
      exact ⟨⟨by omega, g0⟩, ⟨by omega, g1⟩, by omega, pl⟩
  · simp only [h, ite_false, not_false_eq_true, ite_true]
    rw [legWords_iff ft a1 n1 (by unfold lim at s1; omega) (by unfold lim at b1; omega)]
    exact ⟨fun h => ⟨h.1.2, h.2.1.2, ⟨h.1.1, h.2.1.1⟩, h.2.2.2⟩, fun h => ⟨⟨h.2.2.1.1, h.1⟩, ⟨h.2.2.1.2, h.2.1⟩, h.2.2.1.1, h.2.2.2⟩⟩

/-- The region's test of the act of lamports is the purse's. -/
theorem nativeOk_iff {T : Terms} (ft : FitsTerms T) {mem : Heap} {S : Nat → Word} {spent budget places : Nat}
    (hs : spent < lim) (hb : budget < lim) (hp : places < word64)
    (e0 : (oldD mem 0).c = w64 spent) (e1 : (cellD mem (cX 0)).d = w64 budget) (e2 : (cellD mem (cX 1)).a = w64 places)
    (t0 : (termD mem 0).c = w64 T.epochCap) (t1 : (termD mem 0).b = w64 T.reserve) :
    NativeOk mem S ↔ (S (nameWords + 29) = 1#64 ∨ S (nameWords + 29) = 2#64 ∨ S (nameWords + 29) = 7#64) ∧ 0 < (S (nameWords + 34)).toNat ∧
      SpendOk spent (S (nameWords + 34)).toNat T.epochCap budget T.reserve ∧ 0 < places := by
  have hc := ft.cap; have hr := ft.reserve
  unfold NativeOk SpendOk
  rw [e0, e1, e2, t0, t1]
  generalize S (nameWords + 34) = n
  unfold lim at *
  rw [w64_toNat (show budget < 2 ^ 64 by omega), w64_toNat (show T.epochCap < 2 ^ 64 by omega), w64_toNat (show T.reserve < 2 ^ 64 by omega), not_zero_iff,
    show (w64 places ≠ 0#64) ↔ places ≠ 0 from not_congr (w64_eq_zero hp)]
  refine and_congr_right fun _ => ?_
  have add : n.toNat ≤ budget → (w64 spent + n).toNat = spent + n.toNat := fun h => by
    rw [show w64 spent + n = w64 (spent + n.toNat) by rw [← w64_add, w64_of_toNat], w64_toNat (by omega)]
  have sub : n.toNat ≤ budget → (w64 budget - n).toNat = budget - n.toNat := fun h => by
    rw [show w64 budget - n = w64 (budget - n.toNat) by rw [← w64_sub h (by omega), w64_of_toNat], w64_toNat (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [add h2] at h3; rw [sub h2] at h4
    exact ⟨by omega, ⟨h3, h2, h4⟩, by omega⟩
  · rintro ⟨h1, ⟨h3, h2, h4⟩, h5⟩
    rw [add h2, sub h2]
    exact ⟨by omega, h2, h3, h4, by omega⟩

/-! ## Context before and after a move -/

structure BrainBefore (H : Comp) (Q : Asked) (mem : Heap) (T : Terms) (s : Agent Reflex) : Prop where
  nb : ¬ Book.Broken H Q
  terms : IsTerms H (termD mem) T
  old : IsAgent H (oldD mem) s
  termsIn : TermsIn H Q T
  parts : PartsIn H Q s
  ft : FitsTermsBrain T
  fits : FitsBrain T s
  good : Good T s
  goodA : GoodAssets T s

theorem BrainBefore.toBase {H : Comp} {Q : Asked} {mem : Heap} {T : Terms} {s : Agent Reflex}
    (b : BrainBefore H Q mem T s) : Before H Q mem T s :=
  ⟨b.nb, b.terms, b.old, b.termsIn, b.parts, b.ft.toFitsTerms, b.fits.toFits, b.good⟩

structure BrainMoved (H : Comp) (Q : Asked) (mem : Heap) (T : Terms)
    (V : Digest → Prompt Reflex → Digest → Shown → Bool)
    (s : Agent Reflex) (m : Move Reflex) (t : Agent Reflex) : Prop where
  step : step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T (cellD mem cAt).b.toNat s m = some t
  after : IsAgent H (newD mem) t
  parts : PartsIn H Q t
  fits : FitsBrain T t
  goodA : GoodAssets T t
  gain : (cellD mem cAt).d = BitVec.ofInt 64 (m.gain (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T s)
  tx : InTx H (cellD mem cMe) (cellD mem cTx) s m

/-! ## Direct refinement for `fund`, `mail`, `pass`, `collect`, `lapse`, `cut`, and `crank` -/

section Moves

variable {H : Comp} {Q : Asked} {mem : Heap} {T : Terms} {s : Agent Reflex}
  {V : Digest → Prompt Reflex → Digest → Shown → Bool}

theorem brainFund_moves (b : BrainBefore H Q mem T s) (h : fundC mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨l₁, l₂, n0, keep⟩ := h
  have o := b.old
  rw [o.b0] at l₂ n0
  have e : w64 s.treasury + (cellD mem cAt).d = w64 (s.treasury + (cellD mem cAt).d.toNat) := by rw [← w64_add, w64_of_toNat]
  have t1 := b.fits.treasury
  change (w64 s.treasury + _).toNat < lim at l₂
  unfold lim at l₁ l₂ t1
  rw [e, w64_toNat (by omega)] at l₂
  have k : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9], newD mem i = oldD mem i := keep
  refine ⟨.fund (cellD mem cAt).d.toNat, _, ⟨rfl, ?_,
    ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, b.parts.dues, b.parts.next, b.parts.assets⟩,
    ⟨{ b.fits.toFits with treasury := l₂ }, b.fits.vaults, b.fits.adues, b.fits.cutAssets⟩,
    ⟨b.goodA.adues, b.goodA.cutA⟩, (word_nat _).trans (ofInt_nat _).symm, trivial⟩, fun _ e => by cases e⟩
  refine ⟨n0.trans (by show (⟨w64 s.treasury + _, _, _, _⟩ : Dg) = _; rw [e]; rfl),
    (k 1 (by decide)).trans o.b1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3,
    (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5, (k 6 (by decide)).trans o.b6,
    (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩

theorem brainMail_moves (b : BrainBefore H Q mem T s) (h : mailC H Q mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨l₀, inB, ⟨za, zb, zc⟩, least, gain, ⟨ws, len, qw, ew⟩, ql, room, l₁, l₂, n1, ⟨q5, n5⟩, tx, keep⟩ := h
  have o := b.old; have ft := b.ft.toFitsTerms
  have wb : T.withinBeacon (cellD mem cAt).b.toNat := by
    right; rw [b.terms.b2] at inB
    have hd : (numD T.delay T.depth 0 0).b.toNat = T.depth := numD_b (by have := ft.depth.2; omega)
    rw [pow2W_toNat (by rw [hd]; exact ft.depth.2), hd] at inB
    unfold lim at l₀
    rw [word_nat (cellD mem cAt).b, show (1#64 : Word) = w64 1 from rfl, w64_add, w64_toNat (by omega)] at inB
    exact inB
  have k : ∀ i ∈ [0, 2, 3, 4, 6, 7, 8, 9], newD mem i = oldD mem i := keep
  let l : Letter := ⟨wide (cellD mem (cX 0)), ws.map (·.toNat), (cellD mem (cX 1)).d.toNat⟩
  have wd : wordsD H l.words = cellD mem (cX 2) ∧ WordsIn H Q l.words := by
    unfold wordsD WordsIn
    have : (l.words.map fun n => numD n 0 0 0) = ws.map wordB := by
      show ((ws.map (·.toNat)).map _) = _
      rw [List.map_map]; refine List.map_congr_left fun w _ => ?_
      show (⟨w64 w.toNat, _, _, _⟩ : Dg) = _; rw [w64_of_toNat]; rfl
    rw [this]; exact ⟨ew, qw⟩
  have bl : l.blocks H = [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2)] := by
    unfold Letter.blocks; rw [wd.1, nar_wide]
    congr 2; unfold hiN; rw [hi_wide]; exact Dg.ext za.symm zb.symm zc.symm (w64_of_toNat _)
  have dg : l.dg H = chain H [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2)] := by unfold Letter.dg; rw [bl]
  have lin : LetterIn H Q l := ⟨wd.2, by rw [bl]; exact ql⟩
  have inboxLt : s.inbox.length < word64 := by have := b.good.inbox; have := ft.room; omega
  rw [b.terms.b0, numD_a (lt_word ft.least)] at least
  rw [b.terms.b1, numD_c (by have := ft.words; omega)] at len
  rw [b.terms.b1, o.b1, numD_a inboxLt, numD_b (by have := ft.room; omega)] at room
  have ff := b.fits.fees
  rw [o.b1] at l₂ n1
  change (w64 (fees s.inbox) + _).toNat < lim at l₂
  rw [word_nat (cellD mem (cX 1)).d, w64_add] at l₂
  unfold lim at l₁ l₂ ff
  rw [w64_toNat (by omega)] at l₂
  rw [← dg] at q5 n5 tx; rw [o.b5] at q5 n5
  have feesLt : fees (s.inbox ++ [l]) < lim := by rw [fees_one]; exact l₂
  have inboxFits : ∀ x ∈ s.inbox ++ [l], FitsLetter x := by
    intro x m
    rcases List.mem_append.1 m with m | m
    · exact b.fits.inbox x m
    · rw [List.mem_singleton.1 m]
      refine ⟨l₁, fun w mw => ?_⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 mw
      exact x.isLt
  have st : step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T (cellD mem cAt).b.toNat s (.mail l) =
      some { s with inbox := s.inbox ++ [l] } :=
    ite_eq_left ⟨least, by show (ws.map _).length ≤ _; rw [List.length_map]; exact len, room, wb⟩
  refine ⟨.mail l, _, ⟨st, ?_,
    ⟨b.parts.mind, b.parts.memory, b.parts.inbox.append lin q5, b.parts.cut, b.parts.dues, b.parts.next, b.parts.assets⟩,
    ⟨{ b.fits.toFits with fees := feesLt, inbox := inboxFits },
     b.fits.vaults, b.fits.adues, b.fits.cutAssets⟩,
    ⟨b.goodA.adues, b.goodA.cutA⟩, by rw [gain]; exact (word_nat _).trans (ofInt_nat _).symm,
    ⟨hi_wide _, (cellD mem cArg).c, by rw [show nar l.sender = cellD mem (cX 0) from nar_wide _]; exact tx⟩⟩,
    fun _ e => by cases e⟩
  refine ⟨(k 0 (by decide)).trans o.b0, n1.trans ?_, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3,
    (k 4 (by decide)).trans o.b4, n5.trans (letters_append _ _).symm, (k 6 (by decide)).trans o.b6,
    (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
  show (⟨w64 s.inbox.length + 1#64, w64 (fees s.inbox) + _, w64 s.dues.length, w64 0⟩ : Dg) =
    numD (s.inbox ++ [l]).length (fees (s.inbox ++ [l])) s.dues.length 0
  rw [show (1#64 : Word) = w64 1 from rfl, w64_add, fees_one, List.length_append, word_nat (cellD mem (cX 1)).d, w64_add]; rfl

theorem brainPass_moves (b : BrainBefore H Q mem T s) (h : passC H Q mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨l₀, gain, q, e, late, l₁, l₂, n0, n2, n6, keep⟩ := h
  obtain ⟨c, hc, _, fc, bl⟩ := cut_opened b.toBase q e
  have o := b.old; have k : ∀ i ∈ [1, 3, 4, 5, 7, 8, 9], newD mem i = oldD mem i := keep
  simp only [cutCells, Cut.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨c0, _⟩ := bl
  have f1 := fc.slot; have f2 := fc.reward; have f3 := b.fits.treasury; have f4 := b.fits.episode; have f5 := b.ft.lapse
  unfold lim at f1 f2 f3 f4 l₁ l₂
  rw [c0, b.terms.b1] at late
  change (w64 c.slot + w64 T.lapse).toNat < _ at late
  rw [w64_add, w64_toNat (by omega)] at late
  rw [c0, o.b0] at l₁ n0
  change (w64 s.treasury + w64 c.reward).toNat < _ at l₁
  rw [w64_add, w64_toNat (by omega)] at l₁
  rw [o.b0] at l₂; change (w64 s.episode + w64 1).toNat < _ at l₂
  rw [w64_add, w64_toNat (by omega)] at l₂
  have st : step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T (cellD mem cAt).b.toNat s .pass = some (s.passed c) :=
    (withheld_draw_never_blocks hc late).1
  have wk : ∀ n, (s.passed c).wakeAt = some n → n < word64 := fun n hn => by
    unfold Agent.passed at hn; dsimp only at hn; split at hn
    · cases hn
    · exact b.fits.wake n hn
  refine ⟨.pass, _, ⟨st, ?_,
    ⟨b.parts.mind, b.parts.memory, b.parts.inbox, fun _ h => (nomatch h), b.parts.dues, b.parts.next, b.parts.assets⟩,
    ⟨{ b.fits.toFits with treasury := l₁, episode := l₂, wake := wk, cut := fun _ h => (nomatch h) },
     b.fits.vaults, b.fits.adues, fun _ h => (nomatch h)⟩,
    ⟨b.goodA.adues, fun _ h => (nomatch h)⟩, gain, trivial⟩, fun _ e => by cases e⟩
  refine ⟨n0.trans (by show (⟨w64 s.treasury + w64 c.reward, _, _, w64 s.episode + w64 1⟩ : Dg) = _; rw [w64_add, w64_add]; rfl),
    (k 1 (by decide)).trans o.b1, n2.trans ?_, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4,
    (k 5 (by decide)).trans o.b5, n6, (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
  rw [c0, o.b2]
  show (if w64 c.woke.toNat ≠ 0#64 then _ else _) = wakeD (if c.woke then none else s.wakeAt)
  by_cases w : c.woke = true
  · rw [ite_eq_left (bool_word.2 w), w]; rfl
  · rw [ite_eq_right (fun h => w (bool_word.1 h)), ite_eq_right w]

theorem brainCollect_moves (b : BrainBefore H Q mem T s) (h : collectC H Q mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨q, w, gain, narrow, kind, here, above, letter, keep⟩ := h
  obtain ⟨i, d, hd, din, fd, bl, n7, i7, n1⟩ := due_opened b.toBase q w
  have o := b.old
  have k : ∀ i ∈ [0, 2, 3, 4, 5, 6, 8, 9], newD mem i = oldD mem i := keep
  simp only [dueCells, Due.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨x0, x1, x2, x3⟩ := bl
  have hz : hi d.to = Dg.zero := x2.symm.trans narrow
  rw [x0] at gain kind here above letter
  rw [x1] at here above letter
  rw [x3] at letter
  have noAsk : d.ask.isSome = false := by
    unfold Due.ask
    cases hw : d.way with
    | call a => rw [hw] at kind; exact absurd kind (by decide : ¬ (w64 3).toNat ≤ 2)
    | _ => rfl
  have st : step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T (cellD mem cAt).b.toNat s (.collect i) =
      some { s with dues := s.dues.eraseIdx i } := by
    show (s.dues[i]?).bind _ = _
    rw [hd]
    show (if d.ask.isSome = true then none else _) = _
    rw [noAsk]; rfl
  refine ⟨.collect i, _, ⟨st, ?_,
    ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, i7, b.parts.next, b.parts.assets⟩,
    ⟨{ b.fits.toFits with dues := fun x m => b.fits.dues x (List.mem_of_mem_eraseIdx m) },
     b.fits.vaults, b.fits.adues, b.fits.cutAssets⟩,
    ⟨b.goodA.adues, b.goodA.cutA⟩, ?_, ?_⟩, fun _ e => by cases e⟩
  · exact ⟨(k 0 (by decide)).trans o.b0, n1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3,
      (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5, (k 6 (by decide)).trans o.b6, n7,
      (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
  · rw [gain]
    show 0#64 - w64 d.lamports = BitVec.ofInt 64 (-((((s.dues[i]?).map (·.lamports)).getD 0 : Nat) : Int))
    rw [hd]; exact (ofInt_neg _).symm
  · intro d' hd'
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    refine ⟨hz, ?_⟩
    cases hw : d.way with
    | here => rw [hw] at here; exact here rfl
    | above => rw [hw] at above; exact above rfl
    | call a => rw [hw] at kind; exact absurd kind (by decide : ¬ (w64 3).toNat ≤ 2)
    | letter ws =>
      rw [hw] at letter
      refine ⟨(cellD mem cArg).d, (letter rfl).trans ?_⟩
      have bl : Letter.blocks H ⟨wide (cellD mem cMe), ws, d.lamports⟩ = [cellD mem cMe, ⟨0#64, 0#64, 0#64, w64 d.lamports⟩, wordsD H ws] := by
        unfold Letter.blocks hiN
        rw [show nar (wide (cellD mem cMe)) = _ from nar_wide _, show hi (wide (cellD mem cMe)) = _ from hi_wide _]
        rfl
      unfold Letter.dg
      rw [bl]
      rfl

theorem brainLapse_moves (b : BrainBefore H Q mem T s) (h : lapseC H Q mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨q, w, gain, late, l₁, n0, keep⟩ := h
  obtain ⟨i, d, hd, din, fd, bl, n7, i7, n1⟩ := due_opened b.toBase q w
  have o := b.old
  have k : ∀ i ∈ [2, 3, 4, 5, 6, 8, 9], newD mem i = oldD mem i := keep
  simp only [dueCells, Due.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨x0, _⟩ := bl
  have f1 := fd.lamports; have f3 := b.fits.treasury
  unfold lim at f1 f3 l₁
  rw [x0, numD_c fd.last] at late
  rw [x0, o.b0] at l₁ n0
  change (w64 s.treasury + w64 d.lamports).toNat < _ at l₁
  rw [w64_add, w64_toNat (by omega)] at l₁
  have st : step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T (cellD mem cAt).b.toNat s (.lapse i) =
      some { s with dues := s.dues.eraseIdx i, treasury := s.treasury + d.lamports } := by
    show (s.dues[i]?).bind _ = _
    rw [hd]; exact ite_eq_left late
  refine ⟨.lapse i, _, ⟨st, ?_,
    ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, i7, b.parts.next, b.parts.assets⟩,
    ⟨{ b.fits.toFits with treasury := l₁, dues := fun x m => b.fits.dues x (List.mem_of_mem_eraseIdx m) },
     b.fits.vaults, b.fits.adues, b.fits.cutAssets⟩,
    ⟨b.goodA.adues, b.goodA.cutA⟩, gain, trivial⟩, fun _ e => by cases e⟩
  refine ⟨n0.trans ?_, n1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4,
    (k 5 (by decide)).trans o.b5, (k 6 (by decide)).trans o.b6, n7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
  show (⟨w64 s.treasury + w64 d.lamports, _, _, _⟩ : Dg) = _
  rw [w64_add]; rfl

set_option maxHeartbeats 8000000 in
/-- **A cut**, of an agent that may have other assets: the vaults of an epoch that is over begin again, and what the cut says is spent
and there is of the vaults after that. -/
theorem brainCut_moves (b : BrainBefore H Q mem T s) (h : brainCutC H Q mem) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
  obtain ⟨l₀, inB, gain, o6, ⟨e₁, e₂⟩, ⟨ho9p, hqo9⟩, ⟨vs, vd0, qv1, ev1, qv2, ev2, qv3, ev3, qv4, ev4⟩,
    ⟨ads, lenAds, qads, eads⟩, ⟨hn9p, hqn9⟩, hqc3, own_, qc, n6, n0, n1, n5, keep⟩ := h
  have o := b.old
  have ft := b.ft.toFitsTerms
  have fs := b.fits.toFits
  have wb : T.withinBeacon (cellD mem cAt).b.toNat := by
    right
    rw [b.terms.b2] at inB
    have hd : (numD T.delay T.depth 0 0).b.toNat = T.depth := numD_b (by have := ft.depth.2; omega)
    rw [pow2W_toNat (by rw [hd]; exact ft.depth.2), hd] at inB
    unfold lim at l₀
    rw [word_nat (cellD mem cAt).b, show (1#64 : Word) = w64 1 from rfl, w64_add, w64_toNat (by omega)] at inB
    exact inB
  have k : ∀ i ∈ [2, 3, 4, 7, 8], newD mem i = oldD mem i := keep
  have none_ : s.cut = none := by
    rw [o.b6] at o6
    cases hc : s.cut with
    | none => rfl
    | some c => rw [hc] at o6; exact absurd o6 (chain_ne_zero b.nb (b.parts.cut c hc).whole (by simp [Cut.blocks]))
  -- The vaults and the payments of assets that were opened are the agent's.
  rw [o.b9] at ho9p
  obtain ⟨hovEq, hoadEq⟩ := pairD_inj b.nb (asked_pair hqo9) b.parts.assets.pair ho9p
  have hvsEq : vs = s.assetVaults.map vaultBlock := chain_eq b.nb qv1 b.parts.assets.vaults (ev1.trans hovEq)
  have hadsEq : ads = s.assetDues.map fun d => chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas] :=
    chain_eq b.nb qads b.parts.assets.dues (eads.trans hoadEq)
  have hadLen : (cellD mem cADuesArg).b.toNat = s.assetDues.length := by
    rw [← lenAds, hadsEq, List.length_map]
  have r1 := ft.room; have f1 := fs.treasury; have f2 := ft.bounty; have f3 := ft.cap; have f4 := b.good.cap
  have f5 := ft.reserve; have f6 := fs.fees; have f7 := b.good.inbox; have f8 := b.good.dues; have f9 := b.goodA.adues
  unfold lim at l₀ f1 f2 f3 f5 f6
  have oa : (oldD mem 1).a = w64 s.inbox.length := by rw [o.b1]; rfl
  have ob : (oldD mem 1).b = w64 (fees s.inbox) := by rw [o.b1]; rfl
  have oc : (oldD mem 1).c = w64 s.dues.length := by rw [o.b1]; rfl
  have od : (oldD mem 1).d = w64 0 := by rw [o.b1]; rfl
  have za : (oldD mem 0).a = w64 s.treasury := by rw [o.b0]; rfl
  have zb : (oldD mem 0).b = w64 s.epoch := by rw [o.b0]; rfl
  have zc : (oldD mem 0).c = w64 s.spent := by rw [o.b0]; rfl
  have zd : (oldD mem 0).d = w64 s.episode := by rw [o.b0]; rfl
  have t0b : (termD mem 0).b = w64 T.reserve := by rw [b.terms.b0]; rfl
  have t0c : (termD mem 0).c = w64 T.epochCap := by rw [b.terms.b0]; rfl
  have t0d : (termD mem 0).d = w64 T.epochSlots := by rw [b.terms.b0]; rfl
  have t1a : (termD mem 1).a = w64 T.bounty := by rw [b.terms.b1]; rfl
  have t1b : (termD mem 1).b = w64 T.room := by rw [b.terms.b1]; rfl
  rw [t0d, w64_toNat ft.epoch] at e₁ e₂
  have q := div_of e₁ e₂
  generalize hslot : (cellD mem cAt).b.toNat = slot at *
  have slotW : (cellD mem cAt).b = w64 slot := by rw [← hslot, w64_of_toNat]
  have epochW : (newD mem 0).b = w64 (slot / T.epochSlots) := by rw [q, w64_of_toNat]
  have small : slot / T.epochSlots < word64 := by have := Nat.div_le_self slot T.epochSlots; omega
  have sameEp : (newD mem 0).b = (oldD mem 0).b ↔ slot / T.epochSlots = s.epoch := by
    rw [epochW, zb]
    exact ⟨Book.w64_inj small fs.epoch, fun e => by rw [e]⟩
  -- The vaults after it, and what the cut says of them.
  let vaults := resetVaultEpoch (slot / T.epochSlots == s.epoch) s.assetVaults
  obtain ⟨b1, b2, b3⟩ := vaultsCut_blocks s.assetVaults (slot / T.epochSlots == s.epoch)
  have sameB : (newD mem 0).b = (oldD mem 0).b ↔ (slot / T.epochSlots == s.epoch) = true := by rw [sameEp, beq_iff_eq]
  rw [hvsEq] at qv2 ev2 qv3 ev3 qv4 ev4
  simp only [sameB] at qv2 ev2 qv3 ev3
  rw [b1] at qv2 ev2
  rw [b2] at qv3 ev3
  rw [b3] at qv4 ev4
  have hsp : amountsD H (vaults.map fun v => (v.asset, v.spent)) = cellD mem cCutASpent := ev3
  have hbg : amountsD H (vaults.map fun v => (v.asset, v.treasury)) = cellD mem cCutABudgets := ev4
  have hVfits : ∀ v ∈ vaults, FitsAssetVault v := by
    intro v hv
    change v ∈ (if _ then _ else _) at hv
    split at hv
    · exact b.fits.vaults v hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact ⟨(b.fits.vaults u hu).treasury, by show 0 < lim; decide⟩
  -- The numbers.
  have used_ : (if (newD mem 0).b = (oldD mem 0).b then (oldD mem 0).c else 0#64) = w64 (s.used T slot) := by
    unfold Agent.used
    by_cases p : slot / T.epochSlots = s.epoch
    · rw [ite_eq_left (sameEp.2 p), ite_eq_left p, zc]
    · rw [ite_eq_right (fun h => p (sameEp.1 h)), ite_eq_right p]; rfl
  have usedLe : s.used T slot ≤ T.epochCap := b.good.used slot
  have due_ : ((oldD mem 2).a ≠ 0#64 ∧ (oldD mem 2).b.toNat ≤ slot) ↔ s.due slot = true := by
    rw [o.b2]
    unfold Agent.due
    cases w : s.wakeAt with
    | none => simp [wakeD, Dg.zero]
    | some n =>
      simp only [wakeD, Option.map_some, Option.getD_some, decide_eq_true_eq]
      rw [numD_b (fs.wake n w)]
      exact ⟨fun h => h.2, fun h => ⟨by show w64 1 ≠ 0#64; decide, h⟩⟩
  have hasW : (w64 s.inbox.length ≠ 0#64) ↔ s.inbox ≠ [] := by
    rw [Ne, w64_eq_zero (by omega), List.length_eq_zero_iff]
  have placesW : (if (termD mem 1).b.toNat < (oldD mem 1).c.toNat then 0#64 else (termD mem 1).b - (oldD mem 1).c) = w64 (T.room - s.dues.length) := by
    rw [t1b, oc, w64_toNat (by omega), w64_toNat (by omega), ite_eq_right (by omega), w64_sub f8 (by omega)]
  have aPlacesW : (if (termD mem 1).b.toNat < (cellD mem cADuesArg).b.toNat then 0#64 else (termD mem 1).b - (cellD mem cADuesArg).b) =
      w64 (T.room - s.assetDues.length) := by
    have e : (cellD mem cADuesArg).b = w64 s.assetDues.length := by rw [← hadLen, w64_of_toNat]
    rw [t1b, e, w64_toNat (by omega), w64_toNat (by omega), ite_eq_right (by omega), w64_sub f9 (by omega)]
  have after : ∀ (t : Agent Reflex) (c : Cut) (own : Nat), own ≤ s.treasury → s.used T slot + own ≤ T.epochCap →
      t = { s with inbox := [], treasury := s.treasury - own, epoch := slot / T.epochSlots, spent := s.used T slot + own, assetVaults := vaults, cut := some c } →
      (if (oldD mem 1).a ≠ 0#64 then 0#64 else (termD mem 1).a) = w64 own →
      c = ⟨slot, s.inbox, s.due slot, if s.inbox ≠ [] then fees s.inbox else T.bounty, s.treasury - own, T.room - s.dues.length,
        vaults.map fun v => (v.asset, v.spent), vaults.map fun v => (v.asset, v.treasury), T.room - s.assetDues.length⟩ →
      (s.inbox ≠ [] ∨ s.due slot = true) →
      step (brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V) T slot s .cut = some t →
      ∃ m t, BrainMoved H Q mem T V s m t ∧ (∀ x, m ≠ .crank x) := by
    intro t c own le cap ht hown hcut some_ st
    have cb : c.blocks H = [⟨w64 slot, w64 (s.due slot).toNat, w64 (if s.inbox ≠ [] then fees s.inbox else T.bounty), w64 (s.treasury - own)⟩,
        ⟨w64 (T.room - s.dues.length), w64 (T.room - s.assetDues.length), 0#64, 0#64⟩,
        lettersD H s.inbox, pairD H (cellD mem cCutASpent) (cellD mem cCutABudgets)] := by
      rw [hcut, ← hsp, ← hbg]; rfl
    have cells : [(⟨(cellD mem cAt).b, if (oldD mem 2).a ≠ 0#64 ∧ (oldD mem 2).b.toNat ≤ slot then 1#64 else 0#64,
        if (oldD mem 1).a ≠ 0#64 then (oldD mem 1).b else (termD mem 1).a,
        (oldD mem 0).a - if (oldD mem 1).a ≠ 0#64 then 0#64 else (termD mem 1).a⟩ : Dg),
        ⟨if (termD mem 1).b.toNat < (oldD mem 1).c.toNat then 0#64 else (termD mem 1).b - (oldD mem 1).c,
         if (termD mem 1).b.toNat < (cellD mem cADuesArg).b.toNat then 0#64 else (termD mem 1).b - (cellD mem cADuesArg).b, 0#64, 0#64⟩,
        oldD mem 5, pairD H (cellD mem cCutASpent) (cellD mem cCutABudgets)] = c.blocks H := by
      rw [cb, hown, placesW, aPlacesW, slotW, za, w64_sub le (lt_word fs.treasury), o.b5]
      congr 2
      · by_cases d : s.due slot = true
        · rw [ite_eq_left (due_.2 d), d]; rfl
        · rw [ite_eq_right (fun h => d (due_.1 h)), Bool.eq_false_iff.2 d]; rfl
      · rw [oa, ob, t1a]
        by_cases p : s.inbox ≠ []
        · rw [ite_eq_left (hasW.2 p), ite_eq_left p]
        · rw [ite_eq_right (fun h => p (hasW.1 h)), ite_eq_right p]
    rw [cells] at qc n6
    have cin : CutIn H Q c := by
      refine ⟨by rw [hcut]; exact b.parts.inbox, by rw [hcut]; exact qv3, by rw [hcut]; exact qv4, ?_, qc⟩
      rw [hcut]
      show PairIn Q (amountsD H (vaults.map fun v => (v.asset, v.spent))) (amountsD H (vaults.map fun v => (v.asset, v.treasury)))
      rw [hsp, hbg]; exact asked_pair hqc3
    have rew : (if s.inbox ≠ [] then fees s.inbox else T.bounty) < lim := by unfold lim; split <;> omega
    refine ⟨.cut, t, ⟨by rw [hslot]; exact st, ?_, ?_, ?_, ?_, gain, trivial⟩, fun _ e => by cases e⟩
    · rw [ht]
      refine ⟨n0.trans ?_, n1.trans ?_, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3,
        (k 4 (by decide)).trans o.b4, n5, n6, (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, ?_⟩
      · rw [hown, used_, za, w64_sub le (lt_word fs.treasury), w64_add, zd, epochW]; rfl
      · rw [oc, od]; rfl
      · rw [hn9p, ← ev2, hoadEq]; rfl
    · rw [ht]
      refine ⟨b.parts.mind, b.parts.memory, ⟨fun _ h => (nomatch h), trivial⟩, fun x h => by cases h; exact cin, b.parts.dues, b.parts.next,
        ⟨qv2, b.parts.assets.dues, ?_⟩⟩
      refine asked_pair ?_
      rw [← ev2, hoadEq] at hqn9
      exact hqn9
    · rw [ht]
      refine ⟨{ fs with treasury := by unfold lim; dsimp only; omega, epoch := small, fees := (by decide : fees ([] : List Letter) < lim)
                        inbox := fun _ h => (nomatch h), cut := fun x h => ?_ }, hVfits, b.fits.adues, fun x h => ?_⟩
      · obtain rfl := Option.some.inj h
        rw [hcut]
        exact ⟨l₀, rew, some_, fs.inbox⟩
      · obtain rfl := Option.some.inj h
        rw [hcut]
        refine ⟨fun x hx => ?_, fun x hx => ?_, Nat.sub_le ..⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact (hVfits v hv).spent
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact (hVfits v hv).treasury
    · rw [ht]
      refine ⟨b.goodA.adues, fun x h => ?_⟩
      obtain rfl := Option.some.inj h
      rw [hcut]
      show s.assetDues.length + (T.room - s.assetDues.length) ≤ T.room
      omega
  -- With letters, and with none.
  by_cases p : s.inbox ≠ []
  · refine after _ _ 0 (Nat.zero_le _) (by omega) rfl (by rw [oa, ite_eq_left (hasW.2 p)]; rfl) rfl (.inl p) ?_
    show s.cutOff T slot = _
    unfold Agent.cutOff
    simp only [none_, Option.isSome_none, Bool.false_eq_true, wb, not_true_eq_false, or_self, ite_false, Nat.sub_zero, Nat.add_zero]
    rw [ite_eq_left p, ite_eq_left p]
  · have ow : (oldD mem 1).a = 0#64 := by rw [oa]; exact Classical.byContradiction fun h => p (hasW.1 h)
    obtain ⟨d, some_, g₁, g₂, g₃⟩ := own_ ow
    have d := due_.1 d
    rw [ite_eq_right (not_not_intro ow), t1a] at g₁ g₂ g₃
    rw [t1a, Ne, w64_eq_zero (lt_word ft.bounty)] at some_
    rw [za, w64_toNat (lt_word ft.bounty), w64_toNat (lt_word fs.treasury)] at g₁
    rw [used_, w64_add, t0c, w64_toNat (by omega), w64_toNat (lt_word ft.cap)] at g₂
    rw [za, w64_sub g₁ (lt_word fs.treasury), t0b, w64_toNat (lt_word ft.reserve), w64_toNat (by omega)] at g₃
    refine after _ _ T.bounty g₁ g₂ rfl (by rw [ite_eq_right (not_not_intro ow), t1a]) rfl (.inr d) ?_
    show s.cutOff T slot = _
    unfold Agent.cutOff
    have em : s.inbox = [] := Classical.not_not.1 p
    simp only [none_, Option.isSome_none, Bool.false_eq_true, wb, not_true_eq_false, or_self, ite_false]
    rw [ite_eq_right p, ite_eq_left ⟨d, by omega, g₂, g₁, g₃⟩, ite_eq_right p, em, d]

set_option maxHeartbeats 16000000 in
/-- **`Mind.vk` crank refinement**: proves that `brainCrankC` establishes
`step (brainHost H T (wide me) (drawOf H Q T) V) T slot s (.crank (some ⟨outWords, []⟩)) = some t`
for any verifier oracle `V` accepting the `TransparentMachine`-checked output words on the
exact `BrainAbi.inWords` prompt and `seedD` context! -/
theorem brainCrank_moves {CallOk : SRec → Prop} (b : BrainBefore H Q mem T s)
    (h : brainCrankC H Q CallOk mem (T.dg H)) :
    ∃ (c : Cut) (draw brainDesc : Dg) (base : Word) (inp outWords : List Word),
      s.cut = some c ∧
      s.mind = .vk (wide brainDesc) ∧
      brainDesc ≠ Dg.zero ∧
      0 < base.toNat ∧
      Checked CallOk mem base brainDesc ∧
      T.Draws H Q (c.slot + 1) (wide draw) ∧
      inp = (List.range 26).map (fun i => outOf mem base (nameWords + i)) ∧
      outWords = (List.range 18).map (fun i => outOf mem base (nameWords + 26 + i)) ∧
      BrainAbi.inWords H (cellD mem cMe) (s.asks c) draw = some inp ∧
      seedD H (cellD mem cMe) (T.dg H) (s.asks c) draw = dgS (outOf mem base) (nameWords + 44) ∧
      ∀ (V : Digest → Prompt Reflex → Digest → Shown → Bool),
        V (wide brainDesc) (s.asks c) (wide (seedD H (cellD mem cMe) (T.dg H) (s.asks c) draw)) ⟨outWords, []⟩ = true →
        ∃ t, BrainMoved H Q mem T V s (.crank (some ⟨outWords, []⟩)) t := by
  obtain ⟨op, hbpPos, hChecked, asked, native, ⟨payVecOk, pays⟩, hn6, hGain, hKeep⟩ := h
  obtain ⟨lAt, qCut, eCut, hEarly, hLate, ⟨rs, xs, rne, qrs, ers, qxs, exs, hop⟩, qSeed,
    hbdNe, qMind, eMind, hMemLe, hMem0, hMem1, hMem2, ⟨ls, eachL, qL, eL, hLenW, hFirstL⟩, hObsQ⟩ := op
  -- 1. Open Cut `c`.
  obtain ⟨c, hc, ci, fc, bl⟩ := cut_opened b.toBase qCut eCut
  simp only [cutCells, Cut.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨hc0, hc1, hc2, hc3⟩ := bl
  have o := b.old; have ft := b.ft; have fs := b.fits
  have hCA := fs.cutAssets c hc
  -- 2. Open Mind.vk (wide brainDesc) with hi = 0.
  have hMindVk : s.mind = .vk (wide (cellD mem cBrainDesc)) := by
    rw [o.b3] at eMind
    cases hm : s.mind with
    | reflex r =>
      rw [hm] at eMind
      have hmi := b.parts.mind; rw [hm] at hmi
      have hce := chain_eq b.nb qMind hmi.2 eMind
      simp only [List.cons.injEq] at hce
      have : (2#64 : Word) = 1#64 := congrArg Dg.b hce.1
      exact absurd this (by decide)
    | vk d =>
      rw [hm] at eMind
      have hmi := b.parts.mind; rw [hm] at hmi
      have hce := chain_eq b.nb qMind hmi eMind
      simp only [List.cons.injEq, and_true] at hce
      have hd : d = wide (cellD mem cBrainDesc) := by
        rw [← wide_nar hce.2.2.symm, hce.2.1]
      rw [hd]
  -- 3. Open Beacon draw for c.slot + 1.
  rw [b.terms.b3] at ers
  have hrsEq : rs = T.roots.map nar := chain_eq b.nb qrs b.termsIn.roots ers
  have hRootsNe : T.roots ≠ [] := fun e => rne (by rw [hrsEq, e]; rfl)
  have hSlotSucc : ((cellD mem (cX 0)).a + 1#64).toNat = c.slot + 1 := by
    rw [hc0]; unfold numD; rw [show (1#64 : Word) = w64 1 from rfl, w64_add, w64_toNat (by have := fc.slot; unfold lim at this; omega)]
  have hDepthEq : (termD mem 2).b.toNat = T.depth := by
    rw [b.terms.b2]; exact numD_b (by have := ft.depth.2; omega)
  rw [hrsEq, hDepthEq, hSlotSucc] at hop
  have hDraws : T.Draws H Q (c.slot + 1) (wide (cellD mem cDraw)) :=
    ⟨hRootsNe, xs, hop, qxs, by rw [exs]⟩
  -- 4. Open preMemory (length ≤ 2) -> exact match with `s.memory`.
  have hPreMem : s.memory.length ≤ 2 ∧
      w64 (s.memory[0]?.getD 0) = (cellD mem cBrainPtr).b ∧
      w64 (s.memory[1]?.getD 0) = (cellD mem cBrainPtr).c := by
    have hml : (cellD mem cBrainPtr).d = 0#64 ∨ (cellD mem cBrainPtr).d = 1#64 ∨ (cellD mem cBrainPtr).d = 2#64 := by
      have : (cellD mem cBrainPtr).d.toNat ≤ 2 := hMemLe
      have h0 : (cellD mem cBrainPtr).d = BitVec.ofNat 64 (cellD mem cBrainPtr).d.toNat := (w64_of_toNat _).symm
      rcases (show (cellD mem cBrainPtr).d.toNat = 0 ∨ (cellD mem cBrainPtr).d.toNat = 1 ∨ (cellD mem cBrainPtr).d.toNat = 2 by omega) with e | e | e
      · left; rw [h0, e]
      · right; left; rw [h0, e]
      · right; right; rw [h0, e]
    rcases hml with hz0 | hz1 | hz2
    · obtain ⟨hb0, hc0', ho4z⟩ := hMem0 hz0
      rw [o.b4] at ho4z
      have hnil : s.memory = [] := List.map_eq_nil_iff.1 (nil_of_chain b.nb b.parts.memory ho4z)
      rw [hnil, hb0, hc0']; exact ⟨by decide, rfl, rfl⟩
    · obtain ⟨hc0', hq1, he1⟩ := hMem1 hz1
      rw [o.b4] at he1
      have hce := chain_eq b.nb (l := [wordB (cellD mem cBrainPtr).b]) ⟨hq1, trivial⟩ b.parts.memory he1
      cases hm : s.memory with
      | nil => rw [hm] at hce; cases hce
      | cons m0 rest =>
        rw [hm] at hce
        cases rest with
        | cons _ _ => have bad := congrArg List.length hce; simp at bad
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hce
          have hm0 : w64 m0 = (cellD mem cBrainPtr).b := (congrArg Dg.a hce).symm
          rw [hc0']; exact ⟨by change 1 ≤ 2; decide, hm0, rfl⟩
    · obtain ⟨hq1, hq2, he2⟩ := hMem2 hz2
      rw [o.b4] at he2
      have hce := chain_eq b.nb (l := [wordB (cellD mem cBrainPtr).b, wordB (cellD mem cBrainPtr).c]) ⟨hq1, hq2, trivial⟩ b.parts.memory he2
      cases hm : s.memory with
      | nil => rw [hm] at hce; cases hce
      | cons m0 rest =>
        rw [hm] at hce
        cases rest with
        | nil => have bad := congrArg List.length hce; simp at bad
        | cons m1 rest2 =>
          cases rest2 with
          | cons _ _ => have bad := congrArg List.length hce; simp at bad
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hce
            exact ⟨Nat.le_refl 2, (congrArg Dg.a hce.1).symm, (congrArg Dg.a hce.2).symm⟩
  -- 5. Open cut.letters -> `BrainAbi.firstObs c.letters` matches `(cObsSender, cObsWords)`.
  rw [hc2] at eL
  have hLsEq := chain_eq b.nb qL ci.letters.whole eL
  have hObsEq : (cellD mem cObsWords).a = w64 c.letters.length ∧
      cellD mem cObsSender = (BrainAbi.firstObs c.letters).1 ∧
      (cellD mem cObsWords).b = w64 (BrainAbi.firstObs c.letters).2.1 ∧
      (cellD mem cObsWords).c = w64 (BrainAbi.firstObs c.letters).2.2.1 ∧
      (cellD mem cObsWords).d = w64 (BrainAbi.firstObs c.letters).2.2.2 := by
    have hlenEq : ls.length = c.letters.length := by simpa using congrArg List.length hLsEq
    rw [hlenEq] at hLenW
    cases hcl : c.letters with
    | nil =>
      have hlnil : ls = [] := List.eq_nil_of_length_eq_zero (by rw [hlenEq, hcl]; rfl)
      rw [hlnil] at hFirstL
      exact ⟨by rw [← hcl]; exact hLenW, hFirstL.1, by rw [hFirstL.2]; rfl, by rw [hFirstL.2]; rfl, by rw [hFirstL.2]; rfl⟩
    | cons l0 rest =>
      cases hls : ls with
      | nil => rw [hls, hcl] at hlenEq; cases hlenEq
      | cons lW lsRest =>
        rw [hls] at hFirstL eachL
        rw [hls, hcl, List.map_cons, List.map_cons, List.cons.injEq] at hLsEq
        have hEach0 := eachL lW List.mem_cons_self
        have hl0in := ci.letters.each l0 (by rw [hcl]; exact List.mem_cons_self)
        have hblk := chain_eq b.nb hEach0.2 hl0in.whole hLsEq.1
        simp only [Letter.blocks, List.cons.injEq, and_true] at hblk
        have hws := chain_eq b.nb hEach0.1 hl0in.words hblk.2.2
        have hget : ∀ k, lW.words.getD k 0#64 = w64 (l0.words[k]?.getD 0) := fun k => by
          have hg := congrArg (fun xs : List Dg => (xs.getD k Dg.zero).a) hws
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hg
          cases hk : lW.words[k]? <;> cases hk' : l0.words[k]? <;> simp_all [wordB, numD, Dg.zero, w64]
        refine ⟨by rw [← hcl]; exact hLenW, hFirstL.1.trans hblk.1, ?_, ?_, ?_⟩
        · rw [hFirstL.2]; exact hget 0
        · rw [hFirstL.2]; exact hget 1
        · rw [hFirstL.2]; exact hget 2
  -- The words of the brain's proof are the ones that the prompt has, and its context is the seed.
  let S := outOf mem (cellD mem cBrainPtr).a
  change CrankPays H Q mem S payVecOk at pays
  let outWords := (List.range 18).map fun i => S (nameWords + 26 + i)
  have hInWords : BrainAbi.inWords H (cellD mem cMe) (s.asks c) (cellD mem cDraw) = some ((List.range 26).map fun i => S (nameWords + i)) := by
    have e : BrainAbi.inWords H (cellD mem cMe) (s.asks c) (cellD mem cDraw) = some
        ((cellD mem cMe).words ++ (wordsD H s.memory).words ++ [w64 s.episode, w64 c.slot, w64 c.budget, w64 s.spent] ++
          (H (lettersD H c.letters) (cellD mem cDraw)).words ++ [w64 c.letters.length] ++ (BrainAbi.firstObs c.letters).1.words ++
          [w64 (BrainAbi.firstObs c.letters).2.1, w64 (BrainAbi.firstObs c.letters).2.2.1, w64 (BrainAbi.firstObs c.letters).2.2.2,
            w64 (s.memory[0]?.getD 0), w64 (s.memory[1]?.getD 0)]) := by
      unfold BrainAbi.inWords
      exact ite_eq_left hPreMem.1
    rw [e, ← asked.me, ← o.b4, ← asked.memory, ← show (oldD mem 0).d = w64 s.episode by rw [o.b0]; rfl, ← asked.episode,
      ← show (cellD mem (cX 0)).a = w64 c.slot by rw [hc0]; rfl, ← asked.slot,
      ← show (cellD mem (cX 0)).d = w64 c.budget by rw [hc0]; rfl, ← asked.budget,
      ← show (oldD mem 0).c = w64 s.spent by rw [o.b0]; rfl, ← asked.spent, ← hc2, ← asked.root, ← hObsEq.1, ← asked.count,
      ← hObsEq.2.1, ← asked.sender, ← hObsEq.2.2.1, ← asked.word0, ← hObsEq.2.2.2.1, ← asked.word1, ← hObsEq.2.2.2.2, ← asked.word2,
      hPreMem.2.1, ← asked.mem0, hPreMem.2.2, ← asked.mem1]
    rfl
  have hSeedEq : seedD H (cellD mem cMe) (T.dg H) (s.asks c) (cellD mem cDraw) = dgS S (nameWords + 44) := by
    rw [asked.seed]
    unfold seedCells
    rw [o.b0, o.b3, o.b4, o.b6, hc]; rfl
  refine ⟨c, cellD mem cDraw, cellD mem cBrainDesc, (cellD mem cBrainPtr).a, _, outWords,
    hc, hMindVk, hbdNe, hbpPos, hChecked, hDraws, rfl, rfl, hInWords, hSeedEq, fun V hV => ?_⟩
  -- The time.
  have f1 := fc.slot; have f5 := ft.lapse
  unfold lim at f1
  have hSlotLo : c.slot + 2 ≤ (cellD mem cAt).b.toNat := by
    rw [hc0] at hEarly
    change (w64 c.slot + w64 2).toNat ≤ _ at hEarly
    rwa [w64_add, w64_toNat (by omega)] at hEarly
  have hLapseW : (cellD mem (cX 0)).a + (termD mem 1).d = w64 (c.slot + T.lapse) := by
    rw [hc0, b.terms.b1]; exact w64_add c.slot T.lapse
  have hLapse : c.slot + T.lapse < word64 := by omega
  have hSlotHi : (cellD mem cAt).b.toNat ≤ c.slot + T.lapse := by
    rwa [hLapseW, w64_toNat hLapse] at hLate
  -- The thought, and the step.
  let Hbrain := brainHost H T (wide (cellD mem cMe)) (drawOf H Q T) V
  have hBeacDraw : Hbrain.beacon (c.slot + 1) = some (wide (cellD mem cDraw)) :=
    drawOf_eq b.nb hDraws
  have hSeedH : Hbrain.seed (s.asks c) (wide (cellD mem cDraw)) =
      wide (seedD H (cellD mem cMe) (T.dg H) (s.asks c) (cellD mem cDraw)) := by
    show wide (seedD H (nar (wide (cellD mem cMe))) (T.dg H) (s.asks c) (nar (wide (cellD mem cDraw)))) = _
    rw [nar_wide, nar_wide]
  have hThought : Hbrain.thought (s.asks c) (Hbrain.seed (s.asks c) (wide (cellD mem cDraw))) (some ⟨outWords, []⟩) =
      some (BrainAbi.readThought outWords) := by
    rw [hSeedH]
    unfold Host.thought
    rw [show (s.asks c).mind = .vk (wide (cellD mem cBrainDesc)) from hMindVk]
    show (if V (wide (cellD mem cBrainDesc)) (s.asks c) _ ⟨outWords, []⟩ = true then some (BrainAbi.readThought outWords) else none) = _
    exact ite_eq_left hV
  let p : Purse := Purse.ofPrompt (s.asks c)
  let B := admitted T p (BrainAbi.readPayVecAct outWords).toList
  let as := admitted T p (BrainAbi.readNativeAct outWords).toList ++ B
  let memory := (BrainAbi.readThought outWords).memory.take T.words
  let t := s.finish T c ⟨memory, as⟩
  have hStep : step Hbrain T (cellD mem cAt).b.toNat s (.crank (some ⟨outWords, []⟩)) = some t := by
    have e : step Hbrain T (cellD mem cAt).b.toNat s (.crank (some ⟨outWords, []⟩)) = some (s.finish T c (outcome T (s.asks c) (BrainAbi.readThought outWords))) := by
      have op : c.slot + 2 ≤ (cellD mem cAt).b.toNat ∧ s.open_ T c (cellD mem cAt).b.toNat = true := ⟨hSlotLo, decide_eq_true hSlotHi⟩
      simp only [step, hc]
      rw [ite_eq_left op, hBeacDraw]
      show (Hbrain.thought (s.asks c) (Hbrain.seed (s.asks c) (wide (cellD mem cDraw))) (some ⟨outWords, []⟩)).map _ = _
      rw [hThought]; rfl
    rw [e]
    show some (s.finish T c ⟨memory, admitted T p (BrainAbi.readThought outWords).acts⟩) = _
    rw [acts_split]
  -- The output's words by their places.
  have k3 : outWords.getD 3 0#64 = S (nameWords + 29) := rfl
  have k8 : outWords.getD 8 0#64 = S (nameWords + 34) := rfl
  have d4 : BrainAbi.dgOf outWords 4 = dgS S (nameWords + 30) := rfl
  -- The act of lamports.
  have good := b.good.cut c hc
  have rm := ft.room
  have hcg : c.budget < lim := Nat.lt_of_le_of_lt good.1 fs.treasury
  have hsp : s.spent < lim := Nat.lt_of_le_of_lt b.good.cap ft.cap
  have hok := nativeOk_iff ft.toFitsTerms (mem := mem) (S := S) hsp hcg (show c.places < word64 by have := good.2; omega)
    (by rw [o.b0]; rfl) (by rw [hc0]; rfl) (by rw [hc1]; rfl) (by rw [b.terms.b0]; rfl) (by rw [b.terms.b0]; rfl)
  have hB : B = [] ∨ ∃ to ds, B = [.payVec to ds] := by
    show admitted T p (BrainAbi.readPayVecAct outWords).toList = [] ∨ _
    cases hp : BrainAbi.readPayVecAct outWords with
    | none => exact .inl rfl
    | some a =>
      obtain ⟨to, ds, rfl⟩ := payVec_is hp
      show admitted T p [_] = [] ∨ ∃ to ds, admitted T p (BrainAbi.readPayVecAct outWords).toList = _
      rw [hp]
      show admitted T p [_] = [] ∨ ∃ to ds, admitted T p [_] = _
      rw [admitted_one]
      split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl rfl
  obtain ⟨hPaid, hDues, hWakes, hBecomes, hAssets, hADues⟩ := native_comes (T := T) (p := p) (out := outWords) k3 k8 d4 hok hB memory
  change paid as = _ at hPaid
  change ∀ last e, duesOf last e 0 as = _ at hDues
  change ∀ c, (⟨memory, as⟩ : Outcome).wakes c = _ at hWakes
  change (⟨memory, as⟩ : Outcome).becomes = _ at hBecomes
  change paidAssets as = _ at hAssets
  change ∀ last, assetDuesOf last as = _ at hADues
  -- Memory.
  have hMemory : newD mem 4 = wordsD H memory ∧ WordsIn H Q memory ∧ (∀ m ∈ memory, m < word64) ∧ memory.length ≤ T.words := by
    have hw := ft.words
    have kept : (keptWords mem S).toNat = min (min 2 (S (nameWords + 26)).toNat) T.words := by
      unfold keptWords
      rw [b.terms.b1, show (numD T.bounty T.room T.words T.lapse).c = w64 T.words from rfl, w64_toNat (show T.words < 2 ^ 64 by omega)]
      dsimp only
      by_cases h2 : (S (nameWords + 26)).toNat < 2
      · rw [ite_eq_left h2]
        by_cases h3 : (S (nameWords + 26)).toNat < T.words
        · rw [ite_eq_left h3]; omega
        · rw [ite_eq_right h3, w64_toNat (show T.words < 2 ^ 64 by omega)]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : (2#64 : Word).toNat < T.words
        · rw [ite_eq_left h3]; change 2 < T.words at h3; show 2 = _; omega
        · rw [ite_eq_right h3, w64_toNat (show T.words < 2 ^ 64 by omega)]; change ¬ 2 < T.words at h3; omega
    have mem_ : memory = [(S (nameWords + 27)).toNat, (S (nameWords + 28)).toNat].take (keptWords mem S).toNat := by
      show ([(S (nameWords + 27)).toNat, (S (nameWords + 28)).toNat].take (min 2 (S (nameWords + 26)).toNat)).take T.words = _
      rw [List.take_take, kept, Nat.min_comm]
    have w0 : numD (S (nameWords + 27)).toNat 0 0 0 = wordB (S (nameWords + 27)) := by unfold numD; rw [w64_of_toNat]; rfl
    have w1 : numD (S (nameWords + 28)).toNat 0 0 0 = wordB (S (nameWords + 28)) := by unfold numD; rw [w64_of_toNat]; rfl
    have q0 : Q Dg.zero (wordB (S (nameWords + 27))) := native.word0
    have q1 : Q (H Dg.zero (wordB (S (nameWords + 27)))) (wordB (S (nameWords + 28))) := native.word1
    have n4 := native.memory
    have two : (keptWords mem S).toNat ≤ 2 := by omega
    have len : memory.length ≤ T.words := List.length_take_le _ _
    refine ⟨?_, ?_, fun m hm => ?_, len⟩
    · rw [n4, mem_]
      rcases (show (keptWords mem S).toNat = 0 ∨ (keptWords mem S).toNat = 1 ∨ (keptWords mem S).toNat = 2 by omega) with e | e | e
      · rw [ite_eq_left (BitVec.eq_of_toNat_eq (y := 0#64) e), e]; rfl
      · have e' : keptWords mem S = 1#64 := BitVec.eq_of_toNat_eq (y := 1#64) e
        rw [e', ite_eq_right (by decide), ite_eq_left rfl]
        show _ = H Dg.zero (numD _ 0 0 0)
        rw [w0]
      · have e' : keptWords mem S = 2#64 := BitVec.eq_of_toNat_eq (y := 2#64) e
        rw [e', ite_eq_right (by decide), ite_eq_right (by decide)]
        show _ = H (H Dg.zero (numD _ 0 0 0)) (numD _ 0 0 0)
        rw [w0, w1]
    · rw [mem_]
      rcases (show (keptWords mem S).toNat = 0 ∨ (keptWords mem S).toNat = 1 ∨ (keptWords mem S).toNat = 2 by omega) with e | e | e
      · rw [e]; exact trivial
      · rw [e]
        show Q Dg.zero (numD _ 0 0 0) ∧ True
        rw [w0]; exact ⟨q0, trivial⟩
      · rw [e]
        show Q Dg.zero (numD _ 0 0 0) ∧ Q (H Dg.zero (numD _ 0 0 0)) (numD _ 0 0 0) ∧ True
        rw [w0, w1]; exact ⟨q0, q1, trivial⟩
    · rw [mem_] at hm
      have hm := List.mem_of_mem_take hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact BitVec.isLt _
  -- The payments of lamports.
  have hDuesNew : DuesIn H Q t.dues ∧ (∀ d ∈ t.dues, FitsDue d) ∧ newD mem 7 = duesD H t.dues ∧
      newD mem 1 = numD t.inbox.length (fees t.inbox) t.dues.length 0 := by
    have hn7 := native.dues; have hn1 := native.counts
    have td : t.dues = s.dues ++ duesOf (c.slot + T.lapse) s.episode 0 as := rfl
    have ti : t.inbox = s.inbox := rfl
    rw [td, ti, hDues]
    by_cases hn : NativeOk mem S
    · rw [ite_eq_left hn] at hn7 hn1 ⊢
      let way : Way := if S (nameWords + 29) = 1#64 then .here else if S (nameWords + 29) = 2#64 then .above else .call ⟨s.episode, 0⟩
      let d : Due := ⟨wide (dgS S (nameWords + 30)), (S (nameWords + 34)).toNat, way, c.slot + T.lapse⟩
      have tag : w64 way.tag = if S (nameWords + 29) = 1#64 then 0#64 else if S (nameWords + 29) = 2#64 then 1#64 else 3#64 := by
        show w64 (Way.tag (if _ then _ else _)) = _
        split
        · rfl
        · split <;> rfl
      have more : way.more H = if S (nameWords + 29) = 7#64 then ⟨(oldD mem 0).d, 0#64, 1#64, 0#64⟩ else Dg.zero := by
        rcases hn.1 with e | e | e
        · show Way.more H (if _ then _ else _) = _
          rw [e, ite_eq_left rfl, ite_eq_right (by decide)]; rfl
        · show Way.more H (if _ then _ else _) = _
          rw [e, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; rfl
        · show Way.more H (if _ then _ else _) = _
          rw [e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, o.b0]; rfl
      have blocks : d.blocks H = nativeDue mem S := by
        unfold Due.blocks nativeDue
        rw [← tag, ← more, hLapseW]
        show [numD way.tag (S (nameWords + 34)).toNat (c.slot + T.lapse) 0, nar (wide _), hi (wide _), way.more H] = _
        rw [nar_wide, hi_wide]
        unfold numD
        rw [w64_of_toNat]; rfl
      have din : DueIn H Q d := by
        refine ⟨fun ws h => ?_, by rw [blocks]; exact native.dueIn⟩
        change (if _ then _ else _) = _ at h
        split at h
        · cases h
        · split at h <;> cases h
      have dg : d.dg H = chain H (nativeDue mem S) := by unfold Due.dg; rw [blocks]
      have amt : (S (nameWords + 34)).toNat < lim := by
        have := hn.2.2.1
        rw [hc0, numD_d (lt_word hcg)] at this
        exact Nat.lt_of_le_of_lt this hcg
      refine ⟨b.parts.dues.append din (by rw [dg, ← o.b7]; exact native.duesIn), fun x hx => ?_, by rw [hn7, dues_append, o.b7, dg], ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact fs.dues x hx
        · rw [List.mem_singleton.1 hx]; exact ⟨amt, hLapse⟩
      · rw [hn1, o.b1, List.length_append, List.length_singleton]
        show (⟨w64 s.inbox.length, w64 (fees s.inbox), w64 s.dues.length + w64 1, w64 0⟩ : Dg) = _
        rw [w64_add]; rfl
    · rw [ite_eq_right hn] at hn7 hn1 ⊢
      rw [List.append_nil]
      refine ⟨b.parts.dues, fs.dues, hn7.trans o.b7, hn1.trans ?_⟩
      rw [o.b1, BitVec.add_zero]
  -- The payments of assets.
  have hAssetsNew : newD mem 9 = assetsD H t.assetVaults t.assetDues ∧ AssetsIn H Q t.assetVaults t.assetDues ∧
      (∀ v ∈ t.assetVaults, FitsAssetVault v) ∧ (∀ d ∈ t.assetDues, FitsAssetDue d) ∧ t.assetDues.length ≤ T.room := by
    have tv : t.assetVaults = debitVaults s.assetVaults (paidAssets as) := rfl
    have ta : t.assetDues = s.assetDues ++ assetDuesOf (c.slot + T.lapse) as := rfl
    rw [tv, ta, hAssets, hADues]
    have old := pays.old
    rw [o.b9] at old
    obtain ⟨ov, od⟩ := pairD_inj b.nb (asked_pair old.2) b.parts.assets.pair old.1
    have cut := pays.cut
    rw [hc3] at cut
    obtain ⟨cs_, cb⟩ := pairD_inj b.nb (asked_pair cut.2) ci.assets cut.1
    have hread := readPayVec_eq (out := outWords) (k := S (nameWords + 39)) (a0 := S (nameWords + 40)) (n0 := S (nameWords + 41))
      (a1 := S (nameWords + 42)) (n1 := S (nameWords + 43)) (to := dgS S (nameWords + 35)) rfl rfl rfl rfl rfl rfl
    -- The region pays when the purse admits it.
    have adm : ∀ a, BrainAbi.readPayVecAct outWords = some a → (payVecOk = true ↔ p.admits T a = true) := by
      intro a ha
      have k12 : S (nameWords + 39) = 1#64 ∨ S (nameWords + 39) = 2#64 := by
        rw [hread] at ha
        split at ha
        · exact .inl ‹_›
        · split at ha
          · exact .inr ‹_›
          · cases ha
      obtain ⟨caps, aSp, aBg, qc, ec, qs, es, qb, eb, iff_⟩ := pays.test k12
      rw [b.terms.b4] at ec
      obtain rfl := chain_eq b.nb qc b.termsIn.caps ec
      obtain rfl := chain_eq b.nb qs ci.spent (es.trans cs_)
      obtain rfl := chain_eq b.nb qb ci.budgets (eb.trans cb)
      rw [iff_]
      refine payWords_iff ft (p := p) hCA.1 hCA.2.1 ?_ (hread.symm.trans ha)
      rw [hc1, numD_b (by have := hCA.2.2; omega)]; rfl
    have none_ : B = [] → payVecOk = false := by
      intro hb
      cases ha : BrainAbi.readPayVecAct outWords with
      | none =>
        refine pays.none_ fun k12 => ?_
        change S (nameWords + 39) = 1#64 ∨ S (nameWords + 39) = 2#64 at k12
        rw [hread] at ha
        rcases k12 with e | e
        · rw [ite_eq_left e] at ha; cases ha
        · rw [ite_eq_right (by rw [e]; decide), ite_eq_left e] at ha; cases ha
      | some a =>
        refine Bool.eq_false_iff.2 fun h => ?_
        have hb : admitted T p (BrainAbi.readPayVecAct outWords).toList = [] := hb
        rw [ha] at hb
        change admitted T p [a] = [] at hb
        rw [admitted_one, ite_eq_left ((adm a ha).1 h)] at hb
        cases hb
    by_cases hp : ¬ payVecOk = true
    · -- Nothing is paid.
      have hbn : B = [] := by
        show admitted T p (BrainAbi.readPayVecAct outWords).toList = []
        cases ha : BrainAbi.readPayVecAct outWords with
        | none => rfl
        | some a =>
          show admitted T p [a] = []
          rw [admitted_one, ite_eq_right (fun h => hp ((adm a ha).2 h))]
      rw [hbn]
      have n9 := pays.new
      rw [ite_eq_right hp, o.b9] at n9
      show newD mem 9 = assetsD H s.assetVaults (s.assetDues ++ []) ∧ AssetsIn H Q s.assetVaults (s.assetDues ++ []) ∧
        (∀ v ∈ s.assetVaults, FitsAssetVault v) ∧ (∀ d ∈ s.assetDues ++ [], FitsAssetDue d) ∧ (s.assetDues ++ []).length ≤ T.room
      rw [List.append_nil]
      exact ⟨n9, b.parts.assets, fs.vaults, fs.adues, b.goodA.adues⟩
    -- The payment is made: one asset, or two.
    replace hp := Classical.not_not.1 hp
    obtain ⟨a, ha⟩ : ∃ a, BrainAbi.readPayVecAct outWords = some a := by
      cases ha : BrainAbi.readPayVecAct outWords with
      | some a => exact ⟨a, rfl⟩
      | none => exact absurd hp (by rw [none_ (by show admitted T p (BrainAbi.readPayVecAct outWords).toList = []; rw [ha]; rfl)]; decide)
    have adm_ := (adm a ha).1 hp
    have hbs : B = [a] := by
      show admitted T p (BrainAbi.readPayVecAct outWords).toList = [a]
      rw [ha]
      show admitted T p [a] = [a]
      rw [admitted_one, ite_eq_left adm_]
    rw [hbs]
    have n9 := pays.new
    rw [ite_eq_left hp] at n9
    obtain ⟨vs, qv1, ev1, qv2, ev2, props⟩ := pays.vaults hp
    have hvs : vs = s.assetVaults.map vaultBlock := chain_eq b.nb qv1 b.parts.assets.vaults (ev1.trans ov)
    rw [hvs] at qv2 ev2 props
    rw [hread] at ha
    have cutA := b.goodA.cutA c hc
    have hiE : (⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 1).d⟩ : Dg) = hiN (wide (dgS S (nameWords + 35))) (c.slot + T.lapse) := by
      unfold hiN; rw [hi_wide, hLapseW]; rfl
    have l0 : leg0W S = numD (S (nameWords + 40)).toNat (S (nameWords + 41)).toNat 0 0 := by
      unfold leg0W numD; rw [w64_of_toNat, w64_of_toNat]; rfl
    have l1 : leg1W S = numD (S (nameWords + 42)).toNat (S (nameWords + 43)).toNat 0 0 := by
      unfold leg1W numD; rw [w64_of_toNat, w64_of_toNat]; rfl
    -- The blocks of one payment.
    let dueD : AssetDue → Dg := fun d => chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas]
    have due1 : ∀ ds : List (Asset × Nat), dueD ⟨wide (dgS S (nameWords + 35)), ds, c.slot + T.lapse⟩ = chain H (assetDueW mem S (amountsD H ds)) := by
      intro ds
      show chain H [nar (wide _), hiN _ _, amountsD H ds] = _
      unfold assetDueW
      rw [nar_wide, hiE]
    have am0 : amountsD H [(S (nameWords + 40), (S (nameWords + 41)).toNat)] = H Dg.zero (leg0W S) := by rw [l0]; rfl
    have am1 : amountsD H [(S (nameWords + 42), (S (nameWords + 43)).toNat)] = H Dg.zero (leg1W S) := by rw [l1]; rfl
    have am01 : amountsD H [(S (nameWords + 40), (S (nameWords + 41)).toNat), (S (nameWords + 42), (S (nameWords + 43)).toNat)] =
        H (H Dg.zero (leg0W S)) (leg1W S) := by rw [l0, l1]; rfl
    -- It is enough to know the vaults and the payments after it.
    have finish_ : ∀ (vs' : List AssetVault) (ds : List AssetDue), chain H (vs'.map vaultBlock) = cellD mem cNewVaults →
        ChainIn H Q Dg.zero (vs'.map vaultBlock) → (∀ v ∈ vs', FitsAssetVault v) →
        chainFrom H (chain H (s.assetDues.map dueD)) (ds.map dueD) = assetDuesW H mem S →
        ChainIn H Q (chain H (s.assetDues.map dueD)) (ds.map dueD) → (∀ d ∈ ds, FitsAssetDue d) → s.assetDues.length + ds.length ≤ T.room →
        newD mem 9 = assetsD H vs' (s.assetDues ++ ds) ∧ AssetsIn H Q vs' (s.assetDues ++ ds) ∧
          (∀ v ∈ vs', FitsAssetVault v) ∧ (∀ d ∈ s.assetDues ++ ds, FitsAssetDue d) ∧ (s.assetDues ++ ds).length ≤ T.room := by
      intro vs' ds e1 q1 f1 e2 q2 f2 rl
      have e2' : chain H ((s.assetDues ++ ds).map dueD) = assetDuesW H mem S := by
        rw [List.map_append, ← e2]; exact chainFrom_append ..
      refine ⟨?_, ⟨q1, ?_, ?_⟩, f1, fun d hd => ?_, by rw [List.length_append]; exact rl⟩
      · rw [n9]
        show _ = pairD H (chain H (vs'.map vaultBlock)) (chain H ((s.assetDues ++ ds).map dueD))
        rw [e1, e2']
      · show ChainIn H Q Dg.zero ((s.assetDues ++ ds).map dueD)
        rw [List.map_append]; exact ChainIn.append.2 ⟨b.parts.assets.dues, q2⟩
      · show PairIn Q (chain H (vs'.map vaultBlock)) (chain H ((s.assetDues ++ ds).map dueD))
        rw [e1, e2']; exact asked_pair pays.newIn
      · rcases List.mem_append.1 hd with hd | hd
        · exact fs.adues d hd
        · exact f2 d hd
    have od' : chain H (s.assetDues.map dueD) = cellD mem cOldADues := od.symm
    rw [od'] at finish_
    by_cases k1 : S (nameWords + 39) = 1#64
    · rw [ite_eq_left k1] at ha
      obtain rfl := Option.some.inj ha
      obtain ⟨g0, l, pl⟩ := (admits_one ..).1 adm_
      rw [k1] at qv2 ev2 props
      obtain ⟨d1, d2⟩ := debitRows_one_eq _ _ _ _ s.assetVaults fs.vaults props
      rw [d1] at qv2 ev2
      show newD mem 9 = assetsD H (debitVaults s.assetVaults [(_, _)]) (s.assetDues ++ assetDuesOf _ _) ∧ _
      have ds : assetDuesOf (c.slot + T.lapse) [.payVec (wide (dgS S (nameWords + 35))) [(S (nameWords + 40), (S (nameWords + 41)).toNat)]] =
          [⟨wide (dgS S (nameWords + 35)), [(S (nameWords + 40), (S (nameWords + 41)).toNat)], c.slot + T.lapse⟩] := by
        simp only [assetDuesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, totals_one]
      rw [ds]
      refine finish_ _ _ ev2 qv2 d2 ?_ ?_ ?_ ?_
      · show H _ (dueD _) = _
        rw [due1, am0]; unfold assetDuesW; exact (ite_eq_left k1).symm
      · show Q _ (dueD _) ∧ True
        rw [due1, am0]; exact ⟨pays.dues0, trivial⟩
      · intro d hd
        rw [List.mem_singleton.1 hd]
        exact ⟨hLapse, fun x hx => by rw [List.mem_singleton.1 hx]; exact l⟩
      · have : 1 ≤ c.assetPlaces := pl
        rw [List.length_singleton]; omega
    rw [ite_eq_right k1] at ha
    by_cases k2 : ¬ S (nameWords + 39) = 2#64
    · rw [ite_eq_right k2] at ha; cases ha
    replace k2 := Classical.not_not.1 k2
    rw [ite_eq_left k2] at ha
    obtain rfl := Option.some.inj ha
    obtain ⟨g0, g1, l, pl⟩ := (admits_two ..).1 adm_
    rw [k2] at qv2 ev2 props
    obtain ⟨d1, d2⟩ := debitRows_two_eq _ _ _ _ s.assetVaults fs.vaults props
    rw [d1] at qv2 ev2
    show newD mem 9 = assetsD H (debitVaults s.assetVaults [(_, _), (_, _)]) (s.assetDues ++ assetDuesOf _ _) ∧ _
    by_cases same : S (nameWords + 42) = S (nameWords + 40)
    · rw [ite_eq_left same] at l pl
      have ds : assetDuesOf (c.slot + T.lapse) [.payVec (wide (dgS S (nameWords + 35)))
          [(S (nameWords + 40), (S (nameWords + 41)).toNat), (S (nameWords + 42), (S (nameWords + 43)).toNat)]] =
          [⟨wide (dgS S (nameWords + 35)), [(S (nameWords + 40), (S (nameWords + 41)).toNat), (S (nameWords + 42), (S (nameWords + 43)).toNat)],
            c.slot + T.lapse⟩] := by
        simp only [assetDuesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, totals_two, same, ite_true]
      rw [ds]
      refine finish_ _ _ ev2 qv2 d2 ?_ ?_ ?_ ?_
      · show H _ (dueD _) = _
        rw [due1, am01]; unfold assetDuesW; dsimp only; rw [ite_eq_right k1, ite_eq_left same]
      · show Q _ (dueD _) ∧ True
        rw [due1, am01]; exact ⟨pays.dues01, trivial⟩
      · intro d hd
        rw [List.mem_singleton.1 hd]
        refine ⟨hLapse, fun x hx => ?_⟩
        unfold lim
        rcases List.mem_cons.1 hx with rfl | hx
        · dsimp only; omega
        · rw [List.mem_singleton.1 hx]; dsimp only; omega
      · have : 1 ≤ c.assetPlaces := pl
        rw [List.length_singleton]; omega
    · rw [ite_eq_right same] at l pl
      have ds : assetDuesOf (c.slot + T.lapse) [.payVec (wide (dgS S (nameWords + 35)))
          [(S (nameWords + 40), (S (nameWords + 41)).toNat), (S (nameWords + 42), (S (nameWords + 43)).toNat)]] =
          [⟨wide (dgS S (nameWords + 35)), [(S (nameWords + 40), (S (nameWords + 41)).toNat)], c.slot + T.lapse⟩,
           ⟨wide (dgS S (nameWords + 35)), [(S (nameWords + 42), (S (nameWords + 43)).toNat)], c.slot + T.lapse⟩] := by
        simp only [assetDuesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, totals_two, same, ite_false, List.map_cons, List.map_nil]
      rw [ds]
      refine finish_ _ _ ev2 qv2 d2 ?_ ?_ ?_ ?_
      · show H (H _ (dueD _)) (dueD _) = _
        rw [due1, due1, am0, am1]; unfold assetDuesW; dsimp only; rw [ite_eq_right k1, ite_eq_right same]
      · show Q _ (dueD _) ∧ Q (H _ (dueD _)) (dueD _) ∧ True
        rw [due1, due1, am0, am1]; exact ⟨pays.dues0, pays.dues1, trivial⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨hLapse, fun x hx => by rw [List.mem_singleton.1 hx]; exact l.1⟩
        · rw [List.mem_singleton.1 hd]
          exact ⟨hLapse, fun x hx => by rw [List.mem_singleton.1 hx]; exact l.2⟩
      · have : 2 ≤ c.assetPlaces := pl
        show _ + 2 ≤ _
        omega
  -- The wakeup, and the next mind.
  have hWake : newD mem 2 = wakeD t.wakeAt ∧ ∀ n, t.wakeAt = some n → n < word64 := by
    have tw : t.wakeAt = ((⟨memory, as⟩ : Outcome).wakes c).orElse fun _ => if c.woke then none else s.wakeAt := rfl
    have n2 := native.wake
    rw [tw, hWakes]
    by_cases k4 : S (nameWords + 29) = 4#64
    · rw [ite_eq_left k4] at n2 ⊢
      have m : (if (S (nameWords + 34)).toNat < 0x100000000 then S (nameWords + 34) else 0x100000000#64) = w64 (min (S (nameWords + 34)).toNat horizon) := by
        unfold horizon
        by_cases lt : (S (nameWords + 34)).toNat < 0x100000000
        · rw [ite_eq_left lt, Nat.min_eq_left (by omega), w64_of_toNat]
        · rw [ite_eq_right lt, Nat.min_eq_right (by omega)]; rfl
      refine ⟨n2.trans ?_, fun n hn => ?_⟩
      · rw [m, hc0]
        show (⟨1#64, w64 c.slot + w64 _, 0#64, 0#64⟩ : Dg) = numD 1 (c.slot + _) 0 0
        rw [w64_add]; rfl
      · obtain rfl : c.slot + min (S (nameWords + 34)).toNat horizon = n := Option.some.inj hn
        unfold horizon; omega
    · rw [ite_eq_right k4] at n2 ⊢
      show _ = wakeD (if c.woke then none else s.wakeAt) ∧ ∀ n, (if c.woke then none else s.wakeAt) = some n → _
      refine ⟨n2.trans ?_, fun n hn => ?_⟩
      · rw [hc0, o.b2]
        show (if w64 c.woke.toNat ≠ 0#64 then _ else _) = _
        by_cases w : c.woke = true
        · rw [ite_eq_left (bool_word.2 w), w]; rfl
        · rw [ite_eq_right (fun h => w (bool_word.1 h)), ite_eq_right w]
      · split at hn
        · cases hn
        · exact fs.wake n hn
  have hNext : newD mem 8 = nextD H t.next ∧ NextIn Q t.next := by
    have tn : t.next = ((⟨memory, as⟩ : Outcome).becomes.map (·, c.slot + T.delay)).orElse fun _ => s.next := rfl
    have n8 := native.next; have q8 := native.nextIn
    rw [tn, hBecomes]
    by_cases k5 : S (nameWords + 29) = 5#64
    · rw [ite_eq_left k5] at n8 ⊢
      have e : (⟨0#64, 0#64, 0#64, (cellD mem (cX 0)).a + (termD mem 2).a⟩ : Dg) = hiN (wide (dgS S (nameWords + 30))) (c.slot + T.delay) := by
        unfold hiN; rw [hi_wide, hc0, b.terms.b2]
        show (⟨0#64, 0#64, 0#64, w64 c.slot + w64 T.delay⟩ : Dg) = _
        rw [w64_add]; rfl
      rw [e] at n8 q8
      show _ = H (nar (wide _)) (hiN _ _) ∧ Q (nar (wide _)) (hiN _ _)
      rw [nar_wide]; exact ⟨n8, q8⟩
    · rw [ite_eq_right k5] at n8 ⊢
      exact ⟨n8.trans o.b8, b.parts.next⟩
  -- The numbers.
  have hPaidLe : paid as ≤ s.treasury := by
    rw [hPaid]
    split
    · exact Nat.le_trans (hok.1 ‹_›).2.2.1.2.1 good.1
    · exact Nat.zero_le _
  have hNumbers : newD mem 0 = numD t.treasury t.epoch t.spent t.episode := by
    rw [native.numbers, o.b0]
    have w : (if NativeOk mem S then S (nameWords + 34) else 0#64) = w64 (paid as) := by
      rw [hPaid]; split
      · exact (w64_of_toNat _).symm
      · rfl
    change (⟨w64 s.treasury - (if NativeOk mem S then S (nameWords + 34) else 0#64), w64 s.epoch,
      w64 s.spent + (if NativeOk mem S then S (nameWords + 34) else 0#64), w64 s.episode + w64 1⟩ : Dg) = _
    rw [w, w64_sub hPaidLe (lt_word fs.treasury), w64_add, w64_add]; rfl
  have hEpisode : s.episode + 1 < lim := by
    have e := native.episode
    have f := fs.episode
    rw [o.b0] at e
    change (w64 s.episode + w64 1).toNat < _ at e
    unfold lim at f
    rwa [w64_add, w64_toNat (by omega)] at e
  have k35 : ∀ i ∈ [3, 5], newD mem i = oldD mem i := hKeep
  refine ⟨t, hStep, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨hNumbers, hDuesNew.2.2.2, hWake.1, (k35 3 (by decide)).trans o.b3, hMemory.1, (k35 5 (by decide)).trans o.b5, hn6,
      hDuesNew.2.2.1, hNext.1, hAssetsNew.1⟩
  · exact ⟨b.parts.mind, hMemory.2.1, b.parts.inbox, fun _ h => (nomatch h), hDuesNew.1, hNext.2, hAssetsNew.2.1⟩
  · exact ⟨⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) fs.treasury, fs.epoch, hEpisode, fs.fees, hWake.2, hMemory.2.2.1, hMemory.2.2.2, fs.inbox,
      fun _ h => (nomatch h), hDuesNew.2.1, fs.mind⟩, hAssetsNew.2.2.1, hAssetsNew.2.2.2.1, fun _ h => (nomatch h)⟩
  · exact ⟨hAssetsNew.2.2.2.2, fun _ h => (nomatch h)⟩
  · rw [hGain, hc0]
    show 0#64 - w64 c.reward = BitVec.ofInt 64 (-(((s.cut.map (·.reward)).getD 0 : Nat) : Int))
    rw [hc]; exact (ofInt_neg _).symm

end Moves

#assert_std_axioms capsStep_eq_boundsAt amountsStep_eq_assocGet vaultsCut_blocks
  debitRows_one_eq debitRows_two_eq acts_split native_comes legWords_iff payWords_iff nativeOk_iff
  brainFund_moves brainMail_moves brainPass_moves brainCollect_moves brainLapse_moves
  brainCut_moves brainCrank_moves

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
