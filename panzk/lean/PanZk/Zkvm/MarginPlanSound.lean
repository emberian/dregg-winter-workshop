-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MarginPlan
import PanZk.Zkvm.GeneralVenueDealer

/-! `SemBookWP` soundness for `MarginPlan.check` and `MarginPlan.observe`. -/

namespace PanZk.Zkvm.GeneralVenueBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW sub_word)
open Margin (join readWide product wideAdd_bwp wideLt_bwp wideMux_bwp)

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

namespace MarginPlan

def homeOf (m : Heap) : Dg :=
  let a := recAt m (w64 2)
  let b := recAt m (w64 4)
  ⟨a.c, a.d, b.a, b.b⟩

/-- Exact salt folded over the live markets `0 ..< a.b` and live recipients `0 ..< a.c`. -/
def planSalt (H : Comp) (m : Heap) (a : Dg) : Dg :=
  let base := chainFrom H Dg.zero [a, recAt m (w64 20), recAt m (w64 22)]
  let mkts := (List.range a.b.toNat).flatMap fun i =>
    [recAt m (w64 (24 + 4 * i)), recAt m (w64 (26 + 4 * i))]
  let rcpts := (List.range a.c.toNat).flatMap fun j =>
    [recAt m (w64 (56 + 4 * j)), recAt m (w64 (58 + 4 * j))]
  chainFrom H base (mkts ++ rcpts)

/-- Exact transaction root folded over `[H salt 0, escrow]`, live markets, and live recipients. -/
def planTx (H : Comp) (m : Heap) (a : Dg) : Dg :=
  let base := chainFrom H Dg.zero [H (planSalt H m a) Dg.zero, recAt m (w64 20)]
  let mkts := (List.range a.b.toNat).map fun i => recAt m (w64 (24 + 4 * i))
  let rcpts := (List.range a.c.toNat).map fun j => recAt m (w64 (56 + 4 * j))
  chainFrom H base (mkts ++ rcpts)

/-- A valid shared margin-release transaction header and commitment, explicitly
excluding the reserved `RIGHTS` account from the final touched slot. -/
def PlanValid (H : Comp) (m : Heap) (a : Dg) : Prop :=
  a = recAt m (w64 18) ∧
  a.a = w64 tag ∧
  0 < a.b.toNat ∧ a.b.toNat ≤ 8 ∧
  0 < a.c.toNat ∧ a.c.toNat ≤ 2 ∧
  (if a.c = 1#64 then recAt m (w64 56) else recAt m (w64 60)) ≠ Dealer.reserved H ∧
  planTx H m a = recAt m (w64 0)

theorem dg_ne_of_or_xor_ne_zero {x y : Dg}
    (h : (((x.a ^^^ y.a) ||| (x.b ^^^ y.b)) ||| ((x.c ^^^ y.c) ||| (x.d ^^^ y.d))) ≠ 0#64) :
    x ≠ y := by
  intro heq
  subst heq
  apply h
  simp

theorem chainFrom_append (H : Comp) (acc : Dg) (xs ys : List Dg) :
    chainFrom H acc (xs ++ ys) = chainFrom H (chainFrom H acc xs) ys :=
  List.foldl_append

private def stepSalt (H : Comp) (m : Heap) (a : Dg) (acc : Dg) (i : Nat) : Dg :=
  if (if i < 8 then i else i - 8) < (if i < 8 then a.b.toNat else a.c.toNat) then
    H (H acc (recAt m (w64 (24 + 4 * i)))) (recAt m (w64 (26 + 4 * i)))
  else acc

private def stepTx (H : Comp) (m : Heap) (a : Dg) (acc : Dg) (i : Nat) : Dg :=
  if (if i < 8 then i else i - 8) < (if i < 8 then a.b.toNat else a.c.toNat) then
    H acc (recAt m (w64 (24 + 4 * i)))
  else acc

private theorem foldl_stepSalt_prefix (H : Comp) (m : Heap) (a : Dg) (acc : Dg)
    (hb : a.b.toNat ≤ 8) (hc : a.c.toNat ≤ 2) :
    (List.range 10).foldl (stepSalt H m a) acc =
      chainFrom H acc
        (((List.range a.b.toNat).flatMap fun i => [recAt m (w64 (24 + 4 * i)), recAt m (w64 (26 + 4 * i))]) ++
         ((List.range a.c.toNat).flatMap fun j => [recAt m (w64 (56 + 4 * j)), recAt m (w64 (58 + 4 * j))])) := by
  have hb' : ∀ k ≤ 8, (List.range k).foldl (fun s i => if i < a.b.toNat then
      H (H s (recAt m (w64 (24 + 4 * i)))) (recAt m (w64 (26 + 4 * i))) else s) acc =
      chainFrom H acc ((List.range (min k a.b.toNat)).flatMap fun i =>
        [recAt m (w64 (24 + 4 * i)), recAt m (w64 (26 + 4 * i))]) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hlt : k < a.b.toNat
      · rw [ite_eq_left hlt, show min (k + 1) a.b.toNat = k + 1 by omega, show min k a.b.toNat = k by omega,
            List.range_succ, List.flatMap_append, List.flatMap_singleton, chainFrom_append]
        rfl
      · rw [ite_eq_right hlt, show min (k + 1) a.b.toNat = a.b.toNat by omega,
            show min k a.b.toNat = a.b.toNat by omega]
  have hc' : ∀ (base : Dg) (k : Nat), k ≤ 2 → (List.range k).foldl (fun s j => if j < a.c.toNat then
      H (H s (recAt m (w64 (56 + 4 * j)))) (recAt m (w64 (58 + 4 * j))) else s) base =
      chainFrom H base ((List.range (min k a.c.toNat)).flatMap fun j =>
        [recAt m (w64 (56 + 4 * j)), recAt m (w64 (58 + 4 * j))]) := by
    intro base k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hlt : k < a.c.toNat
      · rw [ite_eq_left hlt, show min (k + 1) a.c.toNat = k + 1 by omega, show min k a.c.toNat = k by omega,
            List.range_succ, List.flatMap_append, List.flatMap_singleton, chainFrom_append]
        rfl
      · rw [ite_eq_right hlt, show min (k + 1) a.c.toNat = a.c.toNat by omega,
            show min k a.c.toNat = a.c.toNat by omega]
  have hsplit : List.range 10 = List.range 8 ++ [8, 9] := by decide
  rw [hsplit, List.foldl_append, chainFrom_append]
  have h8 : (List.range 8).foldl (stepSalt H m a) acc =
      (List.range 8).foldl (fun s i => if i < a.b.toNat then
        H (H s (recAt m (w64 (24 + 4 * i)))) (recAt m (w64 (26 + 4 * i))) else s) acc := by
    rfl
  rw [h8, hb' 8 (Nat.le_refl _), Nat.min_eq_right hb]
  have h2 := hc' (chainFrom H acc ((List.range a.b.toNat).flatMap fun i =>
    [recAt m (w64 (24 + 4 * i)), recAt m (w64 (26 + 4 * i))])) 2 (Nat.le_refl _)
  rw [Nat.min_eq_right hc] at h2
  simpa [stepSalt, List.range_succ] using h2

private theorem foldl_stepTx_prefix (H : Comp) (m : Heap) (a : Dg) (acc : Dg)
    (hb : a.b.toNat ≤ 8) (hc : a.c.toNat ≤ 2) :
    (List.range 10).foldl (stepTx H m a) acc =
      chainFrom H acc
        (((List.range a.b.toNat).map fun i => recAt m (w64 (24 + 4 * i))) ++
         ((List.range a.c.toNat).map fun j => recAt m (w64 (56 + 4 * j)))) := by
  have hb' : ∀ k ≤ 8, (List.range k).foldl (fun s i => if i < a.b.toNat then
      H s (recAt m (w64 (24 + 4 * i))) else s) acc =
      chainFrom H acc ((List.range (min k a.b.toNat)).map fun i => recAt m (w64 (24 + 4 * i))) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hlt : k < a.b.toNat
      · rw [ite_eq_left hlt, show min (k + 1) a.b.toNat = k + 1 by omega, show min k a.b.toNat = k by omega,
            List.range_succ, List.map_append, List.map_singleton, chainFrom_append]
        rfl
      · rw [ite_eq_right hlt, show min (k + 1) a.b.toNat = a.b.toNat by omega,
            show min k a.b.toNat = a.b.toNat by omega]
  have hc' : ∀ (base : Dg) (k : Nat), k ≤ 2 → (List.range k).foldl (fun s j => if j < a.c.toNat then
      H s (recAt m (w64 (56 + 4 * j))) else s) base =
      chainFrom H base ((List.range (min k a.c.toNat)).map fun j => recAt m (w64 (56 + 4 * j))) := by
    intro base k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hlt : k < a.c.toNat
      · rw [ite_eq_left hlt, show min (k + 1) a.c.toNat = k + 1 by omega, show min k a.c.toNat = k by omega,
            List.range_succ, List.map_append, List.map_singleton, chainFrom_append]
        rfl
      · rw [ite_eq_right hlt, show min (k + 1) a.c.toNat = a.c.toNat by omega,
            show min k a.c.toNat = a.c.toNat by omega]
  have hsplit : List.range 10 = List.range 8 ++ [8, 9] := by decide
  rw [hsplit, List.foldl_append, chainFrom_append]
  have h8 : (List.range 8).foldl (stepTx H m a) acc =
      (List.range 8).foldl (fun s i => if i < a.b.toNat then
        H s (recAt m (w64 (24 + 4 * i))) else s) acc := by
    rfl
  rw [h8, hb' 8 (Nat.le_refl _), Nat.min_eq_right hb]
  have h2 := hc' (chainFrom H acc ((List.range a.b.toNat).map fun i => recAt m (w64 (24 + 4 * i))))
    2 (Nat.le_refl _)
  rw [Nat.min_eq_right hc] at h2
  simpa [stepTx, List.range_succ] using h2

theorem home_bwp :
    SemBWP mem sponge CallOk V g true n es home (fun x n' _ =>
      n ≤ n' ∧ x.Lt n' ∧ x.v V = homeOf mem) := by
  unfold home
  refine (atD_bwp 2).step ?_
  intro a _ _ _ ⟨_, ⟨_, _, _, _⟩, ha⟩
  refine (atD_bwp 4).step ?_
  intro b _ _ _ ⟨_, ⟨_, _, _, _⟩, hb⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  unfold homeOf
  rw [← ha, ← hb]
  rfl

theorem marketPtr_bwp {i : U} (hi : i.id < n) :
    SemBWP mem sponge CallOk V g true n es (marketPtr i) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ V r.id = (V i.id <<< (2 : UInt8).toNat) + 24#64) := by
  unfold marketPtr
  bstep s hs
  refine (SemBWP.of_semWP (wp_addKW (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, hr, _, hp⟩
  exact ⟨by omega, hr, by rw [hp, hs]⟩

theorem marketPtr_eq (i : Word) (_hi : i.toNat < 8) :
    (i <<< (2 : UInt8).toNat) + 24#64 = w64 (24 + 4 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w64, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show (2 : UInt8).toNat = 2 from rfl]
  omega

local macro "bxor" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_xorW (by vlt) (by vlt))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

private def saltBody (a : DW) (i : Nat) (s : DW × Array (W .mask × DW)) :
    SemM (ForInStep (DW × Array (W .mask × DW))) := do
  let live ← ltW (← lit (if i < 8 then i else i - 8)) (if i < 8 then a.b else a.c)
  let key ← atD (24 + 4 * i)
  let value ← atD (26 + 4 * i)
  let salt' ← muxD live (← chainM s.1 [key, value]) s.1
  pure (ForInStep.yield (salt', s.2.push (live, key)))

private theorem saltList_bwp (hs : IsComp H Q sponge) {a : DW} :
    ∀ (xs : List Nat), (∀ i ∈ xs, i < 10) →
    ∀ (salt : DW) (pairs : Array (W .mask × DW)) (n : Nat) (es : ESt),
      salt.Lt n → a.Lt n →
      (∀ p ∈ pairs.toList, p.1.id < n ∧ p.2.Lt n) →
      SemBWP mem sponge CallOk V g true n es (forIn xs (salt, pairs) (saltBody a)) (fun out n' _ =>
        n ≤ n' ∧ out.1.Lt n' ∧
        out.1.v V = xs.foldl (stepSalt H mem (a.v V)) (salt.v V) ∧
        (∀ p ∈ out.2.toList, p.1.id < n' ∧ p.2.Lt n') ∧
        out.2.toList.map (fun p => ((V p.1.id).getLsbD 0, p.2.v V)) =
          pairs.toList.map (fun p => ((V p.1.id).getLsbD 0, p.2.v V)) ++
          xs.map fun i =>
            (decide ((if i < 8 then i else i - 8) < (if i < 8 then (a.v V).b.toNat else (a.v V).c.toNat)),
             recAt mem (w64 (24 + 4 * i)))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ salt pairs n es hsLt haLt hpLt
    rw [List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hsLt, rfl, hpLt, by simp⟩
  | cons i xs ih =>
    intro hxs salt pairs n es hsLt haLt hpLt
    have hi10 : i < 10 := hxs i List.mem_cons_self
    have hxs' : ∀ j ∈ xs, j < 10 := fun j hj => hxs j (List.mem_cons_of_mem i hj)
    rw [List.forIn_cons]
    unfold saltBody lit
    simp only [bind_assoc]
    have ha_a : a.a.id < n := haLt.a
    have ha_b : a.b.id < n := haLt.b
    have ha_c : a.c.id < n := haLt.c
    have ha_d : a.d.id < n := haLt.d
    have hs1 := hsLt.a; have hs2 := hsLt.b; have hs3 := hsLt.c; have hs4 := hsLt.d
    have hcmp : (if i < 8 then a.b else a.c).id < n := by split <;> assumption
    bstep idx hidx
    refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
    intro live _ _ _ ⟨_, _, _, hlive⟩
    refine (atD_bwp (24 + 4 * i)).step ?_
    intro key _ _ _ ⟨_, ⟨_, _, _, _⟩, hkey⟩
    refine (atD_bwp (26 + 4 * i)).step ?_
    intro val _ _ _ ⟨_, ⟨_, _, _, _⟩, hval⟩
    bfrag chainM_bwp hs _ (by exact ⟨by omega, by omega, by omega, by omega⟩) (by dall) with sc hsc
    refine (muxD_bwp (by omega) (by dlt) (by exact ⟨by omega, by omega, by omega, by omega⟩)).step ?_
    intro salt' _ _ _ ⟨_, hs'Lt, hsalt'⟩
    change SemBWP mem sponge CallOk V g true _ _ (Pure.pure (ForInStep.yield (salt', pairs.push (live, key))) >>= _) _
    refine (SemBWP.pure (Post := fun r _ _ => r = ForInStep.yield (salt', pairs.push (live, key))) (fun _ _ _ => rfl)).step ?_
    intro _ nNext esNext hleNext hr
    subst hr
    have hs'a := hs'Lt.a; have hs'b := hs'Lt.b; have hs'c := hs'Lt.c; have hs'd := hs'Lt.d
    have hs'Lt' : salt'.Lt nNext := ⟨by omega, by omega, by omega, by omega⟩
    have haLt' : a.Lt nNext := ⟨by omega, by omega, by omega, by omega⟩
    have hpLt' : ∀ p ∈ (pairs.push (live, key)).toList, p.1.id < nNext ∧ p.2.Lt nNext := by
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with h | rfl
      · obtain ⟨h1, h2⟩ := hpLt p h
        have h2a := h2.a; have h2b := h2.b; have h2c := h2.c; have h2d := h2.d
        exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩
      · dsimp only
        exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩
    change SemBWP mem sponge CallOk V g true nNext esNext (forIn xs (salt', pairs.push (live, key)) (saltBody a)) _
    refine (ih hxs' salt' (pairs.push (live, key)) nNext esNext hs'Lt' haLt' hpLt').weaken ?_
    intro out n' _ _ ⟨hle, houtLt, houtV, houtP, houtM⟩
    have hlive_bit : (V live.id).getLsbD 0 =
        decide ((if i < 8 then i else i - 8) < (if i < 8 then (a.v V).b.toNat else (a.v V).c.toNat)) := by
      rw [hlive, maskOf_getLsbD_zero, hidx]
      by_cases h8 : i < 8
      · simp [h8, w64, DW.v, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega)]
      · simp [h8, w64, DW.v, Nat.mod_eq_of_lt (show i - 8 < 18446744073709551616 by omega)]
    refine ⟨by omega, houtLt, ?_, houtP, ?_⟩
    · have hsalt'_eq : salt'.v V = stepSalt H mem (a.v V) (salt.v V) i := by
        unfold stepSalt
        rw [hsalt', hlive_bit, hsc.1]
        simp only [List.map_cons, List.map_nil, chainFrom, hkey, hval, decide_eq_true_eq]
        rfl
      rw [houtV, hsalt'_eq]; rfl
    · rw [houtM, Array.toList_push, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, hlive_bit, hkey]
      rfl

private def txBody (p : W .mask × DW) (tx : DW) : SemM (ForInStep DW) := do
  let tx' ← muxD p.1 (← hashD tx p.2) tx
  pure (ForInStep.yield tx')

private theorem txList_bwp (hs : IsComp H Q sponge) :
    ∀ (ps : List (W .mask × DW)) (tx : DW) (n : Nat) (es : ESt),
      tx.Lt n → (∀ p ∈ ps, p.1.id < n ∧ p.2.Lt n) →
      SemBWP mem sponge CallOk V g true n es (forIn ps tx txBody) (fun out n' _ =>
        n ≤ n' ∧ out.Lt n' ∧
        out.v V = (ps.map fun p => ((V p.1.id).getLsbD 0, p.2.v V)).foldl
          (fun acc q => if q.1 = true then H acc q.2 else acc) (tx.v V)) := by
  intro ps
  induction ps with
  | nil =>
    intro tx n es htx _
    rw [List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, htx, rfl⟩
  | cons p ps ih =>
    intro tx n es htx hps
    rw [List.forIn_cons]
    unfold txBody
    simp only [bind_assoc]
    obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
    have ht1 := htx.a; have ht2 := htx.b; have ht3 := htx.c; have ht4 := htx.d
    refine (hashD_bwp hs htx hp2).step ?_
    intro th _ _ _ ⟨_, ⟨_, _, _, _⟩, hth⟩
    refine (muxD_bwp (by omega) (by exact ⟨by omega, by omega, by omega, by omega⟩)
      (by exact ⟨by omega, by omega, by omega, by omega⟩)).step ?_
    intro tx' _ _ _ ⟨_, htx'Lt, htx'⟩
    change SemBWP mem sponge CallOk V g true _ _ (Pure.pure (ForInStep.yield tx') >>= _) _
    refine (SemBWP.pure (Post := fun r _ _ => r = ForInStep.yield tx') (fun _ _ _ => rfl)).step ?_
    intro _ nNext esNext hleNext hr
    subst hr
    have ht'a := htx'Lt.a; have ht'b := htx'Lt.b; have ht'c := htx'Lt.c; have ht'd := htx'Lt.d
    have htx'Lt' : tx'.Lt nNext := ⟨by omega, by omega, by omega, by omega⟩
    have hps' : ∀ q ∈ ps, q.1.id < nNext ∧ q.2.Lt nNext := by
      intro q hq
      obtain ⟨h1, h2⟩ := hps q (List.mem_cons_of_mem p hq)
      have h2a := h2.a; have h2b := h2.b; have h2c := h2.c; have h2d := h2.d
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩
    change SemBWP mem sponge CallOk V g true nNext esNext (forIn ps tx' txBody) _
    refine (ih tx' nNext esNext htx'Lt' hps').weaken ?_
    intro out n' _ _ ⟨hle, houtLt, houtV⟩
    refine ⟨by omega, houtLt, ?_⟩
    rw [houtV, htx', (hth rfl).1]
    rfl

private theorem saltRange_bwp (hs : IsComp H Q sponge) {a salt0 : DW}
    (hsLt : salt0.Lt n) (haLt : a.Lt n) :
    SemBWP mem sponge CallOk V g true n es
      (forIn [:10] (salt0, (#[] : Array (W .mask × DW))) (saltBody a)) (fun out n' _ =>
        n ≤ n' ∧ out.1.Lt n' ∧
        out.1.v V = (List.range 10).foldl (stepSalt H mem (a.v V)) (salt0.v V) ∧
        (∀ p ∈ out.2.toList, p.1.id < n' ∧ p.2.Lt n') ∧
        out.2.toList.map (fun p => ((V p.1.id).getLsbD 0, p.2.v V)) =
          (List.range 10).map fun i =>
            (decide ((if i < 8 then i else i - 8) < (if i < 8 then (a.v V).b.toNat else (a.v V).c.toNat)),
             recAt mem (w64 (24 + 4 * i)))) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr10 : List.range' ([:10] : Std.Legacy.Range).start ([:10] : Std.Legacy.Range).size ([:10] : Std.Legacy.Range).step = List.range 10 := by decide
  rw [hr10]
  refine (saltList_bwp hs (List.range 10) (fun i hi => List.mem_range.mp hi) salt0 #[] n es hsLt haLt (by intro p hp; simp at hp)).weaken ?_
  intro out n' _ _ ⟨hle, h1, h2, h3, h4⟩
  exact ⟨hle, h1, h2, h3, by simpa using h4⟩

private theorem txArray_bwp (hs : IsComp H Q sponge) {a tx0 : DW} {pairs : Array (W .mask × DW)}
    (htx : tx0.Lt n) (hpLt : ∀ p ∈ pairs.toList, p.1.id < n ∧ p.2.Lt n)
    (hpMap : pairs.toList.map (fun p => ((V p.1.id).getLsbD 0, p.2.v V)) =
      (List.range 10).map fun i =>
        (decide ((if i < 8 then i else i - 8) < (if i < 8 then (a.v V).b.toNat else (a.v V).c.toNat)),
         recAt mem (w64 (24 + 4 * i)))) :
    SemBWP mem sponge CallOk V g true n es (forIn pairs tx0 txBody) (fun out n' _ =>
      n ≤ n' ∧ out.Lt n' ∧
      out.v V = (List.range 10).foldl (stepTx H mem (a.v V)) (tx0.v V)) := by
  rw [← Array.forIn_toList]
  refine (txList_bwp hs pairs.toList tx0 n es htx hpLt).weaken ?_
  intro out n' _ _ ⟨hle, houtLt, houtV⟩
  refine ⟨hle, houtLt, ?_⟩
  rw [houtV, hpMap, List.foldl_map]
  simp only [decide_eq_true_eq]
  rfl

theorem check_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge CallOk V g true n es check (fun a n' _ =>
      n ≤ n' ∧ a.Lt n' ∧ PlanValid H mem (a.v V)) := by
  unfold check lit
  bstep z hz
  gread 18 a ha
  bstep t ht
  bstep _tag htag
  bstep _bpos hbpos
  bstep c8 hc8
  gle hbmax
  bstep _cpos hcpos
  bstep c2 hc2
  gle hcmax
  bstep k28 hk28
  bstep tp htp
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro rights _ _ _ ⟨_, ⟨_, _, _, _⟩, hrights⟩
  bstep k1 hk1
  bstep isOne hisOne
  gread 56 r56 hr56
  gread 60 r60 hr60
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro last _ _ _ ⟨_, ⟨_, _, _, _⟩, hlast⟩
  bxor xa hxa
  bxor xb hxb
  bstep x hx
  bxor xc hxc
  bxor xd hxd
  bstep y hy
  bstep xy hxy
  bstep nz hnz
  bstep _diff hdiff
  gread 20 escrow hescrow
  gread 22 post22 hpost22
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt0 hsalt0
  have hlast_ne : last.v V ≠ Dealer.reserved H := by
    have hneq : V xy.id ≠ 0#64 := by
      rw [hnz, maskOf_getLsbD_zero] at hdiff
      simpa only [decide_eq_true_eq] using hdiff
    have hr : rights.v V = Dealer.reserved H := by
      rw [(hrights rfl).1]
      simp only [Dealer.reserved, List.map_cons, List.map_nil, DW.v, hz, hk28, htp]
      rfl
    rw [← hr]
    apply dg_ne_of_or_xor_ne_zero
    dsimp only [DW.v]
    rw [← hxa, ← hxb, ← hx, ← hxc, ← hxd, ← hy, ← hxy]
    exact hneq
  rw [hlast, hisOne, maskOf_getLsbD_zero, hk1, hr56, hr60] at hlast_ne
  simp only [decide_eq_true_eq] at hlast_ne
  rw [ht] at htag
  rw [hz] at hbpos hcpos
  rw [hc8] at hbmax
  rw [hc2] at hcmax
  -- Rewrite both `forIn` lambdas by `rw` BEFORE applying `saltRange_bwp` / `txArray_bwp`
  -- so Lean never unfolds `forIn [:10]` during unification!
  have hSaltFn :
      (fun (i : Nat) (__s : DW × Array (W .mask × DW)) =>
        have salt := __s.1
        have pairs := __s.2
        do
          let __do_lift ← constW (w64 (if i < 8 then i else i - 8))
          let live ← __do_lift <w (if i < 8 then a.b else a.c)
          let key ← atD (24 + 4 * i)
          let value ← atD (26 + 4 * i)
          let __do_lift ← chainM salt [key, value]
          let __x ← muxD live __do_lift salt
          have salt : DW := __x
          have pairs : Array (W .mask × DW) := pairs.push (live, key)
          pure (ForInStep.yield (salt, pairs))) = saltBody a := rfl
  have hTxFn :
      (fun (x : W .mask × DW) (__s : DW) =>
        have tx := __s
        match x with
        | (live, key) => do
          let __do_lift ← hashD tx key
          let __x ← muxD live __do_lift tx
          have tx : DW := __x
          pure (ForInStep.yield tx)) = txBody := by
    funext ⟨live, key⟩ tx; rfl
  rw [hSaltFn]
  refine (saltRange_bwp hs (by dlt) (by exact ⟨by vlt, by vlt, by vlt, by vlt⟩)).step ?_
  intro loopOut _ _ _ ⟨_, hsaltLt, hsaltVal, hpairsLt, hpairsMap⟩
  bfrag hashD_bwp hs hsaltLt (by dlt) with hs_z hsz
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx0 htx0
  rw [hTxFn]
  refine (txArray_bwp hs (by dlt) (fun p hp => by
      obtain ⟨h1, h2⟩ := hpairsLt p hp
      have h2a := h2.a; have h2b := h2.b; have h2c := h2.c; have h2d := h2.d
      exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩) hpairsMap).step ?_
  intro txFinal _ _ _ ⟨_, htxFinalLt, htxFinalVal⟩
  gread 0 actual hactual
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by vlt, by vlt, by vlt, by vlt⟩, ?_⟩
  have htx_eq := hsame rfl
  rw [hactual] at htx_eq
  have hsalt_base : salt0.v V = chainFrom H Dg.zero [a.v V, recAt mem (w64 20), recAt mem (w64 22)] := by
    rw [hsalt0.1]
    simp only [List.map_cons, List.map_nil, hescrow, hpost22]
    dsimp only [DW.v]; rw [hz]; rfl
  have hsalt_full : loopOut.1.v V = planSalt H mem (a.v V) := by
    unfold planSalt
    rw [hsaltVal, hsalt_base, foldl_stepSalt_prefix H mem (a.v V) _ hbmax hcmax]
  have htx_base : tx0.v V = chainFrom H Dg.zero [H (planSalt H mem (a.v V)) Dg.zero, recAt mem (w64 20)] := by
    rw [htx0.1]
    simp only [List.map_cons, List.map_nil, hsz.1, hsalt_full, hescrow]
    dsimp only [DW.v]; rw [hz]; rfl
  have htx_full : txFinal.v V = planTx H mem (a.v V) := by
    unfold planTx
    rw [htxFinalVal, htx_base, foldl_stepTx_prefix H mem (a.v V) _ hbmax hcmax]
  refine ⟨ha, htag, hbpos, hbmax, hcpos, hcmax, hlast_ne, ?_⟩
  rw [← htx_full]
  exact htx_eq

/-- What a read-only `MarginPlan.observe` leg establishes: the partition was already
settled (`done = 1`) with the exact payout digest committed in the shared release plan
at index `a.b`, at the partition's own address `homeOf m`, with zero cash and zero token movement. -/
def ObserveAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 12)
  let plan := recAt m (w64 18)
  let idx := a.b.toNat
  let prices := recAt m (w64 (26 + 4 * idx))
  a.a = 4#64 ∧ a.d.toNat < lim ∧ PlanValid H m plan ∧ idx < plan.b.toNat ∧
  homeOf m = recAt m (w64 (24 + 4 * idx)) ∧
  pre = H (H terms ⟨a.d, 1#64, 0#64, 0#64⟩) prices ∧
  Paid m r pre a.d 0#64 0#64

theorem observe_bwp (hs : IsComp H Q sponge) (size : 10 ≤ n) :
    SemBWP mem sponge CallOk V g true n es observe (fun r _ _ =>
      ObserveAccepted H mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold observe lit
  bstep z hz
  bstep one hone
  gread 12 a ha
  bstep k4 hk4
  bstep _act hact
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hsmall⟩
  refine (check_bwp hs).step ?_
  intro plan _ _ _ ⟨_, ⟨_, _, _, _⟩, hplan⟩
  bstep _idx hidx
  refine (marketPtr_bwp (by vlt)).step ?_
  intro p _ _ _ ⟨_, _, hp⟩
  refine home_bwp.step ?_
  intro hm _ _ _ ⟨_, ⟨_, _, _, _⟩, hhm⟩
  refine (readD_bwp (by vlt)).step ?_
  intro mkt _ _ _ ⟨_, ⟨_, _, _, _⟩, hmkt⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hsame_mkt⟩
  bstep p2 hp2
  refine (readD_bwp (by vlt)).step ?_
  intro prices _ _ _ ⟨_, ⟨_, _, _, _⟩, hprices⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with st hst
  bfrag hashD_bwp hs (by dlt) (by dlt) with settled hsettled
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpre⟩
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  have hplan_eq : plan.v V = recAt mem (w64 18) := hplan.1
  have hplan' : PlanValid H mem (recAt mem (w64 18)) := hplan_eq ▸ hplan
  have hplan_b : V plan.b.id = (recAt mem (w64 18)).b := congrArg Dg.b hplan_eq
  have hlt : (V a.b.id).toNat < (recAt mem (w64 18)).b.toNat := by
    rw [← hplan_b]; exact hidx
  have hlt8 : (V a.b.id).toNat < 8 := Nat.lt_of_lt_of_le hlt hplan'.2.2.2.1
  have hp_eq : V p.id = w64 (24 + 4 * (V a.b.id).toNat) := by
    rw [hp]; exact marketPtr_eq _ hlt8
  have hp2_eq : V p2.id = w64 (26 + 4 * (V a.b.id).toNat) := by
    rw [hp2, hp_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [w64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmkt_eq : mkt.v V = recAt mem (w64 (24 + 4 * (V a.b.id).toNat)) := by
    rw [hmkt rfl, hp_eq]
  have hprices_eq : prices.v V = recAt mem (w64 (26 + 4 * (V a.b.id).toNat)) := by
    rw [hprices rfl, hp2_eq]
  have hpre_eq : (dwAt 2).v V = settled.v V := hpre rfl
  have hsettled_eq : settled.v V = H (H ((dwAt 6).v V) ⟨V a.d.id, 1#64, 0#64, 0#64⟩)
      (recAt mem (w64 (26 + 4 * (V a.b.id).toNat))) := by
    rw [hsettled.1, hst.1, hprices_eq]
    simp only [DW.v, hone, hz]; rfl
  rw [hk4] at hact
  rw [hz] at hpaid
  have haa : (recAt mem (w64 12)).a = V a.a.id := (congrArg Dg.a ha).symm
  have hab : (recAt mem (w64 12)).b = V a.b.id := (congrArg Dg.b ha).symm
  have had : (recAt mem (w64 12)).d = V a.d.id := (congrArg Dg.d ha).symm
  unfold ObserveAccepted
  dsimp only
  rw [haa, hab, had]
  refine ⟨hact, hsmall rfl, hplan', hlt, ?_, ?_, ?_⟩
  · have := hsame_mkt rfl
    rw [hhm, hmkt_eq] at this
    exact this
  · rw [hpre_eq, hsettled_eq]
  · rw [hpre_eq]; exact hpaid

#assert_std_axioms check_bwp observe_bwp

end MarginPlan

end PanZk.Zkvm.GeneralVenueBook
