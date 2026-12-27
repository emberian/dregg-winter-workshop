-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningChainCore

/-!
# Merkle continuation, binding extraction, and prefix-invariance

The continuation `merkleCont` issues the leaf and node hashes used by
the opening verifier. For shaped rows with the decoded lengths,
`merkleCont_within` bounds its cost by `8645 * r.queries` for any coins.

`rootFromOpeningStrat_run` and `merkleGoStrat_paths` locate the paths of
the queried leaves. When the continuation log contains these calls,
`merkle_binds_of_no_bad` turns acceptance outside `badAfter` into
`BindsTo`. Stage zero uses the original prover log, later stages use
the complete log.

`extract0_prefix_eq` and `extractStage_prefix_eq` show that extraction
agrees on two chronological prefixes if every forward call producing
the relevant digest was first issued in the shorter one.
-/

namespace Dsig.Spine.OpeningFs.Query.Unrecovered

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.OpeningFs Dsig.Spine.OpeningFs.Query
open Dsig.Spine.OpeningExtract (capacity zeroCapacity nodeTail xorBytes chainBack
  fiberWidth findNode descend leafPad leafPayload extract0)
open Dsig.Spine.OpeningExtractHonest
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Decoder invariants for `Proof`: every lane list has 64 elements and every Merkle sibling has
`r.target.digestBytes` bytes. Definitionally equal to `Schedule.WellFormed`. -/
def WellFormedProof (r : Row) (o : Output) : Prop :=
  (∀ a ∈ o.pf.lanes, a.length = 64) ∧
    ∀ op ∈ o.pf.openings, ∀ s ∈ op.sibs, s.length = r.target.digestBytes

/-! ## Strategy monotonicity helper -/

theorem within_mono {α : Type} : ∀ (B : Strategy α) (n m : Nat), B.Within n → n ≤ m → B.Within m
  | .done _, _, m, _, _ => by cases m <;> trivial
  | .fwd _ _, 0, _, h, _ => False.elim h
  | .inv _ _, 0, _, h, _ => False.elim h
  | .fwd _ _, _ + 1, 0, _, hnm => by omega
  | .inv _ _, _ + 1, 0, _, hnm => by omega
  | .fwd _ k, n + 1, m + 1, h, hnm => fun y => within_mono (k y) n m (h y) (by omega)
  | .inv _ k, n + 1, m + 1, h, hnm => fun x => within_mono (k x) n m (h x) (by omega)

/-! ## Sponge execution as a forward-query strategy -/

def spongeStratGo (m : Bytes) (d : UInt8) (db : Nat) :
    Nat → Nat → S → (Bytes → Strategy Output) → Strategy Output
  | 0, j, st, k =>
    let x := finalIn st (m.drop (136 * j)) d
    .fwd x fun y => k ((output y).take db)
  | rem + 1, j, st, k =>
    let x := xorList st 0 ((m.drop (136 * j)).take 136)
    .fwd x fun y => spongeStratGo m d db rem (j + 1) y k

def spongeStrat (m : Bytes) (d : UInt8) (db : Nat) (k : Bytes → Strategy Output) : Strategy Output :=
  spongeStratGo m d db (m.length / 136) 0 {} k

theorem spongeStratGo_within (m : Bytes) (d : UInt8) (db : Nat) (hdb : db ≤ 136) :
    ∀ (rem j : Nat) (st : S) (k : Bytes → Strategy Output) (v q : Nat),
      (∀ dig, dig.length = db → (k dig).Within v) → rem + 1 + v ≤ q →
      (spongeStratGo m d db rem j st k).Within q
  | 0, j, st, k, v, 0, _, hq => by omega
  | 0, j, st, k, v, q + 1, hk, hq => fun y =>
    within_mono (k _) v q (hk _ (by rw [List.length_take, length_output]; omega)) (by omega)
  | rem + 1, j, st, k, v, 0, _, hq => by omega
  | rem + 1, j, st, k, v, q + 1, hk, hq => fun y =>
    spongeStratGo_within m d db hdb rem (j + 1) y k v q hk (by omega)

theorem spongeStrat_within (m : Bytes) (d : UInt8) (db : Nat) (hdb : db ≤ 136)
    (k : Bytes → Strategy Output) (v q : Nat)
    (hk : ∀ dig, dig.length = db → (k dig).Within v) (hq : m.length / 136 + 1 + v ≤ q) :
    (spongeStrat m d db k).Within q :=
  spongeStratGo_within m d db hdb (m.length / 136) 0 {} k v q hk hq

theorem spongeStratGo_run (p pinv : S → S) (m : Bytes) (d : UInt8) (db : Nat) (hdb : db ≤ 136) :
    ∀ (rem j : Nat) (k : Bytes → Strategy Output),
      j + rem = m.length / 136 →
      let rest := (k (spongeWith p m d db)).run p pinv
      (spongeStratGo m d db rem j (stAt p m j) k).run p pinv =
        (rest.1, ((List.range (rem + 1)).map fun t => (inAt p m d (j + t), p (inAt p m d (j + t)))) ++ rest.2)
  | 0, j, k, hj => by
    have hjeq : j = m.length / 136 := by omega
    subst hjeq
    have hin : inAt p m d (m.length / 136) =
        finalIn (stAt p m (m.length / 136)) (m.drop (136 * (m.length / 136))) d := by
      unfold inAt; simp
    have hsp : spongeWith p m d db = (output (p (inAt p m d (m.length / 136)))).take db :=
      spongeWith_eq p m d db hdb
    simp only [spongeStratGo, Strategy.run, ← hin, ← hsp]
    simp [List.range_succ]
  | rem + 1, j, k, hj => by
    have hlt : j < m.length / 136 := by omega
    have hin : inAt p m d j = xorList (stAt p m j) 0 ((m.drop (136 * j)).take 136) := by
      unfold inAt; simp [hlt]
    have hst : stAt p m (j + 1) = p (xorList (stAt p m j) 0 ((m.drop (136 * j)).take 136)) := rfl
    have ih := spongeStratGo_run p pinv m d db hdb rem (j + 1) k (by omega)
    simp only [spongeStratGo, Strategy.run]
    rw [← hst, ih, ← hin]
    have hrange : (List.range (rem + 1 + 1)).map (fun t => (inAt p m d (j + t), p (inAt p m d (j + t)))) =
        (inAt p m d j, p (inAt p m d j)) ::
          (List.range (rem + 1)).map (fun t => (inAt p m d (j + 1 + t), p (inAt p m d (j + 1 + t)))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (_ :: ·) (List.map_congr_left fun t _ => ?_)
      simp only [Function.comp_def, show j + (t + 1) = j + 1 + t by omega]
    rw [hrange, List.cons_append]
    exact Prod.ext rfl (by simp only [hst, ← hin])

theorem spongeStrat_run (p pinv : S → S) (m : Bytes) (d : UInt8) (db : Nat) (hdb : db ≤ 136)
    (k : Bytes → Strategy Output) :
    let rest := (k (spongeWith p m d db)).run p pinv
    (spongeStrat m d db k).run p pinv = (rest.1, spongeCalls p m d ++ rest.2) := by
  have h := spongeStratGo_run p pinv m d db hdb (m.length / 136) 0 k (by omega)
  simpa [spongeStrat, stAt, spongeCalls] using h

/-! ## Leaf and Merkle-tree multi-opening strategies -/

def leavesStrat (tree db : Nat) :
    List (Nat × Bytes) → (List (Nat × Bytes) → Strategy Output) → Strategy Output
  | [], k => k []
  | (q, payload) :: rest, k =>
    spongeStrat (payload ++ leafAddr tree q) 0x1A db fun dig =>
      leavesStrat tree db rest fun ds => k ((q, dig) :: ds)

theorem leavesStrat_within (tree db cap : Nat) (hdb : db ≤ 136) :
    ∀ (items : List (Nat × Bytes)) (k : List (Nat × Bytes) → Strategy Output) (v budget : Nat),
      (∀ it ∈ items, it.2.length + 8 ≤ cap) →
      (∀ ds, ds.length = items.length → (∀ nd ∈ ds, nd.2.length = db) → (k ds).Within v) →
      items.length * (cap / 136 + 1) + v ≤ budget →
      (leavesStrat tree db items k).Within budget
  | [], k, v, budget, _, hk, hb =>
    within_mono (k []) v budget (hk [] rfl (fun _ h => by cases h)) (by simpa using hb)
  | (q, payload) :: rest, k, v, budget, hcap, hk, hb => by
    have hlen : (payload ++ leafAddr tree q).length ≤ cap := by
      rw [List.length_append, leafAddr, length_le64]
      exact hcap (q, payload) List.mem_cons_self
    have hdiv : (payload ++ leafAddr tree q).length / 136 ≤ cap / 136 := Nat.div_le_div_right hlen
    rw [List.length_cons, Nat.succ_mul] at hb
    refine spongeStrat_within _ 0x1A db hdb _ (rest.length * (cap / 136 + 1) + v) budget ?_ (by omega)
    intro dig hdig
    exact leavesStrat_within tree db cap hdb rest (fun ds => k ((q, dig) :: ds)) v _
      (fun it hit => hcap it (List.mem_cons_of_mem _ hit))
      (fun ds hdl hdm => hk ((q, dig) :: ds) (by simp [hdl]) fun nd hnd => by
        rcases List.mem_cons.mp hnd with rfl | hnd
        · exact hdig
        · exact hdm nd hnd)
      (Nat.le_refl _)

theorem leavesStrat_run (p pinv : S → S) (tree db : Nat) (hdb : db ≤ 136) :
    ∀ (items : List (Nat × Bytes)) (k : List (Nat × Bytes) → Strategy Output),
      let leaves := items.map fun it => (it.1, @hashLeaf (Permutation.of p) (.turboShake db) tree it.1 it.2)
      let rest := (k leaves).run p pinv
      ∃ emitted,
        (leavesStrat tree db items k).run p pinv = (rest.1, emitted ++ rest.2) ∧
        ∀ it ∈ items, ∀ c ∈ spongeCalls p (it.2 ++ leafAddr tree it.1) 0x1A, c ∈ emitted
  | [], k => ⟨[], by simp [leavesStrat], fun _ h => by cases h⟩
  | (q, payload) :: rest, k => by
    let dig := @hashLeaf (Permutation.of p) (.turboShake db) tree q payload
    have hsp := spongeStrat_run p pinv (payload ++ leafAddr tree q) 0x1A db hdb
      (fun d => leavesStrat tree db rest fun ds => k ((q, d) :: ds))
    obtain ⟨em, hem, hmem⟩ := leavesStrat_run p pinv tree db hdb rest (fun ds => k ((q, dig) :: ds))
    refine ⟨spongeCalls p (payload ++ leafAddr tree q) 0x1A ++ em, ?_, ?_⟩
    · simp only [leavesStrat]
      rw [hsp]
      have heq : spongeWith p (payload ++ leafAddr tree q) 0x1A db = dig := rfl
      simp only [heq, hem, List.append_assoc, List.map_cons, dig]
    · intro it hit c hc
      rcases List.mem_cons.mp hit with rfl | hit
      · exact List.mem_append_left _ hc
      · exact List.mem_append_right _ (hmem it hit c hc)

def hashNodeStrat (tree lvl idx db : Nat) (l r : Bytes) (k : Bytes → Strategy Output) : Strategy Output :=
  spongeStrat (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B db k

def climbOneStrat (tree lvl half db n : Nat) (d : Bytes) :
    List Bytes → (Option ((Nat × Bytes) × List Bytes) → Strategy Output) → Strategy Output
  | [], k => k none
  | s :: ss, k =>
    let q := n / 2
    let a := if n % 2 == 0 then d else s
    let b := if n % 2 == 0 then s else d
    hashNodeStrat tree lvl (q - half) db a b fun dig => k (some ((q, dig), ss))

def climbStrat (tree lvl half db : Nat) :
    List (Nat × Bytes) → List Bytes →
    (Option (List (Nat × Bytes) × List Bytes) → Strategy Output) → Strategy Output
  | [], sibs, k => k (some ([], sibs))
  | [(n, d)], sibs, k =>
    climbOneStrat tree lvl half db n d sibs fun
      | none => k none
      | some (x, s) => k (some ([x], s))
  | (n, d) :: tl@((m, e) :: rest), sibs, k =>
    if m == n ^^^ 1 then
      let q := n / 2
      hashNodeStrat tree lvl (q - half) db d e fun dig =>
        climbStrat tree lvl half db rest sibs fun
          | none => k none
          | some (l, s) => k (some ((q, dig) :: l, s))
    else
      climbOneStrat tree lvl half db n d sibs fun
        | none => k none
        | some (x, s) =>
          climbStrat tree lvl half db tl s fun
            | none => k none
            | some (l, s') => k (some (x :: l, s'))

def climbAllStrat (tree db : Nat) :
    Nat → Nat → List (Nat × Bytes) → List Bytes →
    (Option (List (Nat × Bytes) × List Bytes) → Strategy Output) → Strategy Output
  | 0, _, level, sibs, k => k (some (level, sibs))
  | rem + 1, lvl, level, sibs, k =>
    climbStrat tree lvl (2 ^ rem) db level sibs fun
      | none => k none
      | some (level', sibs') => climbAllStrat tree db rem (lvl + 1) level' sibs' k

def rootFromOpeningStrat (tree h db : Nat) (leaves : List (Nat × Bytes)) (sibs : List Bytes)
    (k : Option Bytes → Strategy Output) : Strategy Output :=
  if leaves.isEmpty || !increasing (leaves.map (·.1)) then k none
  else if h = 0 then
    if leaves.length = 1 ∧ (leaves.headD (0, [])).1 = 0 ∧ sibs.isEmpty then
      k (some (leaves.headD (0, [])).2)
    else k none
  else if 64 ≤ h ∨ ((leaves.getLast?.map (·.1)).getD 0) >>> h ≠ 0 then k none
  else
    climbAllStrat tree db h 1 (leaves.map fun (i, d) => (2 ^ h + i, d)) sibs fun
      | some (level, []) => k (some (level.headD (0, [])).2)
      | _ => k none

theorem hashNodeStrat_within (tree lvl idx db : Nat) (hdb : db ≤ 48) (l r : Bytes)
    (hl : l.length = db) (hr : r.length = db) (k : Bytes → Strategy Output) (v q : Nat)
    (hk : ∀ dig, dig.length = db → (k dig).Within v) (hq : 1 + v ≤ q) :
    (hashNodeStrat tree lvl idx db l r k).Within q := by
  have hlen : (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx).length / 136 = 0 := by
    rw [length_nodeMsg db tree lvl idx l r hl hr]; exact Nat.div_eq_of_lt (by omega)
  exact spongeStrat_within _ 0x1B db (by omega) k v q hk (by rw [hlen]; omega)

theorem hashNodeStrat_run (p pinv : S → S) (tree lvl idx db : Nat) (hdb : db ≤ 48) (l r : Bytes)
    (hl : l.length = db) (hr : r.length = db) (k : Bytes → Strategy Output) :
    let dig := @hashNode (Permutation.of p) (.turboShake db) tree lvl idx l r
    let rest := (k dig).run p pinv
    (hashNodeStrat tree lvl idx db l r k).run p pinv =
      (rest.1, [(nodeIn tree lvl idx l r, p (nodeIn tree lvl idx l r))] ++ rest.2) := by
  have hsp := spongeStrat_run p pinv (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B db (by omega) k
  have hlen : (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx).length < 136 := by
    rw [length_nodeMsg db tree lvl idx l r hl hr]; omega
  have hcalls : spongeCalls p (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B =
      [(nodeIn tree lvl idx l r, p (nodeIn tree lvl idx l r))] := by
    unfold spongeCalls
    rw [Nat.div_eq_of_lt hlen]
    simp only [show (0 : Nat) + 1 = 1 by decide, List.range_one, List.map_cons, List.map_nil]
    have hin : inAt p (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B 0 = nodeIn tree lvl idx l r := by
      have := inAt_short p (l ++ r ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B hlen
      rw [Nat.div_eq_of_lt hlen] at this
      exact this
    rw [hin]
  unfold hashNodeStrat
  rw [hsp, hcalls]
  rfl

theorem climbOneStrat_within (tree lvl half db n : Nat) (hdb : db ≤ 48) (d : Bytes)
    (hd : d.length = db) (sibs : List Bytes) (hsibs : ∀ s ∈ sibs, s.length = db)
    (k : Option ((Nat × Bytes) × List Bytes) → Strategy Output) (v q : Nat)
    (hnone : (k none).Within v)
    (hsome : ∀ x ss, x.2.length = db → (∀ s ∈ ss, s.length = db) → (k (some (x, ss))).Within v)
    (hq : 1 + v ≤ q) :
    (climbOneStrat tree lvl half db n d sibs k).Within q := by
  cases sibs with
  | nil => exact within_mono (k none) v q hnone (by omega)
  | cons s ss =>
    have hs : s.length = db := hsibs s List.mem_cons_self
    unfold climbOneStrat
    dsimp only
    apply hashNodeStrat_within tree lvl (n / 2 - half) db hdb _ _ _ _ _ v q
      (fun dig hdig => hsome (n / 2, dig) ss hdig (fun t ht => hsibs t (List.mem_cons_of_mem _ ht))) hq
    · split <;> assumption
    · split <;> assumption

theorem climbStrat_within (tree lvl half db : Nat) (hdb : db ≤ 48) :
    ∀ (nodes : List (Nat × Bytes)) (sibs : List Bytes)
      (k : Option (List (Nat × Bytes) × List Bytes) → Strategy Output) (v q : Nat),
      (∀ nd ∈ nodes, nd.2.length = db) →
      (∀ s ∈ sibs, s.length = db) →
      (k none).Within v →
      (∀ out ss, out.length ≤ nodes.length → (∀ nd ∈ out, nd.2.length = db) →
        (∀ s ∈ ss, s.length = db) → (k (some (out, ss))).Within v) →
      nodes.length + v ≤ q →
      (climbStrat tree lvl half db nodes sibs k).Within q
  | [], sibs, k, v, q, _, hsibs, _, hsome, hq => by
    unfold climbStrat
    exact within_mono (k (some ([], sibs))) v q (hsome [] sibs (Nat.le_refl _) (fun _ h => by cases h) hsibs)
      (by simpa using hq)
  | [(n, d)], sibs, k, v, q, hnd, hsibs, hnone, hsome, hq => by
    unfold climbStrat
    refine climbOneStrat_within tree lvl half db n hdb d (hnd (n, d) List.mem_cons_self)
      sibs hsibs (fun res => match res with | none => k none | some (x, s) => k (some ([x], s)))
      v q hnone ?_ (by simpa using hq)
    intro x ss hx hss
    exact hsome [x] ss (Nat.le_refl _) (fun nd h => by
      rcases List.mem_singleton.mp h with rfl; exact hx) hss
  | (n, d) :: (m, e) :: rest, sibs, k, v, q, hnd, hsibs, hnone, hsome, hq => by
    unfold climbStrat
    split
    · refine hashNodeStrat_within tree lvl (n / 2 - half) db hdb d e
        (hnd (n, d) List.mem_cons_self) (hnd (m, e) (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (rest.length + v) q ?_ (by simp at hq; omega)
      intro dig hdig
      exact climbStrat_within tree lvl half db hdb rest sibs _ v (rest.length + v)
        (fun nd h => hnd nd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        hsibs hnone
        (fun out ss hout houtD hss => hsome ((n / 2, dig) :: out) ss
          (by simp; omega)
          (fun nd h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact hdig
            · exact houtD nd h) hss)
        (Nat.le_refl _)
    · refine climbOneStrat_within tree lvl half db n hdb d (hnd (n, d) List.mem_cons_self)
        sibs hsibs _ (((m, e) :: rest).length + v) q
        (within_mono (k none) v _ hnone (by omega)) ?_ (by simp at hq ⊢; omega)
      intro x ss hx hss
      exact climbStrat_within tree lvl half db hdb ((m, e) :: rest) ss _ v (((m, e) :: rest).length + v)
        (fun nd h => hnd nd (List.mem_cons_of_mem _ h)) hss hnone
        (fun out ss' hout houtD hss' => hsome (x :: out) ss'
          (by simp at hout ⊢; omega)
          (fun nd h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact hx
            · exact houtD nd h) hss')
        (Nat.le_refl _)

theorem climbAllStrat_within (tree db : Nat) (hdb : db ≤ 48) :
    ∀ (rem lvl : Nat) (level : List (Nat × Bytes)) (sibs : List Bytes)
      (k : Option (List (Nat × Bytes) × List Bytes) → Strategy Output) (v q : Nat),
      (∀ nd ∈ level, nd.2.length = db) →
      (∀ s ∈ sibs, s.length = db) →
      (∀ res, (k res).Within v) →
      rem * level.length + v ≤ q →
      (climbAllStrat tree db rem lvl level sibs k).Within q
  | 0, _, level, sibs, k, v, q, _, _, hk, hq =>
    within_mono (k _) v q (hk _) (by simpa using hq)
  | rem + 1, lvl, level, sibs, k, v, q, hnd, hsibs, hk, hq => by
    rw [Nat.succ_mul] at hq
    refine climbStrat_within tree lvl (2 ^ rem) db hdb level sibs _
      (rem * level.length + v) q hnd hsibs
      (within_mono (k none) v _ (hk none) (by omega))
      (fun out ss hout houtD hss =>
        climbAllStrat_within tree db hdb rem (lvl + 1) out ss k v (rem * level.length + v)
          houtD hss hk (Nat.add_le_add_right (Nat.mul_le_mul_left rem hout) v))
      (by omega)

theorem rootFromOpeningStrat_within (tree h db : Nat) (hdb : db ≤ 48)
    (leaves : List (Nat × Bytes)) (sibs : List Bytes)
    (k : Option Bytes → Strategy Output) (v q : Nat)
    (hl : ∀ nd ∈ leaves, nd.2.length = db)
    (hsibs : ∀ s ∈ sibs, s.length = db)
    (hk : ∀ res, (k res).Within v)
    (hq : h * leaves.length + v ≤ q) :
    (rootFromOpeningStrat tree h db leaves sibs k).Within q := by
  unfold rootFromOpeningStrat
  split
  · exact within_mono (k none) v q (hk none) (by omega)
  split
  · split
    · exact within_mono (k _) v q (hk _) (by omega)
    · exact within_mono (k none) v q (hk none) (by omega)
  split
  · exact within_mono (k none) v q (hk none) (by omega)
  · refine climbAllStrat_within tree db hdb h 1 _ sibs _ v q ?_ hsibs ?_ (by simpa using hq)
    · intro nd hnd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hnd
      exact hl x hx
    · intro res; cases res with
      | none => exact hk none
      | some p =>
        obtain ⟨lvl, ss⟩ := p
        cases ss with
        | nil => exact hk (some (lvl.headD (0, [])).2)
        | cons _ _ => exact hk none

/-! ## Merkle node-path invariants of `climbStrat` and `rootFromOpeningStrat` -/

/-- One level of a Merkle climb: every input node `(n, d)` maps to `(n / 2, d')` in `nodes'`,
witnessed by a `0x1B` node call in `log`. -/
def ClimbStep (p : S → S) (db tree lvl half : Nat) (log : Log)
    (nodes nodes' : List (Nat × Bytes)) : Prop :=
  ∀ n d, (n, d) ∈ nodes →
    ∃ d', (n / 2, d') ∈ nodes' ∧ d'.length = db ∧
      ∃ a b : Bytes, a.length = db ∧ b.length = db ∧
        (nodeIn tree lvl (n / 2 - half) a b, p (nodeIn tree lvl (n / 2 - half) a b)) ∈ log ∧
        (output (p (nodeIn tree lvl (n / 2 - half) a b))).take db = d' ∧
        (if n % 2 == 0 then a = d else b = d)

/-- Full `h`-level Merkle path from leaf `(q, leafDig)` to root `rt`, with every node call in `log`. -/
def IsNodePath (p : S → S) (db tree h : Nat) (rt : Bytes) (log : Log) (q : Nat) (leafDig : Bytes) : Prop :=
  ∃ d : Nat → Bytes,
    d 0 = leafDig ∧ d h = rt ∧ (∀ lvl ≤ h, (d lvl).length = db) ∧
    ∀ lvl, lvl < h →
      ∃ a b : Bytes, a.length = db ∧ b.length = db ∧
        (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b, p (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b)) ∈ log ∧
        (output (p (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b))).take db = d (lvl + 1) ∧
        (if (q >>> lvl) % 2 == 0 then a = d lvl else b = d lvl)

theorem increasing_tail : ∀ {a : Nat} {xs : List Nat}, increasing (a :: xs) = true → increasing xs = true
  | _, [], _ => by simp [increasing]
  | _, _ :: _, h => by simp only [increasing, Bool.and_eq_true] at h; exact h.2

theorem increasing_lt_head {a b : Nat} {xs : List Nat} (h : increasing (a :: b :: xs) = true) : a < b := by
  simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem increasing_all_lt : ∀ {a : Nat} {xs : List Nat}, increasing (a :: xs) = true → ∀ x ∈ xs, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: xs, h, x, hx => by
    have hab : a < b := increasing_lt_head h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact Nat.lt_trans hab (increasing_all_lt (increasing_tail h) x hx)

private theorem even_xor_one (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.xor_false,
      show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]

private theorem odd_xor_one (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.xor_false,
      show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]

theorem xor_one_of_lt {n m : Nat} (hlt : n < m) (hxor : m = n ^^^ 1) :
    n % 2 = 0 ∧ m = n + 1 ∧ m % 2 = 1 ∧ m / 2 = n / 2 := by
  by_cases hev : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    have hm : m = n + 1 := by rw [hxor, hn, even_xor_one]
    exact ⟨hev, hm, by omega, by omega⟩
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hm : m = 2 * (n / 2) := by
      have h1 := odd_xor_one (n / 2)
      rw [hxor]
      conv => lhs; rw [hn]
      exact h1
    omega

theorem climbOneStrat_run (p pinv : S → S) (tree lvl half db n : Nat) (hdb : db ≤ 48)
    (d : Bytes) (hd : d.length = db) (sibs : List Bytes) (hsibs : ∀ s ∈ sibs, s.length = db)
    (k : Option ((Nat × Bytes) × List Bytes) → Strategy Output) :
    let res := @climbOne (Permutation.of p) (.turboShake db) tree lvl half n d sibs
    let rest := (k res).run p pinv
    ∃ emitted,
      (climbOneStrat tree lvl half db n d sibs k).run p pinv = (rest.1, emitted ++ rest.2) ∧
      ∀ x ss, res = some (x, ss) →
        x.1 = n / 2 ∧ x.2.length = db ∧ (∀ s ∈ ss, s.length = db) ∧
        ∃ a b : Bytes, a.length = db ∧ b.length = db ∧
          (nodeIn tree lvl (n / 2 - half) a b, p (nodeIn tree lvl (n / 2 - half) a b)) ∈ emitted ∧
          (output (p (nodeIn tree lvl (n / 2 - half) a b))).take db = x.2 ∧
          (if n % 2 == 0 then a = d else b = d) := by
  cases sibs with
  | nil =>
    refine ⟨[], by simp [climbOneStrat, climbOne], fun _ _ h => by simp [climbOne] at h⟩
  | cons s ss =>
    have hs : s.length = db := hsibs s List.mem_cons_self
    let a := if n % 2 == 0 then d else s
    let b := if n % 2 == 0 then s else d
    have ha : a.length = db := by unfold a; split <;> assumption
    have hb : b.length = db := by unfold b; split <;> assumption
    have hhn := hashNodeStrat_run p pinv tree lvl (n / 2 - half) db hdb a b ha hb
      (fun dig => k (some ((n / 2, dig), ss)))
    let dig := @hashNode (Permutation.of p) (.turboShake db) tree lvl (n / 2 - half) a b
    have hdigEq : dig = (output (p (nodeIn tree lvl (n / 2 - half) a b))).take db :=
      @hashNode_eq (Permutation.of p) db tree lvl (n / 2 - half) hdb a b ha hb
    have hdigLen : dig.length = db := by rw [hdigEq, List.length_take, length_output]; omega
    have hres : @climbOne (Permutation.of p) (.turboShake db) tree lvl half n d (s :: ss) =
        some ((n / 2, dig), ss) := by
      unfold climbOne dig a b
      dsimp only
      by_cases he : (n % 2 == 0) = true <;> simp [he]
    refine ⟨[(nodeIn tree lvl (n / 2 - half) a b, p (nodeIn tree lvl (n / 2 - half) a b))], ?_, ?_⟩
    · simp only [climbOneStrat]
      rw [hres]
      exact hhn
    · intro x ss' h
      rw [hres, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, hdigLen, fun t ht => hsibs t (List.mem_cons_of_mem _ ht), a, b, ha, hb,
        List.mem_singleton.mpr rfl, hdigEq.symm, ?_⟩
      unfold a b; split <;> rfl

theorem climbStrat_run (p pinv : S → S) (tree lvl half db : Nat) (hdb : db ≤ 48) :
    ∀ (nodes : List (Nat × Bytes)) (sibs : List Bytes)
      (k : Option (List (Nat × Bytes) × List Bytes) → Strategy Output),
      increasing (nodes.map Prod.fst) = true →
      (∀ nd ∈ nodes, nd.2.length = db) →
      (∀ s ∈ sibs, s.length = db) →
      let res := @climb (Permutation.of p) (.turboShake db) tree lvl half nodes sibs
      let rest := (k res).run p pinv
      ∃ emitted,
        (climbStrat tree lvl half db nodes sibs k).run p pinv = (rest.1, emitted ++ rest.2) ∧
        ∀ out ss, res = some (out, ss) →
          increasing (out.map Prod.fst) = true ∧
          (∀ nd ∈ out, nd.2.length = db) ∧
          (∀ s ∈ ss, s.length = db) ∧
          (∀ a, (∀ nd ∈ nodes, a ≤ nd.1) → ∀ nd ∈ out, a / 2 ≤ nd.1) ∧
          (∀ b, (∀ nd ∈ nodes, nd.1 < b) → ∀ nd ∈ out, nd.1 < (b + 1) / 2) ∧
          ClimbStep p db tree lvl half emitted nodes out
  | [], sibs, k, _, _, hsibs =>
    ⟨[], by simp [climbStrat, climb], fun out ss h => by
      simp only [climb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [increasing], (fun _ h => by cases h), hsibs, (fun _ _ _ h => by cases h),
        (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
  | [(n, d)], sibs, k, _, hnd, hsibs => by
    obtain ⟨em, hem, hstep⟩ := climbOneStrat_run p pinv tree lvl half db n hdb d
      (hnd (n, d) List.mem_cons_self) sibs hsibs
      (fun res => match res with | none => k none | some (x, s) => k (some ([x], s)))
    refine ⟨em, ?_, ?_⟩
    · simp only [climbStrat]
      rw [hem]
      cases h1 : @climbOne (Permutation.of p) (.turboShake db) tree lvl half n d sibs <;>
        simp [climb, h1]
    · intro out ss h
      simp only [climb] at h
      cases h1 : @climbOne (Permutation.of p) (.turboShake db) tree lvl half n d sibs with
      | none => rw [h1] at h; cases h
      | some xs =>
        rw [h1] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hx1, hx2, hss, a, b, ha, hb, hmem, hdig, hchild⟩ := hstep xs.1 xs.2 h1
        refine ⟨by simp [increasing], fun nd h => by rcases List.mem_singleton.mp h with rfl; exact hx2, hss,
          fun a' ha' nd h => by
            rcases List.mem_singleton.mp h with rfl
            rw [hx1]; exact Nat.div_le_div_right (ha' (n, d) List.mem_cons_self),
          fun b' hb' nd h => by
            rcases List.mem_singleton.mp h with rfl
            rw [hx1]; have := hb' (n, d) List.mem_cons_self; omega,
          fun n' d' h => by
            rcases List.mem_singleton.mp h with heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨xs.1.2, by rw [← hx1]; exact List.mem_singleton.mpr rfl, hx2,
              a, b, ha, hb, hmem, hdig, hchild⟩⟩
  | (n, d) :: (m, e) :: rest, sibs, k, hinc, hnd, hsibs => by
    have hnltm : n < m := increasing_lt_head hinc
    by_cases hpair : (m == n ^^^ 1) = true
    · obtain ⟨hneven, rfl, hmodd, hmdiv⟩ := xor_one_of_lt hnltm (beq_iff_eq.mp hpair)
      have hd : d.length = db := hnd (n, d) List.mem_cons_self
      have he : e.length = db := hnd (n + 1, e) (List.mem_cons_of_mem _ List.mem_cons_self)
      let dig := @hashNode (Permutation.of p) (.turboShake db) tree lvl (n / 2 - half) d e
      have hdigEq : dig = (output (p (nodeIn tree lvl (n / 2 - half) d e))).take db :=
        @hashNode_eq (Permutation.of p) db tree lvl (n / 2 - half) hdb d e hd he
      have hdigLen : dig.length = db := by rw [hdigEq, List.length_take, length_output]; omega
      have hhn := hashNodeStrat_run p pinv tree lvl (n / 2 - half) db hdb d e hd he
        (fun dig' => climbStrat tree lvl half db rest sibs fun
          | none => k none
          | some (l, s) => k (some ((n / 2, dig') :: l, s)))
      obtain ⟨em2, hem2, hrec⟩ := climbStrat_run p pinv tree lvl half db hdb rest sibs
        (fun res => match res with | none => k none | some (l, s) => k (some ((n / 2, dig) :: l, s)))
        (increasing_tail (increasing_tail hinc))
        (fun nd h => hnd nd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hsibs
      let eNode := (nodeIn tree lvl (n / 2 - half) d e, p (nodeIn tree lvl (n / 2 - half) d e))
      refine ⟨[eNode] ++ em2, ?_, ?_⟩
      · simp only [climbStrat, hpair, ↓reduceIte]
        rw [hhn, hem2, List.append_assoc]
        cases hc : @climb (Permutation.of p) (.turboShake db) tree lvl half rest sibs <;>
          simp [climb, hpair, hc, dig, eNode]
      · intro out ss h
        simp only [climb, hpair, ↓reduceIte] at h
        cases hc : @climb (Permutation.of p) (.turboShake db) tree lvl half rest sibs with
        | none => rw [hc] at h; cases h
        | some lss =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hinc', hnd', hss', hlo', hhi', hstep'⟩ := hrec lss.1 lss.2 hc
          have hgt : ∀ nd ∈ rest, n + 2 ≤ nd.1 := fun nd h => by
            have := increasing_all_lt (increasing_tail hinc) nd.1 (List.mem_map.mpr ⟨nd, h, rfl⟩)
            omega
          have hloOut : ∀ nd ∈ lss.1, n / 2 < nd.1 := fun nd h => by
            have := hlo' (n + 2) hgt nd h
            omega
          have hincNew : increasing (((n / 2, dig) :: lss.1).map Prod.fst) = true := by
            cases hl : lss.1 with
            | nil => simp [increasing]
            | cons y ys =>
              rw [hl] at hinc'
              simp only [List.map_cons, increasing, Bool.and_eq_true, decide_eq_true_eq] at hinc' ⊢
              exact ⟨hloOut y (hl ▸ List.mem_cons_self), hinc'⟩
          refine ⟨hincNew, fun nd h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact hdigLen
              · exact hnd' nd h,
            hss',
            fun a' ha' nd h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact Nat.div_le_div_right (ha' (n, d) List.mem_cons_self)
              · exact hlo' a' (fun x hx => ha' x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) nd h,
            fun b' hb' nd h => by
              rcases List.mem_cons.mp h with rfl | h
              · have := hb' (n, d) List.mem_cons_self; omega
              · exact hhi' b' (fun x hx => hb' x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) nd h,
            fun n' d' h => by
              rcases List.mem_cons.mp h with heq | h
              · obtain ⟨hn', hd'⟩ := Prod.mk.inj heq
                rw [hn', hd']
                exact ⟨dig, List.mem_cons_self, hdigLen, d, e, hd, he,
                  List.mem_append_left _ (List.mem_singleton.mpr rfl), hdigEq.symm, by simp [hneven]⟩
              · rcases List.mem_cons.mp h with heq | h
                · obtain ⟨hn', hd'⟩ := Prod.mk.inj heq
                  rw [hn', hd']
                  refine ⟨dig, by rw [hmdiv]; exact List.mem_cons_self, hdigLen, d, e, hd, he, ?_, by rw [hmdiv]; exact hdigEq.symm, ?_⟩
                  · rw [hmdiv]; exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
                  · simp [hmodd]
                · obtain ⟨d'', hd'', hd''L, a, b, ha, hb, hmem, hdig'', hch⟩ := hstep' n' d' h
                  exact ⟨d'', List.mem_cons_of_mem _ hd'', hd''L, a, b, ha, hb,
                    List.mem_append_right _ hmem, hdig'', hch⟩⟩
    · have hpairF : (m == n ^^^ 1) = false := Bool.eq_false_iff.mpr hpair
      have hne_pair : n / 2 < m / 2 := by
        have hne : m ≠ n ^^^ 1 := fun he => hpair (beq_iff_eq.mpr he)
        by_cases hev : n % 2 = 0
        · have hxor : n ^^^ 1 = n + 1 := by
            have hn : n = 2 * (n / 2) := by omega
            conv => lhs; rw [hn]
            rw [even_xor_one]; omega
          omega
        · omega
      obtain ⟨em1, hem1, h1⟩ := climbOneStrat_run p pinv tree lvl half db n hdb d
        (hnd (n, d) List.mem_cons_self) sibs hsibs
        (fun res => match res with
         | none => k none
         | some (x, s) => climbStrat tree lvl half db ((m, e) :: rest) s
             (fun res' => match res' with | none => k none | some (l, s') => k (some (x :: l, s'))))
      cases hco : @climbOne (Permutation.of p) (.turboShake db) tree lvl half n d sibs with
      | none =>
        refine ⟨em1, ?_, fun _ _ h => by simp [climb, hpairF, hco] at h⟩
        simp only [climbStrat, hpairF, Bool.false_eq_true, ↓reduceIte]
        rw [hem1, hco]
        simp [climb, hpairF, hco]
      | some xs =>
        obtain ⟨hx1, hx2, hss1, a1, b1, ha1, hb1, hmem1, hdig1, hch1⟩ := h1 xs.1 xs.2 hco
        obtain ⟨em2, hem2, hrec⟩ := climbStrat_run p pinv tree lvl half db hdb ((m, e) :: rest) xs.2
          (fun res => match res with | none => k none | some (l, s') => k (some (xs.1 :: l, s')))
          (increasing_tail hinc)
          (fun nd h => hnd nd (List.mem_cons_of_mem _ h)) hss1
        refine ⟨em1 ++ em2, ?_, ?_⟩
        · simp only [climbStrat, hpairF, Bool.false_eq_true, ↓reduceIte]
          rw [hem1, hco]
          dsimp only
          rw [hem2, List.append_assoc]
          cases hc : @climb (Permutation.of p) (.turboShake db) tree lvl half ((m, e) :: rest) xs.2 <;>
            simp [climb, hpairF, hco, hc]
        · intro out ss h
          simp only [climb, hpairF, Bool.false_eq_true, ↓reduceIte, hco] at h
          cases hc : @climb (Permutation.of p) (.turboShake db) tree lvl half ((m, e) :: rest) xs.2 with
          | none => rw [hc] at h; cases h
          | some lss =>
            rw [hc] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hinc', hnd', hss', hlo', hhi', hstep'⟩ := hrec lss.1 lss.2 hc
            have hgeM : ∀ nd ∈ (m, e) :: rest, m ≤ nd.1 := fun nd h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact Nat.le_refl _
              · exact Nat.le_of_lt (increasing_all_lt (increasing_tail hinc) nd.1 (List.mem_map.mpr ⟨nd, h, rfl⟩))
            have hincNew : increasing ((xs.1 :: lss.1).map Prod.fst) = true := by
              cases hl : lss.1 with
              | nil => simp [increasing]
              | cons y ys =>
                rw [hl] at hinc'
                simp only [List.map_cons, increasing, Bool.and_eq_true, decide_eq_true_eq] at hinc' ⊢
                have hy := hlo' m hgeM y (hl ▸ List.mem_cons_self)
                exact ⟨by rw [hx1]; omega, hinc'⟩
            refine ⟨hincNew, fun nd h => by
                rcases List.mem_cons.mp h with rfl | h
                · exact hx2
                · exact hnd' nd h,
              hss',
              fun a' ha' nd h => by
                rcases List.mem_cons.mp h with rfl | h
                · rw [hx1]; exact Nat.div_le_div_right (ha' (n, d) List.mem_cons_self)
                · exact hlo' a' (fun x hx => ha' x (List.mem_cons_of_mem _ hx)) nd h,
              fun b' hb' nd h => by
                rcases List.mem_cons.mp h with rfl | h
                · rw [hx1]; have := hb' (n, d) List.mem_cons_self; omega
                · exact hhi' b' (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) nd h,
              fun n' d' h => by
                rcases List.mem_cons.mp h with heq | h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  exact ⟨xs.1.2, by rw [← hx1]; exact List.mem_cons_self, hx2, a1, b1, ha1, hb1,
                    List.mem_append_left _ hmem1, hdig1, hch1⟩
                · obtain ⟨d'', hd'', hd''L, a, b, ha, hb, hmem, hdig'', hch⟩ := hstep' n' d' h
                  exact ⟨d'', List.mem_cons_of_mem _ hd'', hd''L, a, b, ha, hb,
                    List.mem_append_right _ hmem, hdig'', hch⟩⟩

theorem climbAllStrat_run (p pinv : S → S) (tree db : Nat) (hdb : db ≤ 48) :
    ∀ (rem lvl : Nat) (level : List (Nat × Bytes)) (sibs : List Bytes)
      (k : Option (List (Nat × Bytes) × List Bytes) → Strategy Output),
      increasing (level.map Prod.fst) = true →
      (∀ nd ∈ level, nd.2.length = db) →
      (∀ s ∈ sibs, s.length = db) →
      let res := @climbAll (Permutation.of p) (.turboShake db) tree rem lvl level sibs
      let rest := (k res).run p pinv
      ∃ emitted,
        (climbAllStrat tree db rem lvl level sibs k).run p pinv = (rest.1, emitted ++ rest.2) ∧
        ∀ out ss, res = some (out, ss) →
          (∀ n d, (n, d) ∈ level →
            ∃ f : Nat → Bytes,
              f 0 = d ∧ (n / 2 ^ rem, f rem) ∈ out ∧ (∀ j ≤ rem, (f j).length = db) ∧
              ∀ j, j < rem →
                let cur := n / 2 ^ j
                ∃ a b : Bytes, a.length = db ∧ b.length = db ∧
                  (nodeIn tree (lvl + j) (cur / 2 - 2 ^ (rem - 1 - j)) a b,
                    p (nodeIn tree (lvl + j) (cur / 2 - 2 ^ (rem - 1 - j)) a b)) ∈ emitted ∧
                  (output (p (nodeIn tree (lvl + j) (cur / 2 - 2 ^ (rem - 1 - j)) a b))).take db = f (j + 1) ∧
                  (if cur % 2 == 0 then a = f j else b = f j)) ∧
          (∀ a, (∀ nd ∈ level, a ≤ nd.1) → ∀ nd ∈ out, a / 2 ^ rem ≤ nd.1) ∧
          (∀ b, (∀ nd ∈ level, nd.1 < b) → ∀ nd ∈ out, nd.1 < (b + 2 ^ rem - 1) / 2 ^ rem)
  | 0, lvl, level, sibs, k, _, hnd, _ =>
    ⟨[], by simp [climbAllStrat, climbAll], fun out ss h => by
      simp only [climbAll, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun n d hmem => ⟨fun _ => d, rfl, by simpa using hmem,
        fun _ _ => hnd (n, d) hmem, fun _ hj => by omega⟩,
        fun a ha nd h => by simpa using ha nd h,
        fun b hb nd h => by simp only [Nat.pow_zero, Nat.add_sub_cancel, Nat.div_one]; exact hb nd h⟩⟩
  | rem + 1, lvl, level, sibs, k, hinc, hnd, hsibs => by
    obtain ⟨em1, hem1, h1⟩ := climbStrat_run p pinv tree lvl (2 ^ rem) db hdb level sibs
      (fun res => match res with | none => k none | some (l', s') => climbAllStrat tree db rem (lvl + 1) l' s' k)
      hinc hnd hsibs
    cases hc : @climb (Permutation.of p) (.turboShake db) tree lvl (2 ^ rem) level sibs with
    | none =>
      refine ⟨em1, ?_, fun _ _ h => by simp [climbAll, hc] at h⟩
      simp only [climbAllStrat]
      rw [hem1, hc]
      simp [climbAll, hc]
    | some lss =>
      obtain ⟨hinc1, hnd1, hss1, hlo1, hhi1, hstep1⟩ := h1 lss.1 lss.2 hc
      obtain ⟨em2, hem2, h2⟩ := climbAllStrat_run p pinv tree db hdb rem (lvl + 1) lss.1 lss.2 k
        hinc1 hnd1 hss1
      refine ⟨em1 ++ em2, ?_, ?_⟩
      · simp only [climbAllStrat]
        rw [hem1, hc]
        dsimp only
        rw [hem2, List.append_assoc]
        simp [climbAll, hc]
      · intro out ss h
        simp only [climbAll, hc] at h
        obtain ⟨hpath2, hlo2, hhi2⟩ := h2 out ss h
        refine ⟨fun n d hmem => ?_, fun a ha nd hnd' => ?_, fun b hb nd hnd' => ?_⟩
        · obtain ⟨d1, hd1mem, hd1len, a0, b0, ha0, hb0, hmem0, hdig0, hch0⟩ := hstep1 n d hmem
          obtain ⟨f2, hf20, hf2end, hf2len, hf2step⟩ := hpath2 (n / 2) d1 hd1mem
          refine ⟨fun j => match j with | 0 => d | j + 1 => f2 j, rfl, ?_, ?_, ?_⟩
          · have hdiv : n / 2 ^ (rem + 1) = n / 2 / 2 ^ rem := by
              rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
            rw [hdiv]; exact hf2end
          · intro j hj
            cases j with
            | zero => exact hnd (n, d) hmem
            | succ j => exact hf2len j (by omega)
          · intro j hj
            cases j with
            | zero =>
              simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, Nat.sub_zero,
                show rem + 1 - 1 = rem by omega]
              exact ⟨a0, b0, ha0, hb0, List.mem_append_left _ hmem0, by rw [hf20]; exact hdig0, hch0⟩
            | succ j =>
              have hcur : n / 2 ^ (j + 1) = n / 2 / 2 ^ j := by
                rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
              obtain ⟨aj, bj, haj, hbj, hmemj, hdigj, hchj⟩ := hf2step j (by omega)
              rw [hcur, show lvl + (j + 1) = lvl + 1 + j by omega,
                show rem + 1 - 1 - (j + 1) = rem - 1 - j by omega]
              exact ⟨aj, bj, haj, hbj, List.mem_append_right _ hmemj, hdigj, hchj⟩
        · have hdiv : a / 2 ^ (rem + 1) = a / 2 / 2 ^ rem := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
          rw [hdiv]
          exact hlo2 (a / 2) (hlo1 a ha) nd hnd'
        · have hgoal := hhi2 ((b + 1) / 2) (hhi1 b hb) nd hnd'
          have hpow : 0 < 2 ^ rem := Nat.two_pow_pos rem
          have hdiv : ((b + 1) / 2 + 2 ^ rem - 1) / 2 ^ rem ≤ (b + 2 ^ (rem + 1) - 1) / 2 ^ (rem + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ rem) 2, ← Nat.div_div_eq_div_mul]
            apply Nat.div_le_div_right
            have : 2 * ((b + 1) / 2 + 2 ^ rem - 1) ≤ b + 2 * 2 ^ rem - 1 := by omega
            omega
          exact Nat.lt_of_lt_of_le hgoal hdiv

theorem rootFromOpeningStrat_run (p pinv : S → S) (tree h db : Nat) (hdb : db ≤ 48)
    (leaves : List (Nat × Bytes)) (sibs : List Bytes)
    (hl : ∀ nd ∈ leaves, nd.2.length = db)
    (hsibs : ∀ s ∈ sibs, s.length = db)
    (k : Option Bytes → Strategy Output) :
    let res := @rootFromOpening (Permutation.of p) (.turboShake db) tree h leaves sibs
    let rest := (k res).run p pinv
    ∃ emitted,
      (rootFromOpeningStrat tree h db leaves sibs k).run p pinv = (rest.1, emitted ++ rest.2) ∧
      (0 < h → ∀ rt, res = some rt →
        ∀ q leafDig, (q, leafDig) ∈ leaves → IsNodePath p db tree h rt emitted q leafDig) := by
  unfold rootFromOpeningStrat rootFromOpening
  by_cases h1 : (leaves.isEmpty || !increasing (leaves.map (·.1))) = true
  · refine ⟨[], by simp [h1], fun _ _ h => by simp [h1] at h⟩
  have h1F : (leaves.isEmpty || !increasing (leaves.map (·.1))) = false := Bool.eq_false_iff.mpr h1
  by_cases h0 : h = 0
  · refine ⟨[], by simp only [h1F, h0, Bool.false_eq_true, ↓reduceIte, List.nil_append]; split <;> rfl,
      fun hpos => by omega⟩
  by_cases h64 : 64 ≤ h ∨ ((leaves.getLast?.map (·.1)).getD 0) >>> h ≠ 0
  · refine ⟨[], by simp [h1F, h0, h64], fun _ _ h => by simp [h1F, h0, h64] at h⟩
  have hinc : increasing (leaves.map Prod.fst) = true := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1F
    exact h1F.2
  have hincShift : increasing ((leaves.map fun x => (2 ^ h + x.1, x.2)).map Prod.fst) = true := by
    have aux : ∀ xs : List Nat, increasing xs = true → increasing (xs.map (2 ^ h + ·)) = true := by
      intro xs
      induction xs with
      | nil => intro _; simp [increasing]
      | cons a xs ih =>
        cases xs with
        | nil => intro _; simp [increasing]
        | cons b xs =>
          intro hi
          simp only [List.map_cons, increasing, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
          exact ⟨by omega, ih hi.2⟩
    have h := aux (leaves.map Prod.fst) hinc
    rw [List.map_map] at h ⊢
    exact h
  obtain ⟨em, hem, hall⟩ := climbAllStrat_run p pinv tree db hdb h 1
    (leaves.map fun x => (2 ^ h + x.1, x.2)) sibs
    (fun res => match res with | some (level, []) => k (some (level.headD (0, [])).2) | _ => k none)
    hincShift
    (fun nd hnd => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hnd; exact hl x hx) hsibs
  refine ⟨em, ?_, ?_⟩
  · simp only [h1F, h0, h64, Bool.false_eq_true, ↓reduceIte]
    rw [hem]
    cases hca : @climbAll (Permutation.of p) (.turboShake db) tree h 1
        (leaves.map fun x => (2 ^ h + x.1, x.2)) sibs with
    | none => rfl
    | some p' =>
      obtain ⟨lvl, ss⟩ := p'
      cases ss <;> rfl
  · intro hpos rt hrt q leafDig hqmem
    simp only [h1F, h0, h64, Bool.false_eq_true, ↓reduceIte] at hrt
    cases hca : @climbAll (Permutation.of p) (.turboShake db) tree h 1
        (leaves.map fun x => (2 ^ h + x.1, x.2)) sibs with
    | none => rw [hca] at hrt; cases hrt
    | some p' =>
      obtain ⟨lvl, ss⟩ := p'
      rw [hca] at hrt
      cases ss with
      | cons _ _ => cases hrt
      | nil =>
        simp only [Option.some.injEq] at hrt
        obtain ⟨hpath, hlo, hhi⟩ := hall lvl [] hca
        have hqlt : q < 2 ^ h := by
          have hnot2 : ((leaves.getLast?.map (·.1)).getD 0) >>> h = 0 :=
            Classical.byContradiction fun hne => h64 (.inr hne)
          have hlast : ∃ last, leaves.getLast? = some last ∧ q ≤ last.1 := by
            have hne : leaves ≠ [] := by intro he; rw [he] at hqmem; cases hqmem
            refine ⟨leaves.getLast hne, List.getLast?_eq_some_getLast hne, ?_⟩
            have aux : ∀ (xs : List (Nat × Bytes)) (hne' : xs ≠ []),
                increasing (xs.map Prod.fst) = true → ∀ x ∈ xs, x.1 ≤ (xs.getLast hne').1 := by
              intro xs
              induction xs with
              | nil => intro hne'; exact absurd rfl hne'
              | cons a xs ih =>
                cases xs with
                | nil =>
                  intro _ _ x hx
                  rcases List.mem_singleton.mp hx with rfl; exact Nat.le_refl _
                | cons b xs =>
                  intro _ hi x hx
                  simp only [List.getLast_cons (List.cons_ne_nil b xs)]
                  rcases List.mem_cons.mp hx with rfl | hx
                  · have hab := increasing_lt_head hi
                    have hbl := ih (List.cons_ne_nil b xs) (increasing_tail hi) b List.mem_cons_self
                    omega
                  · exact ih (List.cons_ne_nil b xs) (increasing_tail hi) x hx
            exact aux leaves hne hinc (q, leafDig) hqmem
          obtain ⟨last, hgl, hqle⟩ := hlast
          have hsh : last.1 >>> h = 0 := by simpa [hgl] using hnot2
          rw [Nat.shiftRight_eq_div_pow] at hsh
          have : last.1 < 2 ^ h := by
            apply Classical.byContradiction; intro hge
            have : 1 ≤ last.1 / 2 ^ h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).mpr (by omega)
            omega
          omega
        obtain ⟨f, hf0, hfend, hflen, hfstep⟩ :=
          hpath (2 ^ h + q) leafDig (List.mem_map.mpr ⟨(q, leafDig), hqmem, rfl⟩)
        have hq1 : (2 ^ h + q) / 2 ^ h = 1 := by
          rw [Nat.add_div_left _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hqlt]
        rw [hq1] at hfend
        have hall1 : ∀ nd ∈ lvl, nd.1 = 1 := by
          intro nd hnd
          have hlow := hlo (2 ^ h) (fun x hx => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega) nd hnd
          have hhigh := hhi (2 * 2 ^ h) (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hne : leaves ≠ [] := by intro he; rw [he] at hy; cases hy
            have hnot2 : ((leaves.getLast?.map (·.1)).getD 0) >>> h = 0 :=
              Classical.byContradiction fun hne' => h64 (.inr hne')
            have hylt : y.1 < 2 ^ h := by
              have aux : ∀ (xs : List (Nat × Bytes)) (hne' : xs ≠ []),
                  increasing (xs.map Prod.fst) = true → ∀ z ∈ xs, z.1 ≤ (xs.getLast hne').1 := by
                intro xs
                induction xs with
                | nil => intro hne'; exact absurd rfl hne'
                | cons a xs ih =>
                  cases xs with
                  | nil => intro _ _ z hz; rcases List.mem_singleton.mp hz with rfl; exact Nat.le_refl _
                  | cons b xs =>
                    intro _ hi z hz
                    simp only [List.getLast_cons (List.cons_ne_nil b xs)]
                    rcases List.mem_cons.mp hz with rfl | hz
                    · have := increasing_lt_head hi
                      have := ih (List.cons_ne_nil b xs) (increasing_tail hi) b List.mem_cons_self
                      omega
                    · exact ih (List.cons_ne_nil b xs) (increasing_tail hi) z hz
              have hyl := aux leaves hne hinc y hy
              have hgl := List.getLast?_eq_some_getLast hne
              have hsh : (leaves.getLast hne).1 >>> h = 0 := by simpa [hgl] using hnot2
              rw [Nat.shiftRight_eq_div_pow] at hsh
              have hlt' : (leaves.getLast hne).1 < 2 ^ h := by
                apply Classical.byContradiction; intro hge
                have : 1 ≤ (leaves.getLast hne).1 / 2 ^ h :=
                  (Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).mpr (by omega)
                omega
              omega
            omega) nd hnd
          rw [Nat.div_self (Nat.two_pow_pos h)] at hlow
          have hhi2 : (2 * 2 ^ h + 2 ^ h - 1) / 2 ^ h = 2 := by
            have hp := Nat.two_pow_pos h
            have hrew : 2 * 2 ^ h + 2 ^ h - 1 = 2 * 2 ^ h + (2 ^ h - 1) := by omega
            rw [hrew, Nat.mul_comm 2 (2 ^ h), Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]
          rw [hhi2] at hhigh
          omega
        have hfh : f h = rt := by
          have hinc_all : ∀ (rem lvl' : Nat) (xs : List (Nat × Bytes)) (ss' : List Bytes)
              (ys : List (Nat × Bytes)) (ss'' : List Bytes),
              increasing (xs.map Prod.fst) = true →
              (∀ nd ∈ xs, nd.2.length = db) → (∀ s ∈ ss', s.length = db) →
              @climbAll (Permutation.of p) (.turboShake db) tree rem lvl' xs ss' = some (ys, ss'') →
              increasing (ys.map Prod.fst) = true := by
            intro rem
            induction rem with
            | zero =>
              intro _ _ _ _ _ hi _ _ he
              simp only [climbAll, Option.some.injEq, Prod.mk.injEq] at he
              exact he.1 ▸ hi
            | succ rem ih =>
              intro lvl' xs ss' ys ss'' hi hxd hss he
              simp only [climbAll] at he
              cases hcl : @climb (Permutation.of p) (.turboShake db) tree lvl' (2 ^ rem) xs ss' with
              | none => rw [hcl] at he; cases he
              | some p2 =>
                rw [hcl] at he
                obtain ⟨_, _, hcr⟩ := climbStrat_run p pinv tree lvl' (2 ^ rem) db hdb xs ss' (fun _ => k none) hi hxd hss
                obtain ⟨hi2, hxd2, hss2, _⟩ := hcr p2.1 p2.2 hcl
                exact ih (lvl' + 1) p2.1 p2.2 ys ss'' hi2 hxd2 hss2 he
          have hincOut := hinc_all h 1 _ sibs lvl [] hincShift
            (fun nd hnd => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hnd; exact hl x hx) hsibs hca
          cases hp1 : lvl with
          | nil => rw [hp1] at hfend; cases hfend
          | cons a rest =>
            cases rest with
            | nil =>
              rw [hp1, List.mem_singleton] at hfend
              rw [hp1] at hrt
              simp only [List.headD_cons] at hrt
              rw [← hfend] at hrt
              exact hrt
            | cons b rest' =>
              rw [hp1] at hincOut
              have hlt := increasing_lt_head hincOut
              have ha1 := hall1 a (hp1 ▸ List.mem_cons_self)
              have hb1 := hall1 b (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              omega
        refine ⟨f, hf0, hfh, hflen, fun j hj => ?_⟩
        obtain ⟨aj, bj, haj, hbj, hmemj, hdigj, hchj⟩ := hfstep j hj
        have hcur : (2 ^ h + q) / 2 ^ j = 2 ^ (h - j) + (q >>> j) := by
          rw [Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ h = 2 ^ (h - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, Nat.mul_comm (2 ^ (h - j)), Nat.mul_add_div (Nat.two_pow_pos j)]
        have hcur2 : (2 ^ h + q) / 2 ^ j / 2 - 2 ^ (h - 1 - j) = q >>> (j + 1) := by
          rw [hcur, show 2 ^ (h - j) = 2 * 2 ^ (h - 1 - j) by
            rw [← Nat.pow_succ', show (h - 1 - j).succ = h - j by omega],
            Nat.mul_add_div (by decide : 0 < 2), Nat.add_sub_cancel_left,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
        have hmod : ((2 ^ h + q) / 2 ^ j) % 2 = (q >>> j) % 2 := by
          rw [hcur, show 2 ^ (h - j) = 2 * 2 ^ (h - 1 - j) by
            rw [← Nat.pow_succ', show (h - 1 - j).succ = h - j by omega],
            Nat.mul_add_mod]
        rw [hcur2, show 1 + j = j + 1 by omega] at hmemj hdigj
        rw [hmod] at hchj
        exact ⟨aj, bj, haj, hbj, hmemj, hdigj, hchj⟩

/-! ## `merkleCont` and its call budget (`≤ 8645 * r.queries`) -/

def merkleGoStrat (db : Nat) (pf : Proof) :
    List Nat → Nat → Nat → List (List Nat × List E) → Strategy Output → Strategy Output
  | k :: ks, s, d, (qs, fibers) :: rest, done =>
    let items := (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, extsBytes f)
    leavesStrat s db items fun leaves =>
      rootFromOpeningStrat s (d - k) db leaves (pf.openings.getD s default).sibs fun _ =>
        merkleGoStrat db pf ks (s + 1) (d - k) rest done
  | _, _, _, _, done => done

/-- The Merkle-phase continuation for `Schedule.complete`: hashes all opened stage-0 and
later-stage leaves and climbs all Merkle openings in `queryPhase`. -/
def merkleCont (r : Row) (o : Output) (c : Coins) : Strategy Output :=
  let db := r.target.digestBytes
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := (c.rs.take (totalFolds r)).toArray
  let qs := dedupSorted (c.qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := o.pf.openings.headD default
  if c.qIdx.length > r.queries || o.pf.openings.length != r.folds.length ||
     (c.rs.take (totalFolds r)).length != totalFolds r ||
     op0.base.length != qs.length * 2 ^ f0 || !op0.ext.isEmpty then .done o
  else
    let base := chunks (2 ^ f0) op0.base
    let folds0 := (qs.zip base).map fun (q, f) => foldFiber tws fc q f0 0 (f.map ofLimb0)
    match rebuildGo tws fc o.pf r.folds.tail 1 f0 qs folds0 with
    | .error _ => .done o
    | .ok (stages, _, _) =>
      let items0 := (qs.zip base).map fun (q, f) => (q, f.flatMap gfBytes)
      leavesStrat 0 db items0 fun leaves0 =>
        rootFromOpeningStrat 0 (d0 r - f0) db leaves0 op0.sibs fun _ =>
          merkleGoStrat db o.pf r.folds.tail 1 (d0 r - f0) stages (.done o)

/-! ### Helper length bounds for `merkleCont_within` -/

theorem length_dedupSorted_le : ∀ xs : List Nat, (dedupSorted xs).length ≤ xs.length
  | [] => by simp [dedupSorted]
  | [_] => by simp [dedupSorted]
  | a :: b :: tl => by
    unfold dedupSorted
    have ih := length_dedupSorted_le (b :: tl)
    split <;> simp at ih ⊢ <;> omega

theorem length_chunks_go {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (fuel : Nat) (xs : List α), (∀ c ∈ chunks.go k fuel xs, c.length ≤ k)
  | 0, _ => fun _ h => by cases h
  | _ + 1, [] => fun _ h => by cases h
  | fuel + 1, a :: xs => fun c hc => by
    simp only [chunks.go, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact List.length_take_le k (a :: xs)
    · exact length_chunks_go k hk fuel ((a :: xs).drop k) c hc

theorem length_chunks_le {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) :
    ∀ c ∈ chunks k xs, c.length ≤ k :=
  length_chunks_go k hk xs.length xs

theorem length_extBytes (a : E) : (extBytes a).length = 40 := by
  have h5 : a.1.length = 5 := a.2
  unfold extBytes
  rw [length_flatMap_gfBytes, h5]

theorem length_extsBytes : ∀ as : List E, (extsBytes as).length = 40 * as.length
  | [] => rfl
  | a :: as => by
    have ih := length_extsBytes as
    unfold extsBytes at ih ⊢
    rw [List.flatMap_cons, List.length_append, length_extBytes, ih, List.length_cons]
    omega

theorem length_fill : ∀ (ps : List Nat) (known : List (Nat × E)) (sent : List E),
    (fill ps known sent).length = ps.length
  | [], _, _ => rfl
  | p :: ps, known, sent => by
    unfold fill
    dsimp only
    cases known.dropWhile (fun x => decide (x.1 < p)) with
    | nil => simp [length_fill]
    | cons a _ =>
      obtain ⟨q, f⟩ := a
      dsimp only
      split <;> simp [length_fill]

theorem rebuildGo_stages_bound (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) :
    ∀ (ks : List Nat) (s step : Nat) (prev : List Nat) (folds : List E)
      (stages : List (List Nat × List E)) (lq : List Nat) (lf : List E),
      rebuildGo tws fc pf ks s step prev folds = .ok (stages, lq, lf) →
      ∃ hlen : stages.length = ks.length,
        ∀ idx (hidx : idx < ks.length),
          (stages[idx]'(hlen ▸ hidx)).1.length ≤ prev.length ∧
          (stages[idx]'(hlen ▸ hidx)).2.length = (stages[idx]'(hlen ▸ hidx)).1.length * 2 ^ (ks[idx]'hidx)
  | [], _, _, _, _, stages, _, _, h => by
    simp only [rebuildGo, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨rfl, fun _ hidx => by simp at hidx⟩
  | k :: ks, s, step, prev, folds, stages, lq, lf, h => by
    unfold rebuildGo at h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    rename_i st lq' lf' hinner
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hnextLe : (dedupSorted (prev.map (· >>> k))).length ≤ prev.length :=
      Nat.le_trans (length_dedupSorted_le _) (by simp)
    obtain ⟨hlen, hrec⟩ := rebuildGo_stages_bound tws fc pf ks (s + 1) (step + k)
      (dedupSorted (prev.map (· >>> k))) _ st lq' lf' hinner
    refine ⟨by simp [hlen], fun idx hidx => ?_⟩
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, length_fill]
      refine ⟨hnextLe, ?_⟩
      have hfm : ∀ xs : List Nat, (xs.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)).length =
          xs.length * 2 ^ k := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
            List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact hfm _
    | succ idx =>
      simp only [List.getElem_cons_succ]
      obtain ⟨h1, h2⟩ := hrec idx (by simp at hidx; omega)
      exact ⟨Nat.le_trans h1 hnextLe, h2⟩

theorem merkleGoStrat_within (db Q : Nat) (hdb : db ≤ 48) (pf : Proof)
    (hsibAll : ∀ op ∈ pf.openings, ∀ s ∈ op.sibs, s.length = db) :
    ∀ (ks : List Nat) (s d : Nat) (stages : List (List Nat × List E)) (done : Strategy Output),
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 8) →
      d ≤ 60 →
      ∀ (hlen : stages.length = ks.length),
      (∀ idx (hidx : idx < ks.length), (stages[idx]'(hlen ▸ hidx)).1.length ≤ Q) →
      done.Within 0 →
      (merkleGoStrat db pf ks s d stages done).Within (ks.length * (136 * Q))
  | [], _, _, [], done, _, _, _, _, hdone => by
    simp only [merkleGoStrat, List.length_nil, Nat.zero_mul]; exact hdone
  | [], _, _, _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, _, _, hlen, _, _ => by simp at hlen
  | k :: ks, s, d, (qs, fibers) :: rest, done, hks, hd, hlen, hq, hdone => by
    have hk := hks k List.mem_cons_self
    have hq0 : qs.length ≤ Q := hq 0 (by simp)
    have h2k : 2 ^ k ≤ 256 := Nat.pow_le_pow_right (by decide) hk.2
    have hcap : ∀ it ∈ (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, extsBytes f),
        it.2.length + 8 ≤ 10248 := by
      intro it hit
      obtain ⟨⟨q', f'⟩, hqf, rfl⟩ := List.mem_map.mp hit
      have hf' := length_chunks_le (2 ^ k) (Nat.two_pow_pos k) fibers f' (List.of_mem_zip hqf).2
      rw [length_extsBytes]
      omega
    have hitLen : ((qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, extsBytes f)).length ≤ Q := by
      rw [List.length_map, List.length_zip]; omega
    have hsibs : ∀ sb ∈ (pf.openings.getD s default).sibs, sb.length = db := by
      by_cases hs : s < pf.openings.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
        exact hsibAll _ (List.getElem_mem hs)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        intro sb hsb; cases hsb
    have ih := merkleGoStrat_within db Q hdb pf hsibAll ks (s + 1) (d - k) rest done
      (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) (by omega) (by simpa using hlen)
      (fun idx hidx => hq (idx + 1) (by simp at hidx ⊢; omega)) hdone
    rw [List.length_cons, Nat.succ_mul]
    unfold merkleGoStrat
    refine leavesStrat_within s db 10248 (by omega) _ _ (60 * Q + ks.length * (136 * Q)) _ hcap ?_ ?_
    · intro leaves hll hld
      refine rootFromOpeningStrat_within s (d - k) db hdb leaves _ _ (ks.length * (136 * Q)) _
        hld hsibs (fun _ => ih) ?_
      have : (d - k) * leaves.length ≤ 60 * Q := Nat.mul_le_mul (by omega) (by rw [hll]; exact hitLen)
      omega
    · have : ((qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, extsBytes f)).length * (10248 / 136 + 1) ≤
          76 * Q := by
        rw [show 10248 / 136 + 1 = 76 by decide, Nat.mul_comm]
        exact Nat.mul_le_mul_left 76 hitLen
      omega

/-- **Call budget of `merkleCont`:** under `r.shapeOk = true`, `WellFormedProof r o`, and
`shapeBad = false`, `merkleCont r o c` fits inside `8645 * r.queries` queries for EVERY `c : Coins`
(matching `Schedule.complete_within`). -/
theorem merkleCont_within (r : Row) (o : Output) (hr : r.shapeOk = true)
    (hw : WellFormedProof r o) (_hsh : shapeBad r o.claims o.pf = false) (c : Coins) :
    (merkleCont r o c).Within (8645 * r.queries) := by
  have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  have hr' := hr
  unfold Row.shapeOk at hr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hr'
  have hd0 : d0 r ≤ 60 := by
    change r.bitVars - 6 + r.logInvRate ≤ 60; omega
  have hfolds_le : ∀ k ∈ r.folds, 1 ≤ k ∧ k ≤ 8 := hr'.1.1.1.2
  have hf0_le : r.folds.headD 0 ≤ 8 := by
    cases hf : r.folds with
    | nil => simp
    | cons a l =>
      simp only [List.headD_cons]
      exact (hfolds_le a (hf ▸ List.mem_cons_self)).2
  unfold merkleCont
  dsimp only
  split
  · cases 8645 * r.queries <;> trivial
  rename_i hguard
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', not_or] at hguard
  have hqLen : c.qIdx.length ≤ r.queries := by omega
  have hqsLen : (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).length ≤ r.queries :=
    Nat.le_trans (length_dedupSorted_le _) (by rw [List.length_mergeSort]; exact hqLen)
  cases hreb : rebuildGo (twBases (d0 r) (wordVars r + 1)) (c.rs.take (totalFolds r)).toArray
      o.pf r.folds.tail 1 (r.folds.headD 0) (dedupSorted (c.qIdx.mergeSort (· ≤ ·)))
      (((dedupSorted (c.qIdx.mergeSort (· ≤ ·))).zip (chunks (2 ^ r.folds.headD 0)
        (o.pf.openings.headD default).base)).map fun x =>
          foldFiber (twBases (d0 r) (wordVars r + 1)) (c.rs.take (totalFolds r)).toArray x.1
            (r.folds.headD 0) 0 (x.2.map ofLimb0)) with
  | error _ => cases 8645 * r.queries <;> trivial
  | ok st =>
    obtain ⟨stages, lq, lf⟩ := st
    obtain ⟨hstLen, hstBnd⟩ := rebuildGo_stages_bound _ _ _ _ _ _ _ _ stages lq lf hreb
    have htail_len : r.folds.tail.length ≤ 63 := by
      cases hf : r.folds with
      | nil => exact absurd hf hr'.1.1.1.1.1.2
      | cons a l =>
        have : (a :: l).length ≤ 64 := hf ▸ hr'.1.1.1.1.2
        simp only [List.length_cons, List.tail_cons] at this ⊢; omega
    have hgo := merkleGoStrat_within r.target.digestBytes r.queries hdb o.pf hw.2
      r.folds.tail 1 (d0 r - r.folds.headD 0) stages (.done o)
      (fun k hk => hfolds_le k (List.mem_of_mem_tail hk)) (by omega) hstLen
      (fun idx hidx => Nat.le_trans (hstBnd idx hidx).1 hqsLen) trivial
    have hgo_le : r.folds.tail.length * (136 * r.queries) ≤ 8568 * r.queries := by
      have := Nat.mul_le_mul_right (136 * r.queries) htail_len
      calc
        r.folds.tail.length * (136 * r.queries) ≤ 63 * (136 * r.queries) := this
        _ = 8568 * r.queries := by rw [← Nat.mul_assoc]
    have h2f0 : 2 ^ r.folds.headD 0 ≤ 256 := Nat.pow_le_pow_right (by decide) hf0_le
    let items0 := ((dedupSorted (c.qIdx.mergeSort (· ≤ ·))).zip
      (chunks (2 ^ r.folds.headD 0) (o.pf.openings.headD default).base)).map
        fun (q, f) => (q, f.flatMap gfBytes)
    have hcap0 : ∀ it ∈ items0, it.2.length + 8 ≤ 2056 := by
      intro it hit
      obtain ⟨⟨q', f'⟩, hqf, rfl⟩ := List.mem_map.mp hit
      have hf' := length_chunks_le (2 ^ r.folds.headD 0) (Nat.two_pow_pos _) _ f' (List.of_mem_zip hqf).2
      rw [length_flatMap_gfBytes]
      omega
    have hit0Len : items0.length ≤ r.queries := by
      unfold items0; rw [List.length_map, List.length_zip]; omega
    have hsibs0 : ∀ sb ∈ (o.pf.openings.headD default).sibs, sb.length = r.target.digestBytes := by
      cases ho : o.pf.openings with
      | nil => intro sb hsb; cases hsb
      | cons op _ => exact hw.2 op (ho ▸ List.mem_cons_self)
    refine leavesStrat_within 0 r.target.digestBytes 2056 (by omega) items0 _
      (60 * r.queries + r.folds.tail.length * (136 * r.queries)) (8645 * r.queries) hcap0 ?_ ?_
    · intro leaves0 hll hld
      refine rootFromOpeningStrat_within 0 (d0 r - r.folds.headD 0) r.target.digestBytes hdb
        leaves0 _ _ (r.folds.tail.length * (136 * r.queries)) _ hld hsibs0 (fun _ => hgo) ?_
      have : (d0 r - r.folds.headD 0) * leaves0.length ≤ 60 * r.queries :=
        Nat.mul_le_mul (by omega) (by rw [hll]; exact hit0Len)
      omega
    · have h16 : items0.length * (2056 / 136 + 1) ≤ 16 * r.queries := by
        rw [show 2056 / 136 + 1 = 16 by decide, Nat.mul_comm]
        exact Nat.mul_le_mul_left 16 hit0Len
      omega

/-! ## Later-stage extraction (`extractStage`, `extractOracles`) -/

def stageWidth (r : Row) (s : Nat) : Nat := 2 ^ (r.folds.getD s 0)

def stageHeight (r : Row) (s : Nat) : Nat := d0 r - (r.folds.take (s + 1)).sum

/-- Stage `s` (`1 ≤ s < r.folds.length`) leaf payload decoding (`BinExt320` fiber of width `2^k`). -/
def leafPayloadExt (db : Nat) (r : Row) (s : Nat) (log : Log) (q : Nat) (dig : Bytes) : Option (List E) :=
  let len := 40 * stageWidth r s + 8
  match log.find? (fun e => (output e.2).take db == dig) with
  | none => none
  | some (x, _) =>
    match chainBack log (len / 136) x with
    | none => none
    | some blocks =>
      let bytes := blocks.flatten
      if bytes.drop len == leafPad (len % 136) && (bytes.take len).drop (40 * stageWidth r s) == leafAddr s q
      then some ((chunks 40 (bytes.take (40 * stageWidth r s))).map extOf) else none

/-- Extracted stage-`s` oracle from `log` under `root`. -/
def extractStage (db : Nat) (r : Row) (s : Nat) (log : Log) (root : Bytes) (i : Nat) : E :=
  let q := i / stageWidth r s
  match descend db log s q (stageHeight r s) 0 root with
  | none => zero
  | some dig =>
    match leafPayloadExt db r s log q dig with
    | some vals => vals.getD (i % stageWidth r s) zero
    | none => zero

/-- Extracted later-stage oracles `o : Oracles` for `OpeningIop`, nonzero only on stages
`1 ≤ s < r.folds.length` (the stages whose roots are actually committed and verified). -/
def extractOracles (db : Nat) (r : Row) (log : Log) (roots : List Bytes) : Oracles :=
  fun s i => if 0 < s ∧ s < r.folds.length then extractStage db r s log (roots.getD (s - 1) []) i else zero

theorem extOf_extBytes (a : E) : extOf (extBytes a) = a := by
  obtain ⟨xs, hxs⟩ := a
  have h5 : xs.length = 5 := hxs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5
  have h8 (v : GF2_64) : (gfBytes v).length = 8 := length_le64 _
  have hle (v : GF2_64) : GF2_64.ofNat (leNat (gfBytes v)) = v := gfOf_gfBytes v
  have h1 : extBytes ⟨[x0, x1, x2, x3, x4], hxs⟩ =
      gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4 := by
    simp [extBytes, List.append_assoc]
  unfold extOf
  rw [h1]
  have t0 : (gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).take 8 = gfBytes x0 := by
    simp only [List.append_assoc]; exact List.take_left' (h8 x0)
  have d1 : (gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).drop 8 =
      gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4 := by
    simp only [List.append_assoc]; exact List.drop_left' (h8 x0)
  have t1 : (gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).take 8 = gfBytes x1 := by
    simp only [List.append_assoc]; exact List.take_left' (h8 x1)
  have d2 : (gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).drop 16 =
      gfBytes x2 ++ gfBytes x3 ++ gfBytes x4 := by
    rw [show (16 : Nat) = 8 + 8 by decide, ← List.drop_drop, d1]
    simp only [List.append_assoc]; exact List.drop_left' (h8 x1)
  have t2 : (gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).take 8 = gfBytes x2 := by
    simp only [List.append_assoc]; exact List.take_left' (h8 x2)
  have d3 : (gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).drop 24 =
      gfBytes x3 ++ gfBytes x4 := by
    rw [show (24 : Nat) = 16 + 8 by decide, ← List.drop_drop, d2]
    simp only [List.append_assoc]; exact List.drop_left' (h8 x2)
  have t3 : (gfBytes x3 ++ gfBytes x4).take 8 = gfBytes x3 := List.take_left' (h8 x3)
  have d4 : (gfBytes x0 ++ gfBytes x1 ++ gfBytes x2 ++ gfBytes x3 ++ gfBytes x4).drop 32 =
      gfBytes x4 := by
    rw [show (32 : Nat) = 24 + 8 by decide, ← List.drop_drop, d3]
    exact List.drop_left' (h8 x3)
  have t4 : (gfBytes x4).take 8 = gfBytes x4 := List.take_of_length_le (by rw [h8]; exact Nat.le_refl _)
  rw [t0, d1, t1, d2, t2, d3, t3, d4, t4]
  unfold BinExt320.ofWords
  simp only [hle]
  rfl

theorem chunks_go_extsBytes : ∀ (vals : List E) (fuel : Nat),
    (extsBytes vals).length ≤ fuel → chunks.go 40 fuel (extsBytes vals) = vals.map extBytes
  | [], fuel, _ => by cases fuel <;> rfl
  | v :: vs, fuel, h => by
    have h40 : (extBytes v).length = 40 := length_extBytes v
    simp only [extsBytes, List.flatMap_cons, List.length_append, h40] at h ⊢
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨b, bs, hb⟩ : ∃ b bs, extBytes v ++ List.flatMap extBytes vs = b :: bs := by
      cases hc : extBytes v ++ List.flatMap extBytes vs with
      | nil => have := congrArg List.length hc; simp [h40] at this
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]
    simp only [chunks.go, List.map_cons]
    rw [← hb, List.take_left' h40, List.drop_left' h40]
    exact congrArg (_ :: ·) (chunks_go_extsBytes vs f (by unfold extsBytes; omega))

theorem chunks_extsBytes (vals : List E) : chunks 40 (extsBytes vals) = vals.map extBytes :=
  chunks_go_extsBytes vals _ (Nat.le_refl _)

/-! ## `merkleCont_paths`: `queryPhase = .ok ()` produces every leaf sponge and node path -/

theorem merkleGoStrat_paths (p pinv : S → S) (db : Nat) (hdb : db ≤ 48) (pf : Proof)
    (hsibAll : ∀ op ∈ pf.openings, ∀ s ∈ op.sibs, s.length = db) :
    ∀ (ks : List Nat) (s d : Nat) (stages : List (List Nat × List E)) (done : Strategy Output),
      (∀ t, s ≤ t → t < s + ks.length → 0 < d - (ks.take (t - s + 1)).sum) →
      @merkleGo (Permutation.of p) (.turboShake db) pf ks s d stages = .ok () →
      ∀ (hlen : stages.length = ks.length),
      let em := (merkleGoStrat db pf ks s d stages done).run p pinv
      ∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let st := stages[idx]'(hlen ▸ hidx)
        let h_s := d - (ks.take (idx + 1)).sum
        ∀ q fiber, (q, fiber) ∈ st.1.zip (chunks (2 ^ k) st.2) →
          (∀ c ∈ spongeCalls p (extsBytes fiber ++ leafAddr (s + idx) q) 0x1A, c ∈ em.2) ∧
          IsNodePath p db (s + idx) h_s (pf.roots.getD (s + idx - 1) []) em.2 q
            (@hashLeafExt (Permutation.of p) (.turboShake db) (s + idx) q fiber)
  | [], _, _, [], _, _, _, _, idx, hidx => by simp at hidx
  | [], _, _, _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, _, _, hlen, _, _ => by simp at hlen
  | k :: ks, s, d, (qs, fibers) :: rest, done, hpos, hmg, hlen, idx, hidx => by
    simp only [merkleGo] at hmg
    split at hmg; · cases hmg
    rename_i hrt_ok
    have hrt : @rootFromOpening (Permutation.of p) (.turboShake db) s (d - k)
        ((qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) =>
          (q, @hashLeafExt (Permutation.of p) (.turboShake db) s q f))
        (pf.openings.getD s default).sibs = some (pf.roots.getD (s - 1) []) := by
      simpa using hrt_ok
    let items := (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, extsBytes f)
    obtain ⟨emL, hemL, hLmem⟩ := leavesStrat_run p pinv s db (by omega) items
      (fun leaves => rootFromOpeningStrat s (d - k) db leaves (pf.openings.getD s default).sibs
        fun _ => merkleGoStrat db pf ks (s + 1) (d - k) rest done)
    have hleaves_eq : (items.map fun it => (it.1, @hashLeaf (Permutation.of p) (.turboShake db) s it.1 it.2)) =
        (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) =>
          (q, @hashLeafExt (Permutation.of p) (.turboShake db) s q f) := by
      simp [items, List.map_map, Function.comp_def, hashLeafExt]
    have hleaves_len : ∀ nd ∈ items.map (fun it =>
        (it.1, @hashLeaf (Permutation.of p) (.turboShake db) s it.1 it.2)), nd.2.length = db := by
      intro nd hnd
      obtain ⟨it, _, rfl⟩ := List.mem_map.mp hnd
      show (spongeWith p _ 0x1A db).length = db
      rw [spongeWith_eq p _ 0x1A db (by omega), List.length_take, length_output]; omega
    have hsibs : ∀ sb ∈ (pf.openings.getD s default).sibs, sb.length = db := by
      by_cases hs : s < pf.openings.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
        exact hsibAll _ (List.getElem_mem hs)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        intro sb hsb; cases hsb
    obtain ⟨emR, hemR, hRpath⟩ := rootFromOpeningStrat_run p pinv s (d - k) db hdb _ _
      hleaves_len hsibs (fun _ => merkleGoStrat db pf ks (s + 1) (d - k) rest done)
    have hrun_eq : (merkleGoStrat db pf (k :: ks) s d ((qs, fibers) :: rest) done).run p pinv =
        (((merkleGoStrat db pf ks (s + 1) (d - k) rest done).run p pinv).1,
          emL ++ emR ++ ((merkleGoStrat db pf ks (s + 1) (d - k) rest done).run p pinv).2) := by
      rw [merkleGoStrat]
      dsimp only
      rw [hemL, hemR, List.append_assoc]
    cases idx with
    | zero =>
      dsimp only
      intro q fiber hqf
      simp only [List.getElem_cons_zero, Nat.add_zero, List.take_succ_cons, List.take_zero,
        List.sum_cons, List.sum_nil] at hqf ⊢
      have hpos0 : 0 < d - k := by
        have := hpos s (Nat.le_refl _) (by simp)
        simpa using this
      rw [hrun_eq]
      dsimp only
      constructor
      · intro c hc
        exact List.mem_append_left _ (List.mem_append_left _
          (hLmem (q, extsBytes fiber) (List.mem_map.mpr ⟨(q, fiber), hqf, rfl⟩) c hc))
      · have hmemL : (q, @hashLeafExt (Permutation.of p) (.turboShake db) s q fiber) ∈
            items.map (fun it => (it.1, @hashLeaf (Permutation.of p) (.turboShake db) s it.1 it.2)) := by
          rw [hleaves_eq]; exact List.mem_map.mpr ⟨(q, fiber), hqf, rfl⟩
        obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ :=
          hRpath hpos0 (pf.roots.getD (s - 1) []) (by rw [hleaves_eq]; exact hrt) q _ hmemL
        refine ⟨df, hdf0, hdfh, hdflen, fun lvl hlvl => ?_⟩
        obtain ⟨a, b, ha, hb, hm, hdig, hch⟩ := hdfstep lvl hlvl
        exact ⟨a, b, ha, hb, List.mem_append_left _ (List.mem_append_right _ hm), hdig, hch⟩
    | succ idx =>
      have hih := merkleGoStrat_paths p pinv db hdb pf hsibAll ks (s + 1) (d - k) rest done
        (fun t ht1 ht2 => by
          have := hpos t (by omega) (by simp at ht2 ⊢; omega)
          have htake : ((k :: ks).take (t - s + 1)).sum = k + (ks.take (t - (s + 1) + 1)).sum := by
            rw [show t - s + 1 = (t - (s + 1) + 1) + 1 by omega, List.take_succ_cons, List.sum_cons]
          rw [htake] at this; omega)
        hmg (by simpa using hlen) idx (by simp at hidx; omega)
      dsimp only at hih ⊢
      intro q fiber hqf
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at hqf ⊢
      obtain ⟨hsp, hnp⟩ := hih q fiber hqf
      rw [hrun_eq]
      dsimp only
      have hidx_eq : s + (idx + 1) = s + 1 + idx := by omega
      have hht_eq : d - (k + (ks.take (idx + 1)).sum) = d - k - (ks.take (idx + 1)).sum := by omega
      rw [hidx_eq, hht_eq]
      constructor
      · intro c hc; exact List.mem_append_right _ (hsp c hc)
      · obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ := hnp
        refine ⟨df, hdf0, hdfh, hdflen, fun lvl hlvl => ?_⟩
        obtain ⟨a, b, ha, hb, hm, hdig, hch⟩ := hdfstep lvl hlvl
        exact ⟨a, b, ha, hb, List.mem_append_right _ hm, hdig, hch⟩

/-! ## Extracting `BindsTo` and prefix-invariance from `¬ badTest` / `¬ badAfter` -/

section Extraction

variable {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)

/-- In any chronological prefix `L.take n` containing `birth L x_top`, a valid `IsNodePath`
causes `descend` to return `some leafDig` AND forces the level-1 node `x_1` to satisfy `birth < n`. -/
theorem descend_of_nodePath (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    {tree : Nat} :
    ∀ (h idx q : Nat) (d : Nat → Bytes),
      (∀ lvl ≤ h, (d lvl).length = db) →
      q >>> h = idx →
      (∀ lvl, lvl < h →
        ∃ a b : Bytes, a.length = db ∧ b.length = db ∧
          (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b,
            p (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b)) ∈ (B.run p pinv).2 ∧
          (output (p (nodeIn tree (lvl + 1) (q >>> (lvl + 1)) a b))).take db = d (lvl + 1) ∧
          (if (q >>> lvl) % 2 == 0 then a = d lvl else b = d lvl)) →
      ∀ (n : Nat),
        (∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
          ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
          (output (p u)).take db = d h → birth (B.run p pinv).2 u < n) →
        descend db ((B.run p pinv).2.take n) tree q h idx (d h) = some (d 0) ∧
        ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
          ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
          (output (p u)).take db = d 0 → birth (B.run p pinv).2 u < n
  | 0, idx, q, d, _, _, _, n, htop => ⟨rfl, htop⟩
  | h + 1, idx, q, d, hdlen, hqidx, hsteps, n, htop => by
    obtain ⟨a, b, ha, hb, hmem, hdig, hch⟩ := hsteps h (Nat.lt_succ_self h)
    rw [hqidx] at hmem hdig
    let x := nodeIn tree (h + 1) idx a b
    have hxmem : ∃ e ∈ (B.run p pinv).2, e.1 = x := ⟨(x, p x), hmem, rfl⟩
    have hxfwd : ((steps p pinv B)[birth (B.run p pinv).2 x]'(by rw [steps_length]; exact birth_lt hxmem)).1 = false :=
      zeroCap_fwd_born db p pinv B hleft hright hnobad hxmem (capacity_nodeIn db tree (h + 1) idx hdb a b ha hb)
    have hxbirth : birth (B.run p pinv).2 x < n := htop x hxmem hxfwd hdig
    have hfindNode : findNode db ((B.run p pinv).2.take n) (d (h + 1)) tree (h + 1) idx = some (a, b) := by
      unfold findNode
      have hxIn : (x, p x) ∈ (B.run p pinv).2.take n := by
        have hLx : (B.run p pinv).2[birth (B.run p pinv).2 x]'(birth_lt hxmem) = (x, p x) :=
          Prod.ext (birth_fst hxmem) ((run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans
            (congrArg p (birth_fst hxmem)))
        exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 x,
          by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hxbirth, birth_lt hxmem⟩,
          by rw [List.getElem_take, hLx]⟩
      refine findSome?_of_unique _ (x, p x) (a, b) ((B.run p pinv).2.take n) hxIn ?_ ?_
      · simp only
        rw [output_nodeIn db tree (h + 1) idx hdb a b ha hb,
          capacity_nodeIn db tree (h + 1) idx hdb a b ha hb, hdig]
        have hab : (a ++ b).length = 2 * db := by rw [List.length_append, ha, hb]; omega
        rw [List.drop_left' hab, List.append_assoc, List.take_left' ha, List.drop_left' ha, List.take_left' hb]
        simp
      · intro e' he' hsome
        have he'L : e' ∈ (B.run p pinv).2 := List.mem_of_mem_take he'
        have he'valid : e'.2 = p e'.1 := run_edges_valid p pinv hright B e' he'L
        obtain ⟨u', v'⟩ := e'
        simp only at hsome he'valid
        split at hsome
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hu'mem : ∃ e ∈ (B.run p pinv).2, e.1 = u' := ⟨(u', v'), he'L, rfl⟩
          have hu'fwd := zeroCap_fwd_born db p pinv B hleft hright hnobad hu'mem hcond.1.2
          have hu'eq : u' = x := fwd_digest_inj db p pinv B hleft hright hnobad hu'mem hxmem hu'fwd hxfwd
            (by rw [← he'valid, hcond.1.1, hdig])
          exact Prod.ext hu'eq (he'valid.trans (congrArg p hu'eq))
        · simp at hsome
    have hqstep := shiftRight_succ_eq q h
    rw [hqidx] at hqstep
    have hchild_top : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
        ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
        (output (p u)).take db = d h → birth (B.run p pinv).2 u < n := by
      intro u hu hufwd hudig
      have hmatch : (output (p u)).take db = a ∨ (output (p u)).take db = b := by
        split at hch
        · exact .inl (hudig.trans hch.symm)
        · exact .inr (hudig.trans hch.symm)
      have hlt := node_child_birth_lt db p pinv B hleft hright hnobad hdb ha hb hxmem hu hufwd hmatch
      exact Nat.lt_trans hlt hxbirth
    unfold descend
    rw [hfindNode]
    dsimp only
    split at hch
    · rename_i hbit
      rw [ite_eq_left hbit, hch]
      have hbit0 : (q >>> h) % 2 = 0 := beq_iff_eq.mp hbit
      exact descend_of_nodePath hleft hright hnobad hdb h (2 * idx) q d
        (fun lvl hlvl => hdlen lvl (by omega)) (by omega)
        (fun lvl hlvl => hsteps lvl (by omega)) n hchild_top
    · rename_i hbit
      rw [ite_eq_right hbit, hch]
      have hbit1 : (q >>> h) % 2 = 1 := by
        have : (q >>> h) % 2 ≠ 0 := fun hz => hbit (beq_iff_eq.mpr hz)
        omega
      exact descend_of_nodePath hleft hright hnobad hdb h (2 * idx + 1) q d
        (fun lvl hlvl => hdlen lvl (by omega)) (by omega)
        (fun lvl hlvl => hsteps lvl (by omega)) n hchild_top

/-- Under `¬ badTest`, every call of `spongeCalls p m d` is forward-born and born strictly before
`n` once the final call is born before `n`, and `chainBack` on `L.take n` recovers all blocks. -/
theorem sponge_chainBack_prefix (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (m : Bytes) (dom : UInt8)
    (hin : ∀ c ∈ spongeCalls p m dom, c ∈ (B.run p pinv).2) :
    ∀ j (_hj : j ≤ m.length / 136),
      let xj := inAt p m dom j
      (∃ e ∈ (B.run p pinv).2, e.1 = xj) ∧
      (∀ (hx : ∃ e ∈ (B.run p pinv).2, e.1 = xj),
        ((steps p pinv B)[birth (B.run p pinv).2 xj]'(by rw [steps_length]; exact birth_lt hx)).1 = false) ∧
      ∀ n, birth (B.run p pinv).2 xj < n →
        chainBack ((B.run p pinv).2.take n) j xj = some ((List.range (j + 1)).map (blockAt m dom))
  | 0, hj => by
    have hmem : (inAt p m dom 0, p (inAt p m dom 0)) ∈ (B.run p pinv).2 :=
      hin _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩)
    have hx : ∃ e ∈ (B.run p pinv).2, e.1 = inAt p m dom 0 := ⟨_, hmem, rfl⟩
    obtain ⟨ho, hc⟩ := output_inAt p m dom 0 hj
    have hcap0 : capacity (inAt p m dom 0) = zeroCapacity := by rw [hc]; exact capacity_empty
    refine ⟨hx, fun hx' => zeroCap_fwd_born db p pinv B hleft hright hnobad hx' hcap0, fun n _ => ?_⟩
    unfold chainBack
    rw [hcap0]
    simp only [beq_self_eq_true, ↓reduceIte, ho, stAt, output_empty]
    rw [← length_blockAt m dom 0 hj, zipWith_zero_xor]
    rfl
  | j + 1, hj => by
    obtain ⟨hx_prev, hfwd_prev, hcb_prev⟩ := sponge_chainBack_prefix hleft hright hnobad m dom hin j (by omega)
    have hmem : (inAt p m dom (j + 1), p (inAt p m dom (j + 1))) ∈ (B.run p pinv).2 :=
      hin _ (List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hx : ∃ e ∈ (B.run p pinv).2, e.1 = inAt p m dom (j + 1) := ⟨_, hmem, rfl⟩
    obtain ⟨ho, hc⟩ := output_inAt p m dom (j + 1) hj
    have hst : stAt p m (j + 1) = p (inAt p m dom j) := by
      show p _ = p _
      unfold inAt; simp [show j < m.length / 136 by omega]
    have hlink : capacity (inAt p m dom (j + 1)) = capacity (p (inAt p m dom j)) := by rw [hc, hst]
    obtain ⟨hlt, hfwd⟩ := chain_step_fwd db p pinv B hleft hright hnobad hx_prev hx (hfwd_prev hx_prev) hlink
    refine ⟨hx, fun _ => hfwd, fun n hn => ?_⟩
    have hfind := find?_cap_prefix db p pinv B hleft hright hnobad hx_prev (hfwd_prev hx_prev) n (Nat.lt_trans hlt hn)
    unfold chainBack
    rw [hlink, hfind]
    dsimp only
    rw [hcb_prev n (Nat.lt_trans hlt hn), Option.map_some, ho, hst,
      xorBytes_zipWith _ _ (by rw [length_output, length_blockAt m dom _ hj]),
      List.range_succ (n := j + 1), List.map_append, List.map_singleton]

/-- Extract stage-0 leaf payload on `L.take n` once the final leaf call has `birth < n`. -/
theorem leafPayload_of_sponge (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    (r : Row) (q : Nat) (fiber : List GF2_64) (hflen : fiber.length = fiberWidth r)
    (hin : ∀ c ∈ spongeCalls p (fiber.flatMap gfBytes ++ leafAddr 0 q) 0x1A, c ∈ (B.run p pinv).2)
    (n : Nat)
    (hbirth : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = @hashLeafGf (Permutation.of p) (.turboShake db) 0 q fiber →
      birth (B.run p pinv).2 u < n) :
    leafPayload db r ((B.run p pinv).2.take n) q
      (@hashLeafGf (Permutation.of p) (.turboShake db) 0 q fiber) = some fiber := by
  let m := fiber.flatMap gfBytes ++ leafAddr 0 q
  have hmlen : m.length = 8 * fiberWidth r + 8 := by
    unfold m; rw [List.length_append, length_flatMap_gfBytes, hflen, leafAddr, length_le64]
  obtain ⟨hx, hfwd, hcb⟩ := sponge_chainBack_prefix db p pinv B hleft hright hnobad m 0x1A hin
    (m.length / 136) (Nat.le_refl _)
  have hdig : (output (p (inAt p m 0x1A (m.length / 136)))).take db =
      @hashLeafGf (Permutation.of p) (.turboShake db) 0 q fiber :=
    (spongeWith_eq p m 0x1A db (by omega)).symm
  have hbn : birth (B.run p pinv).2 (inAt p m 0x1A (m.length / 136)) < n := hbirth _ hx (hfwd hx) hdig
  have hfind := find?_digest_prefix db p pinv B hleft hright hnobad hx (hfwd hx) n hbn
  rw [hdig] at hfind
  have hw : (fiber.flatMap gfBytes).length = 8 * fiberWidth r := by rw [length_flatMap_gfBytes, hflen]
  have hdec : (fiber.map gfBytes).map gfOf = fiber := by
    rw [List.map_map]; conv => rhs; rw [← List.map_id fiber]
    exact List.map_congr_left fun v _ => gfOf_gfBytes v
  unfold leafPayload
  simp only [hfind]
  rw [show 8 * fiberWidth r + 8 = m.length from hmlen.symm]
  simp only [hcb n hbn]
  rw [flatten_blocks, List.drop_left, List.take_left, leafPad_eq,
    show m.drop (8 * fiberWidth r) = leafAddr 0 q from List.drop_left' hw,
    List.take_append_of_le_length (by rw [hmlen]; omega),
    show m.take (8 * fiberWidth r) = fiber.flatMap gfBytes from List.take_left' hw]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, chunks_gfBytes, hdec]

/-- Extract stage-`s` (`s ≥ 1`) leaf payload on `L.take n` once the final leaf call has `birth < n`. -/
theorem leafPayloadExt_of_sponge (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    (r : Row) (s q : Nat) (fiber : List E) (hflen : fiber.length = stageWidth r s)
    (hin : ∀ c ∈ spongeCalls p (extsBytes fiber ++ leafAddr s q) 0x1A, c ∈ (B.run p pinv).2)
    (n : Nat)
    (hbirth : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = @hashLeafExt (Permutation.of p) (.turboShake db) s q fiber →
      birth (B.run p pinv).2 u < n) :
    leafPayloadExt db r s ((B.run p pinv).2.take n) q
      (@hashLeafExt (Permutation.of p) (.turboShake db) s q fiber) = some fiber := by
  let m := extsBytes fiber ++ leafAddr s q
  have hmlen : m.length = 40 * stageWidth r s + 8 := by
    unfold m; rw [List.length_append, length_extsBytes, hflen, leafAddr, length_le64]
  obtain ⟨hx, hfwd, hcb⟩ := sponge_chainBack_prefix db p pinv B hleft hright hnobad m 0x1A hin
    (m.length / 136) (Nat.le_refl _)
  have hdig : (output (p (inAt p m 0x1A (m.length / 136)))).take db =
      @hashLeafExt (Permutation.of p) (.turboShake db) s q fiber :=
    (spongeWith_eq p m 0x1A db (by omega)).symm
  have hbn : birth (B.run p pinv).2 (inAt p m 0x1A (m.length / 136)) < n := hbirth _ hx (hfwd hx) hdig
  have hfind := find?_digest_prefix db p pinv B hleft hright hnobad hx (hfwd hx) n hbn
  rw [hdig] at hfind
  have hw : (extsBytes fiber).length = 40 * stageWidth r s := by rw [length_extsBytes, hflen]
  have hdec : (fiber.map extBytes).map extOf = fiber := by
    rw [List.map_map]; conv => rhs; rw [← List.map_id fiber]
    exact List.map_congr_left fun v _ => extOf_extBytes v
  unfold leafPayloadExt
  simp only [hfind]
  rw [show 40 * stageWidth r s + 8 = m.length from hmlen.symm]
  simp only [hcb n hbn]
  rw [flatten_blocks, List.drop_left, List.take_left, leafPad_eq,
    show m.drop (40 * stageWidth r s) = leafAddr s q from List.drop_left' hw,
    List.take_append_of_le_length (by rw [hmlen]; omega),
    show m.take (40 * stageWidth r s) = extsBytes fiber from List.take_left' hw]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, chunks_extsBytes, hdec]
/-! ## Prefix-invariance of `descend`, `extract0`, and `extractStage` -/

private theorem findSome?_prefix {β γ : Type} (f : β → Option γ) (xs ys : List β) (v : γ)
    (h : xs.findSome? f = some v) : (xs ++ ys).findSome? f = some v := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.cons_append, List.findSome?_cons] at h ⊢
    cases hf : f a with
    | some w => rw [hf] at h; exact h
    | none => rw [hf] at h; exact ih h

private theorem find?_prefix {β : Type} (P : β → Bool) (xs ys : List β) (v : β)
    (h : xs.find? P = some v) : (xs ++ ys).find? P = some v := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hP : P a with
    | true => rw [hP] at h; exact h
    | false => rw [hP] at h; exact ih h

private theorem take_split {β : Type} (xs : List β) {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    xs.take n₂ = xs.take n₁ ++ (xs.drop n₁).take (n₂ - n₁) := by
  conv => lhs; rw [← List.take_append_drop n₁ xs]
  rw [List.take_append, List.take_take, Nat.min_eq_right hle, List.length_take]
  by_cases h1 : n₁ ≤ xs.length
  · rw [Nat.min_eq_left h1]
  · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, List.take_nil]

theorem chainBack_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    ∀ (stepsBack : Nat) (x : S) (_hx : ∃ e ∈ (B.run p pinv).2, e.1 = x),
      birth (B.run p pinv).2 x < n₁ →
      chainBack ((B.run p pinv).2.take n₁) stepsBack x =
      chainBack ((B.run p pinv).2.take n₂) stepsBack x
  | 0, _, _, _ => rfl
  | stepsBack + 1, x, hx, hbx => by
    unfold chainBack
    cases hf1 : ((B.run p pinv).2.take n₁).find? (fun e => capacity e.2 == capacity x) with
    | some ep =>
      have hf2 : ((B.run p pinv).2.take n₂).find? (fun e => capacity e.2 == capacity x) = some ep := by
        rw [take_split _ hle]; exact find?_prefix _ _ _ _ hf1
      rw [hf2]
      dsimp only
      have hmem1 := List.mem_of_find?_eq_some hf1
      have hmemL : ep ∈ (B.run p pinv).2 := List.mem_of_mem_take hmem1
      have hep : ∃ e ∈ (B.run p pinv).2, e.1 = ep.1 := ⟨ep, hmemL, rfl⟩
      have hbep : birth (B.run p pinv).2 ep.1 < n₁ := by
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem1
        rw [List.getElem_take] at hje
        rw [List.length_take] at hj
        have hjL : j < (B.run p pinv).2.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
        have hle' := birth_le_of_getElem hjL (congrArg Prod.fst hje)
        exact Nat.lt_of_le_of_lt hle' (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))
      rw [chainBack_prefix_eq hleft hright hnobad hle stepsBack ep.1 hep hbep]
    | none =>
      cases hf2 : ((B.run p pinv).2.take n₂).find? (fun e => capacity e.2 == capacity x) with
      | none => rfl
      | some ep =>
        dsimp only
        cases hcb : chainBack ((B.run p pinv).2.take n₂) stepsBack ep.1 with
        | none => rfl
        | some bs' =>
          have hmem2 := List.mem_of_find?_eq_some hf2
          have hmemL : ep ∈ (B.run p pinv).2 := List.mem_of_mem_take hmem2
          have hep : ∃ e ∈ (B.run p pinv).2, e.1 = ep.1 := ⟨ep, hmemL, rfl⟩
          have hpfwd := chainBack_fwd_born db p pinv B hleft hright hnobad n₂ stepsBack ep.1 bs' hep hcb
          have hcap : capacity x = capacity (p ep.1) := by
            have hp := List.find?_some hf2
            simp only [beq_iff_eq, run_edges_valid p pinv hright B ep hmemL] at hp
            exact hp.symm
          obtain ⟨hlt, _⟩ := chain_step_fwd db p pinv B hleft hright hnobad hep hx hpfwd hcap
          have hfind1 := find?_cap_prefix db p pinv B hleft hright hnobad hep hpfwd n₁ (Nat.lt_trans hlt hbx)
          rw [← hcap, hf1] at hfind1
          cases hfind1

set_option maxRecDepth 8192 in
theorem descend_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) {tree q : Nat} :
    ∀ (h idx : Nat) (dig : Bytes),
      (∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
        ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
        (output (p u)).take db = dig → birth (B.run p pinv).2 u < n₁) →
      descend db ((B.run p pinv).2.take n₁) tree q h idx dig =
        descend db ((B.run p pinv).2.take n₂) tree q h idx dig ∧
      ∀ leafDig, descend db ((B.run p pinv).2.take n₁) tree q h idx dig = some leafDig →
        ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
          ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
          (output (p u)).take db = leafDig → birth (B.run p pinv).2 u < n₁
  | 0, _, dig, hguard => ⟨rfl, fun leafDig h => by
      simp only [descend, Option.some.injEq] at h; subst h; exact hguard⟩
  | h + 1, idx, dig, hguard => by
    unfold descend
    cases hf1 : findNode db ((B.run p pinv).2.take n₁) dig tree (h + 1) idx with
    | none =>
      have hf2 : findNode db ((B.run p pinv).2.take n₂) dig tree (h + 1) idx = none := by
        cases hc : findNode db ((B.run p pinv).2.take n₂) dig tree (h + 1) idx with
        | none => rfl
        | some ab =>
          unfold findNode at hc
          obtain ⟨e, he, hval⟩ := List.exists_of_findSome?_eq_some hc
          have heL : e ∈ (B.run p pinv).2 := List.mem_of_mem_take he
          have hevalid : e.2 = p e.1 := run_edges_valid p pinv hright B e heL
          obtain ⟨u, v⟩ := e
          simp only at hval hevalid
          split at hval
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hu : ∃ e' ∈ (B.run p pinv).2, e'.1 = u := ⟨(u, v), heL, rfl⟩
            have hufwd := zeroCap_fwd_born db p pinv B hleft hright hnobad hu hcond.1.2
            have hbu : birth (B.run p pinv).2 u < n₁ :=
              hguard u hu hufwd (by rw [← hevalid]; exact hcond.1.1)
            have huIn : (u, v) ∈ (B.run p pinv).2.take n₁ := by
              have hLu : (B.run p pinv).2[birth (B.run p pinv).2 u]'(birth_lt hu) = (u, v) :=
                Prod.ext (birth_fst hu) ((run_edges_valid p pinv hright B _ (List.getElem_mem _)).trans
                  ((congrArg p (birth_fst hu)).trans hevalid.symm))
              exact List.mem_iff_getElem.mpr ⟨birth (B.run p pinv).2 u,
                by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hbu, birth_lt hu⟩,
                by rw [List.getElem_take, hLu]⟩
            unfold findNode at hf1
            have hnone := List.findSome?_eq_none_iff.mp hf1 (u, v) huIn
            simp only [hcond, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnone
            contradiction
          · cases hval
      rw [hf2]
      exact ⟨rfl, fun _ h => by cases h⟩
    | some ab =>
      have hf2 : findNode db ((B.run p pinv).2.take n₂) dig tree (h + 1) idx = some ab := by
        unfold findNode at hf1 ⊢
        rw [take_split _ hle]
        exact findSome?_prefix _ _ _ _ hf1
      rw [hf2]
      dsimp only
      -- `ab` comes from a `0x1B` node call `e` in `L.take n₁`, hence `birth < n₁` and `e.1 = nodeIn ... ab.1 ab.2`!
      unfold findNode at hf1
      obtain ⟨e, he, hval⟩ := List.exists_of_findSome?_eq_some hf1
      have heL : e ∈ (B.run p pinv).2 := List.mem_of_mem_take he
      obtain ⟨x, y⟩ := e
      simp only at hval
      split at hval
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        simp only [Option.some.injEq] at hval
        obtain ⟨rfl⟩ := hval
        have ha : ((output x).take db).length = db := by rw [List.length_take, length_output]; omega
        have hb : (((output x).drop db).take db).length = db := by
          rw [List.length_take, List.length_drop, length_output]; omega
        have hx_eq : x = nodeIn tree (h + 1) idx ((output x).take db) (((output x).drop db).take db) := by
          have hout_eq : output x = output (nodeIn tree (h + 1) idx ((output x).take db) (((output x).drop db).take db)) := by
            rw [output_nodeIn db tree (h + 1) idx hdb _ _ ha hb, ← hcond.2]
            have h2db : (output x).take db ++ ((output x).drop db).take db = (output x).take (2 * db) := by
              rw [show 2 * db = db + db by omega, List.take_add]
            rw [h2db, List.take_append_drop]
          have hcap_eq : capacity x = capacity (nodeIn tree (h + 1) idx ((output x).take db) (((output x).drop db).take db)) := by
            rw [capacity_nodeIn db tree (h + 1) idx hdb _ _ ha hb]; exact hcond.1.2
          apply state_ext
          intro k hk
          by_cases hrate : k < 1088
          · have hbi : k / 8 < 136 := by omega
            have hb_eq := congrArg (fun bs : Bytes => bs[k / 8]?) hout_eq
            simp only [output_eq, List.getElem?_map, List.getElem?_range hbi, Option.map_some,
              Option.some.injEq] at hb_eq
            have htb := congrArg (fun v : UInt8 => v.toNat.testBit (k % 8)) hb_eq
            have hba (s : S) : (byteAt s (k / 8)).toNat.testBit (k % 8) = stateBit s k := by
              have := stateByte_testBit s (k / 8) (k % 8) (Nat.mod_lt _ (by decide))
              rw [show 8 * (k / 8) + k % 8 = k by omega] at this
              exact this
            rw [hba, hba] at htb
            exact htb
          · have hli : k / 64 - 17 < 8 := by omega
            have hl_eq := congrArg (fun ls : List UInt64 => ls[k / 64 - 17]?) hcap_eq
            simp only [capacity, List.getElem?_map, List.getElem?_range hli, Option.map_some,
              Option.some.injEq, show 17 + (k / 64 - 17) = k / 64 by omega] at hl_eq
            unfold stateBit; rw [hl_eq]
        have hxmem : ∃ e' ∈ (B.run p pinv).2, e'.1 =
            nodeIn tree (h + 1) idx ((output x).take db) (((output x).drop db).take db) :=
          ⟨(x, y), heL, hx_eq⟩
        have hbx : birth (B.run p pinv).2 (nodeIn tree (h + 1) idx ((output x).take db) (((output x).drop db).take db)) < n₁ := by
          obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
          rw [List.getElem_take] at hje
          rw [List.length_take] at hj
          have hjL : j < (B.run p pinv).2.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
          have hle' := birth_le_of_getElem hjL (by
            exact (congrArg Prod.fst hje).trans hx_eq)
          exact Nat.lt_of_le_of_lt hle' (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))
        have hchild (d' : Bytes) (hd' : d' = (output x).take db ∨ d' = ((output x).drop db).take db) :
            ∀ u (hu : ∃ e' ∈ (B.run p pinv).2, e'.1 = u),
              ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
              (output (p u)).take db = d' → birth (B.run p pinv).2 u < n₁ := by
          intro u hu hufwd hudig
          have hm : (output (p u)).take db = (output x).take db ∨
              (output (p u)).take db = ((output x).drop db).take db := by
            rcases hd' with rfl | rfl
            · exact .inl hudig
            · exact .inr hudig
          exact Nat.lt_trans (node_child_birth_lt db p pinv B hleft hright hnobad hdb ha hb hxmem hu hufwd hm) hbx
        split
        · exact descend_prefix_eq hleft hright hnobad hdb hle h (2 * idx) _ (hchild _ (.inl rfl))
        · exact descend_prefix_eq hleft hright hnobad hdb hle h (2 * idx + 1) _ (hchild _ (.inr rfl))
      · cases hval

/-- Prefix-invariance of `leafPayload` whenever no forward-born call at index `≥ n₁` produces `dig`. -/
theorem leafPayload_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) {n₁ n₂ : Nat} (hle : n₁ ≤ n₂)
    (r : Row) (q : Nat) (dig : Bytes)
    (hguard : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = dig → birth (B.run p pinv).2 u < n₁) :
    leafPayload db r ((B.run p pinv).2.take n₁) q dig =
    leafPayload db r ((B.run p pinv).2.take n₂) q dig := by
  unfold leafPayload
  dsimp only
  cases hf1 : ((B.run p pinv).2.take n₁).find? (fun e => (output e.2).take db == dig) with
  | some e1 =>
    have hf2 : ((B.run p pinv).2.take n₂).find? (fun e => (output e.2).take db == dig) = some e1 := by
      rw [take_split _ hle]; exact find?_prefix _ _ _ _ hf1
    rw [hf2]
    dsimp only
    have hmem1 := List.mem_of_find?_eq_some hf1
    have he1 : ∃ e ∈ (B.run p pinv).2, e.1 = e1.1 := ⟨e1, List.mem_of_mem_take hmem1, rfl⟩
    have hbe1 : birth (B.run p pinv).2 e1.1 < n₁ := by
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem1
      rw [List.getElem_take] at hje
      rw [List.length_take] at hj
      have hjL : j < (B.run p pinv).2.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have hle' := birth_le_of_getElem hjL (congrArg Prod.fst hje)
      exact Nat.lt_of_le_of_lt hle' (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))
    rw [chainBack_prefix_eq db p pinv B hleft hright hnobad hle _ e1.1 he1 hbe1]
  | none =>
    cases hf2 : ((B.run p pinv).2.take n₂).find? (fun e => (output e.2).take db == dig) with
    | none => rfl
    | some e2 =>
      dsimp only
      cases hcb : chainBack ((B.run p pinv).2.take n₂) ((8 * fiberWidth r + 8) / 136) e2.1 with
      | none => rfl
      | some bs =>
        have hmem2 := List.mem_of_find?_eq_some hf2
        have hmemL : e2 ∈ (B.run p pinv).2 := List.mem_of_mem_take hmem2
        have he2 : ∃ e ∈ (B.run p pinv).2, e.1 = e2.1 := ⟨e2, hmemL, rfl⟩
        have hfwd := chainBack_fwd_born db p pinv B hleft hright hnobad n₂ _ e2.1 bs he2 hcb
        have hdig : (output (p e2.1)).take db = dig := by
          have hp := List.find?_some hf2
          simp only [beq_iff_eq, run_edges_valid p pinv hright B e2 hmemL] at hp
          exact hp
        have hb := hguard e2.1 he2 hfwd hdig
        have hfind1 := find?_digest_prefix db p pinv B hleft hright hnobad he2 hfwd n₁ hb
        rw [hdig, hf1] at hfind1
        cases hfind1

/-- Prefix-invariance of `leafPayloadExt` whenever no forward-born call at index `≥ n₁` produces `dig`. -/
theorem leafPayloadExt_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) {n₁ n₂ : Nat} (hle : n₁ ≤ n₂)
    (r : Row) (s q : Nat) (dig : Bytes)
    (hguard : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = dig → birth (B.run p pinv).2 u < n₁) :
    leafPayloadExt db r s ((B.run p pinv).2.take n₁) q dig =
    leafPayloadExt db r s ((B.run p pinv).2.take n₂) q dig := by
  unfold leafPayloadExt
  dsimp only
  cases hf1 : ((B.run p pinv).2.take n₁).find? (fun e => (output e.2).take db == dig) with
  | some e1 =>
    have hf2 : ((B.run p pinv).2.take n₂).find? (fun e => (output e.2).take db == dig) = some e1 := by
      rw [take_split _ hle]; exact find?_prefix _ _ _ _ hf1
    rw [hf2]
    dsimp only
    have hmem1 := List.mem_of_find?_eq_some hf1
    have he1 : ∃ e ∈ (B.run p pinv).2, e.1 = e1.1 := ⟨e1, List.mem_of_mem_take hmem1, rfl⟩
    have hbe1 : birth (B.run p pinv).2 e1.1 < n₁ := by
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem1
      rw [List.getElem_take] at hje
      rw [List.length_take] at hj
      have hjL : j < (B.run p pinv).2.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have hle' := birth_le_of_getElem hjL (congrArg Prod.fst hje)
      exact Nat.lt_of_le_of_lt hle' (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))
    rw [chainBack_prefix_eq db p pinv B hleft hright hnobad hle _ e1.1 he1 hbe1]
  | none =>
    cases hf2 : ((B.run p pinv).2.take n₂).find? (fun e => (output e.2).take db == dig) with
    | none => rfl
    | some e2 =>
      dsimp only
      cases hcb : chainBack ((B.run p pinv).2.take n₂) ((40 * stageWidth r s + 8) / 136) e2.1 with
      | none => rfl
      | some bs =>
        have hmem2 := List.mem_of_find?_eq_some hf2
        have hmemL : e2 ∈ (B.run p pinv).2 := List.mem_of_mem_take hmem2
        have he2 : ∃ e ∈ (B.run p pinv).2, e.1 = e2.1 := ⟨e2, hmemL, rfl⟩
        have hfwd := chainBack_fwd_born db p pinv B hleft hright hnobad n₂ _ e2.1 bs he2 hcb
        have hdig : (output (p e2.1)).take db = dig := by
          have hp := List.find?_some hf2
          simp only [beq_iff_eq, run_edges_valid p pinv hright B e2 hmemL] at hp
          exact hp
        have hb := hguard e2.1 he2 hfwd hdig
        have hfind1 := find?_digest_prefix db p pinv B hleft hright hnobad he2 hfwd n₁ hb
        rw [hdig, hf1] at hfind1
        cases hfind1

/-- Prefix-invariance of `extract0`: if no forward-born call at index `≥ n₁` produces `root`,
then `extract0` agrees on `L.take n₁` and `L.take n₂` for every `n₁ ≤ n₂`. -/
theorem extract0_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) (r : Row) (root : Bytes)
    (hguard : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = root → birth (B.run p pinv).2 u < n₁) :
    extract0 db r ((B.run p pinv).2.take n₁) root =
    extract0 db r ((B.run p pinv).2.take n₂) root := by
  funext i
  unfold extract0
  dsimp only
  obtain ⟨hdesc, hleaf⟩ := descend_prefix_eq db p pinv B hleft hright hnobad hdb hle
    (d0 r - r.folds.headD 0) 0 root hguard
  rw [hdesc]
  cases hd : descend db ((B.run p pinv).2.take n₂) 0 (i / fiberWidth r) (d0 r - r.folds.headD 0) 0 root with
  | none => rfl
  | some leafDig =>
    dsimp only
    rw [leafPayload_prefix_eq db p pinv B hleft hright hnobad hle r (i / fiberWidth r) leafDig
      (hleaf leafDig (hdesc.trans hd))]

/-- Prefix-invariance of `extractStage`: if no forward-born call at index `≥ n₁` produces `root`,
then `extractStage` agrees on `L.take n₁` and `L.take n₂` for every `n₁ ≤ n₂`. -/
theorem extractStage_prefix_eq (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) (r : Row) (s : Nat) (root : Bytes)
    (hguard : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = root → birth (B.run p pinv).2 u < n₁) :
    extractStage db r s ((B.run p pinv).2.take n₁) root =
    extractStage db r s ((B.run p pinv).2.take n₂) root := by
  funext i
  unfold extractStage
  dsimp only
  obtain ⟨hdesc, hleaf⟩ := descend_prefix_eq db p pinv B hleft hright hnobad hdb hle
    (stageHeight r s) 0 root hguard
  rw [hdesc]
  cases hd : descend db ((B.run p pinv).2.take n₂) s (i / stageWidth r s) (stageHeight r s) 0 root with
  | none => rfl
  | some leafDig =>
    dsimp only
    rw [leafPayloadExt_prefix_eq db p pinv B hleft hright hnobad hle r s (i / stageWidth r s) leafDig
      (hleaf leafDig (hdesc.trans hd))]

end Extraction

/-! ## `merkle_binds_of_no_bad`: `Accepts` + `WellFormedProof` + `¬ badAfter` implies `BindsTo` -/

private theorem chunks_go_congr {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (f1 f2 : Nat) (xs : List α), xs.length ≤ f1 → xs.length ≤ f2 →
      chunks.go k f1 xs = chunks.go k f2 xs
  | 0, _, [], _, _ => by cases ‹Nat› <;> rfl
  | f1 + 1, f2, [], _, _ => by cases f2 <;> rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, a :: xs, h1, h2 => by
    simp only [chunks.go]
    refine congrArg (_ :: ·) (chunks_go_congr k hk f1 f2 ((a :: xs).drop k) ?_ ?_)
    · rw [List.length_drop, List.length_cons] at *; omega
    · rw [List.length_drop, List.length_cons] at *; omega

private theorem chunks_cons_eq {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) (hne : xs ≠ []) :
    chunks k xs = xs.take k :: chunks k (xs.drop k) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a tl =>
    unfold chunks
    simp only [List.length_cons, chunks.go]
    refine congrArg (_ :: ·) (chunks_go_congr k hk tl.length ((a :: tl).drop k).length _
      (by rw [List.length_drop, List.length_cons]; omega) (Nat.le_refl _))

private theorem chunks_exact_flatMap {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (qs : List Nat) (xs : List α) (f : Nat → α),
      xs.length = qs.length * k →
      (∀ q fiber, (q, fiber) ∈ qs.zip (chunks k xs) →
        fiber.length = k ∧ ∀ j < k, f (q * k + j) = fiber.getD j (f 0)) →
      xs = (qs.flatMap fun q => (List.range k).map (q * k + ·)).map f
  | [], xs, _, hlen, _ => by
    simp only [List.length_nil, Nat.zero_mul, List.length_eq_zero_iff] at hlen
    subst hlen; rfl
  | q :: qs, xs, f, hlen, hmatch => by
    have hxs_ge : k ≤ xs.length := by simp only [List.length_cons, Nat.succ_mul] at hlen; omega
    have hne : xs ≠ [] := by intro h; rw [h] at hxs_ge; simp at hxs_ge; omega
    have hch := chunks_cons_eq k hk xs hne
    have hhead := hmatch q (xs.take k) (by rw [hch]; exact List.mem_cons_self)
    have htake_eq : xs.take k = ((List.range k).map (q * k + ·)).map f := by
      apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]; exact hhead.1)
      intro j h1 h2
      have hjk : j < k := by rw [hhead.1] at h1; exact h1
      simp only [List.getElem_map, List.getElem_range]
      have hj := hhead.2 j hjk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hj
      exact hj.symm
    have hdrop_len : (xs.drop k).length = qs.length * k := by
      rw [List.length_drop, hlen, List.length_cons, Nat.succ_mul]; omega
    have htail_eq := chunks_exact_flatMap k hk qs (xs.drop k) f hdrop_len
      (fun q' fib hmem => hmatch q' fib (by rw [hch]; exact List.mem_cons_of_mem _ hmem))
    rw [← List.take_append_drop k xs, htake_eq, htail_eq, List.flatMap_cons, List.map_append]

private theorem extract0_eq_of_path {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    (r : Row) (root : Bytes) (q : Nat) (fiber : List GF2_64)
    (hflen : fiber.length = fiberWidth r) (hq : q < 2 ^ (d0 r - r.folds.headD 0))
    (hsp : ∀ c ∈ spongeCalls p (fiber.flatMap gfBytes ++ leafAddr 0 q) 0x1A, c ∈ (B.run p pinv).2)
    (hnp : IsNodePath p db 0 (d0 r - r.folds.headD 0) root (B.run p pinv).2 q
      (@hashLeafGf (Permutation.of p) (.turboShake db) 0 q fiber))
    (n : Nat)
    (htop : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = root → birth (B.run p pinv).2 u < n) :
    ∀ j < fiberWidth r, extract0 db r ((B.run p pinv).2.take n) root (q * fiberWidth r + j) = fiber.getD j zero := by
  obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ := hnp
  have hqshift : q >>> (d0 r - r.folds.headD 0) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hq
  obtain ⟨hdesc, hleafTop⟩ := descend_of_nodePath db p pinv B hleft hright hnobad hdb
    (d0 r - r.folds.headD 0) 0 q df hdflen hqshift hdfstep n (hdfh ▸ htop)
  rw [hdfh, hdf0] at hdesc
  rw [hdf0] at hleafTop
  have hlp := leafPayload_of_sponge db p pinv B hleft hright hnobad hdb r q fiber hflen hsp n hleafTop
  intro j hj
  have hpos : 0 < fiberWidth r := Nat.two_pow_pos _
  have hdiv : (q * fiberWidth r + j) / fiberWidth r = q := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (q * fiberWidth r + j) % fiberWidth r = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold extract0
  simp only [hdiv, hmod, hdesc, hlp]

private theorem extractStage_eq_of_path {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false) (hdb : db ≤ 48)
    (r : Row) (s : Nat) (root : Bytes) (q : Nat) (fiber : List E)
    (hflen : fiber.length = stageWidth r s) (hq : q < 2 ^ stageHeight r s)
    (hsp : ∀ c ∈ spongeCalls p (extsBytes fiber ++ leafAddr s q) 0x1A, c ∈ (B.run p pinv).2)
    (hnp : IsNodePath p db s (stageHeight r s) root (B.run p pinv).2 q
      (@hashLeafExt (Permutation.of p) (.turboShake db) s q fiber))
    (n : Nat)
    (htop : ∀ u (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u),
      ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
      (output (p u)).take db = root → birth (B.run p pinv).2 u < n) :
    ∀ j < stageWidth r s,
      extractStage db r s ((B.run p pinv).2.take n) root (q * stageWidth r s + j) = fiber.getD j zero := by
  obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ := hnp
  have hqshift : q >>> stageHeight r s = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hq
  obtain ⟨hdesc, hleafTop⟩ := descend_of_nodePath db p pinv B hleft hright hnobad hdb
    (stageHeight r s) 0 q df hdflen hqshift hdfstep n (hdfh ▸ htop)
  rw [hdfh, hdf0] at hdesc
  rw [hdf0] at hleafTop
  have hlp := leafPayloadExt_of_sponge db p pinv B hleft hright hnobad hdb r s q fiber hflen hsp n hleafTop
  intro j hj
  have hpos : 0 < stageWidth r s := Nat.two_pow_pos _
  have hdiv : (q * stageWidth r s + j) / stageWidth r s = q := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (q * stageWidth r s + j) % stageWidth r s = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold extractStage
  simp only [hdiv, hmod, hdesc, hlp]

private theorem q_lt_of_rootFromOpening [H : Permutation] (db tree h : Nat)
    (leaves : List (Nat × Bytes)) (sibs : List Bytes) (rt : Bytes)
    (hpos : 0 < h) (hrt : rootFromOpening (.turboShake db) tree h leaves sibs = some rt)
    (q : Nat) (d : Bytes) (hq : (q, d) ∈ leaves) : q < 2 ^ h := by
  unfold rootFromOpening at hrt
  split at hrt; · cases hrt
  rename_i h1
  split at hrt; · omega
  split at hrt; · cases hrt
  rename_i h64
  have hinc : increasing (leaves.map Prod.fst) = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1
    exact Decidable.byContradiction (fun hn => h1.2 (Bool.eq_false_iff.mpr hn))
  have hne : leaves ≠ [] := by intro h; rw [h] at hq; cases hq
  have aux : ∀ (xs : List (Nat × Bytes)) (hne' : xs ≠ []),
      increasing (xs.map Prod.fst) = true → ∀ x ∈ xs, x.1 ≤ (xs.getLast hne').1 := by
    intro xs
    induction xs with
    | nil => intro hne'; exact absurd rfl hne'
    | cons a xs ih =>
      cases xs with
      | nil => intro _ _ x hx; rcases List.mem_singleton.mp hx with rfl; exact Nat.le_refl _
      | cons b xs =>
        intro _ hi x hx
        simp only [List.getLast_cons (List.cons_ne_nil b xs)]
        rcases List.mem_cons.mp hx with rfl | hx
        · have := increasing_lt_head hi
          have := ih (List.cons_ne_nil b xs) (increasing_tail hi) b List.mem_cons_self
          omega
        · exact ih (List.cons_ne_nil b xs) (increasing_tail hi) x hx
  have hqle := aux leaves hne hinc (q, d) hq
  have hgl := List.getLast?_eq_some_getLast hne
  have hnot : ¬ (64 ≤ h ∨ ((leaves.getLast?.map (·.1)).getD 0) >>> h ≠ 0) := h64
  have hsh : (leaves.getLast hne).1 >>> h = 0 := by
    have h2 : ¬ ((leaves.getLast?.map (·.1)).getD 0) >>> h ≠ 0 := fun x => hnot (.inr x)
    simpa [hgl] using h2
  rw [Nat.shiftRight_eq_div_pow] at hsh
  have hlt : (leaves.getLast hne).1 < 2 ^ h := by
    apply Classical.byContradiction; intro hge
    have : 1 ≤ (leaves.getLast hne).1 / 2 ^ h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).mpr (by omega)
    omega
  omega

private theorem merkleGo_stagesAre (r : Row) (hr : r.shapeOk = true)
    (db : Nat) (hdb : db ≤ 48) (p pinv : S → S) (B : Strategy Output)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    (pf : Proof) (hsibAll : ∀ op ∈ pf.openings, ∀ s ∈ op.sibs, s.length = db)
    (stages : List (List Nat × List E)) (o : Output)
    (hsub : ∀ x, x ∈ ((merkleGoStrat db pf r.folds.tail 1 (d0 r - r.folds.headD 0) stages (.done o)).run p pinv).2 →
      x ∈ (B.run p pinv).2)
    (hlen : stages.length = r.folds.tail.length)
    (hsize : ∀ idx (hidx : idx < r.folds.tail.length),
      (stages[idx]'(by omega)).2.length = (stages[idx]'(by omega)).1.length * 2 ^ (r.folds.tail[idx]'hidx))
    (hmg : @merkleGo (Permutation.of p) (.turboShake db) pf r.folds.tail 1 (d0 r - r.folds.headD 0) stages = .ok ()) :
    StagesAre (extractOracles db r (B.run p pinv).2 pf.roots) r.folds.tail 1 stages := by
  have hsf := shape_facts r hr
  have hr' := hr
  unfold Row.shapeOk at hr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hr'
  have hfolds_ne : r.folds ≠ [] := hr'.1.1.1.1.1.2
  have htake_tail : ∀ idx, idx < r.folds.tail.length →
      (r.folds.take (1 + idx + 1)).sum = r.folds.headD 0 + (r.folds.tail.take (idx + 1)).sum := by
    intro idx _
    cases hf : r.folds with
    | nil => exact absurd hf hfolds_ne
    | cons a l =>
      simp only [List.headD_cons, List.tail_cons, show 1 + idx + 1 = (idx + 1) + 1 by omega,
        List.take_succ_cons, List.sum_cons]
  have hpos_all : ∀ t, 1 ≤ t → t < 1 + r.folds.tail.length →
      0 < (d0 r - r.folds.headD 0) - (r.folds.tail.take (t - 1 + 1)).sum := by
    intro t ht1 ht2
    have hidx : t - 1 < r.folds.tail.length := by omega
    have hsum := htake_tail (t - 1) hidx
    rw [show 1 + (t - 1) + 1 = t + 1 by omega] at hsum
    have hle : (r.folds.take (t + 1)).sum ≤ r.folds.sum := by
      have := List.take_append_drop (t + 1) r.folds
      have hss : (r.folds.take (t + 1)).sum + (r.folds.drop (t + 1)).sum = r.folds.sum := by
        rw [← List.sum_append, this]
      omega
    have hd0 : d0 r = wordVars r + r.logInvRate := rfl
    omega
  have hpaths := merkleGoStrat_paths p pinv db hdb pf hsibAll r.folds.tail 1 (d0 r - r.folds.headD 0)
    stages (.done o) hpos_all hmg hlen
  -- Induct over suffix `idx` from `0` to `r.folds.tail.length`
  suffices aux : ∀ (ks : List Nat) (sts : List (List Nat × List E)) (off : Nat),
      ks = r.folds.tail.drop off → sts = stages.drop off →
      @merkleGo (Permutation.of p) (.turboShake db) pf ks (1 + off)
        (d0 r - (r.folds.take (1 + off)).sum) sts = .ok () →
      StagesAre (extractOracles db r (B.run p pinv).2 pf.roots) ks (1 + off) sts by
    have htake1 : (r.folds.take 1).sum = r.folds.headD 0 := by
      cases hf : r.folds with
      | nil => exact absurd hf hfolds_ne
      | cons a l => simp
    exact aux r.folds.tail stages 0 rfl rfl (by rw [htake1]; exact hmg)
  intro ks
  induction ks with
  | nil => intro sts off _ _ _; cases sts <;> trivial
  | cons k ks ih =>
    intro sts off hks hsts hmg'
    cases sts with
    | nil =>
      have : (r.folds.tail.drop off).length = (stages.drop off).length := by rw [List.length_drop, List.length_drop, hlen]
      rw [← hks, ← hsts] at this; simp at this
    | cons st rest =>
      obtain ⟨qs, fibers⟩ := st
      have hoff : off < r.folds.tail.length := by
        have : 0 < (r.folds.tail.drop off).length := by rw [← hks]; simp
        rw [List.length_drop] at this; omega
      have hk_eq : k = r.folds.tail[off]'hoff := by
        have := congrArg List.head? hks
        rw [List.head?_drop, List.getElem?_eq_getElem hoff] at this
        exact Option.some.inj this
      have hst_eq : (qs, fibers) = stages[off]'(by omega) := by
        have := congrArg List.head? hsts
        rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hk_fold : r.folds.getD (1 + off) 0 = k := by
        cases hf : r.folds with
        | nil => exact absurd hf hfolds_ne
        | cons a l =>
          simp only [List.tail_cons, hf] at hoff hk_eq
          rw [List.getD_eq_getElem?_getD, show 1 + off = off + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hoff, Option.getD_some, hk_eq]
      have hht_eq : stageHeight r (1 + off) = (d0 r - r.folds.headD 0) - (r.folds.tail.take (off + 1)).sum := by
        unfold stageHeight
        rw [htake_tail off hoff]
        omega
      have hht_step : d0 r - (r.folds.take (1 + off)).sum - k = stageHeight r (1 + off) := by
        unfold stageHeight
        have hlt_f : 1 + off < r.folds.length := by
          cases hf : r.folds with
          | nil => exact absurd hf hfolds_ne
          | cons a l => simp only [List.tail_cons, hf] at hoff; simp; omega
        have htake_succ : (r.folds.take (1 + off + 1)).sum = (r.folds.take (1 + off)).sum + k := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt_f, Option.toList_some, List.sum_append, List.sum_singleton]
          have : r.folds[1 + off]'hlt_f = k := by
            rw [← hk_fold, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_f, Option.getD_some]
          rw [this]
        rw [htake_succ]; omega
      simp only [merkleGo] at hmg'
      split at hmg'; · cases hmg'
      rename_i hrt_ok
      have hrt : @rootFromOpening (Permutation.of p) (.turboShake db) (1 + off) (stageHeight r (1 + off))
          ((qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) =>
            (q, @hashLeafExt (Permutation.of p) (.turboShake db) (1 + off) q f))
          (pf.openings.getD (1 + off) default).sibs = some (pf.roots.getD off []) := by
        rw [← hht_step]; simpa using hrt_ok
      have hpos_s : 0 < stageHeight r (1 + off) := by
        rw [hht_eq]; simpa only [Nat.add_sub_cancel_left] using hpos_all (1 + off) (by omega) (by omega)
      have hfibLen : fibers.length = qs.length * 2 ^ k := by
        have := hsize off hoff
        rw [← hst_eq, ← hk_eq] at this
        exact this
      have hfibEq : fibers = (qs.flatMap (block k)).map (extractOracles db r (B.run p pinv).2 pf.roots (1 + off)) := by
        refine chunks_exact_flatMap (2 ^ k) (Nat.two_pow_pos k) qs fibers _ hfibLen ?_
        intro q fib hqf
        have hfl : fib.length = 2 ^ k := by
          have hmem_ch := (List.of_mem_zip hqf).2
          have hch_exact : ∀ (n : Nat) (xs : List E), xs.length = n * 2 ^ k → ∀ f ∈ chunks (2 ^ k) xs, f.length = 2 ^ k := by
            intro n
            induction n with
            | zero =>
              intro xs hxl f hf
              have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hxl)
              subst this; cases hf
            | succ n ihn =>
              intro xs hxl f hf
              have hne : xs ≠ [] := by
                intro h; rw [h, List.length_nil, Nat.succ_mul] at hxl
                have := Nat.two_pow_pos k; omega
              rw [chunks_cons_eq (2 ^ k) (Nat.two_pow_pos k) xs hne, List.mem_cons] at hf
              rcases hf with rfl | hf
              · rw [List.length_take]; simp [Nat.succ_mul] at hxl; omega
              · exact ihn (xs.drop (2 ^ k)) (by rw [List.length_drop, hxl, Nat.succ_mul]; omega) f hf
          exact hch_exact qs.length fibers hfibLen fib hmem_ch
        have hp_off := hpaths off hoff q fib (by rw [← hk_eq, ← hst_eq]; exact hqf)
        obtain ⟨hsp, hnp⟩ := hp_off
        have hspB : ∀ c ∈ spongeCalls p (extsBytes fib ++ leafAddr (1 + off) q) 0x1A, c ∈ (B.run p pinv).2 :=
          fun c hc => hsub c (hsp c hc)
        have hnpB : IsNodePath p db (1 + off) (stageHeight r (1 + off)) (pf.roots.getD off [])
            (B.run p pinv).2 q (@hashLeafExt (Permutation.of p) (.turboShake db) (1 + off) q fib) := by
          rw [hht_eq]
          obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ := hnp
          exact ⟨df, hdf0, by simpa using hdfh, hdflen, fun lvl hlvl => by
            obtain ⟨a, b, ha, hb, hm, hdg, hch⟩ := hdfstep lvl hlvl
            exact ⟨a, b, ha, hb, hsub _ hm, hdg, hch⟩⟩
        have hqlt : q < 2 ^ stageHeight r (1 + off) :=
          @q_lt_of_rootFromOpening (Permutation.of p) db (1 + off) (stageHeight r (1 + off)) _ _ _
            hpos_s hrt q _ (List.mem_map.mpr ⟨(q, fib), hqf, rfl⟩)
        have hsw : stageWidth r (1 + off) = 2 ^ k := by unfold stageWidth; rw [hk_fold]
        have htake_full : (B.run p pinv).2.take (B.run p pinv).2.length = (B.run p pinv).2 := List.take_length
        have hex := extractStage_eq_of_path db p pinv B hleft hright hnobad hdb r (1 + off)
          (pf.roots.getD off []) q fib (by rw [hsw]; exact hfl) hqlt hspB hnpB (B.run p pinv).2.length
          (fun u hu _ _ => birth_lt hu)
        rw [htake_full] at hex
        refine ⟨hfl, fun j hj => ?_⟩
        have h1 : extractOracles db r (B.run p pinv).2 pf.roots (1 + off) (q * 2 ^ k + j) =
            extractStage db r (1 + off) (B.run p pinv).2 (pf.roots.getD off []) (q * 2 ^ k + j) := by
          have hstage : 0 < 1 + off ∧ 1 + off < r.folds.length := by
            rw [List.length_tail] at hoff
            omega
          unfold extractOracles
          rw [ite_eq_left hstage, Nat.add_sub_cancel_left]
        rw [h1, ← hsw]
        rw [hex j (by rw [hsw]; exact hj)]
        simp only [List.getD_eq_getElem?_getD, Option.getD_some, List.getElem?_eq_getElem (show j < fib.length by omega)]
      refine ⟨hfibEq, ?_⟩
      have hks_next : ks = r.folds.tail.drop (off + 1) := by
        rw [List.drop_eq_getElem_cons hoff] at hks
        exact (List.cons.inj hks).2
      have hsts_next : rest = stages.drop (off + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)] at hsts
        exact (List.cons.inj hsts).2
      have hht_next : d0 r - (r.folds.take (1 + off)).sum - k = d0 r - (r.folds.take (1 + (off + 1))).sum := by
        rw [hht_step]; unfold stageHeight; rw [show 1 + (off + 1) = 1 + off + 1 by omega]
      rw [show 1 + off + 1 = 1 + (off + 1) by omega, hht_next] at hmg'
      exact ih rest (off + 1) hks_next hsts_next hmg'

/-- **Main Merkle binding theorem:** under `r.shapeOk = true`, `WellFormedProof r o`, `Accepts p r o`,
`badAfter db p pinv C A = false`, and assuming `(C o).run`'s log contains the log of `merkleCont r o c`
(supplied by `Schedule.continuation_run`), `BindsTo` holds with stage-0 `extract0` on `A`'s log
and later stages `extractOracles` on the combined log `(finish C A).run`. -/
theorem merkle_binds_of_no_bad (r : Row) (hr : r.shapeOk = true)
    (p pinv : S → S) (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (A : Strategy Output) (C : Continuation)
    (hnobad : badAfter r.target.digestBytes p pinv C A = false)
    (hacc : Accepts p r (A.run p pinv).1)
    (hwf : WellFormedProof r (A.run p pinv).1)
    (hmerkle_sub :
      let o := (A.run p pinv).1
      let c := coinsBoundP p (.turboShake r.target.digestBytes) r o.pf
        (@stmtTranscript (Permutation.of p) r o)
      ∀ e ∈ (merkleCont r o c).run p pinv |>.2, e ∈ ((finish C A).run p pinv).2) :
    let o := (A.run p pinv).1
    let c := coinsBoundP p (.turboShake r.target.digestBytes) r o.pf
      (@stmtTranscript (Permutation.of p) r o)
    BindsTo r o.pf (extracted r A p pinv)
      (extractOracles r.target.digestBytes r ((finish C A).run p pinv).2 o.pf.roots)
      (c.rs.take (totalFolds r)) c.qIdx := by
  letI := Permutation.of p
  let db := r.target.digestBytes
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  let o := (A.run p pinv).1
  let c := coinsBoundP p (.turboShake db) r o.pf (@stmtTranscript (Permutation.of p) r o)
  obtain ⟨hfull, _⟩ := hit_badTest_of_badAfter db p pinv C A hnobad
  have hvb := (verifyBound_ok_iff (.turboShake db) r o.root o.claims o.pf (stmtTranscript r o)).mp hacc
  obtain ⟨_, hsh, _, _, _, _, _, hqp⟩ := hvb
  have hsf := shape_facts r hr
  have hrs_len : c.rs.length = wordVars r :=
    (length_coinsBound_rs (.turboShake db) r o.pf (stmtTranscript r o)).trans hsf.1
  have hqIdx_len : c.qIdx.length = r.queries := by
    have hsq : ∀ (b n : Nat) (t : Transcript), (sampleQueries b n t).1.length = n := by
      intro b n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro t; simp only [sampleQueries]; exact congrArg (· + 1) (ih _)
    unfold c coinsBoundP coinsBound coinsFrom
    dsimp only
    exact hsq _ _ _
  unfold queryPhase at hqp
  dsimp only at hqp
  split at hqp; · cases hqp
  rename_i hg1
  split at hqp; · cases hqp
  rename_i hg2
  split at hqp; · cases hqp
  rename_i stages lastQ lastFolds hreb
  split at hqp; · cases hqp
  rename_i hrt0_ok
  split at hqp; · cases hqp
  rename_i hmg
  have hguard_false : (c.qIdx.length > r.queries || o.pf.openings.length != r.folds.length ||
      (c.rs.take (totalFolds r)).length != totalFolds r ||
      (o.pf.openings.headD default).base.length !=
        (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).length * 2 ^ r.folds.headD 0 ||
      !(o.pf.openings.headD default).ext.isEmpty) = false := by
    have h1 : (o.pf.openings.length != r.folds.length ||
        (c.rs.take (totalFolds r)).length != totalFolds r) = false := Bool.eq_false_iff.mpr hg1
    have h2 : ((o.pf.openings.headD default).base.length !=
        (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).length * 2 ^ r.folds.headD 0 ||
        !(o.pf.openings.headD default).ext.isEmpty) = false := Bool.eq_false_iff.mpr hg2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2 ⊢
    exact ⟨⟨⟨⟨by omega, h1.1⟩, h1.2⟩, h2.1⟩, h2.2⟩
  let qs := dedupSorted (c.qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := o.pf.openings.headD default
  let base := chunks (2 ^ f0) op0.base
  let items0 := (qs.zip base).map fun (q, f) => (q, f.flatMap gfBytes)
  obtain ⟨emL0, hemL0, hL0mem⟩ := leavesStrat_run p pinv 0 db (by omega) items0
    (fun leaves0 => rootFromOpeningStrat 0 (d0 r - f0) db leaves0 op0.sibs fun _ =>
      merkleGoStrat db o.pf r.folds.tail 1 (d0 r - f0) stages (.done o))
  have hleaves0_eq : (items0.map fun it => (it.1, @hashLeaf (Permutation.of p) (.turboShake db) 0 it.1 it.2)) =
      (qs.zip base).map fun (q, f) => (q, @hashLeafGf (Permutation.of p) (.turboShake db) 0 q f) := by
    simp [items0, List.map_map, Function.comp_def, hashLeafGf]
  have hleaves0_len : ∀ nd ∈ items0.map (fun it =>
      (it.1, @hashLeaf (Permutation.of p) (.turboShake db) 0 it.1 it.2)), nd.2.length = db := by
    intro nd hnd
    obtain ⟨it, _, rfl⟩ := List.mem_map.mp hnd
    show (spongeWith p _ 0x1A db).length = db
    rw [spongeWith_eq p _ 0x1A db (by omega), List.length_take, length_output]; omega
  have hsibs0 : ∀ sb ∈ op0.sibs, sb.length = db := by
    unfold op0
    cases ho : o.pf.openings with
    | nil => intro sb hsb; cases hsb
    | cons op _ => exact hwf.2 op (by rw [ho]; exact List.mem_cons_self)
  obtain ⟨emR0, hemR0, hR0path⟩ := rootFromOpeningStrat_run p pinv 0 (d0 r - f0) db hdb _ op0.sibs
    hleaves0_len hsibs0 (fun _ => merkleGoStrat db o.pf r.folds.tail 1 (d0 r - f0) stages (.done o))
  have hmerkle_eq : (merkleCont r o c).run p pinv =
      ((merkleGoStrat db o.pf r.folds.tail 1 (d0 r - f0) stages (.done o)).run p pinv |>.1,
        emL0 ++ emR0 ++ ((merkleGoStrat db o.pf r.folds.tail 1 (d0 r - f0) stages (.done o)).run p pinv).2) := by
    unfold merkleCont
    dsimp only
    rw [ite_eq_right (by rw [hguard_false]; decide)]
    rw [hreb]
    dsimp only
    rw [hemL0, hemR0, List.append_assoc]
  have hrt0 : @rootFromOpening (Permutation.of p) (.turboShake db) 0 (d0 r - f0)
      ((qs.zip base).map fun (q, f) => (q, @hashLeafGf (Permutation.of p) (.turboShake db) 0 q f))
      op0.sibs = some o.root := by
    simpa [qs, f0, op0, base] using hrt0_ok
  have hpos0 : 0 < d0 r - f0 := by
    have hd0 : d0 r = wordVars r + r.logInvRate := rfl
    have hf0le : f0 ≤ r.folds.sum := by
      cases hf : r.folds with
      | nil => simp [f0, hf]
      | cons a l => simp [f0, hf]
    have hr' := hr; unfold Row.shapeOk at hr'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
    omega
  have hbase_len : op0.base.length = qs.length * 2 ^ f0 := by
    simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hg2
    exact Classical.byContradiction hg2.1
  have hLA_take : ((finish C A).run p pinv).2.take (A.run p pinv).2.length = (A.run p pinv).2 := by
    rw [finish_run]; dsimp only; exact List.take_left
  constructor
  · -- Stage 0: `op0.base = (qs.flatMap (block f0)).map (extracted r A p pinv)`
    refine chunks_exact_flatMap (2 ^ f0) (Nat.two_pow_pos f0) qs op0.base (extracted r A p pinv) hbase_len ?_
    intro q fib hqf
    have hfl : fib.length = 2 ^ f0 := by
      have hmem_ch := (List.of_mem_zip hqf).2
      have hch_exact : ∀ (n : Nat) (xs : List GF2_64), xs.length = n * 2 ^ f0 →
          ∀ f ∈ chunks (2 ^ f0) xs, f.length = 2 ^ f0 := by
        intro n
        induction n with
        | zero =>
          intro xs hxl f hf
          have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hxl)
          subst this; cases hf
        | succ n ihn =>
          intro xs hxl f hf
          have hne : xs ≠ [] := by
            intro h; rw [h, List.length_nil, Nat.succ_mul] at hxl
            have := Nat.two_pow_pos f0; omega
          rw [chunks_cons_eq (2 ^ f0) (Nat.two_pow_pos f0) xs hne, List.mem_cons] at hf
          rcases hf with rfl | hf
          · rw [List.length_take]; simp [Nat.succ_mul] at hxl; omega
          · exact ihn (xs.drop (2 ^ f0)) (by rw [List.length_drop, hxl, Nat.succ_mul]; omega) f hf
      exact hch_exact qs.length op0.base hbase_len fib hmem_ch
    have hspB : ∀ e ∈ spongeCalls p (fib.flatMap gfBytes ++ leafAddr 0 q) 0x1A,
        e ∈ ((finish C A).run p pinv).2 := fun e he => by
      apply hmerkle_sub
      rw [hmerkle_eq]
      exact List.mem_append_left _ (List.mem_append_left _
        (hL0mem (q, fib.flatMap gfBytes) (List.mem_map.mpr ⟨(q, fib), hqf, rfl⟩) e he))
    have hmemL0 : (q, @hashLeafGf (Permutation.of p) (.turboShake db) 0 q fib) ∈
        items0.map (fun it => (it.1, @hashLeaf (Permutation.of p) (.turboShake db) 0 it.1 it.2)) := by
      rw [hleaves0_eq]; exact List.mem_map.mpr ⟨(q, fib), hqf, rfl⟩
    obtain ⟨df, hdf0, hdfh, hdflen, hdfstep⟩ :=
      hR0path hpos0 o.root (by rw [hleaves0_eq]; exact hrt0) q _ hmemL0
    have hnpB : IsNodePath p db 0 (d0 r - f0) o.root ((finish C A).run p pinv).2 q
        (@hashLeafGf (Permutation.of p) (.turboShake db) 0 q fib) :=
      ⟨df, hdf0, hdfh, hdflen, fun lvl hlvl => by
        obtain ⟨a, b, ha, hb, hm, hdg, hch⟩ := hdfstep lvl hlvl
        exact ⟨a, b, ha, hb, hmerkle_sub _ (by rw [hmerkle_eq]; exact List.mem_append_left _ (List.mem_append_right _ hm)), hdg, hch⟩⟩
    have hqlt : q < 2 ^ (d0 r - f0) :=
      @q_lt_of_rootFromOpening (Permutation.of p) db 0 (d0 r - f0) _ _ _ hpos0 hrt0 q _
        (List.mem_map.mpr ⟨(q, fib), hqf, rfl⟩)
    have hroot_in_A : ∀ u (hu : ∃ e ∈ ((finish C A).run p pinv).2, e.1 = u),
        ((steps p pinv (finish C A))[birth ((finish C A).run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false →
        (output (p u)).take db = o.root → birth ((finish C A).run p pinv).2 u < (A.run p pinv).2.length :=
      fun u hu hufwd hrt => root_born_in_A db p pinv hleft hright C A hnobad hu hufwd hrt
    have hex := extract0_eq_of_path db p pinv (finish C A) hleft hright hfull hdb r o.root q fib
      hfl hqlt hspB hnpB (A.run p pinv).2.length hroot_in_A
    rw [hLA_take] at hex
    refine ⟨hfl, fun j hj => ?_⟩
    exact (hex j hj).trans (by simp only [List.getD_eq_getElem?_getD,
      Option.getD_some, List.getElem?_eq_getElem (show j < fib.length by rw [hfl]; exact hj)])
  · -- Later stages `1 .. r.folds.length - 1`: `StagesAre`
    intro stages' lastQ' lastFolds' hreb'
    have hsame : stages' = stages := by
      have : (Except.ok (stages', lastQ', lastFolds') : Except Err _) = .ok (stages, lastQ, lastFolds) :=
        hreb'.symm.trans hreb
      exact (Prod.mk.inj (Except.ok.inj this)).1
    subst stages'
    obtain ⟨hstLen, hstBnd⟩ := rebuildGo_stages_bound _ _ _ _ _ _ _ _ stages lastQ lastFolds hreb
    exact merkleGo_stagesAre r hr db hdb p pinv (finish C A) hleft hright hfull o.pf hwf.2 stages o
      (fun e he => hmerkle_sub _ (by rw [hmerkle_eq]; exact List.mem_append_right _ he))
      hstLen (fun idx hidx => (hstBnd idx hidx).2) hmg

#assert_std_axioms spongeStrat_within spongeStrat_run leavesStrat_within leavesStrat_run
  hashNodeStrat_within hashNodeStrat_run climbOneStrat_within climbStrat_within climbAllStrat_within
  rootFromOpeningStrat_within climbOneStrat_run climbStrat_run climbAllStrat_run
  rootFromOpeningStrat_run merkleCont_within extOf_extBytes chunks_extsBytes merkleGoStrat_paths
  descend_of_nodePath sponge_chainBack_prefix leafPayload_of_sponge leafPayloadExt_of_sponge
  chainBack_prefix_eq descend_prefix_eq leafPayload_prefix_eq leafPayloadExt_prefix_eq
  extract0_prefix_eq extractStage_prefix_eq merkle_binds_of_no_bad
end Dsig.Spine.OpeningFs.Query.Unrecovered
