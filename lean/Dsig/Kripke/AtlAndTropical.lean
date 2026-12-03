import Dsig.Piop.Core

/-! Local witnesses for adversarial reachability and min-plus optimality. The
opponent's move table and the weighted graph are part of the public frame. -/
namespace Dsig.Kripke
open Dsig.Piop
set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

structure Game (W A : Type) where
  degree : W → A → Nat
  live : ∀ w a, 0 < degree w a
  step : (w : W) → (a : A) → Fin (degree w a) → W
  target : W → Bool

variable {W A : Type}

structure AtlCert (g : Game W A) where
  region : List W
  move : W → A
  rank : W → Fin (2^32)
  replies : (w : W) → List (Fin (g.degree w (move w)))
  bits : (w : W) → Fin (g.degree w (move w)) → List Fp61

/-- An omitted ordinal would make d+1 distinct elements inhabit Fin d. -/
theorem replies_complete {d : Nat} {l : List (Fin d)}
    (size : l.length = d) (sorted : l.Pairwise (fun a b => a.val < b.val)) (i : Fin d) : i ∈ l := by
  apply Decidable.byContradiction
  intro absent
  have nd : (i :: l).Nodup := List.nodup_cons.mpr
    ⟨absent, sorted.imp (fun h he => Nat.ne_of_lt h (congrArg Fin.val he))⟩
  have bound := nodup_sublist_len_le _ (List.finRange d) nd (fun x _ => List.mem_finRange x)
  simp only [List.length_cons, List.length_finRange, size] at bound
  omega

private def checkReply [DecidableEq W] (g : Game W A) (c : AtlCert g) (w : W)
    (i : Fin (g.degree w (c.move w))) : Bool :=
  let u := g.step w (c.move w) i
  decide (u ∈ c.region) && checkBeforeBound ⟨c.rank u, c.rank w, 32⟩ (c.bits w i)

def checkAtlReachCert [DecidableEq W] (g : Game W A) (start : W) (c : AtlCert g) : Bool :=
  decide (start ∈ c.region) && c.region.all fun w =>
    g.target w || (decide ((c.replies w).length = g.degree w (c.move w)) &&
      decide ((c.replies w).Pairwise (fun a b => a.val < b.val)) && (c.replies w).all (checkReply g c w))

abbrev Opponent (g : Game W A) := Nat → (w : W) → (a : A) → Fin (g.degree w a)

/-- Position after n rounds against a time- and position-dependent opponent. -/
def play (g : Game W A) (move : W → A) (σ : Opponent g) (w : W) : Nat → W
  | 0 => w
  | n+1 => play g move (fun t => σ (t+1)) (g.step w (move w) (σ 0 w (move w))) n

theorem atlReachCert_sound [DecidableEq W] {g : Game W A} {c : AtlCert g} {start : W}
    (h : checkAtlReachCert g start c = true) :
    ∃ strategy : W → A, ∀ σ : Opponent g, ∃ t ≤ (c.rank start).val,
      g.target (play g strategy σ start t) = true := by
  obtain ⟨initial,rows⟩ := Bool.and_eq_true_iff.mp h
  have descent {w} (hw : w ∈ c.region) (ht : g.target w = false) (i : Fin (g.degree w (c.move w))) :
      let u := g.step w (c.move w) i
      u ∈ c.region ∧ (c.rank u).val < (c.rank w).val := by
    have row := List.all_eq_true.mp rows w hw
    simp only [ht, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at row
    have hi := replies_complete row.1.1 row.1.2 i
    obtain ⟨mem,bits⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp row.2 i hi)
    exact ⟨of_decide_eq_true mem, checkBeforeBound_sound bits⟩
  have wins (fuel : Nat) (w : W) (hw : w ∈ c.region) (bound : (c.rank w).val ≤ fuel)
      (σ : Opponent g) : ∃ t ≤ fuel, g.target (play g c.move σ w t) = true := by
    induction fuel generalizing w σ with
    | zero =>
      cases ht : g.target w with
      | true => exact ⟨0,Nat.le_refl _,ht⟩
      | false =>
        have lt := (descent hw ht (σ 0 w (c.move w))).2
        omega
    | succ fuel ih =>
      cases ht : g.target w with
      | true => exact ⟨0,Nat.zero_le _,ht⟩
      | false =>
        obtain ⟨mem,lt⟩ := descent hw ht (σ 0 w (c.move w))
        obtain ⟨t,le,hit⟩ := ih _ mem (by omega) (fun t => σ (t+1))
        exact ⟨t+1, by omega, hit⟩
  exact ⟨c.move,wins _ _ (of_decide_eq_true initial) (Nat.le_refl _)⟩

private def escapeGame : Game Bool Unit where
  degree := fun _ _ => 2
  live := fun _ _ => by decide
  step := fun _ _ i => i.val == 0
  target := id

private def escapeCert (moves : List (Fin 2)) : AtlCert escapeGame where
  region := [false,true]
  move := fun _ => ()
  rank := fun w => if w then 0 else 1
  replies := fun _ => moves
  bits := fun _ _ => compileBeforeBits 32 0

theorem falsifier_atl_omitted_opponent_escape_rejected :
    ((escapeCert [0]).replies false).all (checkReply escapeGame (escapeCert [0]) false) = true ∧
    checkAtlReachCert escapeGame false (escapeCert [0]) = false := by decide

theorem falsifier_atl_cycle_stall_rejected :
    escapeGame.step false () (1 : Fin 2) = false ∧
    checkAtlReachCert escapeGame false (escapeCert [0,1]) = false := by decide

/-- Preserving the claimed length by repeating the safe reply also fails. -/
theorem falsifier_atl_duplicate_masks_escape :
    ((escapeCert [0,0]).replies false).length = 2 ∧
    checkAtlReachCert escapeGame false (escapeCert [0,0]) = false := by decide

private def choiceGame : Game Bool Bool where
  degree := fun _ _ => 2
  live := fun _ _ => by decide
  step := fun _ move i => move || i.val == 0
  target := id

theorem forcing_move_accepts :
    let cert : AtlCert choiceGame := {
      region := [false,true], move := fun _ => true,
      rank := fun w => if w then 0 else 1, replies := fun _ => ([0,1] : List (Fin 2)),
      bits := fun _ _ => compileBeforeBits 32 0 }
    checkAtlReachCert choiceGame false cert = true ∧
      checkAtlReachCert choiceGame false { cert with move := fun _ => false } = false := by decide

/-! ## Min-plus potentials

An edge index addresses the public array in constant time. A path witness
lists at most |E| indices, so the checker uses one potential comparison per
edge and at most |E| path steps. The lower bound covers walks of every length,
including walks that revisit vertices. Weights may be negative. -/

namespace Tropical

/-- Extended integers. The empty alternative has cost infinity. -/
abbrev Cost := Option Int

def best : Cost → Cost → Cost
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def extend : Cost → Cost → Cost
  | none, _ => none
  | some a, b => b.map (a + ·)

theorem best_assoc (a b c : Cost) : best (best a b) c = best a (best b c) := by
  cases a <;> cases b <;> cases c <;> simp [best, Int.min_assoc]

theorem best_comm (a b : Cost) : best a b = best b a := by
  cases a <;> cases b <;> simp [best, Int.min_comm]

theorem best_idem (a : Cost) : best a a = a := by
  cases a <;> simp [best]

theorem best_zero (a : Cost) : best none a = a := rfl

theorem extend_assoc (a b c : Cost) : extend (extend a b) c = extend a (extend b c) := by
  cases a <;> cases b <;> cases c <;> simp [extend, Int.add_assoc]

theorem extend_comm (a b : Cost) : extend a b = extend b a := by
  cases a <;> cases b <;> simp [extend, Int.add_comm]

theorem extend_one (a : Cost) : extend (some 0) a = a := by cases a <;> simp [extend]

theorem extend_zero (a : Cost) : extend none a = none := rfl

theorem extend_best (a b c : Cost) :
    extend a (best b c) = best (extend a b) (extend a c) := by
  cases a <;> cases b <;> cases c <;> simp [extend, best, Int.min_add_left]

end Tropical

structure Edge (W : Type) where
  src : W
  dst : W
  weight : Int
  deriving Repr

abbrev Graph (W : Type) := Array (Edge W)

inductive Walk (g : Graph W) : W → W → Int → Prop where
  | nil (w : W) : Walk g w w 0
  | cons (i : Fin g.size) {goal cost} : Walk g g[i].dst goal cost →
      Walk g g[i].src goal (g[i].weight + cost)

structure DualCert (g : Graph W) where
  potential : W → Int
  path : List (Fin g.size)

def pathCost [DecidableEq W] (g : Graph W) (src dst : W) : List (Fin g.size) → Option Int
  | [] => if src = dst then some 0 else none
  | i :: is => if src = g[i].src then Tropical.extend (some g[i].weight) (pathCost g g[i].dst dst is)
      else none

def checkTropicalDualCert [DecidableEq W] (g : Graph W) (src goal : W) (c : DualCert g) :=
  decide (c.potential src = 0) && decide (c.path.length ≤ g.size) &&
    g.toList.all (fun e => decide (c.potential e.dst ≤ c.potential e.src + e.weight)) &&
    decide (pathCost g src goal c.path = some (c.potential goal))

private theorem pathCost_sound [DecidableEq W] {g : Graph W} {s t : W}
    (p : List (Fin g.size)) {k : Int} (h : pathCost g s t p = some k) : Walk g s t k := by
  induction p generalizing s k with
  | nil =>
    simp only [pathCost] at h
    split at h
    · cases h; subst s; exact .nil _
    · contradiction
  | cons i is ih =>
    simp only [pathCost] at h
    split at h
    · rename_i he
      subst s
      obtain ⟨n,hc,he⟩ := Option.map_eq_some_iff.mp h
      exact he ▸ Walk.cons i (ih hc)
    · contradiction

theorem tropicalDualCert_exact_min_cost [DecidableEq W] {g : Graph W} {s t : W}
    {c : DualCert g} (h : checkTropicalDualCert g s t c = true) :
    Walk g s t (c.potential t) ∧ ∀ k, Walk g s t k → c.potential t ≤ k := by
  simp only [checkTropicalDualCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have lower {x y : W} {k : Int} (path : Walk g x y k) : c.potential y ≤ c.potential x + k := by
    induction path with
    | nil => omega
    | cons i _ ih =>
      have edge := h.1.2 g[i] (Array.getElem_mem_toList i.isLt)
      omega
  exact ⟨pathCost_sound _ h.2, fun k path => by simpa [h.1.1.1] using lower path⟩

theorem tropical_optimum_absorbs_walk [DecidableEq W] {g : Graph W} {s t : W}
    {c : DualCert g} (h : checkTropicalDualCert g s t c = true) {k : Int} (p : Walk g s t k) :
    Tropical.best (some (c.potential t)) (some k) = some (c.potential t) :=
  congrArg some (Int.min_eq_left ((tropicalDualCert_exact_min_cost h).2 k p))

/-- Both presented paths exist and both meet their claimed costs. The
unchosen direct edge rules out the larger price. -/
theorem falsifier_suboptimal_path_rejected :
    let g : Graph Nat := #[⟨0,1,2⟩, ⟨1,2,3⟩, ⟨0,2,4⟩]
    let price := fun (last : Int) (v : Nat) => if v = 0 then 0 else if v = 1 then 2 else last
    pathCost g 0 2 [0,1] = some 5 ∧
    checkTropicalDualCert g 0 2 ⟨price 5,[0,1]⟩ = false ∧
    checkTropicalDualCert g 0 2 ⟨price 4,[2]⟩ = true := by decide

end Dsig.Kripke
