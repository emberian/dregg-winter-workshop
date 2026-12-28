-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenPortCheck
import Dsig.Tactics.KernelDecide

/-! # One positive native port withdrawal with every checked input supplied

As in FrozenVaultItemsExample the compression function is a finite table.
The three keys are distinct. Their synthetic signatures share a prefix to
keep the example small. The final column and Merkle paths differ. The actual
wallet hash and three independent trees run in escape_accounts/port.rs.
-/
namespace PanZk.Zkvm.FrozenPort.Example
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.StepWindOut.Example (tag row junk)
open PanZk.Zkvm.FrozenVaultItems
set_option autoImplicit false

def terms : Policy := ⟨tag 60, tag 1211, tag 1311, tag 1411, tag 61,
  ⟨10, 1, 2, 3⟩, ⟨4, 8, 6, 9⟩⟩
def state : State := ⟨tag 62, ⟨4, 8, 8, 3⟩, Dg.zero, Dg.zero⟩
def port : Dg := ⟨1, 7, 0, 0⟩
def proof (j : Nat) : Sig × List Dg :=
  (⟨0, List.replicate 127 (tag 1) ++ [tag (10*j+1)]⟩, List.replicate 10 (tag (50+j)))
def witness : Witness := ⟨tag 63, tag 64, 7, 0, 0, [List.replicate 32 (tag 90)], proof 1, proof 2, proof 3⟩

/-- The first 78 base-four digits are 3 and the remaining 50 are 0. -/
def digits : Dg := dgOf (2^156 - 1)

def branch (j : Nat) : List ((Dg × Dg) × Dg) :=
  let base := 1100 + 100*j
  ((tag 1127, tag (10*j+4)), tag (base+1)) ::
  (List.range 10).map fun i => ((tag (50+j), tag (base+i+1)), tag (base+i+2))

/-- The blocks that are asked, in the order of the numbers of their digests. -/
def table : List ((Dg × Dg) × Dg) :=
  [((Dg.zero, tag 70), tag 0)] ++
  row 1 (tag 1) (List.replicate 3 Dg.zero) ++
  row 11 (tag 11) (List.replicate 3 Dg.zero) ++
  row 21 (tag 21) (List.replicate 3 Dg.zero) ++
  row 31 (tag 31) (List.replicate 3 Dg.zero) ++
  row 200 Dg.zero [shape] ++ row 210 Dg.zero terms.blocks ++
  row 220 (Closing.boundHead 0#64) (Closing.provenBlocks (tag 201) (tag 217)) ++
  row 240 Dg.zero state.blocks ++
  row 500 (tag 0) (record (tag 70) (tag 232) (tag 244) 1022 port).tail ++
  row 505 (tag 505) (List.replicate 32 (tag 90)) ++
  row 600 Dg.zero [tag 537, tag 63, ⟨0, 1, 0, 0⟩] ++
  row 603 Dg.zero [tag 603, tag 64, ⟨7, 5, 0, 0⟩] ++
  row 700 Dg.zero (scope (tag 606) (tag 70) (tag 232) (tag 244) 1022 7 5) ++
  row 730 Dg.zero [tag 65, tag 706, tag 61, ⟨10, 0, 0, 0⟩] ++
  row 1000 Dg.zero (List.replicate 78 (tag 1) ++ List.replicate 49 (tag 4)) ++
  branch 1 ++ branch 2 ++ branch 3 ++
  [((tag 734, Dg.zero), digits)]

/-! A lookup reads the few entries whose first block has a number near the one asked for. -/

def bucket (k : Nat) : List ((Dg × Dg) × Dg) := table.filter fun e => e.1.1.a.toNat / 32 == k
def near (x : Dg) : List ((Dg × Dg) × Dg) := match (List.range 46).find? (· == x.a.toNat / 32) with
  | some k => bucket k
  | none => []

def comp (x y : Dg) : Dg := match (near x).find? fun e => decide (e.1 = (x,y)) with
  | some e => e.2
  | none => junk
def log : Queries := table.map Prod.fst

theorem low : ∀ e ∈ table, e.1.1.a.toNat / 32 ∈ List.range 46 := by kernel_decide
theorem found : ∀ n ∈ List.range 46, (List.range 46).find? (· == n) = some n := by kernel_decide

theorem near_of {e : (Dg × Dg) × Dg} (h : e ∈ table) : e ∈ near e.1.1 := by
  unfold near
  rw [found _ (low e h)]
  exact List.mem_filter.mpr ⟨h, beq_self_eq_true _⟩

theorem of_near {x : Dg} {e : (Dg × Dg) × Dg} (h : e ∈ near x) : e ∈ table := by
  unfold near at h
  split at h
  · exact (List.mem_filter.mp h).1
  · cases h

/-- The digests have rising numbers, from `n` on. -/
def rises : Nat → List ((Dg × Dg) × Dg) → Bool
  | _, [] => true
  | n, e :: l => decide (n ≤ e.2.a.toNat) && rises (e.2.a.toNat + 1) l

theorem rises_low : ∀ {l : List ((Dg × Dg) × Dg)} {n : Nat}, rises n l = true → ∀ e ∈ l, n ≤ e.2.a.toNat
  | [], _, _, _, h => nomatch h
  | a :: l, n, ok, e, h => by
    simp only [rises, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp h with rfl | h
    · exact ok.1
    · have := rises_low ok.2 e h; omega

theorem rises_once : ∀ {l : List ((Dg × Dg) × Dg)} {n : Nat}, rises n l = true → ∀ e ∈ l, ∀ e' ∈ l, e.2 = e'.2 → e = e'
  | [], _, _, _, h, _, _, _ => nomatch h
  | a :: l, n, ok, e, h, e', h', same => by
    simp only [rises, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp h with here | m <;> rcases List.mem_cons.mp h' with here' | m'
    · rw [here, here']
    · have := rises_low ok.2 e' m'; rw [← same, here] at this; omega
    · have := rises_low ok.2 e m; rw [same, here'] at this; omega
    · exact rises_once ok.2 e m e' m' same

theorem rising : rises 0 table = true := by kernel_decide
theorem nonzero : ∀ e ∈ table, e.2 ≠ Dg.zero := by kernel_decide

theorem in_table {x y : Dg} (h : seen log x y) : ((x,y), comp x y) ∈ table := by
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
  have here : a ∈ near x := by have := near_of ha; rwa [eq] at this
  unfold comp
  cases f : (near x).find? fun e => decide (e.1 = (x,y)) with
  | none => exact absurd (decide_eq_true eq) (List.find?_eq_none.mp f a here)
  | some e =>
    have k : e.1 = (x, y) := by simpa using List.find?_some f
    show ((x, y), e.2) ∈ table
    rw [← k]; exact of_near (List.mem_of_find?_eq_some f)

theorem sound : ¬ Broken comp (seen log) := by
  rintro (⟨a,b,c,d,ha,hc,ne,e⟩ | ⟨a,b,ha,e⟩)
  · exact ne (congrArg Prod.fst (rises_once rising _ (in_table ha) _ (in_table hc) e))
  · exact nonzero _ (in_table ha) e

def asked (q : Dg × Dg) : Bool := (near q.1).any fun e => decide (e.1 = q)

theorem recorded {qs : Queries} (h : qs.all asked = true) : recordedAll log qs = true := by
  refine List.all_eq_true.mpr fun q hq => List.contains_iff_mem.mpr ?_
  obtain ⟨e, he, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h q hq)
  exact List.mem_map.mpr ⟨e, of_near he, of_decide_eq_true eq⟩

/-! One kernel evaluation for each part, so that none holds the memory of all of them. -/

theorem signs : message comp (tag 65) (tag 606) (tag 70) (terms.key comp) (chain comp state.blocks) terms.payee 1022 port.b 5 = tag 734 := by
  kernel_decide
theorem first : verifyOne comp log (tag 734) terms.a (proof 1) = true := by
  unfold verifyOne
  rw [Bool.and_eq_true]
  exact ⟨recorded (by kernel_decide), by kernel_decide⟩
theorem second : verifyOne comp log (tag 734) terms.b (proof 2) = true := by
  unfold verifyOne
  rw [Bool.and_eq_true]
  exact ⟨recorded (by kernel_decide), by kernel_decide⟩
theorem third : verifyOne comp log (tag 734) terms.c (proof 3) = true := by
  unfold verifyOne
  rw [Bool.and_eq_true]
  exact ⟨recorded (by kernel_decide), by kernel_decide⟩

theorem good : verify comp log (tag 65) (tag 606) (tag 70) terms state 1022 5 1 port witness = true := by
  unfold verify
  simp only [Bool.and_eq_true]
  refine ⟨by kernel_decide, recorded (by kernel_decide), by kernel_decide, by kernel_decide, ?_⟩
  rw [signs]
  exact ⟨first, second, third⟩

theorem checked : Checked comp (seen log) (tag 65) (tag 606) (tag 70) terms state 1022 5 port :=
  verified good

/-- A turn of one device took three of the seven lamports after the freeze, and after the three devices signed or before: `good` is the same. -/
def turn : FrozenVaultItems.Paid := ⟨.share (tag 70) ⟨1022, 5, 0, 0⟩, slotOf (tag 70), tag 61, 3⟩
def frozen : Vault7 := ⟨[(tag 80, 7)], 1, [], tag 606, 4, true, [], [], [turn]⟩

/-- The other four leave for the policy's fixed payee on the three signatures, with no live leaves left. -/
theorem pays {M : Type} (N : Native M) :
    ∃ v', Moves7 comp (seen log) N (tag 65) (fun _ => False) (fun _ => False)
      (· = terms.key comp) (fun _ _ => False) (fun _ _ => False) 0 [] id frozen [(tag 61, 4)] v' ∧
      v'.reserve = 0 ∧ out (places v'.paid) (slotOf (tag 70)) = 7 ∧ v'.root = frozen.root := by
  have before : out (places frozen.paid) (slotOf (tag 70)) = 3 := by kernel_decide
  obtain ⟨v, step, amount, all, root, _⟩ :=
    verified_payment (N := N) (ident := id) (v := frozen) sound rfl good (by rw [before]; decide) (by rw [before]; decide)
      (by simp [frozen, turn, tag])
  rw [before] at step amount
  have h : v.reserve + 4 = 4 := amount
  exact ⟨v, step, by omega, all, root⟩

#assert_std_axioms sound good checked pays
end PanZk.Zkvm.FrozenPort.Example
