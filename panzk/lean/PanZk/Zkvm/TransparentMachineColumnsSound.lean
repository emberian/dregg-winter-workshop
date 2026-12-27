-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineLoadsSound
import PanZk.Zkvm.TransparentOpeningSig

/-! # The columns of the values an opening absorbs

`columns_sound`: a status-`0` record of the region `columnsSrc` on lane `0` makes the `3 * 64` words from `cols` on the
columns of the `64` values from `lanes` on: bit `u` of the word for bit `b` of word `l` is that bit of value `u`. A lane
does one word of the values (`ColumnsLane`), its `64` words transposed by `transpose64`; the three follow by induction
along the calls. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.TransparentReplay (cellWord maskOf_bit toNat_small)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_addI tri_ltuI tri_shiftI tri_addKI tri_readCellsI
  tri_neqI tri_trapI tri_callNextI zip_getD_mem getD_mem_of)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)
open PanZk.Zkvm.TransparentOpeningField (tri_pure_bind)
open PanZk.Zkvm.TransparentOpeningSig (tri_transpose64)

set_option autoImplicit false

/-- **A program for each element of a list**, each giving one value id with the fact `G`. -/
private theorem tri_mapMI (E : Env) {α : Type} (f : α → SP Nat) (G : α → Nat → Prop) (I : List Nat)
    (h : ∀ (J : List Nat), (∀ x ∈ I, x ∈ J) → ∀ u, Tri E (fun n _ => Ids J n) (f u) (fun a n _ => Ids (a :: J) n ∧ G u a)) :
    ∀ (l : List α) (J : List Nat), (∀ x ∈ I, x ∈ J) → Tri E (fun n _ => Ids J n) (l.mapM f) (fun ys n _ =>
      Ids (ys ++ J) n ∧ (ys.length = l.length ∧ ∀ j (hj : j < l.length), G l[j] (ys.getD j 0)))
  | [], J, _ => tri_ret E [] fun _ _ hI => ⟨hI, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | u :: l, J, hJ => by
    rw [List.mapM_cons]
    refine tri_thenK E (h J hJ u) fun a => ?_
    refine tri_thenK E (tri_mapMI E f G I h l (a :: J) fun x hx => List.mem_cons_of_mem _ (hJ x hx)) fun ys => ?_
    refine tri_ret E _ fun n _ hI ⟨hl, hv⟩ ha => ⟨ids_mono hI fun x hx => ?_, by simp [hl], fun j hj => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with h | h | h <;> simp [h]
    · cases j with
      | zero => exact ha
      | succ j => exact hv j (by simpa using hj)

/-- The `64` words of a lane, each one word of the heap, transposed. -/
def laneWords (one a : Nat) : SP (List Nat) := do
  let xs ← (List.range 64).mapM fun u => do
    return (← arenaWordsDyn one (← SP.addK a (BitVec.ofNat 64 (3 * u))) 1).getD 0 0
  transpose64 xs

theorem tri_laneWords (E : Env) (I : List Nat) (one a : Nat) (h0 : 0 ∈ I) (h1 : one ∈ I) (ha : a ∈ I) :
    Tri E (fun n _ => Ids I n) (laneWords one a) (fun ys n _ => Ids (ys ++ I) n ∧ (ys.length = 64 ∧
      ((E.w one).getLsbD 0 = true → ∀ b < 64, ∀ u < 64, (E.w (ys.getD b 0)).getLsbD u =
        (word E.heap (E.w a + BitVec.ofNat 64 (3 * u)).toNat).getLsbD b))) := by
  unfold laneWords
  refine tri_bind E (tri_mapMI E _ (fun u x => (E.w one).getLsbD 0 = true →
    E.w x = word E.heap (E.w a + BitVec.ofNat 64 (3 * u)).toNat) I (fun J hJ u => ?_) _ I fun _ h => h) fun xs => ?_
  · refine tri_thenK E (tri_addKI E _ a _ (hJ a ha)) fun d => ?_
    refine tri_thenK E (tri_dynI E _ one d 1 (by simp [hJ one h1]) (by simp)) fun ws => ?_
    refine tri_ret E _ fun n _ hI ⟨_, hw⟩ hd => ⟨ids_mono hI fun x hx => ?_, fun hb => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact getD_mem_of (by simp [hJ 0 h0]) fun x hx => by simp [hx]
      · simp [hx]
    · rw [hw hb 0 (by omega), hd, Nat.add_zero]
  · refine tri_conseq E (tri_frame E (tri_transpose64 E xs) (fun n _ => Ids I n ∧ ∀ j (hj : j < (List.range 64).length),
        (E.w one).getLsbD 0 = true →
          E.w (xs.getD j 0) = word E.heap (E.w a + BitVec.ofNat 64 (3 * (List.range 64)[j])).toNat)
      fun _ _ _ _ h _ ⟨hI, hw⟩ => ⟨fun x hx => by have := hI x hx; omega, hw⟩)
      (fun n _ ⟨hI, hl, hw⟩ => ⟨⟨by simpa using hl, fun x hx => hI x (by simp [hx])⟩, ids_mono hI fun x hx => by simp [hx], hw⟩)
      fun ys n _ ⟨⟨hl, hlt, ht⟩, hI, hw⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (hlt x) (hI x), hl,
        fun hb b hb' u hu => ?_⟩
    have := hw u (by simpa using hu) hb
    rw [List.getElem_range] at this
    rw [ht b hb' u hu, this]

def columnsProg : SP Nat := do
  let one ← SP.const 1#64; let three ← SP.const 3#64
  let self ← SP.const (BitVec.ofNat 64 columnsId)
  let l ← SP.arg0
  let lanes ← SP.carryIn 0; let cols ← SP.carryIn 1
  let a ← SP.add lanes l
  let ys ← laneWords one a
  let c ← SP.add cols (← SP.shl l 6)
  SP.trapIf (← neqWords ys (← readCells one (← SP.shr c 1) 32))
  let l1 ← SP.addK l 1#64
  let more ← SP.ltu l1 three
  let _ ← SP.callNext more self l1 one [lanes, cols]
  pure one

theorem columnsSrc_eq : columnsSrc = SP.regionC columnsId "verifier_columns" 1 2 columnsProg := by
  unfold columnsSrc columnsSrcOf columnsProg laneWords
  simp only [bind_assoc]

/-- What a lane of `columnsSrc` establishes, its word `E.w 0`, and the word addresses `E.w 2` of the values and `E.w 3` of
their columns. -/
def ColumnsLane (E : Env) : Prop :=
  (∀ b < 64, ∀ u < 64, (cellWord E.heap ((PanZk.Zkvm.WordCompile.ShiftOp.srl 1).eval (E.w 3 + E.w 0 <<< 6)) b).getLsbD u =
    (word E.heap (E.w 2 + E.w 0 + BitVec.ofNat 64 (3 * u)).toNat).getLsbD b) ∧
  ((E.w 0 + 1#64).toNat < 3 → Called E (BitVec.ofNat 64 columnsId) (E.w 0 + 1#64) 1#64 [E.w 2, E.w 3])

theorem tri_columnsProg (E : Env) :
    Tri E (fun n _ => Ids (List.range 4) n) columnsProg (fun _ _ _ => ColumnsLane E) := by
  unfold columnsProg
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 3#64) fun three => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_thenK E (tri_addI E _ (2 + 0) 0 (by simp) (by simp)) fun a => ?_
  refine tri_thenK E (tri_laneWords E _ one a (by simp) (by simp) (by simp)) fun ys => ?_
  refine tri_thenK E (tri_shiftI E _ 0 _ (by simp)) fun s => ?_
  refine tri_thenK E (tri_addI E _ (2 + 1) s (by simp) (by simp)) fun c => ?_
  refine tri_thenK E (tri_shiftI E _ c _ (by simp)) fun cc => ?_
  refine tri_thenK E (tri_readCellsI E _ one cc 32 (by simp) (by simp)) fun ws => ?_
  refine tri_thenK E (tri_neqI E _ ys ws fun x hx => by
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) fun bad => ?_
  refine tri_thenK E (tri_trapI E _ bad (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun l1 => ?_
  refine tri_thenK E (tri_ltuI E _ l1 three (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextI E _ more self l1 one [2 + 0, 2 + 1] (by simp) (by simp) (by simp) (by simp) (by simp))
    fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  intro h_call h_more h_l1 h_trap h_bad ⟨h_wl, h_w⟩ h_cc h_c h_s ⟨h_yl, h_y⟩ h_a h_self h_three h_one
  simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl] at h_call h_a h_c
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  refine ⟨fun b hb u hu => ?_, fun hlt => ?_⟩
  · have := h_bad h_trap _ (zip_getD_mem ys ws b (by omega) (by omega))
    dsimp only at this
    rw [h_w hb1 b (by omega), h_cc, h_c, h_s] at this
    rw [← h_a, ← h_y hb1 b hb u hu, this]
    rfl
  · have := h_call (by rw [h_more, h_l1, h_three, maskOf_bit]; simpa using hlt)
    rwa [h_self, h_l1, h_one] at this

/-- The addresses of lane `l`, as numbers. -/
theorem columns_addr (lanes cols l u : Nat) (hl : l < 3) (hu : u < 64) (hlanes : lanes < 2 ^ 60) (hcols : cols < 2 ^ 60) :
    (BitVec.ofNat 64 lanes + BitVec.ofNat 64 l + BitVec.ofNat 64 (3 * u)).toNat = lanes + 3 * u + l ∧
      (PanZk.Zkvm.WordCompile.ShiftOp.srl 1).eval (BitVec.ofNat 64 cols + BitVec.ofNat 64 l <<< 6) =
        BitVec.ofNat 64 ((cols + 64 * l) / 2) := by
  constructor
  · rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_small _ (by omega)]; omega
  · have e : BitVec.ofNat 64 l <<< 6 = BitVec.ofNat 64 (64 * l) := by
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      all_goals rfl
    rw [e, ← BitVec.ofNat_add, srl1_ofNat _ (by omega)]

attribute [local irreducible] SP.regionC in
/-- **The columns hold**, in every book, over every heap and sponge. -/
theorem columns_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : ColumnsSound b heap sponge := by
  intro hhas lanes cols r hlanes hcols h2 hran
  have key := region_ind b heap sponge columnsId "verifier_columns" 1 2 columnsProg
    (fun src hs hid => (hhas src hs hid).trans columnsSrc_eq)
    (fun r => ∀ k < 3, r.arg0 = BitVec.ofNat 64 k → r.carry = [BitVec.ofNat 64 lanes, BitVec.ofNat 64 cols] →
      ∀ l, k ≤ l → l < 3 → ∀ b < 64, ∀ u < 64,
        (word heap (cols + 64 * l + b)).getLsbD u = (word heap (lanes + 3 * u + l)).getLsbD b) ?_
  · exact fun l hl => key r hran.derives hran.region hran.status 0 (by omega) hran.arg0 hran.carry l (Nat.zero_le _) hl
  intro r _ _ _ E hE1 _ _ _ hIH htri k hk ha0 hc
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri _ _
    (tri_frame E (tri_columnsProg E) (fun _ _ => ∀ i < 2 + 2, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64)
      fun _ _ _ _ _ _ h => h) fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have w0 : E.w 0 = BitVec.ofNat 64 k := (hin 0 (by omega)).trans ha0
  have w2 : E.w 2 = BitVec.ofNat 64 lanes := by rw [hin 2 (by omega), hc]; rfl
  have w3 : E.w 3 = BitVec.ofNat 64 cols := by rw [hin 3 (by omega), hc]; rfl
  obtain ⟨hcol, hcall⟩ := hlane
  rw [w0, w2, w3] at hcall
  intro l hkl hl
  by_cases hlk : l = k
  · subst hlk
    intro b hb u hu
    have := hcol b hb u hu
    obtain ⟨e1, e2⟩ := columns_addr lanes cols l u hl hu hlanes hcols
    rw [hE1, w0, w2, w3, e1, e2, cellWord_ofNat, show 2 * ((cols + 64 * l) / 2) + b = cols + 64 * l + b by omega] at this
    exact this
  · obtain ⟨e, hiff⟩ := next_cell k 3 hk (by omega)
    obtain ⟨f, rep, hmem, hst⟩ := hcall (hiff.mpr (by omega))
    exact hIH _ _ _ _ _ _ hmem rfl hst (k + 1) (by omega) e rfl l (by omega) hl

#assert_std_axioms tri_mapMI tri_laneWords tri_columnsProg columns_sound

end PanZk.Zkvm.TransparentMachine
