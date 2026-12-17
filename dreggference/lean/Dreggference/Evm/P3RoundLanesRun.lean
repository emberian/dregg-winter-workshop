-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RoundLanes

/-!
# What the lanes block stores

`P3EqTable.lanes ul vl cols corr gamma linear sameLane` is the `Ln` block both round evaluators
run after the shift correlations. Read through `Ln.run` (`P3WideLineSpec`), from values `ρ` at
its inputs (lane weights at `ul`, witness lane weights at `vl`, correlations at `corr`, `γ` at
`gamma`):

* `lanes_linear`: the word at `linear` is `Σ_{(d, i, s) ∈ piTable} A_d ((W_i + col_{i+4}) C_s +
  col_{i+1} C_{s+1})` (`laneSum`), with `col_j` the column sums the block writes at `cols` first;
* `lanes_same`: the word at `sameLane` is `Σ_{(d, i, s)} L_i W_i`.

Both need only that the block's inputs lie apart from the words it writes (`Apart`, decided for
each evaluator's addresses). `lanes_lanesW` and `lanes_sameW` instantiate them at equality
weights and the correlation table: the stencil is `lanesW`, hence `krSame` (`lanesW_closed`), and
the agreement is `Σ_j L_j W_j`, the lane sum of `krNext`.
-/

namespace Dreggference.Evm.P3RoundLanes
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3RoundShifts (corrC)
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open Dsig.Emit.MlDsa (piSrc)
set_option autoImplicit false

/-! ## Reading blocks -/

theorem assign_eq (ρ : Nat → F) (a : Nat) (x : F) : assign ρ a x a = x := if_pos rfl

theorem assign_ne (ρ : Nat → F) {a b : Nat} (x : F) (h : b ≠ a) : assign ρ a x b = ρ b := if_neg h

theorem eval_congr {ρ ρ' : Nat → F} : ∀ x : Fx, (∀ a ∈ x.reads, ρ a = ρ' a) → x.eval ρ = x.eval ρ'
  | .ld a, h => h a (List.mem_singleton_self a)
  | .zero, _ => rfl
  | .one, _ => rfl
  | .k _, _ => rfl
  | .xor x y, h => by
    show add _ _ = add _ _
    rw [eval_congr x fun a ha => h a (List.mem_append_left _ ha),
      eval_congr y fun a ha => h a (List.mem_append_right _ ha)]
  | .mul x y, h => by
    show mul _ _ = mul _ _
    rw [eval_congr x fun a ha => h a (List.mem_append_left _ ha),
      eval_congr y fun a ha => h a (List.mem_append_right _ ha)]

theorem runs_append (l l' : List Ln) (ρ : Nat → F) : Ln.runs (l ++ l') ρ = Ln.runs l' (Ln.runs l ρ) := by
  induction l generalizing ρ with
  | nil => rfl
  | cons x l ih => exact ih _

theorem runs_flatMap {α : Type} (f : α → List Ln) (ρ : Nat → F) :
    ∀ l : List α, Ln.runs (l.flatMap f) ρ = l.foldl (fun ρ a => Ln.runs (f a) ρ) ρ
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, runs_append, List.foldl_cons, runs_flatMap f _ l]

theorem eval_foldl (ρ : Nat → F) : ∀ (xs : List Fx) (acc : Fx),
    (xs.foldl .xor acc).eval ρ = add (acc.eval ρ) (total (xs.map (Fx.eval ρ)))
  | [], acc => (add_zero _).symm
  | x :: xs, acc => by
    rw [List.foldl_cons, eval_foldl ρ xs, List.map_cons, total_cons]
    exact add_assoc _ _ _

/-- `Fx.total` is the sum of its terms. -/
theorem eval_total (ρ : Nat → F) (xs : List Fx) : (Fx.total xs).eval ρ = total (xs.map (Fx.eval ρ)) := by
  rw [Fx.total, eval_foldl]
  exact zero_add _

/-- Stores at distinct addresses of expressions that read none of them. -/
theorem runs_puts (addr : Nat → Nat) (x : Nat → Fx) (ρ : Nat → F) : ∀ l : List Nat, l.Nodup →
    (∀ j ∈ l, ∀ k ∈ l, ∀ a ∈ (x j).reads, a ≠ addr k) → (∀ j ∈ l, ∀ k ∈ l, j ≠ k → addr j ≠ addr k) →
    (∀ b, (∀ k ∈ l, b ≠ addr k) → Ln.runs (l.map fun j => .put (addr j) (x j)) ρ b = ρ b) ∧
    (∀ j ∈ l, Ln.runs (l.map fun j => .put (addr j) (x j)) ρ (addr j) = (x j).eval ρ)
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | j0 :: l, hn, hr, hd => by
    rw [List.nodup_cons] at hn
    have ih := runs_puts addr x (assign ρ (addr j0) ((x j0).eval ρ)) l hn.2
      (fun j hj k hk => hr j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
      (fun j hj k hk => hd j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    refine ⟨fun b hb => ?_, fun j hj => ?_⟩
    · show Ln.runs _ (assign ρ (addr j0) _) b = _
      rw [ih.1 b fun k hk => hb k (List.mem_cons_of_mem _ hk)]
      exact assign_ne _ _ (hb j0 List.mem_cons_self)
    · show Ln.runs _ (assign ρ (addr j0) _) _ = _
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [ih.1 _ fun k hk e => hd k (List.mem_cons_of_mem _ hk) j List.mem_cons_self
          (fun h => hn.1 (h ▸ hk)) e.symm]
        exact assign_eq _ _ _
      · rw [ih.2 j hj]
        exact eval_congr _ fun a ha => assign_ne _ _
          (hr j (List.mem_cons_of_mem _ hj) j0 List.mem_cons_self a ha)

/-! ## The block -/

variable (ul vl cols corr gamma linear sameLane : Nat)

/-- The five stores of one `piTable` entry, as `lanes` writes them. -/
def laneStep (t : Nat × Nat × Nat) : List Ln :=
  let lane := fun i => Fx.ld (ul + 32 * i)
  let witness := fun i => Fx.ld (vl + 32 * i)
  let g := Fx.ld gamma
  [.put 0xc00 (.xor (lane (prev 1 t.1)) (.mul g (.xor (lane (prev 2 t.1)) (.mul g (lane t.1))))),
   .put 0xc20 (.mul (.xor (witness t.2.1) (.ld (cols + 32 * ((t.2.1 + 4) % 5)))) (.ld (corr + 32 * t.2.2))),
   .put 0xc40 (.mul (.ld (cols + 32 * ((t.2.1 + 1) % 5))) (.ld (corr + 32 * ((t.2.2 + 1) % 64)))),
   .put linear (.xor (.ld linear) (.mul (.ld 0xc00) (.xor (.ld 0xc20) (.ld 0xc40)))),
   .put sameLane (.xor (.ld sameLane) (.mul (lane t.2.1) (witness t.2.1)))]

/-- The column sums' expressions. -/
def colFx (j : Nat) : Fx := Fx.total ((List.range 5).map fun y => Fx.ld (vl + 32 * (5 * y + j)))

theorem lanes_eq : P3EqTable.lanes ul vl cols corr gamma linear sameLane =
    .seq [.seq ((List.range 5).map fun j => .put (cols + 32 * j) (colFx vl j)),
      .put linear .zero, .put sameLane .zero,
      .seq (Zku1.piTable.flatMap (laneStep ul vl cols corr gamma linear sameLane))] := rfl

/-- The scratch words of a step. -/
def Scr (a : Nat) : Prop := a = 0xc00 ∨ a = 0xc20 ∨ a = 0xc40 ∨ a = linear ∨ a = sameLane

/-- Where the block's inputs and outputs may sit: its inputs apart from the words it writes. -/
structure Apart : Prop where
  ul : ∀ k, k < 25 → ¬ Scr linear sameLane (ul + 32 * k) ∧ ∀ j, j < 5 → ul + 32 * k ≠ cols + 32 * j
  vl : ∀ k, k < 25 → ¬ Scr linear sameLane (vl + 32 * k) ∧ ∀ j, j < 5 → vl + 32 * k ≠ cols + 32 * j
  corr : ∀ s, s < 64 → ¬ Scr linear sameLane (corr + 32 * s) ∧ ∀ j, j < 5 → corr + 32 * s ≠ cols + 32 * j
  gamma : ¬ Scr linear sameLane gamma ∧ ∀ j, j < 5 → gamma ≠ cols + 32 * j
  cols : ∀ j, j < 5 → ¬ Scr linear sameLane (cols + 32 * j)
  lin : linear ≠ 0xc00 ∧ linear ≠ 0xc20 ∧ linear ≠ 0xc40 ∧ linear ≠ sameLane
  same : sameLane ≠ 0xc00 ∧ sameLane ≠ 0xc20 ∧ sameLane ≠ 0xc40

variable {ul vl cols corr gamma linear sameLane}

/-- What a step adds to `linear`, from the values `ρ` at its inputs. -/
def laneSum (L W C col : Nat → F) (g : F) (t : Nat × Nat × Nat) : F :=
  mul (add (L (prev 1 t.1)) (mul g (add (L (prev 2 t.1)) (mul g (L t.1)))))
    (add (mul (add (W t.2.1) (col ((t.2.1 + 4) % 5))) (C t.2.2))
      (mul (col ((t.2.1 + 1) % 5)) (C ((t.2.2 + 1) % 64))))

theorem prev_lt (n d : Nat) (hd : d < 25) : prev n d < 25 := by unfold prev; omega

/-- **One step**: `linear` and `sameLane` accumulate, every other word but the scratch is kept. -/
theorem step_run (ha : Apart ul vl cols corr gamma linear sameLane) (ρ : Nat → F) (t : Nat × Nat × Nat)
    (h1 : t.1 < 25) (h2 : t.2.1 < 25) (h3 : t.2.2 < 64) :
    Ln.runs (laneStep ul vl cols corr gamma linear sameLane t) ρ linear =
        add (ρ linear) (laneSum (fun k => ρ (ul + 32 * k)) (fun k => ρ (vl + 32 * k))
          (fun s => ρ (corr + 32 * s)) (fun j => ρ (cols + 32 * j)) (ρ gamma) t) ∧
      Ln.runs (laneStep ul vl cols corr gamma linear sameLane t) ρ sameLane =
        add (ρ sameLane) (mul (ρ (ul + 32 * t.2.1)) (ρ (vl + 32 * t.2.1))) ∧
      ∀ b, ¬ Scr linear sameLane b → Ln.runs (laneStep ul vl cols corr gamma linear sameLane t) ρ b = ρ b := by
  obtain ⟨l1, l2, l3, l4⟩ := ha.lin
  obtain ⟨s1, s2, s3⟩ := ha.same
  have nU := fun k (hk : k < 25) => (ha.ul k hk).1
  have nV := fun k (hk : k < 25) => (ha.vl k hk).1
  have nC := fun s (hs : s < 64) => (ha.corr s hs).1
  have nG := ha.gamma.1
  have nK := ha.cols
  have p1 := prev_lt 1 _ h1
  have p2 := prev_lt 2 _ h1
  have m4 : (t.2.1 + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
  have m1 : (t.2.1 + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have m64 : (t.2.2 + 1) % 64 < 64 := Nat.mod_lt _ (by decide)
  -- an address apart from the scratch words is kept by each store
  have keep : ∀ (ρ : Nat → F) (a b : Nat) (x : F), ¬ Scr linear sameLane b → Scr linear sameLane a →
      assign ρ a x b = ρ b := fun ρ a b x hb ha' => assign_ne _ _ fun e => hb (e ▸ ha')
  have sc0 : Scr linear sameLane 0xc00 := Or.inl rfl
  have sc2 : Scr linear sameLane 0xc20 := Or.inr (Or.inl rfl)
  have sc4 : Scr linear sameLane 0xc40 := Or.inr (Or.inr (Or.inl rfl))
  have scl : Scr linear sameLane linear := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have scs : Scr linear sameLane sameLane := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  -- the five stores, one at a time
  simp only [laneSum]
  have pc : ∀ (a : Nat) (x : Fx) (l : List Ln) (ρ : Nat → F),
      Ln.runs (.put a x :: l) ρ = Ln.runs l (assign ρ a (x.eval ρ)) := fun _ _ _ _ => rfl
  have p0 : ∀ ρ : Nat → F, Ln.runs [] ρ = ρ := fun _ => rfl
  rw [show laneStep ul vl cols corr gamma linear sameLane t = [
      .put 0xc00 (.xor (.ld (ul + 32 * prev 1 t.1)) (.mul (.ld gamma) (.xor (.ld (ul + 32 * prev 2 t.1))
        (.mul (.ld gamma) (.ld (ul + 32 * t.1)))))),
      .put 0xc20 (.mul (.xor (.ld (vl + 32 * t.2.1)) (.ld (cols + 32 * ((t.2.1 + 4) % 5)))) (.ld (corr + 32 * t.2.2))),
      .put 0xc40 (.mul (.ld (cols + 32 * ((t.2.1 + 1) % 5))) (.ld (corr + 32 * ((t.2.2 + 1) % 64)))),
      .put linear (.xor (.ld linear) (.mul (.ld 0xc00) (.xor (.ld 0xc20) (.ld 0xc40)))),
      .put sameLane (.xor (.ld sameLane) (.mul (.ld (ul + 32 * t.2.1)) (.ld (vl + 32 * t.2.1))))] from rfl,
    pc, pc, pc, pc, pc, p0]
  generalize eA : Fx.eval ρ (.xor (.ld (ul + 32 * prev 1 t.1)) (.mul (.ld gamma) (.xor (.ld (ul + 32 * prev 2 t.1))
    (.mul (.ld gamma) (.ld (ul + 32 * t.1)))))) = A
  generalize e1 : assign ρ 0xc00 A = ρ1
  have k1 : ∀ b, ¬ Scr linear sameLane b → ρ1 b = ρ b := fun b hb => e1 ▸ keep ρ _ b _ hb sc0
  have eB : Fx.eval ρ1 (.mul (.xor (.ld (vl + 32 * t.2.1)) (.ld (cols + 32 * ((t.2.1 + 4) % 5))))
      (.ld (corr + 32 * t.2.2))) =
      mul (add (ρ (vl + 32 * t.2.1)) (ρ (cols + 32 * ((t.2.1 + 4) % 5)))) (ρ (corr + 32 * t.2.2)) := by
    show mul (add (ρ1 _) (ρ1 _)) (ρ1 _) = _
    rw [k1 _ (nV _ h2), k1 _ (nK _ m4), k1 _ (nC _ h3)]
  rw [eB]
  generalize mul (add (ρ (vl + 32 * t.2.1)) (ρ (cols + 32 * ((t.2.1 + 4) % 5)))) (ρ (corr + 32 * t.2.2)) = B
  generalize e2 : assign ρ1 0xc20 B = ρ2
  have k2 : ∀ b, ¬ Scr linear sameLane b → ρ2 b = ρ b := fun b hb => e2 ▸ (keep ρ1 _ b _ hb sc2).trans (k1 b hb)
  have eC : Fx.eval ρ2 (.mul (.ld (cols + 32 * ((t.2.1 + 1) % 5))) (.ld (corr + 32 * ((t.2.2 + 1) % 64)))) =
      mul (ρ (cols + 32 * ((t.2.1 + 1) % 5))) (ρ (corr + 32 * ((t.2.2 + 1) % 64))) := by
    show mul (ρ2 _) (ρ2 _) = _
    rw [k2 _ (nK _ m1), k2 _ (nC _ m64)]
  rw [eC]
  generalize mul (ρ (cols + 32 * ((t.2.1 + 1) % 5))) (ρ (corr + 32 * ((t.2.2 + 1) % 64))) = C
  generalize e3 : assign ρ2 0xc40 C = ρ3
  have k3 : ∀ b, ¬ Scr linear sameLane b → ρ3 b = ρ b := fun b hb => e3 ▸ (keep ρ2 _ b _ hb sc4).trans (k2 b hb)
  have r0 : ρ3 0xc00 = A := by
    rw [← e3, ← e2, ← e1, assign_ne _ _ (by decide), assign_ne _ _ (by decide), assign_eq]
  have r2 : ρ3 0xc20 = B := by
    rw [← e3, ← e2, assign_ne _ _ (by decide), assign_eq]
  have r4 : ρ3 0xc40 = C := by rw [← e3, assign_eq]
  have rl : ρ3 linear = ρ linear := by
    rw [← e3, ← e2, ← e1, assign_ne _ _ l3, assign_ne _ _ l2, assign_ne _ _ l1]
  have eL : Fx.eval ρ3 (.xor (.ld linear) (.mul (.ld 0xc00) (.xor (.ld 0xc20) (.ld 0xc40)))) =
      add (ρ linear) (mul A (add B C)) := by
    show add (ρ3 _) (mul (ρ3 _) (add (ρ3 _) (ρ3 _))) = _
    rw [rl, r0, r2, r4]
  rw [eL]
  generalize e4 : assign ρ3 linear (add (ρ linear) (mul A (add B C))) = ρ4
  have k4 : ∀ b, ¬ Scr linear sameLane b → ρ4 b = ρ b := fun b hb => e4 ▸ (keep ρ3 _ b _ hb scl).trans (k3 b hb)
  have rs : ρ4 sameLane = ρ sameLane := by
    rw [← e4, ← e3, ← e2, ← e1, assign_ne _ _ (Ne.symm l4), assign_ne _ _ s3, assign_ne _ _ s2,
      assign_ne _ _ s1]
  have r4l : ρ4 linear = add (ρ linear) (mul A (add B C)) := by rw [← e4, assign_eq]
  have eS : Fx.eval ρ4 (.xor (.ld sameLane) (.mul (.ld (ul + 32 * t.2.1)) (.ld (vl + 32 * t.2.1)))) =
      add (ρ sameLane) (mul (ρ (ul + 32 * t.2.1)) (ρ (vl + 32 * t.2.1))) := by
    show add (ρ4 _) (mul (ρ4 _) (ρ4 _)) = _
    rw [rs, k4 _ (nU _ h2), k4 _ (nV _ h2)]
  rw [eS]
  refine ⟨?_, assign_eq _ _ _, fun b hb => (keep ρ4 _ b _ hb scs).trans (k4 b hb)⟩
  rw [assign_ne _ _ l4, r4l, ← eA]
  rfl

/-- **The steps**: `linear` and `sameLane` accumulate the entries' sums. -/
theorem steps_run (ha : Apart ul vl cols corr gamma linear sameLane) :
    ∀ (l : List (Nat × Nat × Nat)) (ρ : Nat → F), (∀ t ∈ l, t.1 < 25 ∧ t.2.1 < 25 ∧ t.2.2 < 64) →
      Ln.runs (l.flatMap (laneStep ul vl cols corr gamma linear sameLane)) ρ linear =
          add (ρ linear) (total (l.map (laneSum (fun k => ρ (ul + 32 * k)) (fun k => ρ (vl + 32 * k))
            (fun s => ρ (corr + 32 * s)) (fun j => ρ (cols + 32 * j)) (ρ gamma)))) ∧
        Ln.runs (l.flatMap (laneStep ul vl cols corr gamma linear sameLane)) ρ sameLane =
          add (ρ sameLane) (total (l.map fun t => mul (ρ (ul + 32 * t.2.1)) (ρ (vl + 32 * t.2.1)))) ∧
        ∀ b, ¬ Scr linear sameLane b → Ln.runs (l.flatMap (laneStep ul vl cols corr gamma linear sameLane)) ρ b = ρ b
  | [], ρ, _ => ⟨(add_zero _).symm, (add_zero _).symm, fun _ _ => rfl⟩
  | t :: l, ρ, hl => by
    obtain ⟨h1, h2, h3⟩ := hl t List.mem_cons_self
    have st := step_run ha ρ t h1 h2 h3
    rw [List.flatMap_cons, runs_append]
    generalize Ln.runs (laneStep ul vl cols corr gamma linear sameLane t) ρ = ρ' at st ⊢
    have ih := steps_run ha l ρ' fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have kU : ∀ k, k < 25 → ρ' (ul + 32 * k) = ρ (ul + 32 * k) := fun k hk => st.2.2 _ (ha.ul k hk).1
    have kV : ∀ k, k < 25 → ρ' (vl + 32 * k) = ρ (vl + 32 * k) := fun k hk => st.2.2 _ (ha.vl k hk).1
    have kC : ∀ s, s < 64 → ρ' (corr + 32 * s) = ρ (corr + 32 * s) := fun s hs => st.2.2 _ (ha.corr s hs).1
    have kK : ∀ j, j < 5 → ρ' (cols + 32 * j) = ρ (cols + 32 * j) := fun j hj => st.2.2 _ (ha.cols j hj)
    have kG : ρ' gamma = ρ gamma := st.2.2 _ ha.gamma.1
    have sumL : ∀ t' ∈ l, laneSum (fun k => ρ' (ul + 32 * k)) (fun k => ρ' (vl + 32 * k))
        (fun s => ρ' (corr + 32 * s)) (fun j => ρ' (cols + 32 * j)) (ρ' gamma) t' =
        laneSum (fun k => ρ (ul + 32 * k)) (fun k => ρ (vl + 32 * k))
        (fun s => ρ (corr + 32 * s)) (fun j => ρ (cols + 32 * j)) (ρ gamma) t' := fun t' ht' => by
      obtain ⟨g1, g2, g3⟩ := hl t' (List.mem_cons_of_mem _ ht')
      simp only [laneSum]
      rw [kU _ (prev_lt 1 _ g1), kU _ (prev_lt 2 _ g1), kU _ g1, kV _ g2, kK _ (Nat.mod_lt _ (by decide)),
        kK _ (Nat.mod_lt _ (by decide)), kC _ g3, kC _ (Nat.mod_lt _ (by decide)), kG]
    refine ⟨?_, ?_, fun b hb => (ih.2.2 b hb).trans (st.2.2 b hb)⟩
    · rw [ih.1, st.1, total_map_congr sumL, List.map_cons, total_cons]
      exact add_assoc _ _ _
    · rw [ih.2.1, st.2.1, total_map_congr (g := fun t => mul (ρ (ul + 32 * t.2.1)) (ρ (vl + 32 * t.2.1)))
        fun t' ht' => by
          obtain ⟨_, g2, _⟩ := hl t' (List.mem_cons_of_mem _ ht')
          rw [kU _ g2, kV _ g2], List.map_cons, total_cons]
      exact add_assoc _ _ _

theorem piTable_lt : ∀ t ∈ Zku1.piTable, t.1 < 25 ∧ t.2.1 < 25 ∧ t.2.2 < 64 := by decide

/-- The column sums of the witness lanes' values. -/
def colSum (W : Nat → F) (j : Nat) : F := total ((List.range 5).map fun y => W (5 * y + j))

/-- **The lanes block's two sums**, from the values at its inputs. -/
theorem lanes_run (ha : Apart ul vl cols corr gamma linear sameLane) (ρ : Nat → F) :
    let ρ' := Ln.run (P3EqTable.lanes ul vl cols corr gamma linear sameLane) ρ
    ρ' linear = total (Zku1.piTable.map (laneSum (fun k => ρ (ul + 32 * k)) (fun k => ρ (vl + 32 * k))
        (fun s => ρ (corr + 32 * s)) (colSum fun k => ρ (vl + 32 * k)) (ρ gamma))) ∧
      ρ' sameLane = total (Zku1.piTable.map fun t => mul (ρ (ul + 32 * t.2.1)) (ρ (vl + 32 * t.2.1))) := by
  intro ρ'
  obtain ⟨l1, l2, l3, l4⟩ := ha.lin
  obtain ⟨s1, s2, s3⟩ := ha.same
  -- the column sums
  have pc := runs_puts (fun j => cols + 32 * j) (colFx vl) ρ (List.range 5) (List.nodup_range)
    (fun j hj k hk a ha' => by
      have hj := List.mem_range.1 hj
      have hk := List.mem_range.1 hk
      rw [colFx, Fx.total] at ha'
      have : ∀ (xs : List Fx) (acc : Fx), ∀ a ∈ (xs.foldl .xor acc).reads, a ∈ acc.reads ∨ ∃ x ∈ xs, a ∈ x.reads := by
        intro xs
        induction xs with
        | nil => exact fun acc a h => Or.inl h
        | cons x xs ih =>
          intro acc a h
          rcases ih _ a h with h | ⟨y, hy, h⟩
          · rcases List.mem_append.1 h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨x, List.mem_cons_self, h⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
      rcases this _ _ a ha' with h | ⟨y, hy, h⟩
      · cases h
      · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
        rw [List.mem_singleton.1 h]
        exact (ha.vl _ (by have := List.mem_range.1 hy'; omega)).2 k hk)
    (fun j _ k _ hjk e => hjk (by omega))
  let ρc := Ln.runs ((List.range 5).map fun j => .put (cols + 32 * j) (colFx vl j)) ρ
  have cU : ∀ k, k < 25 → ρc (ul + 32 * k) = ρ (ul + 32 * k) := fun k hk =>
    pc.1 _ fun j hj => (ha.ul k hk).2 j (List.mem_range.1 hj)
  have cV : ∀ k, k < 25 → ρc (vl + 32 * k) = ρ (vl + 32 * k) := fun k hk =>
    pc.1 _ fun j hj => (ha.vl k hk).2 j (List.mem_range.1 hj)
  have cC : ∀ s, s < 64 → ρc (corr + 32 * s) = ρ (corr + 32 * s) := fun s hs =>
    pc.1 _ fun j hj => (ha.corr s hs).2 j (List.mem_range.1 hj)
  have cG : ρc gamma = ρ gamma := pc.1 _ fun j hj => ha.gamma.2 j (List.mem_range.1 hj)
  have cK : ∀ j, j < 5 → ρc (cols + 32 * j) = colSum (fun k => ρ (vl + 32 * k)) j := fun j hj => by
    show Ln.runs _ ρ _ = _
    rw [pc.2 j (List.mem_range.2 hj), colFx, eval_total, List.map_map]
    rfl
  -- the two zeros
  let ρz := assign (assign ρc linear zero) sameLane zero
  have zl : ρz linear = zero := by
    show assign _ _ _ _ = _; rw [assign_ne _ _ l4, assign_eq]
  have zs : ρz sameLane = zero := assign_eq _ _ _
  have zk : ∀ b, b ≠ linear → b ≠ sameLane → ρz b = ρc b := fun b h1 h2 => by
    show assign _ _ _ _ = _; rw [assign_ne _ _ h2, assign_ne _ _ h1]
  have hrun : ρ' = Ln.runs (Zku1.piTable.flatMap (laneStep ul vl cols corr gamma linear sameLane)) ρz := by
    show Ln.run _ ρ = _
    rw [lanes_eq]
    rfl
  have st := steps_run ha Zku1.piTable ρz piTable_lt
  have nl : ∀ a, ¬ Scr linear sameLane a → a ≠ linear ∧ a ≠ sameLane := fun a h =>
    ⟨fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e)))), fun e => h (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  have zU : ∀ k, k < 25 → ρz (ul + 32 * k) = ρ (ul + 32 * k) := fun k hk => by
    have := nl _ (ha.ul k hk).1; rw [zk _ this.1 this.2, cU k hk]
  have zV : ∀ k, k < 25 → ρz (vl + 32 * k) = ρ (vl + 32 * k) := fun k hk => by
    have := nl _ (ha.vl k hk).1; rw [zk _ this.1 this.2, cV k hk]
  have zC : ∀ s, s < 64 → ρz (corr + 32 * s) = ρ (corr + 32 * s) := fun s hs => by
    have := nl _ (ha.corr s hs).1; rw [zk _ this.1 this.2, cC s hs]
  have zK : ∀ j, j < 5 → ρz (cols + 32 * j) = colSum (fun k => ρ (vl + 32 * k)) j := fun j hj => by
    have := nl _ (ha.cols j hj); rw [zk _ this.1 this.2, cK j hj]
  have zG : ρz gamma = ρ gamma := by
    have := nl _ ha.gamma.1; rw [zk _ this.1 this.2, cG]
  rw [hrun]
  refine ⟨?_, ?_⟩
  · rw [st.1, zl, zero_add]
    apply total_map_congr
    intro t ht
    obtain ⟨g1, g2, g3⟩ := piTable_lt t ht
    simp only [laneSum]
    rw [zU _ (prev_lt 1 _ g1), zU _ (prev_lt 2 _ g1), zU _ g1, zV _ g2, zK _ (Nat.mod_lt _ (by decide)),
      zK _ (Nat.mod_lt _ (by decide)), zC _ g3, zC _ (Nat.mod_lt _ (by decide)), zG]
  · rw [st.2.1, zs, zero_add]
    apply total_map_congr
    intro t ht
    obtain ⟨_, g2, _⟩ := piTable_lt t ht
    rw [zU _ g2, zV _ g2]

/-! ## At the equality weights and the correlation table -/

theorem colSum_tab (vL : List F) (j : Nat) : colSum (tab vL) j = colW vL j := by
  simp only [colSum, colW, colLin, List.range, List.range.loop, List.map_cons, List.map_nil, total_cons,
    total_nil, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
  rw [show 5 * 2 + j = j + 10 by omega, show 5 * 3 + j = j + 15 by omega, show 5 * 4 + j = j + 20 by omega,
    show 5 + j = j + 5 by omega]

/-- **The stencil** the lanes block accumulates at `linear` is `lanesW`, when the inputs hold the
lane weights, the witness lanes' weights, the correlation table and `γ`. -/
theorem laneSum_lanesW (U V uL vL : List F) (g : F) :
    total (Zku1.piTable.map (laneSum (tab uL) (tab vL) (corrC U V) (colSum (tab vL)) g)) = lanesW U V uL vL g := by
  unfold lanesW
  apply total_map_congr
  intro t _
  unfold laneSum laneTerm
  rw [colSum_tab, colSum_tab, Nat.zero_add, show (t.2.1 % 5 + 4) % 5 = (t.2.1 + 4) % 5 by omega,
    show (t.2.1 % 5 + 1) % 5 = (t.2.1 + 1) % 5 by omega]

theorem piSrc_perm : (Zku1.piTable.map fun t => t.2.1).Perm (List.range 25) := by decide

/-- **The agreement** the lanes block accumulates at `sameLane` is `Σ_j L_j W_j`. -/
theorem same_total (L W : Nat → F) :
    total (Zku1.piTable.map fun t => mul (L t.2.1) (W t.2.1)) = total ((List.range 25).map fun j => mul (L j) (W j)) := by
  rw [← total_perm (fun j => mul (L j) (W j)) piSrc_perm, List.map_map]
  rfl

end Dreggference.Evm.P3RoundLanes

open Dreggference.Evm.P3RoundLanes in
#assert_std_axioms runs_puts step_run steps_run lanes_run laneSum_lanesW same_total
