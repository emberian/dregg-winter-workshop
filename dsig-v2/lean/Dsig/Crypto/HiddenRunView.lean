-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenRun

/-!
# `Dsig.Crypto.HiddenRunView` — what the hiding runs of a proof show is independent of the witness

`Dsig.Crypto.HiddenRun` models one verifier program and its run on padded values. Here the prover
is honest: it pads each message and product of its transparent run with the slots of its block of
the mask bank (`Tx::padded`, `Recorder::seal_prover`), and a proof is a list of such runs on one
bank, in blocks that do not overlap (`MaskLayout::at`, one after the other).

* `trace`: the messages and the products' factors of a transparent run, at fixed coins.
* `view`: what the hiding run shows before the opening: the padded messages, the padded products
  `w'`, the padded cross terms `t'`, and the opened values `z = e a + alpha`.
* `verifierOut`: the verifier's queries, hidden claims and factors, computed from the view.
  `honest_holds`, `honest_products`: on an honest view they hold of the bank exactly when the
  transparent verifier accepts, and the product check passes.
* `rebank`, `view_rebank`, `rebank_rebank`: the change of one block under which another witness
  shows the same view, and that it is an involution between the two witnesses. No coin is
  excluded: the change divides by nothing.
* `rebankAll`, `views_rebankAll`, `rebankAll_rebankAll`: the same for every run of a proof, when
  the blocks lie one after the other (`Apart`).
* `views_count`: over uniform banks of `N` slots, any test of the views has the same number of
  accepting banks for two witnesses. `views_simulated`: the same against a simulator that reads
  the views off a uniform bank and is given no witness.
* `shared_slot_shows_the_difference`, `tooth_shared_slot`: with one slot under two messages the sum
  of the two padded messages is the sum of the clear ones, and over `GF(2)` one view has two banks
  for one witness and none for the other.

The coins are fixed: this is honest-verifier zero knowledge of the interactive runs. What is left
of the proof is the opening, which answers one linear query on the bank and one evaluation claim
(`Dsig.Crypto.OpeningMask`; composed with these views in `PanZk.Zkvm.CycleSeal.nodeView_rekey`).
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The transparent run's messages and factors, and the view -/

section View

variable {R P : Type} [LawfulCommRing R]

/-- The messages and the products' factors of the transparent run, in order. -/
def trace (msg : Nat → List R → R) :
    VProg R P → Nat → List R → List R → List R → List R × List (R × R)
  | .done, _, _, _, _ => ([], [])
  | .recv k, i, dr, env, us =>
    let o := trace msg k (i + 1) dr (env ++ [msg i dr]) us
    (msg i dr :: o.1, o.2)
  | .coin k, i, dr, env, us => trace msg (k (us.headD zero)) i (dr ++ [us.headD zero]) env us.tail
  | .mul a b k, i, dr, env, us =>
    let x := a.eval (wire zero env)
    let y := b.eval (wire zero env)
    let o := trace msg k i dr (env ++ [mul x y]) us
    (o.1, (x, y) :: o.2)
  | .check _ k, i, dr, env, us => trace msg k i dr env us
  | .claim _ _ k, i, dr, env, us => trace msg k i dr env us

/-- What a run has to hide: message `i`, and the factors of product `j`. -/
structure Clear (R : Type) where
  msg : Nat → R
  a : Nat → R
  b : Nat → R

/-- A trace read by index. -/
def Clear.of (t : List R × List (R × R)) : Clear R where
  msg i := t.1.getD i zero
  a j := (t.2.getD j (zero, zero)).1
  b j := (t.2.getD j (zero, zero)).2

/-- What the verifier sees of a hiding run before the opening. -/
structure View (R : Type) where
  sent : List R
  product : List R
  cross : List R
  opened : List R

/-- **The view** of a run with clear values `w` in block `b` of the bank, at product challenge `e`:
`m_i + pad`, `a b + pad`, `alpha b + pad`, `e a + alpha`. -/
def view (b : Block) (e : R) (w : Clear R) (bank : Nat → R) : View R where
  sent := (List.range b.sends).map fun i => add (w.msg i) (bank (b.msg i))
  product := (List.range b.products).map fun j => add (mul (w.a j) (w.b j)) (bank (b.prod j))
  cross := (List.range b.products).map fun j => add (mul (bank (b.alpha j)) (w.b j)) (bank (b.cross j))
  opened := (List.range b.products).map fun j => add (mul e (w.a j)) (bank (b.alpha j))

/-! ## 2. The change of pads -/

theorem char2_cancel (h2 : Char2 R) (x q : R) : add x (mul (add one one) q) = x := by
  rw [show add one one = (zero : R) from h2, LawfulCommRing.zero_mul, add_zero]

/-- The bank under which the clear values `w'` show what `w` shows under `bank`, in block `b`. -/
def rebank (b : Block) (e : R) (w w' : Clear R) (bank : Nat → R) (s : Nat) : R :=
  if s < b.base ∨ b.base + b.slots ≤ s then bank s
  else if s < b.base + b.sends then
    add (bank s) (add (w.msg (s - b.base)) (w'.msg (s - b.base)))
  else
    let j := (s - (b.base + b.sends)) / 3
    if (s - (b.base + b.sends)) % 3 = 0 then
      add (bank s) (add (mul (w.a j) (w.b j)) (mul (w'.a j) (w'.b j)))
    else if (s - (b.base + b.sends)) % 3 = 1 then add (bank s) (mul e (add (w.a j) (w'.a j)))
    else add (bank s) (add (mul (bank (b.alpha j)) (w.b j))
      (mul (add (bank (b.alpha j)) (mul e (add (w.a j) (w'.a j)))) (w'.b j)))

section Slots

variable (b : Block) (e : R) (w w' : Clear R) (bank : Nat → R)

theorem rebank_out {s : Nat} (h : s < b.base ∨ b.base + b.slots ≤ s) : rebank b e w w' bank s = bank s := by
  unfold rebank; rw [ite_eq_left h]

theorem rebank_msg {i : Nat} (hi : i < b.sends) :
    rebank b e w w' bank (b.msg i) = add (bank (b.msg i)) (add (w.msg i) (w'.msg i)) := by
  unfold rebank
  have h1 : ¬ (b.msg i < b.base ∨ b.base + b.slots ≤ b.msg i) := by
    unfold Block.msg Block.slots; omega
  have h2 : b.msg i < b.base + b.sends := by unfold Block.msg; omega
  have h3 : b.msg i - b.base = i := by unfold Block.msg; omega
  rw [ite_eq_right h1, ite_eq_left h2, h3]

theorem slot_facts {j r : Nat} (hj : j < b.products) (hr : r < 3) :
    ¬ (b.prod j + r < b.base ∨ b.base + b.slots ≤ b.prod j + r) ∧ ¬ b.prod j + r < b.base + b.sends ∧
      (b.prod j + r - (b.base + b.sends)) / 3 = j ∧ (b.prod j + r - (b.base + b.sends)) % 3 = r := by
  unfold Block.prod Block.slots; omega

theorem rebank_prod {j : Nat} (hj : j < b.products) :
    rebank b e w w' bank (b.prod j)
      = add (bank (b.prod j)) (add (mul (w.a j) (w.b j)) (mul (w'.a j) (w'.b j))) := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_facts b hj (show 0 < 3 by decide)
  rw [Nat.add_zero] at h1 h2 h3 h4
  unfold rebank
  rw [ite_eq_right h1, ite_eq_right h2]
  simp only [h3, h4, ite_true]

theorem rebank_alpha {j : Nat} (hj : j < b.products) :
    rebank b e w w' bank (b.alpha j) = add (bank (b.alpha j)) (mul e (add (w.a j) (w'.a j))) := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_facts b hj (show 1 < 3 by decide)
  unfold rebank Block.alpha
  rw [ite_eq_right h1, ite_eq_right h2]
  simp only [h3, h4, ite_true, show ¬ (1 : Nat) = 0 by decide, ite_false]

theorem rebank_cross {j : Nat} (hj : j < b.products) :
    rebank b e w w' bank (b.cross j) = add (bank (b.cross j)) (add (mul (bank (b.alpha j)) (w.b j))
      (mul (add (bank (b.alpha j)) (mul e (add (w.a j) (w'.a j)))) (w'.b j))) := by
  obtain ⟨h1, h2, h3, h4⟩ := slot_facts b hj (show 2 < 3 by decide)
  unfold rebank Block.cross
  rw [ite_eq_right h1, ite_eq_right h2]
  simp only [h3, h4, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, ite_false]

/-- Every slot of a block is one of the four kinds. -/
theorem slot_cases {s : Nat} (h : ¬ (s < b.base ∨ b.base + b.slots ≤ s)) :
    (∃ i, i < b.sends ∧ s = b.msg i) ∨ ∃ j, j < b.products ∧ (s = b.prod j ∨ s = b.alpha j ∨ s = b.cross j) := by
  unfold Block.slots at h
  by_cases h1 : s < b.base + b.sends
  · exact Or.inl ⟨s - b.base, by omega, by unfold Block.msg; omega⟩
  · refine Or.inr ⟨(s - (b.base + b.sends)) / 3, by omega, ?_⟩
    unfold Block.alpha Block.cross Block.prod
    omega

/-- **One view, two witnesses.** Under the changed pads the clear values `w'` show the view that
`w` shows, at every coin `e`. -/
theorem view_rebank (h2 : Char2 R) : view b e w bank = view b e w' (rebank b e w w' bank) := by
  unfold view
  congr 1 <;> apply List.map_congr_left <;> intro i hi <;> have hi := List.mem_range.mp hi
  · rw [rebank_msg b e w w' bank hi]
    refine (char2_cancel h2 _ (w'.msg i)).symm.trans ?_
    field_alg
  · rw [rebank_prod b e w w' bank hi]
    refine (char2_cancel h2 _ (mul (w'.a i) (w'.b i))).symm.trans ?_
    field_alg
  · rw [rebank_alpha b e w w' bank hi, rebank_cross b e w w' bank hi]
    refine (char2_cancel h2 _ (mul (add (bank (b.alpha i)) (mul e (add (w.a i) (w'.a i)))) (w'.b i))).symm.trans ?_
    field_alg
  · rw [rebank_alpha b e w w' bank hi]
    refine (char2_cancel h2 _ (mul e (w'.a i))).symm.trans ?_
    field_alg

/-- **The change is undone by the change back**, so it is a bijection of the banks. -/
theorem rebank_rebank (h2 : Char2 R) (s : Nat) : rebank b e w' w (rebank b e w w' bank) s = bank s := by
  by_cases h : s < b.base ∨ b.base + b.slots ≤ s
  · rw [rebank_out _ _ _ _ _ h, rebank_out _ _ _ _ _ h]
  · rcases slot_cases b h with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
    · rw [rebank_msg _ _ _ _ _ hi, rebank_msg _ _ _ _ _ hi]
      refine Eq.trans ?_ (char2_cancel h2 _ (add (w.msg i) (w'.msg i)))
      field_alg
    · rw [rebank_prod _ _ _ _ _ hj, rebank_prod _ _ _ _ _ hj]
      refine Eq.trans ?_ (char2_cancel h2 _ (add (mul (w.a j) (w.b j)) (mul (w'.a j) (w'.b j))))
      field_alg
    · rw [rebank_alpha _ _ _ _ _ hj, rebank_alpha _ _ _ _ _ hj]
      refine Eq.trans ?_ (char2_cancel h2 _ (mul e (add (w.a j) (w'.a j))))
      field_alg
    · rw [rebank_cross _ _ _ _ _ hj, rebank_cross _ _ _ _ _ hj, rebank_alpha _ _ _ _ _ hj]
      refine Eq.trans ?_ (char2_cancel h2 _ (add (add (mul (bank (b.alpha j)) (w.b j))
        (mul (add (bank (b.alpha j)) (mul e (add (w.a j) (w'.a j)))) (w'.b j)))
        (mul (mul e (add (w.a j) (w'.a j))) (w.b j))))
      field_alg

end Slots

/-- The view of a block reads the bank in the block only. -/
theorem view_congr (b : Block) (e : R) (w : Clear R) (bank bank' : Nat → R)
    (h : ∀ s, b.base ≤ s → s < b.base + b.slots → bank s = bank' s) : view b e w bank = view b e w bank' := by
  unfold view
  congr 1 <;> apply List.map_congr_left <;> intro i hi <;> have hi := List.mem_range.mp hi <;>
    (try rw [h (b.msg i) (by unfold Block.msg; omega) (by unfold Block.msg Block.slots; omega)]) <;>
    (try rw [h (b.prod i) (by unfold Block.prod; omega) (by unfold Block.prod Block.slots; omega)]) <;>
    (try rw [h (b.alpha i) (by unfold Block.alpha Block.prod; omega)
      (by unfold Block.alpha Block.prod Block.slots; omega)]) <;>
    (try rw [h (b.cross i) (by unfold Block.cross Block.prod; omega)
      (by unfold Block.cross Block.prod Block.slots; omega)])

/-- The change of a block reads the bank in the block only. -/
theorem rebank_congr (b : Block) (e : R) (w w' : Clear R) (bank bank' : Nat → R)
    (h : ∀ s, b.base ≤ s → s < b.base + b.slots → bank s = bank' s) (s : Nat) (h1 : b.base ≤ s)
    (h3 : s < b.base + b.slots) : rebank b e w w' bank s = rebank b e w w' bank' s := by
  rcases slot_cases b (s := s) (by omega) with ⟨i, hi, rfl⟩ | ⟨j, hj, hs⟩
  · rw [rebank_msg _ _ _ _ _ hi, rebank_msg _ _ _ _ _ hi, h _ h1 h3]
  · have ha : bank (b.alpha j) = bank' (b.alpha j) :=
      h _ (by unfold Block.alpha Block.prod; omega) (by unfold Block.alpha Block.prod Block.slots; omega)
    rcases hs with rfl | rfl | rfl
    · rw [rebank_prod _ _ _ _ _ hj, rebank_prod _ _ _ _ _ hj, h _ h1 h3]
    · rw [rebank_alpha _ _ _ _ _ hj, rebank_alpha _ _ _ _ _ hj, h _ h1 h3]
    · rw [rebank_cross _ _ _ _ _ hj, rebank_cross _ _ _ _ _ hj, h _ h1 h3, ha]

/-! ## 3. Every run of a proof, on one bank -/

/-- One run of a proof at fixed coins: its block, its product challenge, and what it hides for
each of two witnesses. -/
structure Run (R : Type) where
  b : Block
  e : R
  w : Clear R
  w' : Clear R

/-- The run with the two witnesses exchanged. -/
def Run.swap (r : Run R) : Run R := ⟨r.b, r.e, r.w', r.w⟩

/-- The blocks lie one after the other: a run's ends where or before any later run's begins. -/
def Apart : List (Run R) → Prop
  | [] => True
  | r :: rs => (∀ q ∈ rs, r.b.base + r.b.slots ≤ q.b.base) ∧ Apart rs

/-- What the first witness shows. -/
def views (rs : List (Run R)) (bank : Nat → R) : List (View R) := rs.map fun r => view r.b r.e r.w bank

/-- The change of the whole bank: every block's. -/
def rebankAll : List (Run R) → (Nat → R) → Nat → R
  | [], bank => bank
  | r :: rs, bank => rebankAll rs (rebank r.b r.e r.w r.w' bank)

theorem rebankAll_out : ∀ (rs : List (Run R)) (bank : Nat → R) (s : Nat),
    (∀ r ∈ rs, s < r.b.base ∨ r.b.base + r.b.slots ≤ s) → rebankAll rs bank s = bank s
  | [], _, _, _ => rfl
  | r :: rs, bank, s, h => by
    show rebankAll rs _ s = _
    rw [rebankAll_out rs _ s (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      rebank_out _ _ _ _ _ (h r List.mem_cons_self)]

/-- In a run's block the whole change is the run's own. -/
theorem rebankAll_in : ∀ (rs : List (Run R)) (_ : Apart rs) (bank : Nat → R) (r : Run R) (_ : r ∈ rs)
    (s : Nat), r.b.base ≤ s → s < r.b.base + r.b.slots →
    rebankAll rs bank s = rebank r.b r.e r.w r.w' bank s
  | q :: rs, hap, bank, r, hr, s, h1, h2 => by
    show rebankAll rs (rebank q.b q.e q.w q.w' bank) s = _
    rcases List.mem_cons.mp hr with rfl | hr
    · exact rebankAll_out rs _ s fun q hq => Or.inl (Nat.lt_of_lt_of_le h2 (hap.1 q hq))
    · rw [rebankAll_in rs hap.2 _ r hr s h1 h2]
      have := hap.1 r hr
      exact rebank_congr _ _ _ _ _ _ (fun s' h1' _ => rebank_out _ _ _ _ _ (Or.inr (by omega))) s h1 h2

omit [LawfulCommRing R] in
theorem Apart.swap : ∀ {rs : List (Run R)}, Apart rs → Apart (rs.map Run.swap)
  | [], _ => trivial
  | _ :: _, h => ⟨fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact h.1 q' hq', h.2.swap⟩

/-- **One list of views, two witnesses**: under the changed bank the second witness shows, in every
run, what the first shows. -/
theorem views_rebankAll (h2 : Char2 R) (rs : List (Run R)) (hap : Apart rs) (bank : Nat → R) :
    views rs bank = views (rs.map Run.swap) (rebankAll rs bank) := by
  unfold views
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  show view r.b r.e r.w bank = view r.b r.e r.w' (rebankAll rs bank)
  rw [view_congr r.b r.e r.w' _ _ (fun s h1 h3 => rebankAll_in rs hap bank r hr s h1 h3)]
  exact view_rebank _ _ _ _ _ h2

/-- **Changing back is the identity.** -/
theorem rebankAll_rebankAll (h2 : Char2 R) (rs : List (Run R)) (hap : Apart rs) (bank : Nat → R) (s : Nat) :
    rebankAll (rs.map Run.swap) (rebankAll rs bank) s = bank s := by
  by_cases h : ∃ r ∈ rs, r.b.base ≤ s ∧ s < r.b.base + r.b.slots
  · obtain ⟨r, hr, h1, h3⟩ := h
    rw [rebankAll_in _ hap.swap _ r.swap (List.mem_map.mpr ⟨r, hr, rfl⟩) s h1 h3]
    show rebank r.b r.e r.w' r.w (rebankAll rs bank) s = _
    rw [rebank_congr _ _ _ _ _ _ (fun s' h1' h3' => rebankAll_in rs hap bank r hr s' h1' h3') s h1 h3]
    exact rebank_rebank _ _ _ _ _ h2 s
  · have ho : ∀ r ∈ rs, s < r.b.base ∨ r.b.base + r.b.slots ≤ s := fun r hr => by
      have : ¬ (r.b.base ≤ s ∧ s < r.b.base + r.b.slots) := fun hh => h ⟨r, hr, hh⟩
      omega
    rw [rebankAll_out _ _ s (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact ho q' hq'), rebankAll_out rs bank s ho]

end View

/-! ## 4. The verifier's queries are functions of the view, and true of an honest bank -/

section Honest

variable {R P : Type} [LawfulCommRing R]

/-- What the verifier computes from the view at the coins `u`: its queries, its hidden claims and
the products' factors. -/
def verifierOut (b : Block) (p : VProg R P) (u : List R) (v : View R) : Out R P :=
  hidden b (fun i _ => v.sent.getD i zero) (fun j => v.product.getD j zero) p 0 0 [] [] u

/-- The program uses exactly `s` messages and `n` products from here, at every coin
(`Tx::used_exactly`, `Recorder::seal_verifier`). -/
def Shaped : VProg R P → Nat → Nat → Prop
  | .done, s, n => s = 0 ∧ n = 0
  | .recv k, s, n => ∃ s', s = s' + 1 ∧ Shaped k s' n
  | .coin k, s, n => ∀ r, Shaped (k r) s n
  | .mul _ _ k, s, n => ∃ n', n = n' + 1 ∧ Shaped k s n'
  | .check _ k, s, n => Shaped k s n
  | .claim _ _ k, s, n => Shaped k s n

theorem trace_shape (msg : Nat → List R → R) : ∀ (p : VProg R P) (s n i : Nat) (dr env us : List R),
    Shaped p s n → (trace msg p i dr env us).1.length = s ∧ (trace msg p i dr env us).2.length = n
  | .done, _, _, _, _, _, _, h => ⟨h.1.symm, h.2.symm⟩
  | .recv k, _, n, i, dr, env, us, ⟨s', hs, h⟩ => by
    obtain ⟨h1, h2⟩ := trace_shape msg k s' n (i + 1) dr (env ++ [msg i dr]) us h
    exact ⟨by rw [hs]; exact congrArg (· + 1) h1, h2⟩
  | .coin k, s, n, i, dr, env, us, h => trace_shape msg (k (us.headD zero)) s n i _ env us.tail (h _)
  | .mul x y k, s, _, i, dr, env, us, ⟨n', hn, h⟩ => by
    obtain ⟨h1, h2⟩ := trace_shape msg k s n' i dr
      (env ++ [mul (x.eval (wire zero env)) (y.eval (wire zero env))]) us h
    exact ⟨h1, by rw [hn]; exact congrArg (· + 1) h2⟩
  | .check _ k, s, n, i, dr, env, us, h => trace_shape msg k s n i dr env us h
  | .claim _ _ k, s, n, i, dr, env, us, h => trace_shape msg k s n i dr env us h

variable [DecidableEq R]

/-- The run on messages that stand for the honest ones and products that stand for the products of
the honest factors: every product is exact, the factors are the honest ones, and the queries and
claims hold as the transparent checks do. -/
theorem honest_run (Q : P → R → Bool) (b : Block) (bank : Nat → R) (msg sent : Nat → List R → R)
    (w : Nat → R) : ∀ (p : VProg R P) (i j : Nat) (dr : List R) (env : List (Lin R)) (us : List R),
    (∀ m x, (trace msg p i dr (env.map (Lin.eval bank)) us).1[m]? = some x →
      ∀ dr', add (sent (i + m) dr') (bank (b.msg (i + m))) = x) →
    (∀ m f, (trace msg p i dr (env.map (Lin.eval bank)) us).2[m]? = some f →
      add (w (j + m)) (bank (b.prod (j + m))) = mul f.1 f.2) →
    exact b bank w j (hidden b sent w p i j dr env us).factors = true ∧
    (hidden b sent w p i j dr env us).factors.map (fun f => (f.1.eval bank, f.2.eval bank))
      = (trace msg p i dr (env.map (Lin.eval bank)) us).2 ∧
    holds Q bank (hidden b sent w p i j dr env us) = clear Q msg p i dr (env.map (Lin.eval bank)) us
  | .done, i, j, dr, env, us, _, _ => ⟨rfl, rfl, rfl⟩
  | .recv k, i, j, dr, env, us, hs, hw => by
    have h0 := hs 0 _ rfl dr
    rw [Nat.add_zero] at h0
    have he : (env ++ [Lin.padded (sent i dr) (b.msg i)]).map (Lin.eval bank)
        = env.map (Lin.eval bank) ++ [msg i dr] := by
      rw [List.map_append, List.map_singleton, Lin.eval_padded, h0]
    have ih := honest_run Q b bank msg sent w k (i + 1) j dr (env ++ [Lin.padded (sent i dr) (b.msg i)]) us
    rw [he] at ih
    exact ih (fun m x hx dr' => by
      have := hs (m + 1) x hx dr'
      rwa [show i + (m + 1) = i + 1 + m by omega] at this) hw
  | .coin k, i, j, dr, env, us, hs, hw =>
    honest_run Q b bank msg sent w (k (us.headD zero)) i j _ env us.tail hs hw
  | .mul x y k, i, j, dr, env, us, hs, hw => by
    have h0 := hw 0 _ rfl
    rw [Nat.add_zero] at h0
    have he : (env ++ [Lin.padded (w j) (b.prod j)]).map (Lin.eval bank)
        = env.map (Lin.eval bank) ++ [mul (x.eval (wire zero (env.map (Lin.eval bank))))
            (y.eval (wire zero (env.map (Lin.eval bank))))] := by
      rw [List.map_append, List.map_singleton, Lin.eval_padded, h0]
    have ih := honest_run Q b bank msg sent w k i (j + 1) dr (env ++ [Lin.padded (w j) (b.prod j)]) us
    rw [he] at ih
    obtain ⟨h1, h3, h4⟩ := ih hs (fun m f hf => by
      have := hw (m + 1) f hf
      rwa [show j + (m + 1) = j + 1 + m by omega] at this)
    refine ⟨?_, ?_, h4⟩
    · simp only [hidden, exact, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by rw [subst_eval, subst_eval]; exact h0, h1⟩
    · simp only [hidden, trace, List.map_cons, subst_eval]
      rw [h3]
  | .check x k, i, j, dr, env, us, hs, hw => by
    obtain ⟨h1, h3, h4⟩ := honest_run Q b bank msg sent w k i j dr env us hs hw
    refine ⟨h1, h3, ?_⟩
    simp only [clear, ← h4]
    simp only [holds, hidden, List.all_cons, subst_eval, Bool.and_assoc]
  | .claim q x k, i, j, dr, env, us, hs, hw => by
    obtain ⟨h1, h3, h4⟩ := honest_run Q b bank msg sent w k i j dr env us hs hw
    refine ⟨h1, h3, ?_⟩
    simp only [clear, ← h4]
    simp only [holds, hidden, List.all_cons, subst_eval, Bool.and_left_comm]

omit [DecidableEq R] in
theorem getD_range_map {α : Type} (n : Nat) (f : Nat → α) (d : α) {i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The honest prover's product check passes. -/
theorem honest_prodOk (h2 : Char2 R) (b : Block) (bank : Nat → R) (e : R) (w t z : Nat → R) :
    ∀ (fs : List (Lin R × Lin R)) (j : Nat), exact b bank w j fs = true →
      (∀ m f, fs[m]? = some f → z (j + m) = add (mul e (f.1.eval bank)) (bank (b.alpha (j + m))) ∧
        t (j + m) = add (mul (bank (b.alpha (j + m))) (f.2.eval bank)) (bank (b.cross (j + m)))) →
      prodOk b bank e w t z j fs = true
  | [], _, _, _ => rfl
  | f :: fs, j, hx, h => by
    simp only [exact, Bool.and_eq_true, decide_eq_true_eq] at hx
    have h0 := h 0 f rfl
    rw [Nat.add_zero] at h0
    simp only [prodOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, honest_prodOk h2 b bank e w t z fs (j + 1) hx.2 (fun m f' hf => by
      have := h (m + 1) f' hf
      rwa [show j + (m + 1) = j + 1 + m by omega] at this)⟩
    · rw [h0.1]
      refine Eq.trans ?_ ((zero_add _).symm.trans
        (char2_cancel h2 zero (add (mul e (f.1.eval bank)) (bank (b.alpha j)))))
      field_alg
    · rw [h0.1, h0.2, hx.1]
      refine Eq.trans ?_ ((zero_add _).symm.trans (char2_cancel h2 zero
        (add (add (mul (mul e (f.1.eval bank)) (f.2.eval bank)) (mul (bank (b.alpha j)) (f.2.eval bank)))
          (bank (b.cross j)))))
      field_alg

/-- **The queries an honest view leaves are the transparent checks.** For a program of the block's
shape, the queries and claims the verifier computes from the honest view hold of the bank exactly
when the transparent verifier accepts the honest messages, and the product check passes. The
queries' coefficients and values are functions of the view and the coins (`verifierOut`). -/
theorem honest_holds (h2 : Char2 R) (Q : P → R → Bool) (b : Block) (bank : Nat → R) (e : R) (p : VProg R P)
    (hp : Shaped p b.sends b.products) (msg : Nat → List R → R) (u : List R) :
    let v := view b e (Clear.of (trace msg p 0 [] [] u)) bank
    holds Q bank (verifierOut b p u v) = clear Q msg p 0 [] [] u ∧
      prodOk b bank e (fun j => v.product.getD j zero) (fun j => v.cross.getD j zero)
        (fun j => v.opened.getD j zero) 0 (verifierOut b p u v).factors = true := by
  intro v
  obtain ⟨hl1, hl2⟩ := trace_shape msg p b.sends b.products 0 [] [] u hp
  have hrun := honest_run Q b bank msg (fun i _ => v.sent.getD i zero) (fun j => v.product.getD j zero)
    p 0 0 [] [] u
    (fun m x hx _ => by
      obtain ⟨hm, hxe⟩ := List.getElem?_eq_some_iff.mp hx
      have hm' : m < b.sends := by rw [← hl1]; exact hm
      rw [Nat.zero_add]
      show add (v.sent.getD m zero) _ = x
      rw [show v.sent.getD m zero = _ from getD_range_map _ _ _ hm']
      show add (add (List.getD _ m zero) _) _ = x
      rw [List.getD_eq_getElem?_getD, show (trace msg p 0 [] [] u).1[m]? = some x from hx]
      refine Eq.trans ?_ (char2_cancel h2 x (bank (b.msg m)))
      show add (add x _) _ = _
      field_alg)
    (fun m f hf => by
      obtain ⟨hm, _⟩ := List.getElem?_eq_some_iff.mp hf
      have hm' : m < b.products := by rw [← hl2]; exact hm
      rw [Nat.zero_add]
      show add (v.product.getD m zero) _ = _
      rw [show v.product.getD m zero = _ from getD_range_map _ _ _ hm']
      show add (add (mul (List.getD _ m (zero, zero)).1 (List.getD _ m (zero, zero)).2) _) _ = _
      rw [List.getD_eq_getElem?_getD, show (trace msg p 0 [] [] u).2[m]? = some f from hf]
      refine Eq.trans ?_ (char2_cancel h2 (mul f.1 f.2) (bank (b.prod m)))
      show add (add (mul f.1 f.2) _) _ = _
      field_alg)
  obtain ⟨hx, hfac, hh⟩ := hrun
  refine ⟨hh, honest_prodOk h2 b bank e _ _ _ _ 0 hx (fun m f hf => ?_)⟩
  have hf' : (trace msg p 0 [] [] u).2[m]? = some (f.1.eval bank, f.2.eval bank) := by
    show (trace msg p 0 [] (([] : List (Lin R)).map (Lin.eval bank)) u).2[m]? = _
    rw [← hfac, List.getElem?_map]
    show ((verifierOut b p u v).factors[m]?).map _ = _
    rw [hf]; rfl
  obtain ⟨hm, _⟩ := List.getElem?_eq_some_iff.mp hf'
  have hm' : m < b.products := by rw [← hl2]; exact hm
  rw [Nat.zero_add]
  constructor
  · show v.opened.getD m zero = _
    rw [show v.opened.getD m zero = _ from getD_range_map _ _ _ hm']
    show add (mul e (List.getD _ m (zero, zero)).1) _ = _
    rw [List.getD_eq_getElem?_getD, hf']; rfl
  · show v.cross.getD m zero = _
    rw [show v.cross.getD m zero = _ from getD_range_map _ _ _ hm']
    show add (mul _ (List.getD _ m (zero, zero)).2) _ = _
    rw [List.getD_eq_getElem?_getD, hf']; rfl

end Honest

/-! ## 5. Uniform banks -/

section Uniform

variable {R : Type} [LawfulCommRing R]

/-- A list read as a bank. -/
def bankOf (l : List R) (s : Nat) : R := l.getD s zero

theorem mem_tuples {α : Type} (S : List α) : ∀ (n : Nat) (l : List α),
    l ∈ tuples S n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ S
  | 0, l => by
    show l ∈ [[]] ↔ _
    simp only [List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun h => List.eq_nil_of_length_eq_zero h.1⟩
  | n + 1, l => by
    show l ∈ S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs)) ↔ _
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r, hr, rs, hrs, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_tuples S n rs).mp hrs
      refine ⟨by simp [h1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons a l =>
        exact ⟨a, h2 a List.mem_cons_self, l, (mem_tuples S n l).mpr
          ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem nodup_tuples {α : Type} (S : List α) (hS : S.Nodup) : ∀ n, (tuples S n).Nodup
  | 0 => by show ([[]] : List (List α)).Nodup; simp
  | n + 1 => by
    have ih := nodup_tuples S hS n
    show (S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs))).Nodup
    refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) ih
    · refine List.Pairwise.imp (fun {a b} hab => ?_) hS
      intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj hxy).1

/-- A change of `N`-slot banks that maps those passing `p` to those passing `q` and can be undone
leaves no more banks passing `p` than `q`. -/
theorem count_le_of_change (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (N : Nat)
    (f g : (Nat → R) → Nat → R) (p q : (Nat → R) → Bool)
    (hg : ∀ l : List R, l.length = N → ∀ s, s < N →
      g (bankOf ((List.range N).map (f (bankOf l)))) s = bankOf l s)
    (hpq : ∀ l : List R, l.length = N → p (bankOf l) = true →
      q (bankOf ((List.range N).map (f (bankOf l)))) = true) :
    ((tuples S N).filter fun l => p (bankOf l)).length ≤ ((tuples S N).filter fun l => q (bankOf l)).length := by
  let F : List R → List R := fun l => (List.range N).map (f (bankOf l))
  have hinj : ∀ l l', l.length = N → l'.length = N → F l = F l' → l = l' := by
    intro l l' h h' he
    apply List.ext_getElem (h.trans h'.symm)
    intro s h1 h2
    have e1 := hg l h s (by omega)
    have e2 := hg l' h' s (by omega)
    rw [show (List.range N).map (f (bankOf l)) = (List.range N).map (f (bankOf l')) from he, e2] at e1
    simpa [bankOf, List.getD_eq_getElem?_getD, h1, h2] using e1.symm
  rw [← List.length_map (f := F)]
  apply List.Nodup.length_le_of_subset
  · refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab he => hab ?_)
      (List.Pairwise.filter _ (nodup_tuples S hS N))
    exact hinj a b (tuples_length S N a (List.mem_filter.mp ha).1)
      (tuples_length S N b (List.mem_filter.mp hb).1) he
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
    exact List.mem_filter.mpr ⟨(mem_tuples S N _).mpr ⟨by simp [F], fun x _ => hall x⟩,
      hpq l (tuples_length S N l hl1) hl2⟩

/-- The blocks lie inside the first `N` slots. -/
def Inside (N : Nat) (rs : List (Run R)) : Prop := ∀ r ∈ rs, r.b.base + r.b.slots ≤ N

theorem bankOf_range (N : Nat) (f : Nat → R) {s : Nat} (hs : s < N) : bankOf ((List.range N).map f) s = f s :=
  getD_range_map N f zero hs

theorem views_restrict (N : Nat) (rs : List (Run R)) (hin : Inside N rs) (f : Nat → R) :
    views rs (bankOf ((List.range N).map f)) = views rs f := by
  apply List.map_congr_left
  intro r hr
  exact view_congr _ _ _ _ _ fun s _ h => bankOf_range N f (Nat.lt_of_lt_of_le h (hin r hr))

theorem views_count_le (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (N : Nat)
    (rs : List (Run R)) (hap : Apart rs) (hin : Inside N rs) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (views rs (bankOf l))).length
      ≤ ((tuples S N).filter fun l => D (views (rs.map Run.swap) (bankOf l))).length := by
  have hin' : Inside N (rs.map Run.swap) := fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hin q' hq'
  refine count_le_of_change S hS hall N (rebankAll rs) (rebankAll (rs.map Run.swap))
    (fun b => D (views rs b)) (fun b => D (views (rs.map Run.swap) b)) (fun l _ s hs => ?_) (fun l _ hD => ?_)
  · have hc : ∀ s, s < N → rebankAll (rs.map Run.swap) (bankOf ((List.range N).map (rebankAll rs (bankOf l)))) s
        = rebankAll (rs.map Run.swap) (rebankAll rs (bankOf l)) s := by
      intro s hs
      by_cases h : ∃ r ∈ rs.map Run.swap, r.b.base ≤ s ∧ s < r.b.base + r.b.slots
      · obtain ⟨r, hr, h1, h3⟩ := h
        rw [rebankAll_in _ hap.swap _ r hr s h1 h3, rebankAll_in _ hap.swap _ r hr s h1 h3]
        exact rebank_congr _ _ _ _ _ _
          (fun s' _ h' => bankOf_range N _ (Nat.lt_of_lt_of_le h' (hin' r hr))) s h1 h3
      · have ho : ∀ r ∈ rs.map Run.swap, s < r.b.base ∨ r.b.base + r.b.slots ≤ s := fun r hr => by
          have : ¬ (r.b.base ≤ s ∧ s < r.b.base + r.b.slots) := fun hh => h ⟨r, hr, hh⟩
          omega
        rw [rebankAll_out _ _ s ho, rebankAll_out _ _ s ho, bankOf_range N _ hs]
    rw [hc s hs]
    exact rebankAll_rebankAll h2 rs hap _ s
  · rw [views_restrict N _ hin', ← views_rebankAll h2 rs hap]
    exact hD

omit [LawfulCommRing R] in
theorem swap_swap (rs : List (Run R)) : (rs.map Run.swap).map Run.swap = rs := by
  rw [List.map_map]; exact List.map_id _

/-- **Two witnesses cannot be told apart.** Over uniform banks of `N` slots (`S` every field
element once), any test `D` of the views of all the runs accepts the same number of banks for the
two witnesses, at any fixed coins. -/
theorem views_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (N : Nat)
    (rs : List (Run R)) (hap : Apart rs) (hin : Inside N rs) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (views rs (bankOf l))).length
      = ((tuples S N).filter fun l => D (views (rs.map Run.swap) (bankOf l))).length := by
  apply Nat.le_antisymm (views_count_le h2 S hS hall N rs hap hin D)
  have h := views_count_le h2 S hS hall N (rs.map Run.swap) hap.swap (fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hin q' hq') D
  rwa [swap_swap] at h

/-- Nothing hidden. -/
def Clear.zero : Clear R := ⟨fun _ => CommRingOps.zero, fun _ => CommRingOps.zero, fun _ => CommRingOps.zero⟩

/-- The simulator's view of a block: the pads themselves. -/
def simView (b : Block) (bank : Nat → R) : View R where
  sent := (List.range b.sends).map fun i => bank (b.msg i)
  product := (List.range b.products).map fun j => bank (b.prod j)
  cross := (List.range b.products).map fun j => bank (b.cross j)
  opened := (List.range b.products).map fun j => bank (b.alpha j)

theorem view_zero (b : Block) (e : R) (bank : Nat → R) : view b e Clear.zero bank = simView b bank := by
  simp only [view, simView, Clear.zero, LawfulCommRing.mul_zero, zero_add]

/-- **The simulator.** Given the blocks alone (no witness, no coin), it reads the views off a
uniform bank, and any test accepts as many banks of the simulator as of the honest prover. -/
theorem views_simulated (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (N : Nat)
    (rs : List (Block × R × Clear R)) (hap : Apart (rs.map fun r => ⟨r.1, r.2.1, r.2.2, Clear.zero⟩))
    (hin : ∀ r ∈ rs, r.1.base + r.1.slots ≤ N) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (rs.map fun r => view r.1 r.2.1 r.2.2 (bankOf l))).length
      = ((tuples S N).filter fun l => D (rs.map fun r => simView r.1 (bankOf l))).length := by
  have h := views_count h2 S hS hall N (rs.map fun r => ⟨r.1, r.2.1, r.2.2, Clear.zero⟩) hap
    (fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; exact hin r hr) D
  simp only [views, List.map_map] at h
  refine h.trans ?_
  congr 1
  apply List.filter_congr
  intro l _
  congr 1
  apply List.map_congr_left
  intro r _
  exact view_zero _ _ _

end Uniform

/-! ## 6. One slot under two messages -/

section Shared

/-- **A shared slot shows the difference.** If two runs send a message under the same slot, the sum
of what they show is the sum of the clear messages, for every bank. -/
theorem shared_slot_shows_the_difference {R : Type} [LawfulCommRing R] (h2 : Char2 R) (b b' : Block)
    (e e' : R) (w w' : Clear R) (i i' : Nat) (hi : i < b.sends) (hi' : i' < b'.sends)
    (hs : b.msg i = b'.msg i') (bank : Nat → R) :
    add ((view b e w bank).sent.getD i zero) ((view b' e' w' bank).sent.getD i' zero)
      = add (w.msg i) (w'.msg i') := by
  rw [show (view b e w bank).sent.getD i zero = _ from getD_range_map _ _ _ hi,
    show (view b' e' w' bank).sent.getD i' zero = _ from getD_range_map _ _ _ hi', hs]
  refine Eq.trans ?_ (char2_cancel h2 _ (bank (b'.msg i')))
  field_alg

attribute [local instance] PointerLink.boolDomain

/-- Two runs of one message each, over `GF(2)`, in the blocks at `s` and `s'`; the first witness
sends `(x, y)` and the second `(x', y')`. -/
def twoRuns (s s' : Nat) (x y x' y' : Bool) : List (Run Bool) :=
  [⟨⟨s, 1, 0⟩, false, ⟨fun _ => x, fun _ => false, fun _ => false⟩, ⟨fun _ => x', fun _ => false, fun _ => false⟩⟩,
   ⟨⟨s', 1, 0⟩, false, ⟨fun _ => y, fun _ => false, fun _ => false⟩, ⟨fun _ => y', fun _ => false, fun _ => false⟩⟩]

/-- The test "the two padded messages are equal". -/
def sameSent : List (View Bool) → Bool
  | [v, v'] => v.sent == v'.sent
  | _ => false

/-- **`Apart` is needed.** Both blocks at slot 0: the test accepts every bank of the witness that
sends `(0, 0)` and none of the one that sends `(0, 1)`. In blocks 0 and 1 it accepts two of the
four banks of each. -/
theorem tooth_shared_slot :
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views (twoRuns 0 0 false false false true) (bankOf l))).length = 4 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views ((twoRuns 0 0 false false false true).map Run.swap) (bankOf l))).length = 0 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views (twoRuns 0 1 false false false true) (bankOf l))).length = 2 ∧
    ((tuples [false, true] 2).filter fun l =>
      sameSent (views ((twoRuns 0 1 false false false true).map Run.swap) (bankOf l))).length = 2 := by
  decide

end Shared

#assert_std_axioms view_rebank rebank_rebank views_rebankAll rebankAll_rebankAll honest_run honest_holds
  views_count views_simulated shared_slot_shows_the_difference tooth_shared_slot

end Dsig.Crypto.HiddenRun
