-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxWiring
import Dsig.Piop.TwistSharedAlg

/-!
# The boundary equations of `verify_calls`

Index the defects by their **anchors** in the stacked table, exactly as in
`dsig-agg/src/wiring.rs`. A free byte, an unused permutation or a padding bit in
the 2048-bit row contributes the empty equation. A digest copy in a continuation
block reads three positions, including two *different* output rows. The public
target is the extension of the right-hand sides at the same challenge.
-/

namespace Solana.QAx.Wiring

open Dsig.Emit (WiringPermInfo PermInfoHolds copyTerm)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

abbrev Pos := Nat × Nat
abbrev Table (α : Type) := Nat → Nat → α

/-- Input rows first, then output rows. `N` is the padded instance count. -/
def stacked (N : Nat) (tin tout : Table Bool) : Table Bool :=
  fun i j => if i < N then tin i j else tout (i - N) j

/-- A sum of bits in characteristic two. Repeated positions contribute with multiplicity. -/
def parity (t : Table Bool) : List Pos → Bool
  | [] => false
  | (i,j) :: ps => t i j != parity t ps

structure Equation where
  terms : List Pos
  rhs : Bool

def Equation.failed (e : Equation) (t : Table Bool) : Bool := parity t e.terms != e.rhs

def sources (N c j : Nat) : List (Nat × Nat × Nat) → List Pos
  | [] => []
  | e :: es =>
    if e.1 = c / 8 then (N + e.2.1, 8 * (8 * e.2.2 + c % 8) + j) :: sources N c j es
    else sources N c j es

theorem parity_sources (N c j : Nat) (tin tout : Table Bool) :
    ∀ es, parity (stacked N tin tout) (sources N c j es) = copyTerm tout es c j
  | [] => rfl
  | e :: es => by
    simp only [sources, copyTerm]
    split
    · rw [parity, parity_sources N c j tin tout es]
      simp [stacked, show ¬ N + e.2.1 < N by omega]
    · exact parity_sources N c j tin tout es

def inputEq (N : Nat) (w : WiringPermInfo) (x : Nat) : Equation :=
  if x < 1600 ∧ (w.masks (x / 64)).testBit (x / 8 % 8) then
    let ps := sources N (x / 8) (x % 8) w.copies
    ⟨(w.perm, x) :: (if w.chain then (N + (w.perm - 1), x) :: ps else ps),
      (w.consts (x / 8)).testBit (x % 8)⟩
  else ⟨[], false⟩

def outputEq (N : Nat) (w : WiringPermInfo) (x : Nat) : Equation :=
  match w.expect with
  | none => ⟨[], false⟩
  | some e => if x / 8 < 8 * w.expectLanes then
      ⟨[(N + w.perm, x)], (e (x / 8)).testBit (x % 8)⟩
    else ⟨[], false⟩

/-- Read the block at permutation `p` among the first `k` calls. -/
def row (dom : UInt8) (cs : List Call) (p : Nat) : Nat → Option WiringPermInfo
  | 0 => none
  | k + 1 => if callFirst cs k ≤ p then
      some (blockInfo dom cs k (p - callFirst cs k))
    else row dom cs p k

def infoAt (dom : UInt8) (cs : List Call) (p : Nat) : Option WiringPermInfo :=
  if p < callsPerms cs then row dom cs p cs.length else none

theorem infoAt_block (dom : UInt8) (cs : List Call) (i b : Nat)
    (hi : i < cs.length) (hb : b < blocks (cs.getD i noCall).len) :
    infoAt dom cs (callFirst cs i + b) = some (blockInfo dom cs i b) := by
  have hs : ∀ k, k < cs.length →
      callFirst cs (k+1) = callFirst cs k + blocks (cs.getD k noCall).len :=
    fun k hk => take_succ_sum cs (fun c => blocks c.len) k hk
  have aux : ∀ k, i < k → k ≤ cs.length →
      callFirst cs i + b < callFirst cs k ∧
      row dom cs (callFirst cs i + b) k = some (blockInfo dom cs i b) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hle
      rw [hs k (by omega), row]
      by_cases h : i = k
      · subst k
        exact ⟨by omega, by simp⟩
      · obtain ⟨hlt, hr⟩ := ih (by omega) (by omega)
        exact ⟨by omega, by rw [ite_eq_right (by omega), hr]⟩
  have := callFirst_add_le cs i hi
  unfold infoAt
  rw [ite_eq_left (by omega)]
  exact (aux _ hi (Nat.le_refl _)).2

/-- The low 11 bits select the bit in the row. The highest bit selects the side. -/
def equations (dom : UInt8) (cs : List Call) (N a : Nat) : Equation :=
  let h := a / 2048
  let inp := decide (h < N)
  match infoAt dom cs (if inp then h else h - N) with
  | none => ⟨[], false⟩
  | some w => if inp then inputEq N w (a % 2048) else outputEq N w (a % 2048)

theorem eq_input (dom : UInt8) (cs : List Call) (N p x : Nat)
    (hp : p < N) (hx : x < 2048) {w : WiringPermInfo} (hw : infoAt dom cs p = some w) :
    equations dom cs N (2048 * p + x) = inputEq N w x := by
  simp only [equations, show (2048*p+x)/2048 = p by omega, show (2048*p+x)%2048 = x by omega,
    decide_eq_true hp, ite_true, hw]

theorem eq_output (dom : UInt8) (cs : List Call) (N p x : Nat)
    (hx : x < 2048) {w : WiringPermInfo} (hw : infoAt dom cs p = some w) :
    equations dom cs N (2048 * (N + p) + x) = outputEq N w x := by
  simp [equations, show (2048*(N+p)+x)/2048 = N+p by omega,
    show (2048*(N+p)+x)%2048 = x by omega, show ¬ N + p < N by omega, hw]

/-- The range checks used here from `analyze_calls`. The verifier also checks
alignment and that a digest comes from an earlier call. -/
def fits (dom : UInt8) (cs : List Call) (N : Nat) : Bool :=
  decide (callsPerms cs ≤ N) &&
  (List.range cs.length).all fun i =>
    (List.range (blocks (cs.getD i noCall).len)).all fun b =>
      let w := blockInfo dom cs i b
      decide (w.expectLanes ≤ 4) && w.copies.all fun e => decide (e.2.1 < N ∧ e.2.2 < 4)

private theorem xor_eq (a b c d : Bool) :
    ((a != (b != c)) != d) = false → a = ((d != b) != c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem input_holds (N : Nat) (tin tout : Table Bool) (w : WiringPermInfo) (hp : w.perm < N)
    (h : ∀ x, x < 2048 → (inputEq N w x).failed (stacked N tin tout) = false)
    (l : Nat) (hl : l < 25) (k : Nat) (hk : k < 8) (hm : (w.masks l).testBit k = true)
    (j : Nat) (hj : j < 8) :
    tin w.perm (8*(8*l+k)+j) =
      (((w.consts (8*l+k)).testBit j != (w.chain && tout (w.perm-1) (8*(8*l+k)+j)))
        != copyTerm tout w.copies (8*l+k) j) := by
  let x := 8*(8*l+k)+j
  have he := h x (by unfold x; omega)
  have hx : x < 1600 := by unfold x; omega
  have hd : x / 8 = 8*l+k := by unfold x; omega
  have hr : x % 8 = j := by unfold x; omega
  have hl' : x / 64 = l := by unfold x; omega
  simp only [inputEq, hx, hl', hd, hr, show (8*l+k)%8 = k by omega, hm, and_self,
    ite_true, Equation.failed, parity] at he
  apply xor_eq
  cases hc : w.chain <;>
    simp only [hc, Bool.false_eq_true, ite_false, ite_true, parity, parity_sources] at he <;>
    simpa [stacked, hp, show ¬ N + (w.perm - 1) < N by omega, x] using he

theorem output_holds (N : Nat) (tin tout : Table Bool) (w : WiringPermInfo)
    (hw : w.expectLanes ≤ 4)
    (h : ∀ x, x < 2048 → (outputEq N w x).failed (stacked N tin tout) = false)
    (e : Nat → Nat) (he : w.expect = some e) (c : Nat) (hc : c < 8*w.expectLanes)
    (j : Nat) (hj : j < 8) : tout w.perm (8*c+j) = (e c).testBit j := by
  have heq := h (8*c+j) (by omega)
  simpa [outputEq, he, show (8*c+j)/8 = c by omega, show (8*c+j)%8 = j by omega,
    hc, Equation.failed, parity, stacked, show ¬ N + w.perm < N by omega] using heq

theorem calls_of_no_failures (dom : UInt8) (cs : List Call) (N : Nat) (tin tout : Table Bool)
    (hf : fits dom cs N = true)
    (h : ∀ a, a < 2048 * (2*N) →
      (equations dom cs N a).failed (stacked N tin tout) = false) :
    CallsEqsHold dom cs tin tout := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hf
  intro i hi b hb
  have hrow := infoAt_block dom cs i b hi hb
  have hp : callFirst cs i + b < N := by have := callFirst_add_le cs i hi; omega
  constructor
  · apply input_holds N tin tout _ hp
    intro x hx
    rw [← eq_input dom cs N _ x hp hx hrow]
    apply h; omega
  · apply output_holds N tin tout _ (hf.2 i hi b hb).1
    intro x hx
    rw [← eq_output dom cs N _ x hx hrow]
    apply h; omega


/-! ## The verifier only reads committed positions -/

theorem infoAt_spec {dom : UInt8} {cs : List Call} {p : Nat} {w : WiringPermInfo}
    (hw : infoAt dom cs p = some w) :
    ∃ i, i < cs.length ∧ ∃ b, b < blocks (cs.getD i noCall).len ∧
      blockInfo dom cs i b = w ∧ callFirst cs i + b = p := by
  unfold infoAt at hw
  split at hw
  · rename_i hp
    have aux : ∀ k, k ≤ cs.length → p < callFirst cs k → row dom cs p k = some w →
        ∃ i, i < cs.length ∧ ∃ b, b < blocks (cs.getD i noCall).len ∧
          blockInfo dom cs i b = w ∧ callFirst cs i + b = p := by
      intro k
      induction k with
      | zero => simp [row]
      | succ k ih =>
        intro hk hpk hr
        have hk' : k < cs.length := hk
        have hs : callFirst cs (k+1) = callFirst cs k + blocks (cs.getD k noCall).len :=
          take_succ_sum cs (fun c => blocks c.len) k hk'
        rw [row] at hr
        split at hr
        · exact ⟨k, hk', p - callFirst cs k, by omega, Option.some.inj hr, by omega⟩
        · exact ih (by omega) (by omega) hr
    exact aux _ (Nat.le_refl _) (by simpa [callFirst, callsPerms] using hp) hw
  · cases hw

private theorem sources_bound (N c j : Nat) (hj : j < 8) :
    ∀ es, (∀ e ∈ es, e.2.1 < N ∧ e.2.2 < 4) →
      ∀ q ∈ sources N c j es, q.1 < 2*N ∧ q.2 < 2048
  | [], _, _, h => by simp [sources] at h
  | e :: es, he, q, h => by
    have ih := sources_bound N c j hj es (fun x hx => he x (List.mem_cons_of_mem _ hx)) q
    rw [sources] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · have := he e List.mem_cons_self
        dsimp; omega
      · exact ih h
    · exact ih h

theorem terms_bound (dom : UInt8) (cs : List Call) (N : Nat) (hf : fits dom cs N = true)
    (a : Nat) (q : Pos) (hq : q ∈ (equations dom cs N a).terms) :
    q.1 < 2*N ∧ q.2 < 2048 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hf
  simp only [equations] at hq
  split at hq
  · contradiction
  · rename_i w hw
    obtain ⟨i, hi, b, hb, rfl, _⟩ := infoAt_spec hw
    have hp : (blockInfo dom cs i b).perm < N := by
      change callFirst cs i + b < N
      have := callFirst_add_le cs i hi
      omega
    split at hq
    · unfold inputEq at hq
      split at hq
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · dsimp only; omega
        · have hs := sources_bound N (a%2048/8) (a%2048%8) (by omega) _ (hf.2 i hi b hb).2 q
          split at hq
          · rcases List.mem_cons.mp hq with rfl | hq
            · dsimp only; omega
            · exact hs hq
          · exact hs hq
      · contradiction
    · unfold outputEq at hq
      split at hq
      · contradiction
      · split at hq
        · have := List.mem_singleton.mp hq
          subst q
          dsimp only; omega
        · contradiction

/-! ## Zero test, in the order of `bind_calls` -/

variable {F : Type} [LawfulIntegralDomain F]

def defect (es : Nat → Equation) (t : Table Bool) (a : Nat) : F :=
  bitVal ((es a).failed t)

theorem calls_of_zero (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool)
    (hf : fits dom cs (2^m) = true)
    (hz : ∀ a, a < 2^(11+(m+1)) →
      (defect (equations dom cs (2^m)) (stacked (2^m) tin tout) a : F) = zero) :
    CallsEqsHold dom cs tin tout := by
  apply calls_of_no_failures dom cs _ tin tout hf
  intro a ha
  have hsize : 2^(11+(m+1)) = 2048 * (2 * 2^m) := by
    rw [Nat.pow_add _ 11, Nat.pow_succ 2 m, Nat.mul_comm (2^m)]
  have h := hz a (hsize.symm ▸ ha)
  unfold defect at h
  cases he : (equations dom cs (2^m) a).failed (stacked (2^m) tin tout)
  · rfl
  · rw [he] at h
    exact absurd h LawfulIntegralDomain.zero_ne_one.symm

theorem zero_test [DecidableEq F] (S : List F) (hS : S.Nodup)
    (dom : UInt8) (cs : List Call) (m : Nat) (tin tout : Table Bool)
    (hf : fits dom cs (2^m) = true) (hno : ¬ CallsEqsHold dom cs tin tout) :
    ((tuples S (11+(m+1))).filter (fun s => decide
      (mle (defect (equations dom cs (2^m)) (stacked (2^m) tin tout)) s = zero))).length * S.length
      ≤ (11+(m+1)) * S.length ^ (11+(m+1)) := by
  apply mle_zero_count S hS
  apply Classical.byContradiction
  intro h
  exact hno (calls_of_zero (F := F) dom cs m tin tout hf fun a ha =>
    Classical.byContradiction fun hne => h ⟨a, ha, hne⟩)


/-! ## Transpose the public equations -/

/-- Incidence of a position in the left-hand side, before weighting. -/
def coeff : List Pos → Table F
  | [] => fun _ _ => zero
  | (p,x) :: ps => fun i j =>
    add (if i = p ∧ j = x then one else zero) (coeff ps i j)

def embed (t : Table Bool) : Table F := fun i j => bitVal (t i j)

def dot (n : Nat) (w t : Table F) : F :=
  sumTo (fun i => sumTo (fun j => mul (w i j) (t i j)) 2048) n

theorem bit_xor (h2 : Char2 F) (a b : Bool) :
    (bitVal (a != b) : F) = add (bitVal a) (bitVal b) := by
  cases a <;> cases b <;> simp [bitVal, add_zero, zero_add, h2]

theorem dot_add (n : Nat) (u v t : Table F) :
    dot n (fun i j => add (u i j) (v i j)) t = add (dot n u t) (dot n v t) := by
  unfold dot
  simp only [right_distrib, sumTo_add]

theorem dot_single (n : Nat) (t : Table F) (p x : Nat) (hp : p < n) (hx : x < 2048) :
    dot n (fun i j => if i = p ∧ j = x then one else zero) t = t p x := by
  unfold dot
  rw [Shared.sumTo_single _ p (fun i hi => sumTo_eq_zero _ (fun j _ => by
        simp [hi, zero_mul])) n hp,
    Shared.sumTo_single _ x (fun j hj => by simp [hj, zero_mul]) 2048 hx]
  simp [one_mul]

theorem dot_terms (h2 : Char2 F) (n : Nat) (t : Table Bool) :
    ∀ ps, (∀ q ∈ ps, q.1 < n ∧ q.2 < 2048) →
      dot n (coeff ps) (embed t) = (bitVal (parity t ps) : F)
  | [], _ => by
    simp only [dot, coeff, zero_mul]
    exact sumTo_eq_zero _ (fun _ _ => sumTo_eq_zero _ (fun _ _ => rfl))
  | (i,j) :: ps, h => by
    have hp := h (i,j) List.mem_cons_self
    rw [coeff, dot_add, dot_single n _ i j hp.1 hp.2,
      dot_terms h2 n t ps (fun q hq => h q (List.mem_cons_of_mem _ hq)), parity, bit_xor h2]
    rfl

/-- The weight placed at each table position by all anchors reading it. -/
def weight (es : Nat → Equation) (s : List F) : Table F :=
  fun i j => mle (fun a => coeff (es a).terms i j) s

def target (es : Nat → Equation) (s : List F) : F := mle (fun a => bitVal (es a).rhs) s

/-- Transposition commutes with the MLE. Neither the coefficients nor the target
use the private table. -/
theorem rearrange (h2 : Char2 F) (n : Nat) (es : Nat → Equation) (t : Table Bool) (s : List F)
    (hb : ∀ a, ∀ q ∈ (es a).terms, q.1 < n ∧ q.2 < 2048) :
    mle (defect es t) s = sub (dot n (weight es s) (embed t)) (target es s) := by
  have hd : defect es t = fun a =>
      sub (dot n (coeff (es a).terms) (embed t)) (bitVal (es a).rhs : F) := by
    funext a
    rw [dot_terms h2 n t _ (hb a), sub_char2 h2, defect, Equation.failed, bit_xor h2]
  rw [hd, mle_sub]
  unfold dot weight target
  rw [mle_sumTo (fun i a => sumTo (fun j =>
    mul (coeff (es a).terms i j) (embed t i j)) 2048) s n]
  congr 1
  apply sumTo_congr
  intro i _
  rw [mle_sumTo (fun j a => mul (coeff (es a).terms i j) (embed t i j)) s 2048]
  exact sumTo_congr _ (fun j _ => mle_scale_right _ _ s)



/-! ## Public tensor representation used by the split sumcheck -/

/-- Family order matters for gamma batching. Both factors are functions of the
initial challenge, fixed before either sumcheck. -/
structure Layout (F : Type) where
  count : Nat
  X : List F → Table F
  Y : List F → Table F

def Layout.entry (L : Layout F) (s : List F) (i j : Nat) : F :=
  sumTo (fun g => mul (L.X s g i) (L.Y s g j)) L.count

/-- A public, pointwise criterion for a family layout. It contains no table
values, proof messages or sumcheck coins. -/
def Layout.Agrees (L : Layout F) (dom : UInt8) (cs : List Call) (m : Nat) (s : List F) : Prop :=
  ∀ i, i < 2^(m+1) → ∀ j, j < 2048 →
    L.entry s i j = weight (equations dom cs (2^m)) s i j

/-- A reference factorization with one column per low address. The same
soundness theorem applies to compressed layouts with their own family counts. -/
def Layout.dense (dom : UInt8) (cs : List Call) (m : Nat) : Layout F :=
  ⟨2048, fun s g i => weight (equations dom cs (2^m)) s i g,
    fun _ g j => if g = j then one else zero⟩

theorem Layout.dense_agrees (dom : UInt8) (cs : List Call) (m : Nat) (s : List F) :
    (dense dom cs m).Agrees dom cs m s := by
  intro i _ j hj
  unfold entry dense
  dsimp only
  rw [Shared.sumTo_single _ j (fun g hg => by simp [hg, mul_zero]) 2048 hj]
  simp [mul_one]

/-! ## The converse and a chained example -/

private theorem input_ok (N : Nat) (tin tout : Table Bool) (w : WiringPermInfo)
    (hp : w.perm < N) (hh : PermInfoHolds tin tout w) (x : Nat) :
    (inputEq N w x).failed (stacked N tin tout) = false := by
  unfold inputEq
  split
  · rename_i ha
    have h := hh.1 (x/64) (by omega) (x/8%8) (by omega) ha.2 (x%8) (by omega)
    rw [show 8*(x/64)+x/8%8 = x/8 by omega, show 8*(x/8)+x%8 = x by omega] at h
    simp only [Equation.failed, parity]
    cases hc : w.chain <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, parity, parity_sources] <;>
      simp only [stacked, ite_eq_left hp, ite_eq_right (show ¬ N + (w.perm-1) < N by omega),
        Nat.add_sub_cancel_left, h, hc] <;>
      cases (w.consts (x/8)).testBit (x%8) <;> cases tout (w.perm-1) x <;>
      cases copyTerm tout w.copies (x/8) (x%8) <;> rfl
  · rfl

private theorem output_ok (N : Nat) (tin tout : Table Bool) (w : WiringPermInfo)
    (hh : PermInfoHolds tin tout w) (x : Nat) :
    (outputEq N w x).failed (stacked N tin tout) = false := by
  unfold outputEq
  split
  · rfl
  · rename_i e he
    split
    · rename_i hc
      have h := hh.2 e he (x/8) hc (x%8) (by omega)
      rw [show 8*(x/8)+x%8 = x by omega] at h
      simp [Equation.failed, parity, stacked, show ¬ N + w.perm < N by omega, h]
    · rfl

theorem no_failures_of_calls (dom : UInt8) (cs : List Call) (N : Nat) (tin tout : Table Bool)
    (hf : fits dom cs N = true) (hh : CallsEqsHold dom cs tin tout) (a : Nat) :
    (equations dom cs N a).failed (stacked N tin tout) = false := by
  have hN := of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1
  simp only [equations]
  split
  · rfl
  · rename_i w hw
    obtain ⟨i, hi, b, hb, rfl, _⟩ := infoAt_spec hw
    have hp : (blockInfo dom cs i b).perm < N := by
      change callFirst cs i + b < N
      have := callFirst_add_le cs i hi
      omega
    split
    · exact input_ok N tin tout _ hp (hh i hi b hb) _
    · exact output_ok N tin tout _ (hh i hi b hb) _

/-- Fill the inputs from the chosen outputs. This witnesses the wiring relation
alone. The permutation relation is the separate GKR obligation. -/
def fill (dom : UInt8) (cs : List Call) (tout : Table Bool) : Table Bool :=
  fun p x => match infoAt dom cs p with
  | none => false
  | some w => ((w.consts (x/8)).testBit (x%8) != (w.chain && tout (p-1) x))
                != copyTerm tout w.copies (x/8) (x%8)

theorem calls_of_fill (dom : UInt8) (cs : List Call) (tout : Table Bool)
    (ho : ∀ i, i < cs.length → ∀ b, b < blocks (cs.getD i noCall).len →
      (blockInfo dom cs i b).expect = none) :
    CallsEqsHold dom cs (fill dom cs tout) tout := by
  intro i hi b hb
  constructor
  · intro l _ k hk _ j hj
    have hr : infoAt dom cs (blockInfo dom cs i b).perm = some (blockInfo dom cs i b) :=
      infoAt_block dom cs i b hi hb
    simp only [fill, hr, show (8*(8*l+k)+j)/8 = 8*l+k by omega,
      show (8*(8*l+k)+j)%8 = j by omega]
  · intro e he
    rw [ho i hi b hb] at he
    contradiction

/-- The last call of Rust's `lanes34` fixture, with the digest producer reduced
to a single permutation. Its second block copies two lanes of that producer. -/
def chained : List Call :=
  [⟨[], none⟩, ⟨[.free 136, .digest 0 16, .const (List.replicate 5 0)], none⟩]

def exampleOut : Table Bool := fun p _ => p == 0

theorem chained_fits : fits 1 chained 4 = true := by decide +kernel

theorem chained_holds : CallsEqsHold 1 chained (fill 1 chained exampleOut) exampleOut := by
  apply calls_of_fill
  intro i hi b _
  change i < 2 at hi
  have he : (chained.getD i noCall).expect = none := by
    match i, hi with
    | 0, _ | 1, _ => rfl
    | _ + 2, h => omega
  simp only [blockInfo, he, Option.map_none, ite_self]

/-- At bit zero of input row 2, the previous output is row 1 and the copied
digest is row 0. All three table addresses are distinct. -/
theorem chained_three_terms :
    (blockInfo 1 chained 1 1).chain = true ∧
    (equations 1 chained 4 4096).terms = [(2,0), (5,0), (4,0)] ∧
    (equations 1 chained 4 4096).rhs = false ∧
    fill 1 chained exampleOut 2 0 = true ∧
    CallsEqsHold 1 chained (fill 1 chained exampleOut) exampleOut :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, chained_holds⟩

/-- Changing just that input bit produces a nonzero defect at the same anchor. -/
def changed : Table Bool := fun p x =>
  if p = 2 ∧ x = 0 then false else fill 1 chained exampleOut p x

theorem chained_changed :
    ¬ CallsEqsHold 1 chained changed exampleOut ∧
      (equations 1 chained 4 4096).failed (stacked 4 changed exampleOut) = true := by
  have h : (equations 1 chained 4 4096).failed (stacked 4 changed exampleOut) = true := by
    rw [Equation.failed, chained_three_terms.2.1, chained_three_terms.2.2.1]
    rfl
  exact ⟨fun he => Bool.noConfusion
    (h.symm.trans (no_failures_of_calls _ _ _ _ _ chained_fits he 4096)), h⟩

end Solana.QAx.Wiring

#assert_std_axioms Solana.QAx.Wiring.calls_of_zero Solana.QAx.Wiring.zero_test
  Solana.QAx.Wiring.rearrange Solana.QAx.Wiring.chained_three_terms Solana.QAx.Wiring.chained_changed
