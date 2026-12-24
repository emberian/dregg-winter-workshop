/-
# `Dsig.Kripke.ModalFixpoint` — Multi-Agent Kripke Frames, Modal $\mu$-Calculus, Epistemic Group Modalities & a Checker of Model-Checking Certificates

Constructive modal fixpoint
arithmetization on top of `Dsig.Piop.Core` and `Dsig.Piop.Ir`:
1. Sparse multi-agent Kripke frames `KripkeFrame` where out-degrees `outDeg a w` and indexed
   static `Shape B` lookup tables `(a, w, idx, u)` (`idx < outDeg a w`) are derived from the
   public or `WideAnchor`-committed frame held by the verifier (never chosen freely by the prover).
2. Full positive modal $\mu$-calculus syntax (`top`, `bot`, `atom`, `var`, `neg`, `and`, `or`,
   `dia`, `box`, `everyone` $E_G$, `common` $C_G$, `mu` $\mu X.\,\Phi(X)$, `nu` $\nu X.\,\Phi(X)$)
   with constructive finite Knaster–Tarski stabilization (`iterBot_is_least_fixpoint`,
   `iterTop_is_greatest_fixpoint`), epistemic transitive reachability equivalence
   (`commonKnowledge_iff_reachable`), and the semantic converse well-foundedness meta-theorem
   (`converseWellFounded_ind_via_before`) justifying strict `Before` rank descent for $\mu$ vs.
   rank-free post-fixpoints for $\nu$.
3. A certificate checker `verifyKripkeCert`. It reads the whole certificate, and tests the lookup
   identity at more challenges than the table and the queries have rows, so the test is exhaustive and
   the check has no error: it is neither succinct nor a PIOP. `compileKripkeToPiop` writes a descriptor
   for the same frame and formula, of which it is proved only that it tells formulas apart. What is owed
   for it is `Sat (compileKripkeToPiop M φ w) pub wit → evalModal M emptyVarEnv φ w = true`, as the Horn
   layer has for CTL and parity games. The checker's rules:
   - $\Diamond_a \varphi$ lowered to $O(1)$ `Shape B` `LookupPull`,
   - $\Box_a \varphi$ lowered to indexed `(a, w, idx, u)` non-omission `LookupPull`s over `idx < outDeg a w`,
   - $\mu X.\,\Phi(X)$ lowered to range-safe `BeforeBound` ($B = 32$) strict rank descent $\tau(u) < \tau(w)$,
   - $\nu X.\,\Phi(X)$ lowered to rank-free post-fixpoint closure $S \subseteq \Phi(S)$,
4. End-to-end `verifyKripkeCert_sound`, `verifyKripkeCert_complete`, and `theorem` refutation theorems:
   `falsifier_omitted_world_rejected`, `falsifier_box_duplicate_pull_forges`,
   `falsifier_duplicate_neighbor_pull_rejected`, `falsifier_unfounded_cycle_rejected`, and
   `falsifier_mu_vs_nu_cycle_polarity`.
-/
import Dsig.Piop.Ir

namespace Dsig.Kripke

open Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

private theorem list_all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem list_any_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem range_map_getD {α : Type} (f : Nat → α) (d : α) {n z : Nat} (hz : z < n) :
    (((List.range n).map f)[z]?).getD d = f z := by
  rw [List.getElem?_map, List.getElem?_range hz]; rfl

/-! ## 1. Multi-Agent Sparse Kripke Frame & Indexed `(a, w, idx, u)` `Shape B` Edge Table -/

structure KripkeFrame where
  numWorlds : Nat
  numAgents : Nat
  numProps : Nat
  neighbors : Nat → Nat → List Nat
  valProp : Nat → Nat → Bool

def KripkeFrame.outDeg (M : KripkeFrame) (a w : Nat) : Nat :=
  (M.neighbors a w).length

def KripkeFrame.WF (M : KripkeFrame) : Prop :=
  ∀ a, a < M.numAgents → ∀ w, w < M.numWorlds →
    (M.neighbors a w).Nodup ∧ ∀ u ∈ M.neighbors a w, u < M.numWorlds

/-- Radix $2^{15} = 32768$ so 4-tuples `[a, w, idx, u]` pack collision-freely into `Fp61` ($32768^4 = 2^{60} < p_{61}$). -/
def kripkeTupleRadix : Nat := 32768

/-- Standard 32-bit range-safe width for `BeforeBound` ($2^{33} \ll p_{61}$). -/
def kripkeRankBits : Nat := 32

def KripkeFrame.RadixSafe (M : KripkeFrame) : Bool :=
  decide (M.numAgents < kripkeTupleRadix) &&
  decide (M.numWorlds < kripkeTupleRadix) &&
  (List.range M.numAgents).all (fun a =>
    (List.range M.numWorlds).all (fun w => decide (M.outDeg a w < kripkeTupleRadix)))

def indexedEdgeRowsFor (M : KripkeFrame) (a w : Nat) : List (List Nat) :=
  (List.range (M.outDeg a w)).map (fun idx => [a, w, idx, ((M.neighbors a w)[idx]?).getD 0])

def indexedEdgeRows (M : KripkeFrame) : List (List Nat) :=
  (List.range M.numAgents).flatMap (fun a =>
    (List.range M.numWorlds).flatMap (fun w => indexedEdgeRowsFor M a w))

theorem mem_indexedEdgeRowsFor_iff (M : KripkeFrame) (a w : Nat) (row : List Nat) :
    row ∈ indexedEdgeRowsFor M a w ↔
      ∃ idx u, idx < M.outDeg a w ∧ (M.neighbors a w)[idx]? = some u ∧ row = [a, w, idx, u] := by
  unfold indexedEdgeRowsFor KripkeFrame.outDeg
  rw [List.mem_map]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    rw [List.mem_range] at hidx
    have hget : (M.neighbors a w)[idx]? = some ((M.neighbors a w)[idx]'hidx) :=
      List.getElem?_eq_getElem hidx
    refine ⟨idx, (M.neighbors a w)[idx]'hidx, hidx, hget, ?_⟩
    simp [hget]
  · rintro ⟨idx, u, hidx, hget, rfl⟩
    refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
    simp [hget]

theorem mem_indexedEdgeRows_iff (M : KripkeFrame) (a w idx u : Nat) :
    [a, w, idx, u] ∈ indexedEdgeRows M ↔
      a < M.numAgents ∧ w < M.numWorlds ∧ (M.neighbors a w)[idx]? = some u := by
  unfold indexedEdgeRows
  simp only [List.mem_flatMap, List.mem_range, mem_indexedEdgeRowsFor_iff]
  constructor
  · rintro ⟨a', ha', w', hw', idx', u', _hidx', hget, hEq⟩
    simp only [List.cons.injEq, and_true] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨ha', hw', hget⟩
  · rintro ⟨ha, hw, hget⟩
    have ⟨hidx, _⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨a, ha, w, hw, idx, u, hidx, hget, rfl⟩

private theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ y, y ∈ f a₁ → y ∈ f a₂ → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne z hz1 hz2 =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne z hz1 hz2),
      ?_⟩
    intro y hy1 z hz2 heq
    subst heq
    rcases List.mem_flatMap.mp hz2 with ⟨a₂, ha₂, hza₂⟩
    have hne : a ≠ a₂ := fun he => hl.1 (he ▸ ha₂)
    exact hdisj a List.mem_cons_self a₂ (List.mem_cons_of_mem a ha₂) hne y hy1 hza₂

theorem indexedEdgeRows_nodup (M : KripkeFrame) : (indexedEdgeRows M).Nodup := by
  unfold indexedEdgeRows
  apply nodup_flatMap_disjoint List.nodup_range
  · intro a _
    apply nodup_flatMap_disjoint List.nodup_range
    · intro w _
      unfold indexedEdgeRowsFor
      apply nodup_map_of_lt_inj _ _ (pairwise_lt_range _)
      intro i _ j _ hij hEq
      simp only [List.cons.injEq] at hEq
      omega
    · intro w₁ _ w₂ _ hne row hr1 hr2
      rcases (mem_indexedEdgeRowsFor_iff M a w₁ row).mp hr1 with ⟨_, _, _, _, rfl⟩
      rcases (mem_indexedEdgeRowsFor_iff M a w₂ _).mp hr2 with ⟨_, _, _, _, hEq⟩
      simp only [List.cons.injEq] at hEq
      exact hne hEq.2.1
  · intro a₁ _ a₂ _ hne row hr1 hr2
    rcases List.mem_flatMap.mp hr1 with ⟨w₁, _, hrw1⟩
    rcases List.mem_flatMap.mp hr2 with ⟨w₂, _, hrw2⟩
    rcases (mem_indexedEdgeRowsFor_iff M a₁ w₁ row).mp hrw1 with ⟨_, _, _, _, rfl⟩
    rcases (mem_indexedEdgeRowsFor_iff M a₂ w₂ _).mp hrw2 with ⟨_, _, _, _, hEq⟩
    simp only [List.cons.injEq] at hEq
    exact hne hEq.1

def kripkeEdgeLookupTable (M : KripkeFrame) : StaticLookupTable where
  tableId := 0
  name := "kripke_indexed_edges"
  entries := (indexedEdgeRows M).map (packTupleFp61 kripkeTupleRadix)

theorem indexedEdgeRows_bounds {M : KripkeFrame} (hWF : M.WF) (hRad : M.RadixSafe = true) :
    ∀ row ∈ indexedEdgeRows M, row.length = 4 ∧ ∀ x ∈ row, x < kripkeTupleRadix := by
  simp only [KripkeFrame.RadixSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hRad
  rcases hRad with ⟨⟨hAg, hWo⟩, hDeg⟩
  intro row hrow
  unfold indexedEdgeRows at hrow
  rcases List.mem_flatMap.mp hrow with ⟨a, haR, hrowW⟩
  rcases List.mem_flatMap.mp hrowW with ⟨w, hwR, hrowI⟩
  rw [List.mem_range] at haR hwR
  rcases (mem_indexedEdgeRowsFor_iff M a w row).mp hrowI with ⟨idx, u, hidx, hget, rfl⟩
  have huMem : u ∈ M.neighbors a w := List.mem_of_getElem? hget
  have huLtW : u < M.numWorlds := (hWF a haR w hwR).2 u huMem
  have hIdxLt : idx < kripkeTupleRadix := Nat.lt_trans hidx (hDeg a haR w hwR)
  refine ⟨rfl, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

theorem nodup_map_inj_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hfy⟩ => hnd.1 (hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hfy.symm ▸ hy),
      nodup_map_inj_on hnd.2 (fun u hu v hv =>
        hinj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv))⟩

theorem kripkeEdgeLookupTable_nodup {M : KripkeFrame} (hWF : M.WF) (hRad : M.RadixSafe = true) :
    (kripkeEdgeLookupTable M).entries.Nodup := by
  unfold kripkeEdgeLookupTable; dsimp only
  have hb := indexedEdgeRows_bounds hWF hRad
  apply nodup_map_inj_on (indexedEdgeRows_nodup M)
  intro r1 hr1 r2 hr2 hEq
  exact packTupleFp61_injective (arity := 4) (by decide : 0 < kripkeTupleRadix)
    (by decide : kripkeTupleRadix ^ 4 ≤ p61)
    (hb r1 hr1).1 (hb r2 hr2).1 (hb r1 hr1).2 (hb r2 hr2).2 hEq

theorem mem_kripkeEdgeLookupTable_iff {M : KripkeFrame} (hWF : M.WF) (hRad : M.RadixSafe = true)
    {q : List Nat} (hqLen : q.length = 4) (hqBnd : ∀ x ∈ q, x < kripkeTupleRadix) :
    packTupleFp61 kripkeTupleRadix q ∈ (kripkeEdgeLookupTable M).entries ↔
      q ∈ indexedEdgeRows M := by
  unfold kripkeEdgeLookupTable; dsimp only
  rw [List.mem_map]
  have hb := indexedEdgeRows_bounds hWF hRad
  constructor
  · rintro ⟨r, hr, hEq⟩
    have hrEq := packTupleFp61_injective (arity := 4) (by decide : 0 < kripkeTupleRadix)
      (by decide : kripkeTupleRadix ^ 4 ≤ p61)
      (hb r hr).1 hqLen (hb r hr).2 hqBnd hEq
    exact hrEq ▸ hr
  · intro hq
    exact ⟨q, hq, rfl⟩

/-! ## 2. Modal $\mu$-Calculus + Epistemic Group Modalities & Constructive Knaster–Tarski -/

inductive ModalFormula where
  | top
  | bot
  | atom (p : Nat)
  | var (x : Nat)
  | neg (φ : ModalFormula)
  | and (φ ψ : ModalFormula)
  | or (φ ψ : ModalFormula)
  | dia (a : Nat) (φ : ModalFormula)
  | box (a : Nat) (φ : ModalFormula)
  | everyone (group : List Nat) (φ : ModalFormula)
  | common (group : List Nat) (φ : ModalFormula)
  | mu (x : Nat) (body : ModalFormula)
  | nu (x : Nat) (body : ModalFormula)
  deriving DecidableEq, Repr

def ModalFormula.freeVars : ModalFormula → List Nat
  | .top | .bot | .atom _ => []
  | .var x => [x]
  | .neg φ => φ.freeVars
  | .and φ ψ | .or φ ψ => φ.freeVars ++ ψ.freeVars
  | .dia _ φ | .box _ φ | .everyone _ φ | .common _ φ => φ.freeVars
  | .mu x body | .nu x body => body.freeVars.filter (fun y => decide (y ≠ x))

def ModalFormula.maxVar : ModalFormula → Nat
  | .top | .bot | .atom _ => 0
  | .var x => x + 1
  | .neg φ | .dia _ φ | .box _ φ | .everyone _ φ | .common _ φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max φ.maxVar ψ.maxVar
  | .mu x body | .nu x body => max (x + 1) body.maxVar

theorem freeVars_lt_maxVar : ∀ (φ : ModalFormula) (x : Nat), x ∈ φ.freeVars → x < φ.maxVar
  | .top, _, hm | .bot, _, hm | .atom _, _, hm => nomatch hm
  | .var y, x, hm => by simp [ModalFormula.freeVars] at hm; subst hm; simp [ModalFormula.maxVar]
  | .neg φ, x, hm | .dia _ φ, x, hm | .box _ φ, x, hm
  | .everyone _ φ, x, hm | .common _ φ, x, hm => freeVars_lt_maxVar φ x hm
  | .and φ ψ, x, hm | .or φ ψ, x, hm => by
    rcases List.mem_append.mp hm with h1 | h2
    · have := freeVars_lt_maxVar φ x h1; simp only [ModalFormula.maxVar]; omega
    · have := freeVars_lt_maxVar ψ x h2; simp only [ModalFormula.maxVar]; omega
  | .mu y body, x, hm | .nu y body, x, hm => by
    have hb := freeVars_lt_maxVar body x (List.mem_filter.mp hm).1
    simp only [ModalFormula.maxVar]; omega

theorem maxVar_not_mem_freeVars (φ : ModalFormula) : φ.maxVar ∉ φ.freeVars :=
  fun hm => Nat.lt_irrefl _ (freeVars_lt_maxVar φ φ.maxVar hm)

def ModalFormula.WF (M : KripkeFrame) : ModalFormula → Bool
  | .top | .bot => true
  | .atom p => decide (p < M.numProps)
  | .var _ => true
  | .neg φ => decide (φ.freeVars = []) && φ.WF M
  | .and φ ψ | .or φ ψ => φ.WF M && ψ.WF M
  | .dia a φ | .box a φ => decide (a < M.numAgents) && φ.WF M
  | .everyone G φ | .common G φ => G.all (fun a => decide (a < M.numAgents)) && φ.WF M
  | .mu _ body | .nu _ body => body.WF M

abbrev WorldPred := Nat → Bool
abbrev VarEnv := Nat → WorldPred

def emptyVarEnv : VarEnv := fun _ _ => false

def updateVarEnv (env : VarEnv) (x : Nat) (P : WorldPred) : VarEnv :=
  fun y => if y = x then P else env y

def SubPred (N : Nat) (P Q : WorldPred) : Prop :=
  ∀ w, w < N → P w = true → Q w = true

def EqPred (N : Nat) (P Q : WorldPred) : Prop :=
  ∀ w, w < N → P w = Q w

def iterBot (F : WorldPred → WorldPred) : Nat → WorldPred
  | 0 => fun _ => false
  | k + 1 => F (iterBot F k)

def iterTop (F : WorldPred → WorldPred) (N : Nat) : Nat → WorldPred
  | 0 => fun w => decide (w < N)
  | k + 1 => F (iterTop F N k)

def MonotoneOn (N : Nat) (F : WorldPred → WorldPred) : Prop :=
  (∀ P w, w < N → F P w = F (fun u => decide (u < N) && P u) w) ∧
  (∀ P Q, SubPred N P Q → SubPred N (F P) (F Q))

theorem monotoneOn_congr {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F)
    {P Q : WorldPred} (hEq : EqPred N P Q) : EqPred N (F P) (F Q) := by
  intro w hw
  apply Bool.eq_iff_iff.mpr
  exact ⟨hF.2 P Q (fun u hu hpu => (hEq u hu) ▸ hpu) w hw,
         hF.2 Q P (fun u hu hqu => (hEq u hu).symm ▸ hqu) w hw⟩

private def cardPred (N : Nat) (P : WorldPred) : Nat :=
  ((List.range N).filter P).length

private theorem cardPred_le (N : Nat) (P : WorldPred) : cardPred N P ≤ N := by
  unfold cardPred
  have h := List.length_filter_le P (List.range N)
  rw [List.length_range] at h
  exact h

private theorem subPred_eq_or_card_lt {N : Nat} {P Q : WorldPred} (hSub : SubPred N P Q) :
    EqPred N P Q ∨ cardPred N P < cardPred N Q := by
  cases hDiff : (List.range N).filter (fun w => !P w && Q w) with
  | nil =>
    left
    intro w hw
    cases hpw : P w
    · cases hqw : Q w
      · rfl
      · exfalso
        have hm : w ∈ (List.range N).filter (fun u => !P u && Q u) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hw, by simp [hpw, hqw]⟩
        rw [hDiff] at hm; cases hm
    · rw [hSub w hw hpw]
  | cons w₀ _ =>
    right
    have hm : w₀ ∈ (List.range N).filter (fun u => !P u && Q u) := by
      rw [hDiff]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have hNdP : ((List.range N).filter P).Nodup := nodup_filter P List.nodup_range
    have hw₀Not : w₀ ∉ (List.range N).filter P := fun h => by
      rw [List.mem_filter, hm.2.1] at h; exact Bool.false_ne_true h.2
    have hNdCons : (w₀ :: (List.range N).filter P).Nodup := List.nodup_cons.mpr ⟨hw₀Not, hNdP⟩
    have hSubList : ∀ z ∈ w₀ :: (List.range N).filter P, z ∈ (List.range N).filter Q := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | htail
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hm.1, hm.2.2⟩
      · rw [List.mem_filter, List.mem_range] at htail ⊢
        exact ⟨htail.1, hSub z htail.1 htail.2⟩
    have hLen := nodup_sublist_len_le _ _ hNdCons hSubList
    simp only [List.length_cons] at hLen
    exact hLen

theorem iterBot_chain {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    ∀ k : Nat, SubPred N (iterBot F k) (iterBot F (k + 1))
  | 0 => fun _ _ h => by simp [iterBot] at h
  | k + 1 => hF.2 _ _ (iterBot_chain hF k)

theorem iterBot_mono_step {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    ∀ {i j : Nat}, i ≤ j → SubPred N (iterBot F i) (iterBot F j) := by
  intro i j hij
  have hd : i + (j - i) = j := by omega
  rw [← hd]
  generalize j - i = d
  induction d with
  | zero => intro w _ h; exact h
  | succ m ihm =>
    intro w hw h
    exact iterBot_chain hF (i + m) w hw (ihm w hw h)

private theorem iterBot_eq_from_step {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F)
    {k : Nat} (hEq : EqPred N (iterBot F k) (iterBot F (k + 1))) :
    ∀ d : Nat, EqPred N (iterBot F (k + d)) (iterBot F (k + d + 1))
  | 0 => hEq
  | d + 1 => by
    simp only [Nat.add_assoc]
    exact monotoneOn_congr hF (iterBot_eq_from_step hF hEq d)

/-- **Constructive Finite Knaster–Tarski Least Fixpoint (`iterBot_is_least_fixpoint`)**. -/
theorem iterBot_is_least_fixpoint {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    EqPred N (iterBot F N) (F (iterBot F N)) ∧
    ∀ S : WorldPred, SubPred N (F S) S → SubPred N (iterBot F N) S := by
  refine ⟨?_, ?_⟩
  · have stepCard : (∀ k, k ≤ N → ¬ EqPred N (iterBot F k) (iterBot F (k + 1))) →
        ∀ j, j ≤ N + 1 → j ≤ cardPred N (iterBot F j) := by
      intro hNo j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        rcases subPred_eq_or_card_lt (iterBot_chain hF m) with hEq | hLt
        · exact absurd hEq (hNo m (by omega))
        · omega
    have hNotAllFalse : ¬ (∀ k, k ≤ N → ¬ EqPred N (iterBot F k) (iterBot F (k + 1))) := by
      intro hNo
      have h1 := stepCard hNo (N + 1) (Nat.le_refl _)
      have h2 := cardPred_le N (iterBot F (N + 1))
      omega
    let eqB := fun k => (List.range N).all (fun w => iterBot F k w == iterBot F (k + 1) w)
    cases hFind : (List.range (N + 1)).filter eqB with
    | nil =>
      exfalso
      apply hNotAllFalse
      intro k hk hEqK
      have hm : k ∈ (List.range (N + 1)).filter eqB := by
        rw [List.mem_filter, List.mem_range]
        refine ⟨by omega, List.all_eq_true.mpr fun w hw => ?_⟩
        rw [List.mem_range] at hw
        exact beq_iff_eq.mpr (hEqK w hw)
      rw [hFind] at hm; cases hm
    | cons k₀ _ =>
      have hm : k₀ ∈ (List.range (N + 1)).filter eqB := by rw [hFind]; exact List.mem_cons_self
      rw [List.mem_filter, List.mem_range] at hm
      have hEqK : EqPred N (iterBot F k₀) (iterBot F (k₀ + 1)) := fun w hw =>
        beq_iff_eq.mp (List.all_eq_true.mp hm.2 w (List.mem_range.mpr hw))
      have hd : k₀ + (N - k₀) = N := by omega
      intro w hw
      have hStep := iterBot_eq_from_step hF hEqK (N - k₀) w hw
      dsimp only [iterBot] at hStep
      rw [hd] at hStep
      exact hStep
  · intro S hPre
    have aux : ∀ k, SubPred N (iterBot F k) S := by
      intro k
      induction k with
      | zero => intro _ _ h; simp [iterBot] at h
      | succ j ih => exact fun w hw h => hPre w hw (hF.2 _ _ ih w hw h)
    exact aux N

theorem iterTop_chain {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    ∀ k : Nat, SubPred N (iterTop F N (k + 1)) (iterTop F N k)
  | 0 => fun w hw _ => by simp [iterTop, hw]
  | k + 1 => hF.2 _ _ (iterTop_chain hF k)

theorem iterTop_antitone_step {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    ∀ {i j : Nat}, i ≤ j → SubPred N (iterTop F N j) (iterTop F N i) := by
  intro i j hij
  have hd : i + (j - i) = j := by omega
  rw [← hd]
  generalize j - i = d
  induction d with
  | zero => intro w _ h; exact h
  | succ m ihm =>
    intro w hw h
    exact ihm w hw (iterTop_chain hF (i + m) w hw h)

/-- **Constructive Finite Knaster–Tarski Greatest Fixpoint (`iterTop_is_greatest_fixpoint`)**. -/
theorem iterTop_is_greatest_fixpoint {N : Nat} {F : WorldPred → WorldPred} (hF : MonotoneOn N F) :
    EqPred N (iterTop F N N) (F (iterTop F N N)) ∧
    ∀ S : WorldPred, SubPred N S (F S) → SubPred N S (iterTop F N N) := by
  let Fdual : WorldPred → WorldPred :=
    fun P w => decide (w < N) && !(F (fun u => decide (u < N) && !P u) w)
  have hDualMono : MonotoneOn N Fdual := by
    refine ⟨?_, ?_⟩
    · intro P w hw
      dsimp only [Fdual]
      simp only [hw, decide_true, Bool.true_and]
      congr 1
      have h1 := hF.1 (fun u => decide (u < N) && !P u) w hw
      have h2 := hF.1 (fun u => decide (u < N) && !(decide (u < N) && P u)) w hw
      rw [h1, h2]; congr 1; funext u
      by_cases hu : u < N <;> simp [hu]
    · intro P Q hSub w hw hFP
      dsimp only [Fdual] at hFP ⊢
      simp only [hw, decide_true, Bool.true_and, Bool.not_eq_true'] at hFP ⊢
      cases hFQ : F (fun u => decide (u < N) && !Q u) w with
      | false => rfl
      | true =>
        exfalso
        have hSubRev : SubPred N (fun u => decide (u < N) && !Q u) (fun u => decide (u < N) && !P u) := by
          intro u hu hqu
          simp only [hu, decide_true, Bool.true_and, Bool.not_eq_true'] at hqu ⊢
          cases hpu : P u with
          | false => rfl
          | true => rw [hSub u hu hpu] at hqu; cases hqu
        have h1 := hF.2 _ _ hSubRev w hw hFQ
        rw [hFP] at h1; cases h1
  have hRel : ∀ (k w : Nat), w < N → iterTop F N k w = !(iterBot Fdual k w) := by
    intro k
    induction k with
    | zero => intro w hw; simp [iterTop, iterBot, hw]
    | succ m ih =>
      intro w hw
      rw [iterTop, iterBot]
      change F (iterTop F N m) w = !(decide (w < N) && !F (fun u => decide (u < N) && !(iterBot Fdual m u)) w)
      simp only [hw, decide_true, Bool.true_and, Bool.not_not]
      rw [hF.1 (iterTop F N m) w hw]
      exact monotoneOn_congr hF (fun u hu => by rw [ih u hu]) w hw
  obtain ⟨hBotFix, hBotLeast⟩ := iterBot_is_least_fixpoint hDualMono
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hRel N w hw, hBotFix w hw]
    change (!(decide (w < N) && !F (fun u => decide (u < N) && !(iterBot Fdual N u)) w)) = F (iterTop F N N) w
    simp only [hw, decide_true, Bool.true_and, Bool.not_not]
    rw [hF.1 (iterTop F N N) w hw]
    exact (monotoneOn_congr hF (fun u hu => by rw [hRel N u hu]) w hw).symm
  · intro S hPost w hw hSw
    rw [hRel N w hw]
    have hPreDual : SubPred N (Fdual (fun u => decide (u < N) && !S u)) (fun u => decide (u < N) && !S u) := by
      intro u hu hfd
      dsimp only [Fdual] at hfd
      simp only [hu, decide_true, Bool.true_and, Bool.not_eq_true'] at hfd ⊢
      cases hSu : S u with
      | false => rfl
      | true =>
        have hFS := hPost u hu hSu
        have hEqS : EqPred N S (fun z => decide (z < N) && !(decide (z < N) && !S z)) := by
          intro z hz; simp [hz]
        rw [monotoneOn_congr hF hEqS u hu] at hFS
        rw [hFS] at hfd; cases hfd
    have hSubBot := hBotLeast _ hPreDual w hw
    cases hb : iterBot Fdual N w with
    | false => rfl
    | true =>
      have hNotS := hSubBot hb
      simp [hw, hSw] at hNotS

/-- Executable modal $\mu$-calculus evaluator over a finite `KripkeFrame`. -/
def evalModal (M : KripkeFrame) (env : VarEnv) : ModalFormula → WorldPred
  | .top => fun w => decide (w < M.numWorlds)
  | .bot => fun _ => false
  | .atom p => fun w => decide (w < M.numWorlds) && M.valProp p w
  | .var x => fun w => decide (w < M.numWorlds) && env x w
  | .neg φ => fun w => decide (w < M.numWorlds) && !(evalModal M env φ w)
  | .and φ ψ => fun w => evalModal M env φ w && evalModal M env ψ w
  | .or φ ψ => fun w => evalModal M env φ w || evalModal M env ψ w
  | .dia a φ => fun w => decide (w < M.numWorlds) && (M.neighbors a w).any (evalModal M env φ)
  | .box a φ => fun w => decide (w < M.numWorlds) && (M.neighbors a w).all (evalModal M env φ)
  | .everyone G φ => fun w =>
      decide (w < M.numWorlds) && G.all (fun a => (M.neighbors a w).all (evalModal M env φ))
  | .common G φ =>
      iterTop (fun X w =>
        decide (w < M.numWorlds) &&
        G.all (fun a => (M.neighbors a w).all (fun u => evalModal M env φ u && X u)))
        M.numWorlds M.numWorlds
  | .mu x body =>
      iterBot (fun X => evalModal M (updateVarEnv env x X) body) M.numWorlds
  | .nu x body =>
      iterTop (fun X => evalModal M (updateVarEnv env x X) body) M.numWorlds M.numWorlds

theorem evalModal_congr_freeVars (M : KripkeFrame) (hM : M.WF) :
    ∀ (φ : ModalFormula) (env₁ env₂ : VarEnv),
      φ.WF M = true →
      (∀ x ∈ φ.freeVars, EqPred M.numWorlds (env₁ x) (env₂ x)) →
      EqPred M.numWorlds (evalModal M env₁ φ) (evalModal M env₂ φ)
  | .top, _, _, _, _, _, _ => rfl
  | .bot, _, _, _, _, _, _ => rfl
  | .atom _, _, _, _, _, _, _ => rfl
  | .var x, env₁, env₂, _, hEq, w, hw => by
    simp only [evalModal, hw, decide_true, Bool.true_and]
    exact hEq x List.mem_cons_self w hw
  | .neg φ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    have ih := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2 hEq w hw
    simp [evalModal, hw, ih]
  | .and φ ψ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    have ih1 := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.1
      (fun x hx => hEq x (List.mem_append.mpr (.inl hx))) w hw
    have ih2 := evalModal_congr_freeVars M hM ψ env₁ env₂ hWF.2
      (fun x hx => hEq x (List.mem_append.mpr (.inr hx))) w hw
    simp [evalModal, ih1, ih2]
  | .or φ ψ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    have ih1 := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.1
      (fun x hx => hEq x (List.mem_append.mpr (.inl hx))) w hw
    have ih2 := evalModal_congr_freeVars M hM ψ env₁ env₂ hWF.2
      (fun x hx => hEq x (List.mem_append.mpr (.inr hx))) w hw
    simp [evalModal, ih1, ih2]
  | .dia a φ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    have ih := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2 hEq
    have hNb := (hM a hWF.1 w hw).2
    simp only [evalModal, hw, decide_true, Bool.true_and]
    apply list_any_congr_mem
    intro u hu; exact ih u (hNb u hu)
  | .box a φ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    have ih := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2 hEq
    have hNb := (hM a hWF.1 w hw).2
    simp only [evalModal, hw, decide_true, Bool.true_and]
    apply list_all_congr_mem
    intro u hu; exact ih u (hNb u hu)
  | .everyone G φ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    have ih := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2 hEq
    simp only [evalModal, hw, decide_true, Bool.true_and]
    apply list_all_congr_mem; intro a ha
    apply list_all_congr_mem; intro u hu
    exact ih u ((hM a (hWF.1 a ha) w hw).2 u hu)
  | .common G φ, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    have ih := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2 hEq
    unfold evalModal
    have stepEq : ∀ (k v : Nat), v < M.numWorlds →
        iterTop (fun X z => decide (z < M.numWorlds) &&
          G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env₁ φ u && X u))) M.numWorlds k v =
        iterTop (fun X z => decide (z < M.numWorlds) &&
          G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env₂ φ u && X u))) M.numWorlds k v := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro v hv
        simp only [iterTop, hv, decide_true, Bool.true_and]
        apply list_all_congr_mem; intro a ha
        apply list_all_congr_mem; intro u hu
        have huLt := (hM a (hWF.1 a ha) v hv).2 u hu
        rw [ih u huLt, ihm u huLt]
    exact stepEq M.numWorlds w hw
  | .mu x body, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF] at hWF
    unfold evalModal
    have stepEq : ∀ (k v : Nat), v < M.numWorlds →
        iterBot (fun X => evalModal M (updateVarEnv env₁ x X) body) k v =
        iterBot (fun X => evalModal M (updateVarEnv env₂ x X) body) k v := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro v hv
        simp only [iterBot]
        refine evalModal_congr_freeVars M hM body _ _ hWF (fun y hy z hz => ?_) v hv
        unfold updateVarEnv
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte]; exact ihm z hz
        · simp only [hyx, ↓reduceIte]
          exact hEq y (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩) z hz
    exact stepEq M.numWorlds w hw
  | .nu x body, env₁, env₂, hWF, hEq, w, hw => by
    simp only [ModalFormula.WF] at hWF
    unfold evalModal
    have stepEq : ∀ (k v : Nat), v < M.numWorlds →
        iterTop (fun X => evalModal M (updateVarEnv env₁ x X) body) M.numWorlds k v =
        iterTop (fun X => evalModal M (updateVarEnv env₂ x X) body) M.numWorlds k v := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro v hv
        simp only [iterTop]
        refine evalModal_congr_freeVars M hM body _ _ hWF (fun y hy z hz => ?_) v hv
        unfold updateVarEnv
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte]; exact ihm z hz
        · simp only [hyx, ↓reduceIte]
          exact hEq y (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩) z hz
    exact stepEq M.numWorlds w hw

theorem evalModal_mono (M : KripkeFrame) (hM : M.WF) :
    ∀ (φ : ModalFormula) (env₁ env₂ : VarEnv),
      φ.WF M = true →
      (∀ x, SubPred M.numWorlds (env₁ x) (env₂ x)) →
      SubPred M.numWorlds (evalModal M env₁ φ) (evalModal M env₂ φ)
  | .top, _, _, _, _, _, _, h => h
  | .bot, _, _, _, _, _, _, h => h
  | .atom _, _, _, _, _, _, _, h => h
  | .var x, env₁, env₂, _, hSub, w, hw, h => by
    simp only [evalModal, hw, decide_true, Bool.true_and] at h ⊢
    exact hSub x w hw h
  | .neg φ, env₁, env₂, hWF, _, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    have hCongr := evalModal_congr_freeVars M hM φ env₁ env₂ hWF.2
      (fun x hx => by rw [hWF.1] at hx; nomatch hx) w hw
    simpa only [evalModal, hCongr] using h
  | .and φ ψ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    simp only [evalModal, Bool.and_eq_true] at h ⊢
    exact ⟨evalModal_mono M hM φ env₁ env₂ hWF.1 hSub w hw h.1,
           evalModal_mono M hM ψ env₁ env₂ hWF.2 hSub w hw h.2⟩
  | .or φ ψ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    simp only [evalModal, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h1 => .inl (evalModal_mono M hM φ env₁ env₂ hWF.1 hSub w hw h1))
                 (fun h2 => .inr (evalModal_mono M hM ψ env₁ env₂ hWF.2 hSub w hw h2))
  | .dia a φ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    simp only [evalModal, hw, decide_true, Bool.true_and, List.any_eq_true] at h ⊢
    rcases h with ⟨u, hu, hφ⟩
    exact ⟨u, hu, evalModal_mono M hM φ env₁ env₂ hWF.2 hSub u ((hM a hWF.1 w hw).2 u hu) hφ⟩
  | .box a φ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    simp only [evalModal, hw, decide_true, Bool.true_and, List.all_eq_true] at h ⊢
    exact fun u hu => evalModal_mono M hM φ env₁ env₂ hWF.2 hSub u ((hM a hWF.1 w hw).2 u hu) (h u hu)
  | .everyone G φ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    simp only [evalModal, hw, decide_true, Bool.true_and, List.all_eq_true] at h ⊢
    exact fun a ha u hu =>
      evalModal_mono M hM φ env₁ env₂ hWF.2 hSub u ((hM a (hWF.1 a ha) w hw).2 u hu) (h a ha u hu)
  | .common G φ, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    unfold evalModal at h ⊢
    have stepSub : ∀ k, SubPred M.numWorlds
        (iterTop (fun X z => decide (z < M.numWorlds) &&
          G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env₁ φ u && X u))) M.numWorlds k)
        (iterTop (fun X z => decide (z < M.numWorlds) &&
          G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env₂ φ u && X u))) M.numWorlds k) := by
      intro k
      induction k with
      | zero => intro _ _ hz; exact hz
      | succ m ihm =>
        intro v hv hv1
        simp only [iterTop, hv, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true] at hv1 ⊢
        intro a ha u hu
        have huLt := (hM a (hWF.1 a ha) v hv).2 u hu
        exact ⟨evalModal_mono M hM φ env₁ env₂ hWF.2 hSub u huLt (hv1 a ha u hu).1,
               ihm u huLt (hv1 a ha u hu).2⟩
    exact stepSub M.numWorlds w hw h
  | .mu x body, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF] at hWF
    unfold evalModal at h ⊢
    have stepSub : ∀ k, SubPred M.numWorlds
        (iterBot (fun X => evalModal M (updateVarEnv env₁ x X) body) k)
        (iterBot (fun X => evalModal M (updateVarEnv env₂ x X) body) k) := by
      intro k
      induction k with
      | zero => intro _ _ hz; exact hz
      | succ m ihm =>
        refine evalModal_mono M hM body _ _ hWF (fun y => ?_)
        unfold updateVarEnv
        by_cases hyx : y = x
        · subst hyx; simp; exact ihm
        · simp [hyx]; exact hSub y
    exact stepSub M.numWorlds w hw h
  | .nu x body, env₁, env₂, hWF, hSub, w, hw, h => by
    simp only [ModalFormula.WF] at hWF
    unfold evalModal at h ⊢
    have stepSub : ∀ k, SubPred M.numWorlds
        (iterTop (fun X => evalModal M (updateVarEnv env₁ x X) body) M.numWorlds k)
        (iterTop (fun X => evalModal M (updateVarEnv env₂ x X) body) M.numWorlds k) := by
      intro k
      induction k with
      | zero => intro _ _ hz; exact hz
      | succ m ihm =>
        refine evalModal_mono M hM body _ _ hWF (fun y => ?_)
        unfold updateVarEnv
        by_cases hyx : y = x
        · subst hyx; simp; exact ihm
        · simp [hyx]; exact hSub y
    exact stepSub M.numWorlds w hw h

theorem body_monotoneOn (M : KripkeFrame) (hM : M.WF) (env : VarEnv) (x : Nat)
    (body : ModalFormula) (hBodyWF : body.WF M = true) :
    MonotoneOn M.numWorlds (fun X => evalModal M (updateVarEnv env x X) body) := by
  refine ⟨?_, ?_⟩
  · intro P w hw
    refine evalModal_congr_freeVars M hM body _ _ hBodyWF (fun y _ u hu => ?_) w hw
    unfold updateVarEnv
    by_cases hyx : y = x <;> simp [hyx, hu]
  · intro P Q hSub
    refine evalModal_mono M hM body _ _ hBodyWF (fun y u hu => ?_)
    unfold updateVarEnv
    by_cases hyx : y = x
    · subst hyx; simp; exact hSub u hu
    · simp [hyx]

/-! ### Epistemic Common Knowledge ($C_G \varphi$) $\leftrightarrow$ Transitive Group Reachability & Converse Well-Foundedness Meta-Theorem -/

def GroupStep (M : KripkeFrame) (G : List Nat) (w u : Nat) : Prop :=
  ∃ a ∈ G, u ∈ M.neighbors a w

def PlusGroupReach (M : KripkeFrame) (G : List Nat) (w v : Nat) : Prop :=
  ∃ u, GroupStep M G w u ∧ ReflTransGen (GroupStep M G) u v

theorem commonKnowledge_iff_reachable (M : KripkeFrame) (hM : M.WF) (env : VarEnv)
    (G : List Nat) (φ : ModalFormula)
    (hG : ∀ a ∈ G, a < M.numAgents)
    {w : Nat} (hw : w < M.numWorlds) :
    evalModal M env (.common G φ) w = true ↔
      ∀ v, PlusGroupReach M G w v → evalModal M env φ v = true := by
  let F : WorldPred → WorldPred := fun X z =>
    decide (z < M.numWorlds) &&
    G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env φ u && X u))
  have hFMono : MonotoneOn M.numWorlds F := by
    refine ⟨?_, ?_⟩
    · intro P z hz
      dsimp only [F]
      simp only [hz, decide_true, Bool.true_and]
      apply list_all_congr_mem; intro a ha
      apply list_all_congr_mem; intro u hu
      have huLt := (hM a (hG a ha) z hz).2 u hu
      simp [huLt]
    · intro P Q hSub z hz hf
      dsimp only [F] at hf ⊢
      simp only [hz, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true] at hf ⊢
      intro a ha u hu
      have huLt := (hM a (hG a ha) z hz).2 u hu
      exact ⟨(hf a ha u hu).1, hSub u huLt (hf a ha u hu).2⟩
  obtain ⟨hFix, hGreat⟩ := iterTop_is_greatest_fixpoint hFMono
  change iterTop F M.numWorlds M.numWorlds w = true ↔ _
  constructor
  · intro hC v ⟨u, ⟨a, ha, hu⟩, hReach⟩
    have step : ∀ {x y : Nat}, ReflTransGen (GroupStep M G) x y →
        x < M.numWorlds → evalModal M env φ x = true → iterTop F M.numWorlds M.numWorlds x = true →
        evalModal M env φ y = true := by
      intro x y hr
      induction hr with
      | refl _ => intro _ hφx _; exact hφx
      | @head x b y hxb _ ih =>
        intro hx hφx hCx
        rcases hxb with ⟨a', ha', hb⟩
        have hbLt := (hM a' (hG a' ha') x hx).2 b hb
        have hFx : F (iterTop F M.numWorlds M.numWorlds) x = true := by rwa [← hFix x hx]
        dsimp only [F] at hFx
        simp only [hx, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true] at hFx
        obtain ⟨hφb, hCb⟩ := hFx a' ha' b hb
        exact ih hbLt hφb hCb
    have hFw : F (iterTop F M.numWorlds M.numWorlds) w = true := by rwa [← hFix w hw]
    dsimp only [F] at hFw
    simp only [hw, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true] at hFw
    obtain ⟨hφu, hCu⟩ := hFw a ha u hu
    exact step hReach ((hM a (hG a ha) w hw).2 u hu) hφu hCu
  · intro hAll
    let Rstep : WorldPred → WorldPred := fun R z =>
      decide (z < M.numWorlds) &&
      (decide (z = w) || (List.range M.numWorlds).any (fun p =>
        R p && G.any (fun a => decide (z ∈ M.neighbors a p))))
    have hRMono : MonotoneOn M.numWorlds Rstep := by
      refine ⟨?_, ?_⟩
      · intro P z hz
        dsimp only [Rstep]
        simp only [hz, decide_true, Bool.true_and]
        congr 1; apply list_any_congr_mem; intro p hp
        rw [List.mem_range] at hp; simp [hp]
      · intro P Q hSub z hz hr
        dsimp only [Rstep] at hr ⊢
        simp only [hz, decide_true, Bool.true_and, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, List.mem_range] at hr ⊢
        rcases hr with hzw | ⟨p, hp, hRp, hEdge⟩
        · exact .inl hzw
        · exact .inr ⟨p, hp, hSub p hp hRp, hEdge⟩
    obtain ⟨hRFix, _⟩ := iterBot_is_least_fixpoint hRMono
    let S := iterBot Rstep M.numWorlds
    have hSw : S w = true := by
      change iterBot Rstep M.numWorlds w = true
      rw [hRFix w hw]; simp [Rstep, hw]
    have hSReach : ∀ k z, iterBot Rstep k z = true → ReflTransGen (GroupStep M G) w z := by
      intro k
      induction k with
      | zero => intro _ hz; simp [iterBot] at hz
      | succ m ihm =>
        intro z hz
        dsimp only [iterBot, Rstep] at hz
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.any_eq_true] at hz
        rcases hz.2 with rfl | ⟨p, _, hRp, a, ha, hzp⟩
        · exact .refl z
        · exact (ihm p hRp).tail ⟨a, ha, hzp⟩
    have hSPost : SubPred M.numWorlds S (F S) := by
      intro z hz hSz
      have hWz : ReflTransGen (GroupStep M G) w z := hSReach M.numWorlds z hSz
      dsimp only [F]
      simp only [hz, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true]
      intro a ha u hu
      have huLt := (hM a (hG a ha) z hz).2 u hu
      have hPlusU : PlusGroupReach M G w u := by
        cases hWz with
        | refl => exact ⟨u, ⟨a, ha, hu⟩, .refl u⟩
        | @head _ b _ hwb hbz => exact ⟨b, hwb, hbz.tail ⟨a, ha, hu⟩⟩
      have hSu : S u = true := by
        change iterBot Rstep M.numWorlds u = true
        rw [hRFix u huLt]
        dsimp only [Rstep]
        simp only [huLt, decide_true, Bool.true_and, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq]
        exact .inr ⟨z, hz, hSz, a, ha, hu⟩
      exact ⟨hAll u hPlusU, hSu⟩
    exact hGreat S hSPost w hw hSw

/-- **Semantic Converse Well-Foundedness Meta-Theorem (`converseWellFounded_ind_via_before`)**:
    When every edge `(w, u)` carries a `BeforeBound` strict rank descent $\tau(u) < \tau(w)$, the
    frame relation is conversely well-founded, justifying well-founded induction for least fixpoints
    ($\mu$) in contrast to rank-free post-fixpoint certificates for greatest fixpoints ($\nu$). -/
theorem converseWellFounded_ind_via_before (M : KripkeFrame) (hM : M.WF) (env : VarEnv)
    (a : Nat) (ha : a < M.numAgents) (φ : ModalFormula)
    (τ : Nat → Nat) (bitW : Nat) (witBits : Nat → Nat → List Fp61)
    (hBefore : ∀ w, w < M.numWorlds → ∀ u ∈ M.neighbors a w,
      checkBeforeBound ⟨τ u, τ w, bitW⟩ (witBits w u) = true)
    (hStep : ∀ w, w < M.numWorlds →
      (evalModal M env (.box a φ) w = true → evalModal M env φ w = true)) :
    ∀ w, w < M.numWorlds → evalModal M env (.box a φ) w = true ∧ evalModal M env φ w = true := by
  have ind : ∀ (r w : Nat), τ w = r → w < M.numWorlds →
      evalModal M env (.box a φ) w = true ∧ evalModal M env φ w = true := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro w hr hw
      have hBox : evalModal M env (.box a φ) w = true := by
        simp only [evalModal, hw, decide_true, Bool.true_and, List.all_eq_true]
        intro u hu
        have huLt := (hM a ha w hw).2 u hu
        have hRankLt : τ u < τ w := checkBeforeBound_sound (hBefore w hw u hu)
        exact (ih (τ u) (hr ▸ hRankLt) u rfl huLt).2
      exact ⟨hBox, hStep w hw hBox⟩
  exact fun w hw => ind (τ w) w rfl hw

/-! ## 3. Proof-Producing Compiler `compileKripkeToPiop`, Certificate Verifier & Prover -/

inductive KripkeCert where
  | leaf
  | unary (sub : KripkeCert)
  | andBoth (left right : KripkeCert)
  | orPick (pickRight : Bool) (sub : KripkeCert)
  | edgeWitness (witIdx targetWorld : Nat) (sub : KripkeCert)
  | edgeAll (pulls : List (Nat × KripkeCert))
  | everyoneAll (agentCerts : List KripkeCert)
  | everyoneCounter (agentIdx witIdx targetWorld : Nat) (sub : KripkeCert)
  | fixClosure (setBits : List Bool) (worldCerts : List KripkeCert)
  | fixRanked (setBits : List Bool) (ranks : List Nat) (bitWidth : Nat)
      (worldCerts : List (List Bool × List (Nat × List Fp61) × KripkeCert))

structure KripkeProof where
  cert : KripkeCert
  edgeMults : StaticLookupMultWitness

def bitsToPred (N : Nat) (bits : List Bool) : WorldPred :=
  fun w => decide (w < N) && bits[w]?.getD false

theorem bitsToPred_map_range (N : Nat) (P : WorldPred) :
    EqPred N (bitsToPred N ((List.range N).map P)) P := by
  intro w hw
  unfold bitsToPred
  rw [range_map_getD P false hw]
  simp [hw]

def checkKripkeCert (M : KripkeFrame) (env : VarEnv) :
    KripkeCert → ModalFormula → Nat → Bool → Option (List (List Nat))
  | .leaf, .top, w, val =>
      if decide (w < M.numWorlds) && (val == true) then some [] else none
  | .leaf, .bot, w, val =>
      if decide (w < M.numWorlds) && (val == false) then some [] else none
  | .leaf, .atom p, w, val =>
      if decide (w < M.numWorlds) && (M.valProp p w == val) then some [] else none
  | .leaf, .var x, w, val =>
      if decide (w < M.numWorlds) && (env x w == val) then some [] else none
  | .unary sub, .neg φ, w, val =>
      if decide (w < M.numWorlds) then checkKripkeCert M env sub φ w (!val) else none
  | .andBoth l r, .and φ ψ, w, true =>
      if decide (w < M.numWorlds) then
        match checkKripkeCert M env l φ w true, checkKripkeCert M env r ψ w true with
        | some q1, some q2 => some (q1 ++ q2)
        | _, _ => none
      else none
  | .orPick pickR sub, .and φ ψ, w, false =>
      if decide (w < M.numWorlds) then
        checkKripkeCert M env sub (if pickR then ψ else φ) w false
      else none
  | .orPick pickR sub, .or φ ψ, w, true =>
      if decide (w < M.numWorlds) then
        checkKripkeCert M env sub (if pickR then ψ else φ) w true
      else none
  | .andBoth l r, .or φ ψ, w, false =>
      if decide (w < M.numWorlds) then
        match checkKripkeCert M env l φ w false, checkKripkeCert M env r ψ w false with
        | some q1, some q2 => some (q1 ++ q2)
        | _, _ => none
      else none
  | .edgeWitness witIdx u sub, .dia a φ, w, true =>
      if decide (w < M.numWorlds) && decide (u < M.numWorlds) then
        match checkKripkeCert M env sub φ u true with
        | some qs => some ([a, w, witIdx, u] :: qs)
        | none => none
      else none
  | .edgeAll pulls, .dia a φ, w, false =>
      if decide (w < M.numWorlds) && decide (pulls.length = M.outDeg a w) then
        checkIndexedPulls M env a w φ false 0 pulls
      else none
  | .edgeAll pulls, .box a φ, w, true =>
      if decide (w < M.numWorlds) && decide (pulls.length = M.outDeg a w) then
        checkIndexedPulls M env a w φ true 0 pulls
      else none
  | .edgeWitness witIdx u sub, .box a φ, w, false =>
      if decide (w < M.numWorlds) && decide (u < M.numWorlds) then
        match checkKripkeCert M env sub φ u false with
        | some qs => some ([a, w, witIdx, u] :: qs)
        | none => none
      else none
  | .everyoneAll subs, .everyone G φ, w, true =>
      if decide (w < M.numWorlds) && decide (subs.length = G.length) then
        checkEveryoneList M env G φ w subs
      else none
  | .everyoneCounter agPos witIdx u sub, .everyone G φ, w, false =>
      match G[agPos]? with
      | some a =>
        if decide (w < M.numWorlds) && decide (u < M.numWorlds) then
          match checkKripkeCert M env sub φ u false with
          | some qs => some ([a, w, witIdx, u] :: qs)
          | none => none
        else none
      | none => none
  | .fixClosure setBits worldCerts, .common G φ, w, true =>
      let xFresh := φ.maxVar
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (worldCerts.length = M.numWorlds) && (bitsToPred M.numWorlds setBits w == true) then
        checkClosureWorlds M env xFresh (.everyone G (.and φ (.var xFresh))) true setBits 0 worldCerts
      else none
  | .fixRanked setBits ranks bitW worldCerts, .common G φ, w, false =>
      let xFresh := φ.maxVar
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (ranks.length = M.numWorlds) && decide (worldCerts.length = M.numWorlds) &&
         (bitsToPred M.numWorlds setBits w == false) then
        checkRankedWorlds M env xFresh (.everyone G (.and φ (.var xFresh))) false setBits ranks bitW 0 worldCerts
      else none
  | .fixRanked setBits ranks bitW worldCerts, .mu x body, w, true =>
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (ranks.length = M.numWorlds) && decide (worldCerts.length = M.numWorlds) &&
         (bitsToPred M.numWorlds setBits w == true) then
        checkRankedWorlds M env x body true setBits ranks bitW 0 worldCerts
      else none
  | .fixClosure setBits worldCerts, .mu x body, w, false =>
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (worldCerts.length = M.numWorlds) && (bitsToPred M.numWorlds setBits w == false) then
        checkClosureWorlds M env x body false setBits 0 worldCerts
      else none
  | .fixClosure setBits worldCerts, .nu x body, w, true =>
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (worldCerts.length = M.numWorlds) && (bitsToPred M.numWorlds setBits w == true) then
        checkClosureWorlds M env x body true setBits 0 worldCerts
      else none
  | .fixRanked setBits ranks bitW worldCerts, .nu x body, w, false =>
      if decide (w < M.numWorlds) && decide (setBits.length = M.numWorlds) &&
         decide (ranks.length = M.numWorlds) && decide (worldCerts.length = M.numWorlds) &&
         (bitsToPred M.numWorlds setBits w == false) then
        checkRankedWorlds M env x body false setBits ranks bitW 0 worldCerts
      else none
  | _, _, _, _ => none
where
  checkIndexedPulls (M : KripkeFrame) (env : VarEnv) (a w : Nat) (φ : ModalFormula)
      (val : Bool) (idx : Nat) : List (Nat × KripkeCert) → Option (List (List Nat))
    | [] => some []
    | (u, sub) :: rest =>
      if decide (u < M.numWorlds) then
        match checkKripkeCert M env sub φ u val, checkIndexedPulls M env a w φ val (idx + 1) rest with
        | some q1, some q2 => some ([a, w, idx, u] :: (q1 ++ q2))
        | _, _ => none
      else none
  checkEveryoneList (M : KripkeFrame) (env : VarEnv) :
      List Nat → ModalFormula → Nat → List KripkeCert → Option (List (List Nat))
    | [], _, _, [] => some []
    | a :: gs, φ, w, sub :: subs =>
      match checkKripkeCert M env sub (.box a φ) w true, checkEveryoneList M env gs φ w subs with
      | some q1, some q2 => some (q1 ++ q2)
      | _, _ => none
    | _, _, _, _ => none
  checkClosureWorlds (M : KripkeFrame) (env : VarEnv) (x : Nat) (body : ModalFormula)
      (activeVal : Bool) (setBits : List Bool) (wIdx : Nat) :
      List KripkeCert → Option (List (List Nat))
    | [] => some []
    | wCert :: rest =>
      let S := bitsToPred M.numWorlds setBits
      if S wIdx == activeVal then
        match checkKripkeCert M (updateVarEnv env x S) wCert body wIdx activeVal,
              checkClosureWorlds M env x body activeVal setBits (wIdx + 1) rest with
        | some q1, some q2 => some (q1 ++ q2)
        | _, _ => none
      else
        checkClosureWorlds M env x body activeVal setBits (wIdx + 1) rest
  checkRankedWorlds (M : KripkeFrame) (env : VarEnv) (x : Nat) (body : ModalFormula)
      (activeVal : Bool) (setBits : List Bool) (ranks : List Nat) (bitW : Nat) (wIdx : Nat) :
      List (List Bool × List (Nat × List Fp61) × KripkeCert) → Option (List (List Nat))
    | [] => some []
    | (maskBits, rankProofs, wCert) :: rest =>
      let S := bitsToPred M.numWorlds setBits
      if S wIdx == activeVal then
        let maskPred := bitsToPred M.numWorlds maskBits
        let rw := ranks[wIdx]?.getD 0
        let maskOk := decide (maskBits.length = M.numWorlds) &&
          (List.range M.numWorlds).all (fun u =>
            if maskPred u == activeVal then
              (S u == activeVal) &&
              rankProofs.any (fun p => decide (p.1 = u) && checkBeforeBound ⟨ranks[u]?.getD 0, rw, bitW⟩ p.2)
            else true)
        if maskOk then
          match checkKripkeCert M (updateVarEnv env x maskPred) wCert body wIdx activeVal,
                checkRankedWorlds M env x body activeVal setBits ranks bitW (wIdx + 1) rest with
          | some q1, some q2 => some (q1 ++ q2)
          | _, _ => none
        else none
      else
        checkRankedWorlds M env x body activeVal setBits ranks bitW (wIdx + 1) rest

/-- Check a whole certificate that `φ` holds at `rootWorld`: its rules, and that each edge it uses is in the
frame's table, by the lookup identity at more challenges than it has roots. -/
def verifyKripkeCert (M : KripkeFrame) (φ : ModalFormula) (rootWorld : Nat)
    (proof : KripkeProof) (challenges : List Fp61) : Bool :=
  M.RadixSafe &&
  φ.WF M &&
  match checkKripkeCert M emptyVarEnv proof.cert φ rootWorld true with
  | none => false
  | some rawQueries =>
    rawQueries.all (fun q => decide (q.length = 4) && q.all (fun x => decide (x < kripkeTupleRadix))) &&
    let packedQueries := rawQueries.map (packTupleFp61 kripkeTupleRadix)
    let tbl := kripkeEdgeLookupTable M
    decide (packedQueries.length < p61) &&
    decide (tbl.entries.length + packedQueries.length < challenges.length) &&
    challenges.all (fun γ => checkShapeBAt tbl proof.edgeMults packedQueries γ)

/-- Flatten subformula spine of `φ : ModalFormula` into `[subIdx, tag, arg1, arg2]` rows so
    `compileKripkeToPiop` binds `φ` structurally rather than ignoring the input formula. -/
def subformulaSpine : ModalFormula → List (List Nat)
  | .top => [[0, 0, 0]]
  | .bot => [[1, 0, 0]]
  | .atom p => [[2, p, 0]]
  | .var x => [[3, x, 0]]
  | .neg ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[4, sub.length - 1, 0]]
  | .and ψ₁ ψ₂ =>
    let s1 := subformulaSpine ψ₁
    let s2 := subformulaSpine ψ₂
    s1 ++ s2 ++ [[5, s1.length - 1, s1.length + s2.length - 1]]
  | .or ψ₁ ψ₂ =>
    let s1 := subformulaSpine ψ₁
    let s2 := subformulaSpine ψ₂
    s1 ++ s2 ++ [[6, s1.length - 1, s1.length + s2.length - 1]]
  | .dia a ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[7, a, sub.length - 1]]
  | .box a ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[8, a, sub.length - 1]]
  | .everyone gs ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[9, gs.length, sub.length - 1]]
  | .common gs ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[10, gs.length, sub.length - 1]]
  | .mu x ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[11, x, sub.length - 1]]
  | .nu x ψ =>
    let sub := subformulaSpine ψ
    sub ++ [[12, x, sub.length - 1]]

def subformulaRows (φ : ModalFormula) : List (List Nat) :=
  let sp := subformulaSpine φ
  (List.range sp.length).map fun idx => idx :: (sp[idx]?.getD [0, 0, 0])

/-- Emit the canonical `PiopDescriptor` for `(M, φ, rootWorld)`, binding `φ`'s `subformulaRows`
    into `kripke_subformulas` and pinning `rootIdx = (subformulaRows φ).length - 1`. -/
def compileKripkeToPiop (M : KripkeFrame) (φ : ModalFormula) (rootWorld : Nat) : PiopDescriptor :=
  let edgeTbl : StaticTableDecl := {
    tableId := 0
    name := "kripke_indexed_edges"
    arity := 4
    multMode := "prover_supplied_mult"
    rows := indexedEdgeRows M
  }
  let valRows := (List.range M.numProps).flatMap (fun p =>
    (List.range M.numWorlds).map (fun w => [p, w, if M.valProp p w then 1 else 0]))
  let valTbl : StaticTableDecl := {
    tableId := 1
    name := "kripke_prop_valuation"
    arity := 3
    multMode := "prover_supplied_mult"
    rows := valRows
  }
  let subRows := subformulaRows φ
  let rootSubIdx := subRows.length - 1
  let subTbl : StaticTableDecl := {
    tableId := 2
    name := "kripke_subformulas"
    arity := 4
    multMode := "prover_supplied_mult"
    rows := subRows
  }
  {
    schemaVersion := 1
    name := s!"kripke_modal_mu_w{rootWorld}_n{subRows.length}"
    primeModulus := p61
    extensionDegree := 5
    sorts := [
      { sortId := 0, name := "world_eval_and_ranks", width := 5 },
      { sortId := 1, name := "dia_witness_pulls", width := 5 },
      { sortId := 2, name := "box_indexed_pulls", width := 5 }
    ]
    staticTables := [edgeTbl, valTbl, subTbl]
    constraints := [
      .PolyGate "root_world_accepts" 0 (some rootWorld) (.sub (.col 0 1 0) (.const 1)),
      .PolyGate "root_subformula_pinned" 0 (some rootWorld) (.sub (.col 0 4 0) (.const rootSubIdx)),
      .PolyGate "world_truth_boolean" 0 none (.mul (.col 0 1 0) (.sub (.col 0 1 0) (.const 1))),
      .LookupPull "dia_edge_witness_pull" 1 0 (.col 1 0 0)
        [.col 1 1 0, .col 1 2 0, .col 1 3 0, .col 1 4 0],
      .LookupPull "box_indexed_edge_pull" 2 0 (.col 2 0 0)
        [.col 2 1 0, .col 2 2 0, .col 2 3 0, .col 2 4 0],
      .LookupPull "atom_valuation_pull" 0 1 (.const 1)
        [.col 0 0 0, .col 0 2 0, .col 0 1 0],
      .LookupPull "subformula_ast_pull" 0 2 (.const 1)
        [.col 0 4 0, .col 0 0 0, .col 0 2 0, .col 0 3 0],
      .BeforeBound "mu_strict_rank_descent" 0 (.col 0 3 0)
        (.col 0 2 1) (.col 0 2 0) kripkeRankBits
    ]
  }

theorem compileKripkeToPiop_binds_formula (M : KripkeFrame) (φ₁ φ₂ : ModalFormula) (rootWorld : Nat)
    (hEq : compileKripkeToPiop M φ₁ rootWorld = compileKripkeToPiop M φ₂ rootWorld) :
    subformulaRows φ₁ = subformulaRows φ₂ := by
  have hTbls := congrArg PiopDescriptor.staticTables hEq
  dsimp only [compileKripkeToPiop] at hTbls
  simp only [List.cons.injEq, StaticTableDecl.mk.injEq, true_and, and_true] at hTbls
  exact hTbls

/-! ## 4. End-to-End Soundness (`verifyKripkeCert_sound`) -/

private theorem common_eq_nu_desugar (M : KripkeFrame) (hM : M.WF) (env : VarEnv)
    (G : List Nat) (φ : ModalFormula)
    (hG : ∀ a ∈ G, a < M.numAgents) (hφWF : φ.WF M = true) :
    EqPred M.numWorlds (evalModal M env (.common G φ))
      (evalModal M env (.nu φ.maxVar (.everyone G (.and φ (.var φ.maxVar))))) := by
  unfold evalModal
  have hFresh := maxVar_not_mem_freeVars φ
  have step : ∀ (k w : Nat), w < M.numWorlds →
      iterTop (fun X z => decide (z < M.numWorlds) &&
        G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env φ u && X u))) M.numWorlds k w =
      iterTop (fun X => evalModal M (updateVarEnv env φ.maxVar X) (.everyone G (.and φ (.var φ.maxVar))))
        M.numWorlds k w := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro w hw
      rw [iterTop, iterTop]
      conv => rhs; rw [evalModal]
      simp only [hw, decide_true, Bool.true_and]
      apply list_all_congr_mem; intro a ha
      apply list_all_congr_mem; intro u hu
      have huLt := (hM a (hG a ha) w hw).2 u hu
      conv => rhs; rw [evalModal]
      have hφCongr := evalModal_congr_freeVars M hM φ env
        (updateVarEnv env φ.maxVar
          (iterTop (fun X => evalModal M (updateVarEnv env φ.maxVar X)
            (.everyone G (.and φ (.var φ.maxVar)))) M.numWorlds m))
        hφWF
        (fun y hy _ _ => by
          unfold updateVarEnv
          have hne : y ≠ φ.maxVar := fun he => hFresh (he ▸ hy)
          simp [hne]) u huLt
      rw [hφCongr, ihm u huLt]
      congr 1
      simp [evalModal, huLt, updateVarEnv]
  exact step M.numWorlds

private theorem sizeOf_mem_lt {α : Type} [SizeOf α] {x : α} :
    ∀ {l : List α}, x ∈ l → sizeOf x < sizeOf l
  | _ :: as, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · simp +arith
    · have ih := sizeOf_mem_lt ht
      simp +arith
      omega

private theorem checkIndexedPulls_sound (M : KripkeFrame) (env : VarEnv)
    (a w : Nat) (φ : ModalFormula) (val : Bool) :
    ∀ (idx : Nat) (pulls : List (Nat × KripkeCert)) (qs : List (List Nat)),
      (∀ (u : Nat) (c : KripkeCert) (qsub : List (List Nat)),
        (u, c) ∈ pulls →
        checkKripkeCert M env c φ u val = some qsub →
        (∀ q ∈ qsub, q ∈ indexedEdgeRows M) → evalModal M env φ u = val) →
      checkKripkeCert.checkIndexedPulls M env a w φ val idx pulls = some qs →
      (∀ q ∈ qs, q ∈ indexedEdgeRows M) →
      ∀ j, j < pulls.length →
        ∃ u, (M.neighbors a w)[idx + j]? = some u ∧ evalModal M env φ u = val
  | _, [], _, _, _, _, _, hj => by simp at hj
  | idx, (u, sub) :: rest, qs, ihSub, hChk, hEdges, j, hj => by
    unfold checkKripkeCert.checkIndexedPulls at hChk
    split at hChk
    · cases h1 : checkKripkeCert M env sub φ u val <;> rw [h1] at hChk
      · simp at hChk
      · cases h2 : checkKripkeCert.checkIndexedPulls M env a w φ val (idx + 1) rest <;> rw [h2] at hChk
        · simp at hChk
        · simp only [Option.some.injEq] at hChk; subst hChk
          have hHeadMem : [a, w, idx, u] ∈ indexedEdgeRows M := hEdges _ List.mem_cons_self
          have hGet := ((mem_indexedEdgeRows_iff M a w idx u).mp hHeadMem).2.2
          cases j with
          | zero =>
            rw [Nat.add_zero]
            refine ⟨u, hGet, ihSub u sub _ List.mem_cons_self h1 fun q hq =>
              hEdges q (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hq)))⟩
          | succ k =>
            rw [show idx + (k + 1) = (idx + 1) + k by omega]
            exact checkIndexedPulls_sound M env a w φ val (idx + 1) rest _
              (fun u' c' qsub hm => ihSub u' c' qsub (List.mem_cons_of_mem _ hm))
              h2
              (fun q hq => hEdges q (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hq))))
              k (by simp at hj; omega)
    · simp at hChk

theorem checkKripkeCert_sound (M : KripkeFrame) (hM : M.WF) :
    ∀ (cert : KripkeCert) (env : VarEnv) (φ : ModalFormula) (w : Nat) (val : Bool)
      (qs : List (List Nat)),
      φ.WF M = true →
      checkKripkeCert M env cert φ w val = some qs →
      (∀ q ∈ qs, q ∈ indexedEdgeRows M) →
      w < M.numWorlds ∧ evalModal M env φ w = val
  | .leaf, env, .top, w, val, _, _, hChk, _ => by
    simp only [checkKripkeCert] at hChk
    split at hChk <;> rename_i hCond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      exact ⟨hCond.1, by simp [evalModal, hCond.1, hCond.2]⟩
    · simp at hChk
  | .leaf, env, .bot, w, val, _, _, hChk, _ => by
    simp only [checkKripkeCert] at hChk
    split at hChk <;> rename_i hCond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      exact ⟨hCond.1, by simp [evalModal, hCond.2]⟩
    · simp at hChk
  | .leaf, env, .atom p, w, val, _, _, hChk, _ => by
    simp only [checkKripkeCert] at hChk
    split at hChk <;> rename_i hCond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      exact ⟨hCond.1, by simp [evalModal, hCond.1, hCond.2]⟩
    · simp at hChk
  | .leaf, env, .var x, w, val, _, _, hChk, _ => by
    simp only [checkKripkeCert] at hChk
    split at hChk <;> rename_i hCond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      exact ⟨hCond.1, by simp [evalModal, hCond.1, hCond.2]⟩
    · simp at hChk
  | .leaf, _, .neg _, _, _, _, _, hChk, _ => by cases hChk
  | .leaf, _, .and _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .or _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .dia _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .box _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .everyone _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .common _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .mu _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .leaf, _, .nu _ _, _, val, _, _, hChk, _ => by cases val <;> cases hChk
  | .unary sub, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ with
    | neg ψ =>
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hw
      · simp only [decide_eq_true_eq] at hw
        obtain ⟨_, hEv⟩ := checkKripkeCert_sound M hM sub env ψ w (!val) qs hWF.2 hChk hEdges
        exact ⟨hw, by simp [evalModal, hw, hEv]⟩
      · simp at hChk
    | _ => cases val <;> cases hChk
  | .andBoth l r, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    · rename_i φ₁ φ₂
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk
      · cases h1 : checkKripkeCert M env l φ₁ w true <;> rw [h1] at hChk
        · simp at hChk
        · cases h2 : checkKripkeCert M env r φ₂ w true <;> rw [h2] at hChk
          · simp at hChk
          · simp only [Option.some.injEq] at hChk; subst hChk
            have hl := checkKripkeCert_sound M hM l env φ₁ w true _ hWF.1 h1
              (fun q hq => hEdges q (List.mem_append.mpr (.inl hq)))
            have hr := checkKripkeCert_sound M hM r env φ₂ w true _ hWF.2 h2
              (fun q hq => hEdges q (List.mem_append.mpr (.inr hq)))
            exact ⟨hl.1, by simp [evalModal, hl.2, hr.2]⟩
      · simp at hChk
    · rename_i φ₁ φ₂
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk
      · cases h1 : checkKripkeCert M env l φ₁ w false <;> rw [h1] at hChk
        · simp at hChk
        · cases h2 : checkKripkeCert M env r φ₂ w false <;> rw [h2] at hChk
          · simp at hChk
          · simp only [Option.some.injEq] at hChk; subst hChk
            have hl := checkKripkeCert_sound M hM l env φ₁ w false _ hWF.1 h1
              (fun q hq => hEdges q (List.mem_append.mpr (.inl hq)))
            have hr := checkKripkeCert_sound M hM r env φ₂ w false _ hWF.2 h2
              (fun q hq => hEdges q (List.mem_append.mpr (.inr hq)))
            exact ⟨hl.1, by simp [evalModal, hl.2, hr.2]⟩
      · simp at hChk
  | .orPick pickR sub, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    · rename_i φ₁ φ₂
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk
      · cases pickR
        · have hs := checkKripkeCert_sound M hM sub env φ₁ w false qs hWF.1 hChk hEdges
          exact ⟨hs.1, by simp [evalModal, hs.2]⟩
        · have hs := checkKripkeCert_sound M hM sub env φ₂ w false qs hWF.2 hChk hEdges
          exact ⟨hs.1, by simp [evalModal, hs.2]⟩
      · simp at hChk
    · rename_i φ₁ φ₂
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk
      · cases pickR
        · have hs := checkKripkeCert_sound M hM sub env φ₁ w true qs hWF.1 hChk hEdges
          exact ⟨hs.1, by simp [evalModal, hs.2]⟩
        · have hs := checkKripkeCert_sound M hM sub env φ₂ w true qs hWF.2 hChk hEdges
          exact ⟨hs.1, by simp [evalModal, hs.2]⟩
      · simp at hChk
  | .edgeWitness witIdx u sub, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    · rename_i a ψ
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hwu
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwu
        cases hSub : checkKripkeCert M env sub ψ u true <;> rw [hSub] at hChk
        · simp at hChk
        · simp only [Option.some.injEq] at hChk; subst hChk
          have hEdgeMem : [a, w, witIdx, u] ∈ indexedEdgeRows M := hEdges _ List.mem_cons_self
          have huNb : u ∈ M.neighbors a w :=
            List.mem_of_getElem? ((mem_indexedEdgeRows_iff M a w witIdx u).mp hEdgeMem).2.2
          have hs := checkKripkeCert_sound M hM sub env ψ u true _ hWF.2 hSub
            (fun q hq => hEdges q (List.mem_cons_of_mem _ hq))
          refine ⟨hwu.1, ?_⟩
          simp only [evalModal, hwu.1, decide_true, Bool.true_and, List.any_eq_true]
          exact ⟨u, huNb, hs.2⟩
      · simp at hChk
    · rename_i a ψ
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hwu
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwu
        cases hSub : checkKripkeCert M env sub ψ u false <;> rw [hSub] at hChk
        · simp at hChk
        · simp only [Option.some.injEq] at hChk; subst hChk
          have hEdgeMem : [a, w, witIdx, u] ∈ indexedEdgeRows M := hEdges _ List.mem_cons_self
          have huNb : u ∈ M.neighbors a w :=
            List.mem_of_getElem? ((mem_indexedEdgeRows_iff M a w witIdx u).mp hEdgeMem).2.2
          have hs := checkKripkeCert_sound M hM sub env ψ u false _ hWF.2 hSub
            (fun q hq => hEdges q (List.mem_cons_of_mem _ hq))
          refine ⟨hwu.1, ?_⟩
          simp only [evalModal, hwu.1, decide_true, Bool.true_and, List.all_eq_false]
          exact ⟨u, huNb, by simp [hs.2]⟩
      · simp at hChk
  | .edgeAll pulls, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    · rename_i a ψ
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hwd
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwd
        have hAllPulls := checkIndexedPulls_sound M env a w ψ false
          0 pulls qs
          (fun u c qsub hMem hc hq => by
            have : sizeOf c < sizeOf (KripkeCert.edgeAll pulls) := by
              have hm := sizeOf_mem_lt hMem
              simp +arith at hm ⊢
              omega
            exact (checkKripkeCert_sound M hM c env ψ u false qsub hWF.2 hc hq).2)
          hChk hEdges
        refine ⟨hwd.1, ?_⟩
        simp only [evalModal, hwd.1, decide_true, Bool.true_and, List.any_eq_false]
        intro u hu
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hu
        have hjPull : j < pulls.length := by rw [hwd.2]; exact hj
        obtain ⟨u', hget', hEv'⟩ := hAllPulls j hjPull
        have hEqU : some u = some u' := by
          have h1 : (M.neighbors a w)[j]? = some u := by rw [List.getElem?_eq_getElem hj, hget]
          have h2 : (M.neighbors a w)[j]? = some u' := by simpa [Nat.zero_add] using hget'
          exact h1.symm.trans h2
        cases Option.some.inj hEqU
        simp [hEv']
      · simp at hChk
    · rename_i a ψ
      simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hwd
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwd
        have hAllPulls := checkIndexedPulls_sound M env a w ψ true
          0 pulls qs
          (fun u c qsub hMem hc hq => by
            have : sizeOf c < sizeOf (KripkeCert.edgeAll pulls) := by
              have hm := sizeOf_mem_lt hMem
              simp +arith at hm ⊢
              omega
            exact (checkKripkeCert_sound M hM c env ψ u true qsub hWF.2 hc hq).2)
          hChk hEdges
        refine ⟨hwd.1, ?_⟩
        simp only [evalModal, hwd.1, decide_true, Bool.true_and, List.all_eq_true]
        intro u hu
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hu
        have hjPull : j < pulls.length := by rw [hwd.2]; exact hj
        obtain ⟨u', hget', hEv'⟩ := hAllPulls j hjPull
        have hEqU : some u = some u' := by
          have h1 : (M.neighbors a w)[j]? = some u := by rw [List.getElem?_eq_getElem hj, hget]
          have h2 : (M.neighbors a w)[j]? = some u' := by simpa [Nat.zero_add] using hget'
          exact h1.symm.trans h2
        cases Option.some.inj hEqU
        exact hEv'
      · simp at hChk
  | .everyoneAll subs, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    rename_i G ψ
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    simp only [checkKripkeCert] at hChk
    split at hChk <;> rename_i hwl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwl
      have walk : ∀ (gs : List Nat) (cs : List KripkeCert) (qlist : List (List Nat)),
          (∀ c ∈ cs, sizeOf c < sizeOf (KripkeCert.everyoneAll subs)) →
          (∀ a ∈ gs, a < M.numAgents) →
          checkKripkeCert.checkEveryoneList M env gs ψ w cs = some qlist →
          (∀ q ∈ qlist, q ∈ indexedEdgeRows M) →
          ∀ a ∈ gs, (M.neighbors a w).all (evalModal M env ψ) = true := by
        intro gs cs
        induction cs generalizing gs with
        | nil =>
          intro qlist _ _ hc _ a ha
          cases gs <;> simp [checkKripkeCert.checkEveryoneList] at hc ha
        | cons c rest ih =>
          intro qlist hSz hgs hc hqe a' ha'
          cases gs with
          | nil => simp [checkKripkeCert.checkEveryoneList] at hc
          | cons g gs' =>
            simp only [checkKripkeCert.checkEveryoneList] at hc
            cases h1 : checkKripkeCert M env c (.box g ψ) w true <;> rw [h1] at hc
            · simp at hc
            · cases h2 : checkKripkeCert.checkEveryoneList M env gs' ψ w rest <;> rw [h2] at hc
              · simp at hc
              · simp only [Option.some.injEq] at hc; subst hc
                rcases List.mem_cons.mp ha' with rfl | htail
                · have hBoxWF : (ModalFormula.box a' ψ).WF M = true := by
                    simp [ModalFormula.WF, hgs a' List.mem_cons_self, hWF.2]
                  have : sizeOf c < sizeOf (KripkeCert.everyoneAll subs) := hSz c List.mem_cons_self
                  have hs := checkKripkeCert_sound M hM c env (.box a' ψ) w true _ hBoxWF h1
                    (fun q hq => hqe q (List.mem_append.mpr (.inl hq)))
                  simpa [evalModal, hwl.1] using hs.2
                · exact ih gs' _
                    (fun c' hc' => hSz c' (List.mem_cons_of_mem c hc'))
                    (fun b hb => hgs b (List.mem_cons_of_mem g hb)) h2
                    (fun q hq => hqe q (List.mem_append.mpr (.inr hq))) a' htail
      have hall := walk G subs qs
        (fun c hc => by have hm := sizeOf_mem_lt hc; simp +arith; omega)
        hWF.1 hChk hEdges
      exact ⟨hwl.1, by simp [evalModal, hwl.1, List.all_eq_true]; exact fun a ha u hu =>
        List.all_eq_true.mp (hall a ha) u hu⟩
    · simp at hChk
  | .everyoneCounter agPos witIdx u sub, env, φ, w, val, qs, hWF, hChk, hEdges => by
    cases φ <;> cases val <;> try cases hChk
    rename_i G ψ
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    simp only [checkKripkeCert] at hChk
    cases hAg : G[agPos]? <;> rw [hAg] at hChk
    · simp at hChk
    · rename_i a
      by_cases hwu : w < M.numWorlds ∧ u < M.numWorlds
      · simp only [hwu.1, hwu.2, decide_true, Bool.and_self, ↓reduceIte] at hChk
        cases hSub : checkKripkeCert M env sub ψ u false <;> rw [hSub] at hChk
        · simp at hChk
        · simp only [Option.some.injEq] at hChk; subst hChk
          have haMem : a ∈ G := List.mem_of_getElem? hAg
          have hEdgeMem : [a, w, witIdx, u] ∈ indexedEdgeRows M := hEdges _ List.mem_cons_self
          have huNb : u ∈ M.neighbors a w :=
            List.mem_of_getElem? ((mem_indexedEdgeRows_iff M a w witIdx u).mp hEdgeMem).2.2
          have hs := checkKripkeCert_sound M hM sub env ψ u false _ hWF.2 hSub
            (fun q hq => hEdges q (List.mem_cons_of_mem _ hq))
          refine ⟨hwu.1, ?_⟩
          simp only [evalModal, hwu.1, decide_true, Bool.true_and]
          refine List.all_eq_false.mpr ⟨a, haMem, ?_⟩
          rw [Bool.not_eq_true, List.all_eq_false]
          exact ⟨u, huNb, by rw [hs.2]; decide⟩
      · have hNot : (decide (w < M.numWorlds) && decide (u < M.numWorlds)) = false := by
          cases hw' : decide (w < M.numWorlds)
          · rfl
          · cases hu' : decide (u < M.numWorlds)
            · rfl
            · exact absurd ⟨of_decide_eq_true hw', of_decide_eq_true hu'⟩ hwu
        simp [hNot] at hChk
  | .fixClosure setBits worldCerts, env, φ, w, val, qs, hWF, hChk, hEdges => by
    have walkClosure : ∀ (x : Nat) (body : ModalFormula) (act : Bool)
        (hBodyWF : body.WF M = true)
        (wIdx : Nat) (wcs : List KripkeCert) (qlist : List (List Nat)),
        (∀ wc ∈ wcs, sizeOf wc < sizeOf (KripkeCert.fixClosure setBits worldCerts)) →
        checkKripkeCert.checkClosureWorlds M env x body act setBits wIdx wcs = some qlist →
        (∀ q ∈ qlist, q ∈ indexedEdgeRows M) →
        ∀ j, j < wcs.length → wIdx + j < M.numWorlds →
          bitsToPred M.numWorlds setBits (wIdx + j) = act →
          evalModal M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) body (wIdx + j) = act := by
      intro x body act hBodyWF wIdx wcs
      induction wcs generalizing wIdx with
      | nil => intros _ _ _ _ _ hj; simp at hj
      | cons wc rest ih =>
        intro qlist hSz hc hqe j hj hwLt hAct
        simp only [checkKripkeCert.checkClosureWorlds] at hc
        cases j with
        | zero =>
          rw [Nat.add_zero] at hwLt hAct
          simp only [hAct, beq_self_eq_true, ↓reduceIte] at hc
          cases h1 : checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) wc body wIdx act
              <;> rw [h1] at hc
          · simp at hc
          · cases h2 : checkKripkeCert.checkClosureWorlds M env x body act setBits (wIdx + 1) rest
                <;> rw [h2] at hc
            · simp at hc
            · simp only [Option.some.injEq] at hc; subst hc
              rw [Nat.add_zero]
              have : sizeOf wc < sizeOf (KripkeCert.fixClosure setBits worldCerts) := hSz wc List.mem_cons_self
              exact (checkKripkeCert_sound M hM wc _ body wIdx act _ hBodyWF h1
                (fun q hq => hqe q (List.mem_append.mpr (.inl hq)))).2
        | succ k =>
          rw [show wIdx + (k + 1) = (wIdx + 1) + k by omega] at hwLt hAct ⊢
          have hSzR : ∀ wc' ∈ rest, sizeOf wc' < sizeOf (KripkeCert.fixClosure setBits worldCerts) :=
            fun wc' hwc' => hSz wc' (List.mem_cons_of_mem wc hwc')
          split at hc
          · cases h1 : checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) wc body wIdx act
                <;> rw [h1] at hc
            · simp at hc
            · cases h2 : checkKripkeCert.checkClosureWorlds M env x body act setBits (wIdx + 1) rest
                  <;> rw [h2] at hc
              · simp at hc
              · simp only [Option.some.injEq] at hc; subst hc
                exact ih (wIdx + 1) _ hSzR h2 (fun q hq => hqe q (List.mem_append.mpr (.inr hq)))
                  k (by simp at hj; omega) hwLt hAct
          · exact ih (wIdx + 1) _ hSzR hc hqe k (by simp at hj; omega) hwLt hAct
    have hSzInit : ∀ wc ∈ worldCerts, sizeOf wc < sizeOf (KripkeCert.fixClosure setBits worldCerts) :=
      fun _ hwc => by have hm := sizeOf_mem_lt hwc; simp +arith; omega
    cases φ <;> cases val <;> try cases hChk
    · rename_i G ψ
      simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨hw, _⟩, hwcLen⟩, hSw⟩
        let xF := ψ.maxVar
        let body := ModalFormula.everyone G (.and ψ (.var xF))
        have hBodyWF : body.WF M = true := by
          dsimp +zetaDelta only [body]
          simp +contextual [ModalFormula.WF, List.all_eq_true, hWF.1, hWF.2]
        have hPost : SubPred M.numWorlds (bitsToPred M.numWorlds setBits)
            (evalModal M (updateVarEnv env xF (bitsToPred M.numWorlds setBits)) body) := by
          intro u hu hSu
          have h := walkClosure xF body true hBodyWF 0 worldCerts qs hSzInit hChk hEdges
            u (by omega) (by omega) (by simpa using hSu)
          simpa using h
        obtain ⟨_, hGreat⟩ := iterTop_is_greatest_fixpoint (body_monotoneOn M hM env xF body hBodyWF)
        rw [common_eq_nu_desugar M hM env G ψ hWF.1 hWF.2 w hw]
        exact ⟨hw, hGreat _ hPost w hw hSw⟩
      · simp at hChk
    · rename_i x body
      simp only [ModalFormula.WF] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨hw, _⟩, hwcLen⟩, hSw⟩
        have hPre : SubPred M.numWorlds
            (evalModal M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) body)
            (bitsToPred M.numWorlds setBits) := by
          intro u hu hFu
          cases hSu : bitsToPred M.numWorlds setBits u with
          | true => rfl
          | false =>
            have hFalse := walkClosure x body false hWF 0 worldCerts qs hSzInit hChk hEdges
              u (by omega) (by omega) (by simpa using hSu)
            simp at hFalse
            rw [hFu] at hFalse; cases hFalse
        obtain ⟨_, hLeast⟩ := iterBot_is_least_fixpoint (body_monotoneOn M hM env x body hWF)
        refine ⟨hw, ?_⟩
        cases hMu : evalModal M env (.mu x body) w with
        | false => rfl
        | true =>
          have hSub := hLeast _ hPre w hw hMu
          rw [hSw] at hSub; cases hSub
      · simp at hChk
    · rename_i x body
      simp only [ModalFormula.WF] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨hw, _⟩, hwcLen⟩, hSw⟩
        have hPost : SubPred M.numWorlds (bitsToPred M.numWorlds setBits)
            (evalModal M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) body) := by
          intro u hu hSu
          have h := walkClosure x body true hWF 0 worldCerts qs hSzInit hChk hEdges
            u (by omega) (by omega) (by simpa using hSu)
          simpa using h
        obtain ⟨_, hGreat⟩ := iterTop_is_greatest_fixpoint (body_monotoneOn M hM env x body hWF)
        exact ⟨hw, hGreat _ hPost w hw hSw⟩
      · simp at hChk
  | .fixRanked setBits ranks bitW worldCerts, env, φ, w, val, qs, hWF, hChk, hEdges => by
    have walkRanked : ∀ (x : Nat) (body : ModalFormula) (act : Bool)
        (hBodyWF : body.WF M = true)
        (wIdx : Nat) (wcs : List (List Bool × List (Nat × List Fp61) × KripkeCert))
        (qlist : List (List Nat)),
        (∀ tr ∈ wcs, sizeOf tr.2.2 < sizeOf (KripkeCert.fixRanked setBits ranks bitW worldCerts)) →
        checkKripkeCert.checkRankedWorlds M env x body act setBits ranks bitW wIdx wcs = some qlist →
        (∀ q ∈ qlist, q ∈ indexedEdgeRows M) →
        ∀ j, j < wcs.length → wIdx + j < M.numWorlds →
          bitsToPred M.numWorlds setBits (wIdx + j) = act →
          ∃ maskPred : WorldPred,
            (∀ u, u < M.numWorlds → maskPred u = act →
              bitsToPred M.numWorlds setBits u = act ∧ (ranks[u]?.getD 0) < (ranks[wIdx + j]?.getD 0)) ∧
            evalModal M (updateVarEnv env x maskPred) body (wIdx + j) = act := by
      intro x body act hBodyWF wIdx wcs
      induction wcs generalizing wIdx with
      | nil => intros _ _ _ _ _ hj; simp at hj
      | cons triple rest ih =>
        rcases triple with ⟨maskBits, rankProofs, wc⟩
        intro qlist hSz hc hqe j hj hwLt hAct
        simp only [checkKripkeCert.checkRankedWorlds] at hc
        cases j with
        | zero =>
          rw [Nat.add_zero] at hwLt hAct ⊢
          simp only [hAct, beq_self_eq_true, ↓reduceIte] at hc
          split at hc <;> rename_i hMaskOk
          · cases h1 : checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds maskBits)) wc body wIdx act
                <;> rw [h1] at hc
            · simp at hc
            · cases h2 : checkKripkeCert.checkRankedWorlds M env x body act setBits ranks bitW (wIdx + 1) rest
                  <;> rw [h2] at hc
              · simp at hc
              · simp only [Option.some.injEq] at hc; subst hc
                have : sizeOf wc < sizeOf (KripkeCert.fixRanked setBits ranks bitW worldCerts) :=
                  hSz (maskBits, rankProofs, wc) List.mem_cons_self
                refine ⟨bitsToPred M.numWorlds maskBits, ?_,
                  (checkKripkeCert_sound M hM wc _ body wIdx act _ hBodyWF h1
                    (fun q hq => hqe q (List.mem_append.mpr (.inl hq)))).2⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hMaskOk
                intro u hu hMu
                have huChk := hMaskOk.2 u hu
                simp only [hMu, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                  List.any_eq_true, decide_eq_true_eq] at huChk
                rcases huChk with ⟨hSu, ⟨p, _, rfl, hBef⟩⟩
                exact ⟨hSu, checkBeforeBound_sound hBef⟩
          · simp at hc
        | succ k =>
          rw [show wIdx + (k + 1) = (wIdx + 1) + k by omega] at hwLt hAct ⊢
          have hSzR : ∀ tr ∈ rest, sizeOf tr.2.2 < sizeOf (KripkeCert.fixRanked setBits ranks bitW worldCerts) :=
            fun tr htr => hSz tr (List.mem_cons_of_mem _ htr)
          split at hc
          · split at hc
            · cases h1 : checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds maskBits)) wc body wIdx act
                  <;> rw [h1] at hc
              · simp at hc
              · cases h2 : checkKripkeCert.checkRankedWorlds M env x body act setBits ranks bitW (wIdx + 1) rest
                    <;> rw [h2] at hc
                · simp at hc
                · simp only [Option.some.injEq] at hc; subst hc
                  exact ih (wIdx + 1) _ hSzR h2 (fun q hq => hqe q (List.mem_append.mpr (.inr hq)))
                    k (by simp at hj; omega) hwLt hAct
            · simp at hc
          · exact ih (wIdx + 1) _ hSzR hc hqe k (by simp at hj; omega) hwLt hAct
    have hSzInit : ∀ tr ∈ worldCerts, sizeOf tr.2.2 < sizeOf (KripkeCert.fixRanked setBits ranks bitW worldCerts) := by
      rintro ⟨mb, rp, wc⟩ htr
      have hm := sizeOf_mem_lt htr
      simp +arith at hm ⊢
      omega
    cases φ <;> cases val <;> try cases hChk
    · rename_i G ψ
      simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨hw, _⟩, _⟩, hwcLen⟩, hSw⟩
        let xF := ψ.maxVar
        let body := ModalFormula.everyone G (.and ψ (.var xF))
        have hBodyWF : body.WF M = true := by
          dsimp +zetaDelta only [body]
          simp +contextual [ModalFormula.WF, List.all_eq_true, hWF.1, hWF.2]
        have hMono := body_monotoneOn M hM env xF body hBodyWF
        obtain ⟨hFix, _⟩ := iterTop_is_greatest_fixpoint hMono
        have ind : ∀ (r z : Nat), (ranks[z]?.getD 0) = r → z < M.numWorlds →
            bitsToPred M.numWorlds setBits z = false →
            evalModal M env (.nu xF body) z = false := by
          intro r
          induction r using Nat.strongRecOn with
          | ind r ihr =>
            intro z hrz hz hSz
            obtain ⟨maskPred, hMask, hBodyEv⟩ := walkRanked xF body false hBodyWF
              0 worldCerts qs hSzInit hChk hEdges z (by omega) (by omega) (by simpa using hSz)
            rw [Nat.zero_add] at hMask hBodyEv
            have hSubMask : SubPred M.numWorlds (evalModal M env (.nu xF body)) maskPred := by
              intro u hu hNu
              cases hMu : maskPred u with
              | true => rfl
              | false =>
                obtain ⟨hSu, hLt⟩ := hMask u hu hMu
                have hNuFalse := ihr (ranks[u]?.getD 0) (hrz ▸ hLt) u rfl hu hSu
                rw [hNu] at hNuFalse; cases hNuFalse
            have hFixZ : evalModal M env (.nu xF body) z =
                evalModal M (updateVarEnv env xF (evalModal M env (.nu xF body))) body z :=
              hFix z hz
            rw [hFixZ]
            cases hG : evalModal M (updateVarEnv env xF (evalModal M env (.nu xF body))) body z with
            | false => rfl
            | true =>
              have hContra := hMono.2 _ _ hSubMask z hz hG
              dsimp only at hContra
              rw [hBodyEv] at hContra; cases hContra
        rw [common_eq_nu_desugar M hM env G ψ hWF.1 hWF.2 w hw]
        exact ⟨hw, ind (ranks[w]?.getD 0) w rfl hw hSw⟩
      · simp at hChk
    · rename_i x body
      simp only [ModalFormula.WF] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨hw, _⟩, _⟩, hwcLen⟩, hSw⟩
        have hMono := body_monotoneOn M hM env x body hWF
        obtain ⟨hFix, _⟩ := iterBot_is_least_fixpoint hMono
        have ind : ∀ (r z : Nat), (ranks[z]?.getD 0) = r → z < M.numWorlds →
            bitsToPred M.numWorlds setBits z = true →
            evalModal M env (.mu x body) z = true := by
          intro r
          induction r using Nat.strongRecOn with
          | ind r ihr =>
            intro z hrz hz hSz
            obtain ⟨maskPred, hMask, hBodyEv⟩ := walkRanked x body true hWF
              0 worldCerts qs hSzInit hChk hEdges z (by omega) (by omega) (by simpa using hSz)
            rw [Nat.zero_add] at hMask hBodyEv
            have hSubMask : SubPred M.numWorlds maskPred (evalModal M env (.mu x body)) := by
              intro u hu hMu
              obtain ⟨hSu, hLt⟩ := hMask u hu hMu
              exact ihr (ranks[u]?.getD 0) (hrz ▸ hLt) u rfl hu hSu
            have hStep : evalModal M (updateVarEnv env x (evalModal M env (.mu x body))) body z = true :=
              hMono.2 _ _ hSubMask z hz hBodyEv
            exact (hFix z hz).trans hStep
        exact ⟨hw, ind (ranks[w]?.getD 0) w rfl hw hSw⟩
      · simp at hChk
    · rename_i x body
      simp only [ModalFormula.WF] at hWF
      simp only [checkKripkeCert] at hChk
      split at hChk <;> rename_i hCond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨hw, _⟩, _⟩, hwcLen⟩, hSw⟩
        have hMono := body_monotoneOn M hM env x body hWF
        obtain ⟨hFix, _⟩ := iterTop_is_greatest_fixpoint hMono
        have ind : ∀ (r z : Nat), (ranks[z]?.getD 0) = r → z < M.numWorlds →
            bitsToPred M.numWorlds setBits z = false →
            evalModal M env (.nu x body) z = false := by
          intro r
          induction r using Nat.strongRecOn with
          | ind r ihr =>
            intro z hrz hz hSz
            obtain ⟨maskPred, hMask, hBodyEv⟩ := walkRanked x body false hWF
              0 worldCerts qs hSzInit hChk hEdges z (by omega) (by omega) (by simpa using hSz)
            rw [Nat.zero_add] at hMask hBodyEv
            have hSubMask : SubPred M.numWorlds (evalModal M env (.nu x body)) maskPred := by
              intro u hu hNu
              cases hMu : maskPred u with
              | true => rfl
              | false =>
                obtain ⟨hSu, hLt⟩ := hMask u hu hMu
                have hNuFalse := ihr (ranks[u]?.getD 0) (hrz ▸ hLt) u rfl hu hSu
                rw [hNu] at hNuFalse; cases hNuFalse
            have hFixZ : evalModal M env (.nu x body) z =
                evalModal M (updateVarEnv env x (evalModal M env (.nu x body))) body z :=
              hFix z hz
            rw [hFixZ]
            cases hG : evalModal M (updateVarEnv env x (evalModal M env (.nu x body))) body z with
            | false => rfl
            | true =>
              have hbad := hMono.2 _ _ hSubMask z hz hG
              dsimp only at hbad
              rw [hBodyEv] at hbad; cases hbad
        exact ⟨hw, ind (ranks[w]?.getD 0) w rfl hw hSw⟩
      · simp at hChk
termination_by cert => sizeOf cert
decreasing_by
  all_goals
    simp_wf
    try simp +arith [KripkeCert.fixRanked.sizeOf_spec, KripkeCert.fixClosure.sizeOf_spec] at *
    try omega

/-- **An accepted certificate proves its formula**: `φ` holds at `rootWorld` of the frame. -/
theorem verifyKripkeCert_sound (M : KripkeFrame) (hM : M.WF) (φ : ModalFormula) (rootWorld : Nat)
    (proof : KripkeProof) (challenges : List Fp61) (hChNodup : challenges.Nodup)
    (hAcc : verifyKripkeCert M φ rootWorld proof challenges = true) :
    rootWorld < M.numWorlds ∧ evalModal M emptyVarEnv φ rootWorld = true := by
  unfold verifyKripkeCert at hAcc
  cases hCert : checkKripkeCert M emptyVarEnv proof.cert φ rootWorld true <;> rw [hCert] at hAcc
  · simp at hAcc
  · rename_i rawQueries
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hAcc
    rcases hAcc with ⟨⟨hRad, hφWF⟩, hRawBnd, ⟨⟨hQLt, hDeg⟩, hShB⟩⟩
    have hTblNd := kripkeEdgeLookupTable_nodup hM hRad
    obtain ⟨hMemPacked, _⟩ := shapeB_staticLookup_sound (kripkeEdgeLookupTable M) proof.edgeMults
      (rawQueries.map (packTupleFp61 kripkeTupleRadix)) challenges hChNodup hTblNd hQLt hDeg hShB
    have hRawEdges : ∀ q ∈ rawQueries, q ∈ indexedEdgeRows M := by
      intro q hq
      obtain ⟨hqLen, hqElts⟩ := hRawBnd q hq
      have hPackedMem := hMemPacked _ (List.mem_map_of_mem hq)
      exact (mem_kripkeEdgeLookupTable_iff hM hRad hqLen hqElts).mp hPackedMem
    exact checkKripkeCert_sound M hM proof.cert emptyVarEnv φ rootWorld true rawQueries hφWF hCert hRawEdges

/-! ## 5. Constructive Honest Prover & End-to-End Completeness (`verifyKripkeCert_complete`) -/

set_option maxRecDepth 400000
set_option maxHeartbeats 1200000

def firstTrueIdx (p : Nat → Bool) : List Nat → Option (Nat × Nat)
  | [] => none
  | u :: us =>
    if p u then some (0, u)
    else match firstTrueIdx p us with
      | some (i, v) => some (i + 1, v)
      | none => none

theorem firstTrueIdx_spec {p : Nat → Bool} :
    ∀ {l : List Nat}, (l.any p = true) →
      ∃ idx u, firstTrueIdx p l = some (idx, u) ∧ l[idx]? = some u ∧ p u = true
  | [], h => by simp at h
  | u :: us, h => by
    simp only [firstTrueIdx]
    cases hpu : p u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [List.any_cons, hpu, Bool.false_or] at h
      obtain ⟨idx, v, hfi, hget, hpv⟩ := firstTrueIdx_spec h
      exact ⟨idx + 1, v, by simp [hfi], hget, hpv⟩
    · exact ⟨0, u, rfl, rfl, hpu⟩

/-- Least `k < N` such that `iterBot F (k + 1) w = true` (`0` if none). -/
def firstBotRank (F : WorldPred → WorldPred) (N w : Nat) : Nat :=
  match ((List.range N).find? (fun k => iterBot F (k + 1) w)) with
  | some k => k
  | none => 0

/-- Least `k < N` such that `iterTop F N (k + 1) w = false` (`0` if none). -/
def firstTopCoRank (F : WorldPred → WorldPred) (N w : Nat) : Nat :=
  match ((List.range N).find? (fun k => !(iterTop F N (k + 1) w))) with
  | some k => k
  | none => 0

private theorem list_find?_spec {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, l.find? p = some x → x ∈ l ∧ p x = true
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.find?_cons] at h
    cases hpa : p a <;> rw [hpa] at h
    · obtain ⟨hm, hpx⟩ := list_find?_spec h
      exact ⟨List.mem_cons_of_mem a hm, hpx⟩
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨List.mem_cons_self, hpa⟩

private theorem list_find?_none_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.find? p = none ↔ ∀ a ∈ l, p a = false
  | [] => by constructor; exact fun _ _ hm => nomatch hm; exact fun _ => rfl
  | a :: as => by
    simp only [List.find?_cons]
    constructor
    · intro h x hx
      cases hpa : p a <;> rw [hpa] at h
      · rcases List.mem_cons.mp hx with rfl | ht
        · exact hpa
        · exact list_find?_none_iff.mp h x ht
      · simp at h
    · intro h
      rw [h a List.mem_cons_self]
      exact list_find?_none_iff.mpr (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_find?_min_nat {p : Nat → Bool} {N k : Nat}
    (hFind : (List.range N).find? p = some k) {j : Nat} (hj : j < k) : p j = false := by
  have hkLt : k < N := List.mem_range.mp (list_find?_spec hFind).1
  have aux : ∀ (l : List Nat), l.Pairwise (· < ·) → l.find? p = some k → ∀ m ∈ l, m < k → p m = false := by
    intro l hpw hf m hm hmk
    induction l with
    | nil => simp at hf
    | cons a as ih =>
      rw [List.pairwise_cons] at hpw
      simp only [List.find?_cons] at hf
      cases hpa : p a <;> rw [hpa] at hf
      · rcases List.mem_cons.mp hm with rfl | ht
        · exact hpa
        · exact ih hpw.2 hf ht
      · simp only [Option.some.injEq] at hf; subst hf
        rcases List.mem_cons.mp hm with rfl | ht
        · omega
        · have := hpw.1 m ht; omega
  exact aux (List.range N) (pairwise_lt_range N) hFind j (List.mem_range.mpr (by omega)) hj

theorem firstBotRank_spec {N : Nat} {F : WorldPred → WorldPred}
    {w : Nat} (_hw : w < N) (hTrue : iterBot F N w = true) :
    firstBotRank F N w < N ∧
    iterBot F (firstBotRank F N w + 1) w = true ∧
    ∀ u, iterBot F (firstBotRank F N w) u = true → firstBotRank F N u < firstBotRank F N w := by
  cases N with
  | zero => simp [iterBot] at hTrue
  | succ n =>
    unfold firstBotRank
    cases hFnd : (List.range (n + 1)).find? (fun k => iterBot F (k + 1) w) with
    | none =>
      exfalso
      have hnFalse := list_find?_none_iff.mp hFnd n (List.mem_range.mpr (by omega))
      rw [hTrue] at hnFalse; cases hnFalse
    | some k =>
      dsimp only
      obtain ⟨hkMem, hkEv⟩ := list_find?_spec hFnd
      rw [List.mem_range] at hkMem
      refine ⟨hkMem, hkEv, fun u hu => ?_⟩
      cases k with
      | zero => simp [iterBot] at hu
      | succ m =>
        cases hFndU : (List.range (n + 1)).find? (fun j => iterBot F (j + 1) u) with
        | none =>
          exfalso
          have hmFalse := list_find?_none_iff.mp hFndU m (List.mem_range.mpr (by omega))
          rw [hu] at hmFalse; cases hmFalse
        | some j =>
          dsimp only
          exact Decidable.byContradiction fun hNotLt => by
            have hle : m < j := by omega
            have hmFalse := list_find?_min_nat hFndU hle
            rw [hu] at hmFalse; cases hmFalse

theorem firstTopCoRank_spec {N : Nat} {F : WorldPred → WorldPred}
    {w : Nat} (hw : w < N) (hFalse : iterTop F N N w = false) :
    firstTopCoRank F N w < N ∧
    iterTop F N (firstTopCoRank F N w + 1) w = false ∧
    ∀ u, u < N → iterTop F N (firstTopCoRank F N w) u = false →
      firstTopCoRank F N u < firstTopCoRank F N w := by
  cases N with
  | zero => omega
  | succ n =>
    unfold firstTopCoRank
    cases hFnd : (List.range (n + 1)).find? (fun k => !(iterTop F (n + 1) (k + 1) w)) with
    | none =>
      exfalso
      have hn := list_find?_none_iff.mp hFnd n (List.mem_range.mpr (by omega))
      simp [hFalse] at hn
    | some k =>
      dsimp only
      obtain ⟨hkMem, hkEv⟩ := list_find?_spec hFnd
      rw [List.mem_range] at hkMem
      simp only [Bool.not_eq_true'] at hkEv
      refine ⟨hkMem, hkEv, fun u hu hfu => ?_⟩
      cases k with
      | zero =>
        simp [iterTop, hu] at hfu
      | succ m =>
        cases hFndU : (List.range (n + 1)).find? (fun j => !(iterTop F (n + 1) (j + 1) u)) with
        | none =>
          exfalso
          have hm := list_find?_none_iff.mp hFndU m (List.mem_range.mpr (by omega))
          simp [hfu] at hm
        | some j =>
          dsimp only
          exact Decidable.byContradiction fun hNotLt => by
            have hle : m < j := by omega
            have hm := list_find?_min_nat hFndU hle
            simp [hfu] at hm

/-- Constructive honest prover building a `KripkeCert` by pure structural recursion on `φ`. -/
def proveKripkeCert (M : KripkeFrame) (env : VarEnv) : ModalFormula → Nat → KripkeCert
  | .top, _ | .bot, _ | .atom _, _ | .var _, _ => .leaf
  | .neg φ, w => .unary (proveKripkeCert M env φ w)
  | .and φ ψ, w =>
    if evalModal M env φ w && evalModal M env ψ w then
      .andBoth (proveKripkeCert M env φ w) (proveKripkeCert M env ψ w)
    else if !(evalModal M env φ w) then
      .orPick false (proveKripkeCert M env φ w)
    else
      .orPick true (proveKripkeCert M env ψ w)
  | .or φ ψ, w =>
    if evalModal M env φ w then
      .orPick false (proveKripkeCert M env φ w)
    else if evalModal M env ψ w then
      .orPick true (proveKripkeCert M env ψ w)
    else
      .andBoth (proveKripkeCert M env φ w) (proveKripkeCert M env ψ w)
  | .dia a φ, w =>
    match firstTrueIdx (evalModal M env φ) (M.neighbors a w) with
    | some (witIdx, u) => .edgeWitness witIdx u (proveKripkeCert M env φ u)
    | none => .edgeAll ((M.neighbors a w).map (fun u => (u, proveKripkeCert M env φ u)))
  | .box a φ, w =>
    match firstTrueIdx (fun u => !(evalModal M env φ u)) (M.neighbors a w) with
    | none => .edgeAll ((M.neighbors a w).map (fun u => (u, proveKripkeCert M env φ u)))
    | some (witIdx, u) => .edgeWitness witIdx u (proveKripkeCert M env φ u)
  | .everyone G φ, w =>
    let boxCert (a : Nat) : KripkeCert :=
      .edgeAll ((M.neighbors a w).map (fun u => (u, proveKripkeCert M env φ u)))
    match firstTrueIdx (fun a => !((M.neighbors a w).all (evalModal M env φ))) G with
    | none => .everyoneAll (G.map boxCert)
    | some (agPos, a) =>
      match firstTrueIdx (fun u => !(evalModal M env φ u)) (M.neighbors a w) with
      | some (witIdx, u) => .everyoneCounter agPos witIdx u (proveKripkeCert M env φ u)
      | none => .leaf
  | .common G φ, w =>
    let N := M.numWorlds
    let xFresh := φ.maxVar
    let F : WorldPred → WorldPred := fun X z =>
      decide (z < N) && G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env φ u && X u))
    let S := iterTop F N N
    let setBits := (List.range N).map S
    let proveEveryoneStep (envX : VarEnv) (z : Nat) : KripkeCert :=
      let andCert (u : Nat) : KripkeCert :=
        if evalModal M envX φ u && envX xFresh u then
          .andBoth (proveKripkeCert M envX φ u) .leaf
        else if !(evalModal M envX φ u) then
          .orPick false (proveKripkeCert M envX φ u)
        else
          .orPick true .leaf
      match firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) G with
      | none => .everyoneAll (G.map (fun a => .edgeAll ((M.neighbors a z).map (fun u => (u, andCert u)))))
      | some (agPos, a) =>
        match firstTrueIdx (fun u => !(evalModal M envX φ u && envX xFresh u)) (M.neighbors a z) with
        | some (witIdx, u) => .everyoneCounter agPos witIdx u (andCert u)
        | none => .leaf
    if S w then
      let S' := bitsToPred N setBits
      .fixClosure setBits ((List.range N).map (fun z => proveEveryoneStep (updateVarEnv env xFresh S') z))
    else
      let ranks := (List.range N).map (firstTopCoRank F N)
      let worldCerts := (List.range N).map (fun z =>
        let rz := ranks[z]?.getD 0
        let maskPred := iterTop F N rz
        let maskBits := (List.range N).map maskPred
        let maskPred' := bitsToPred N maskBits
        let rankProofs := ((List.range N).filter (fun u => !(maskPred' u))).map (fun u =>
          (u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩))
        (maskBits, rankProofs, proveEveryoneStep (updateVarEnv env xFresh maskPred') z))
      .fixRanked setBits ranks kripkeRankBits worldCerts
  | .mu x body, w =>
    let N := M.numWorlds
    let F : WorldPred → WorldPred := fun X => evalModal M (updateVarEnv env x X) body
    let L := iterBot F N
    let setBits := (List.range N).map L
    if L w then
      let ranks := (List.range N).map (firstBotRank F N)
      let worldCerts := (List.range N).map (fun z =>
        let rz := ranks[z]?.getD 0
        let maskPred := iterBot F rz
        let maskBits := (List.range N).map maskPred
        let maskPred' := bitsToPred N maskBits
        let rankProofs := ((List.range N).filter maskPred').map (fun u =>
          (u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩))
        (maskBits, rankProofs, proveKripkeCert M (updateVarEnv env x maskPred') body z))
      .fixRanked setBits ranks kripkeRankBits worldCerts
    else
      let L' := bitsToPred N setBits
      .fixClosure setBits ((List.range N).map (fun z => proveKripkeCert M (updateVarEnv env x L') body z))
  | .nu x body, w =>
    let N := M.numWorlds
    let F : WorldPred → WorldPred := fun X => evalModal M (updateVarEnv env x X) body
    let Gpred := iterTop F N N
    let setBits := (List.range N).map Gpred
    if Gpred w then
      let G' := bitsToPred N setBits
      .fixClosure setBits ((List.range N).map (fun z => proveKripkeCert M (updateVarEnv env x G') body z))
    else
      let ranks := (List.range N).map (firstTopCoRank F N)
      let worldCerts := (List.range N).map (fun z =>
        let rz := ranks[z]?.getD 0
        let maskPred := iterTop F N rz
        let maskBits := (List.range N).map maskPred
        let maskPred' := bitsToPred N maskBits
        let rankProofs := ((List.range N).filter (fun u => !(maskPred' u))).map (fun u =>
          (u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩))
        (maskBits, rankProofs, proveKripkeCert M (updateVarEnv env x maskPred') body z))
      .fixRanked setBits ranks kripkeRankBits worldCerts

/-- Assemble the full `KripkeProof` (certificate + `Shape B` `LogUp` multiplicities). -/
def proveKripkePiop (M : KripkeFrame) (φ : ModalFormula) (rootWorld : Nat) : KripkeProof :=
  let cert := proveKripkeCert M emptyVarEnv φ rootWorld
  let rawQueries := (checkKripkeCert M emptyVarEnv cert φ rootWorld true).getD []
  let packedQueries := rawQueries.map (packTupleFp61 kripkeTupleRadix)
  ⟨cert, computeShapeBMult (kripkeEdgeLookupTable M) packedQueries⟩

private theorem proveIndexedPulls_complete (M : KripkeFrame) (hM : M.WF) (env : VarEnv)
    (a : Nat) (ha : a < M.numAgents) (w : Nat) (hw : w < M.numWorlds)
    (φ : ModalFormula) (val : Bool) (cFn : Nat → KripkeCert)
    (hSub : ∀ u ∈ M.neighbors a w,
      ∃ qs, checkKripkeCert M env (cFn u) φ u val = some qs ∧ ∀ q ∈ qs, q ∈ indexedEdgeRows M) :
    ∃ qs,
      checkKripkeCert.checkIndexedPulls M env a w φ val 0 ((M.neighbors a w).map fun u => (u, cFn u)) = some qs ∧
      ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
  have gen : ∀ (idx : Nat) (us : List Nat),
      (∀ j, j < us.length → (M.neighbors a w)[idx + j]? = us[j]?) →
      (∀ u ∈ us, u ∈ M.neighbors a w) →
      ∃ qs, checkKripkeCert.checkIndexedPulls M env a w φ val idx (us.map fun u => (u, cFn u)) = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
    intro idx us
    induction us generalizing idx with
    | nil => intros; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    | cons u rest ih =>
      intro hAlign hMem
      have huNb : u ∈ M.neighbors a w := hMem u List.mem_cons_self
      have huLt : u < M.numWorlds := (hM a ha w hw).2 u huNb
      obtain ⟨q1, hq1, hq1Mem⟩ := hSub u huNb
      obtain ⟨q2, hq2, hq2Mem⟩ := ih (idx + 1)
        (fun j hj => by
          rw [show (idx + 1) + j = idx + (j + 1) by omega]
          exact hAlign (j + 1) (by simp; omega))
        (fun v hv => hMem v (List.mem_cons_of_mem u hv))
      refine ⟨[a, w, idx, u] :: (q1 ++ q2), ?_, ?_⟩
      · simp [checkKripkeCert.checkIndexedPulls, huLt, hq1, hq2]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | htail
        · have hGet0 := hAlign 0 (by simp)
          rw [Nat.add_zero] at hGet0
          exact (mem_indexedEdgeRows_iff M a w idx u).mpr ⟨ha, hw, hGet0⟩
        · rcases List.mem_append.mp htail with h1 | h2
          · exact hq1Mem q h1
          · exact hq2Mem q h2
  exact gen 0 (M.neighbors a w) (fun j _ => by rw [Nat.zero_add]) (fun _ h => h)

/-- Helper proving `checkClosureWorlds` succeeds when every active world succeeds. -/
private theorem checkClosureWorlds_complete (M : KripkeFrame) (env : VarEnv)
    (x : Nat) (body : ModalFormula) (act : Bool) (setBits : List Bool) (cFn : Nat → KripkeCert)
    (hSub : ∀ z, z < M.numWorlds → bitsToPred M.numWorlds setBits z = act →
      ∃ qs, checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds setBits)) (cFn z) body z act = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M) :
    ∃ qs, checkKripkeCert.checkClosureWorlds M env x body act setBits 0
        ((List.range M.numWorlds).map cFn) = some qs ∧
      ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
  have gen : ∀ (idx : Nat) (zs : List Nat),
      (∀ j, j < zs.length → zs[j]? = some (idx + j) ∧ idx + j < M.numWorlds) →
      ∃ qs, checkKripkeCert.checkClosureWorlds M env x body act setBits idx (zs.map cFn) = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
    intro idx zs
    induction zs generalizing idx with
    | nil => intros; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    | cons z rest ih =>
      intro hAlign
      obtain ⟨hzEq, hzLt⟩ := hAlign 0 (by simp)
      rw [Nat.add_zero] at hzEq hzLt
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hzEq; subst hzEq
      obtain ⟨q2, hq2, hq2Mem⟩ := ih (z + 1) (fun j hj => by
        rw [show (z + 1) + j = z + (j + 1) by omega]
        exact hAlign (j + 1) (by simp; omega))
      simp only [List.map_cons, checkKripkeCert.checkClosureWorlds]
      cases hAct : (bitsToPred M.numWorlds setBits z == act)
      · exact ⟨q2, hq2, hq2Mem⟩
      · obtain ⟨q1, hq1, hq1Mem⟩ := hSub z hzLt (beq_iff_eq.mp hAct)
        refine ⟨q1 ++ q2, by simp [hq1, hq2], fun q hq => ?_⟩
        rcases List.mem_append.mp hq with h1 | h2
        · exact hq1Mem q h1
        · exact hq2Mem q h2
  exact gen 0 (List.range M.numWorlds) fun j hj => by
    rw [List.length_range] at hj
    exact ⟨by simp [hj], by omega⟩

/-- Helper proving `checkRankedWorlds` succeeds when honest stage ranks & `BeforeBound` witnesses are supplied. -/
private theorem checkRankedWorlds_complete (M : KripkeFrame) (hWBound : M.numWorlds ≤ 2 ^ kripkeRankBits)
    (env : VarEnv) (x : Nat) (body : ModalFormula) (act : Bool)
    (setBits : List Bool) (rankFn : Nat → Nat)
    (maskFn : Nat → WorldPred) (cFn : Nat → KripkeCert)
    (hRankBound : ∀ u, u < M.numWorlds → rankFn u < M.numWorlds)
    (hMaskRank : ∀ z, z < M.numWorlds → bitsToPred M.numWorlds setBits z = act →
      ∀ u, u < M.numWorlds →
        bitsToPred M.numWorlds ((List.range M.numWorlds).map (maskFn z)) u = act →
        bitsToPred M.numWorlds setBits u = act ∧ rankFn u < rankFn z)
    (hSub : ∀ z, z < M.numWorlds → bitsToPred M.numWorlds setBits z = act →
      let maskBits := (List.range M.numWorlds).map (maskFn z)
      ∃ qs, checkKripkeCert M (updateVarEnv env x (bitsToPred M.numWorlds maskBits)) (cFn z) body z act = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M) :
    let ranks := (List.range M.numWorlds).map rankFn
    let worldCerts := (List.range M.numWorlds).map (fun z =>
      let rz := ranks[z]?.getD 0
      let maskBits := (List.range M.numWorlds).map (maskFn z)
      let maskPred' := bitsToPred M.numWorlds maskBits
      let rankProofs := ((List.range M.numWorlds).filter (fun u => maskPred' u == act)).map (fun u =>
        (u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩))
      (maskBits, rankProofs, cFn z))
    ∃ qs, checkKripkeCert.checkRankedWorlds M env x body act setBits ranks kripkeRankBits 0 worldCerts = some qs ∧
      ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
  intro ranks worldCerts
  have hRankAt : ∀ u, u < M.numWorlds → ranks[u]?.getD 0 = rankFn u :=
    fun _ hu => range_map_getD rankFn 0 hu
  have hSafe32 : beforeWidthSafeP61 kripkeRankBits = true := by decide
  have gen : ∀ (idx : Nat) (zs : List Nat),
      (∀ j, j < zs.length → zs[j]? = some (idx + j) ∧ idx + j < M.numWorlds) →
      ∃ qs, checkKripkeCert.checkRankedWorlds M env x body act setBits ranks kripkeRankBits idx
        (zs.map fun z =>
          let rz := ranks[z]?.getD 0
          let maskBits := (List.range M.numWorlds).map (maskFn z)
          let maskPred' := bitsToPred M.numWorlds maskBits
          let rankProofs := ((List.range M.numWorlds).filter (fun u => maskPred' u == act)).map (fun u =>
            (u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩))
          (maskBits, rankProofs, cFn z)) = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
    intro idx zs
    induction zs generalizing idx with
    | nil => intros; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    | cons z rest ih =>
      intro hAlign
      obtain ⟨hzEq, hzLt⟩ := hAlign 0 (by simp)
      rw [Nat.add_zero] at hzEq hzLt
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hzEq; subst hzEq
      obtain ⟨q2, hq2, hq2Mem⟩ := ih (z + 1) (fun j hj => by
        rw [show (z + 1) + j = z + (j + 1) by omega]
        exact hAlign (j + 1) (by simp; omega))
      simp only [List.map_cons, checkKripkeCert.checkRankedWorlds]
      cases hAct : (bitsToPred M.numWorlds setBits z == act)
      · exact ⟨q2, hq2, hq2Mem⟩
      · have hActEq : bitsToPred M.numWorlds setBits z = act := beq_iff_eq.mp hAct
        let maskBits := (List.range M.numWorlds).map (maskFn z)
        let maskPred' := bitsToPred M.numWorlds maskBits
        let rz := ranks[z]?.getD 0
        have hMaskOk : (decide (maskBits.length = M.numWorlds) &&
            (List.range M.numWorlds).all (fun u =>
              if maskPred' u == act then
                (bitsToPred M.numWorlds setBits u == act) &&
                (((List.range M.numWorlds).filter (fun v => maskPred' v == act)).map (fun v =>
                  (v, compileBeforeWitness ⟨ranks[v]?.getD 0, rz, kripkeRankBits⟩))).any
                  (fun p => decide (p.1 = u) && checkBeforeBound ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩ p.2)
              else true)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          refine ⟨by dsimp +zetaDelta only [maskBits]; simp, fun u hu => ?_⟩
          cases hMu : (maskPred' u == act)
          · rfl
          · obtain ⟨hSu, hLtR⟩ := hMaskRank z hzLt hActEq u hu (beq_iff_eq.mp hMu)
            simp only [ ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
            refine ⟨hSu, ?_⟩
            rw [List.any_eq_true]
            refine ⟨(u, compileBeforeWitness ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩), ?_, ?_⟩
            · rw [List.mem_map]
              exact ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, hMu⟩, rfl⟩
            · rw [Bool.and_eq_true]
              refine ⟨decide_eq_true rfl, ?_⟩
              have hruEq := hRankAt u hu
              have hrzEq := hRankAt z hzLt
              have hruB := hRankBound u hu
              have hrzB := hRankBound z hzLt
              have hruLtW : ranks[u]?.getD 0 < M.numWorlds := by rw [hruEq]; exact hruB
              have hrzLtW : rz < M.numWorlds := by dsimp +zetaDelta only [rz]; rw [hrzEq]; exact hrzB
              exact checkBeforeBound_complete ⟨ranks[u]?.getD 0, rz, kripkeRankBits⟩ hSafe32
                (Nat.lt_of_lt_of_le hruLtW hWBound)
                (Nat.le_of_lt (Nat.lt_of_lt_of_le hrzLtW hWBound))
                (by dsimp +zetaDelta only [rz]; rw [hruEq, hrzEq]; exact hLtR)
        rw [hMaskOk]; simp only [↓reduceIte]
        obtain ⟨q1, hq1, hq1Mem⟩ := hSub z hzLt hActEq
        refine ⟨q1 ++ q2, by simp [hq1, hq2], fun q hq => ?_⟩
        rcases List.mem_append.mp hq with h1 | h2
        · exact hq1Mem q h1
        · exact hq2Mem q h2
  exact gen 0 (List.range M.numWorlds) fun j hj => by
    rw [List.length_range] at hj
    exact ⟨by simp [hj], by omega⟩

/-- Honest prover completeness on `checkKripkeCert`. -/
theorem proveKripkeCert_complete (M : KripkeFrame) (hM : M.WF)
    (hWBound : M.numWorlds ≤ 2 ^ kripkeRankBits) :
    ∀ (φ : ModalFormula) (env : VarEnv) (w : Nat),
      φ.WF M = true → w < M.numWorlds →
      ∃ qs, checkKripkeCert M env (proveKripkeCert M env φ w) φ w (evalModal M env φ w) = some qs ∧
        ∀ q ∈ qs, q ∈ indexedEdgeRows M
  | .top, env, w, _, hw => ⟨[], by simp [proveKripkeCert, checkKripkeCert, evalModal, hw], fun _ h => nomatch h⟩
  | .bot, env, w, _, hw => ⟨[], by simp [proveKripkeCert, checkKripkeCert, evalModal, hw], fun _ h => nomatch h⟩
  | .atom p, env, w, _, hw => ⟨[], by simp [proveKripkeCert, checkKripkeCert, evalModal, hw], fun _ h => nomatch h⟩
  | .var x, env, w, _, hw => ⟨[], by simp [proveKripkeCert, checkKripkeCert, evalModal, hw], fun _ h => nomatch h⟩
  | .neg φ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.2 hw
    refine ⟨qs, ?_, hMem⟩
    simp [proveKripkeCert, checkKripkeCert, evalModal, hw, hqs]
  | .and φ ψ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    unfold proveKripkeCert
    cases hφ : evalModal M env φ w <;> cases hψ : evalModal M env ψ w
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      rw [hφ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      rw [hφ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound ψ env w hWF.2 hw
      rw [hψ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
    · obtain ⟨q1, hq1, hMem1⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      obtain ⟨q2, hq2, hMem2⟩ := proveKripkeCert_complete M hM hWBound ψ env w hWF.2 hw
      rw [hφ] at hq1; rw [hψ] at hq2
      refine ⟨q1 ++ q2, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hq1, hq2], fun q hq => ?_⟩
      rcases List.mem_append.mp hq with h1 | h2; exact hMem1 q h1; exact hMem2 q h2
  | .or φ ψ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true] at hWF
    unfold proveKripkeCert
    cases hφ : evalModal M env φ w <;> cases hψ : evalModal M env ψ w
    · obtain ⟨q1, hq1, hMem1⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      obtain ⟨q2, hq2, hMem2⟩ := proveKripkeCert_complete M hM hWBound ψ env w hWF.2 hw
      rw [hφ] at hq1; rw [hψ] at hq2
      refine ⟨q1 ++ q2, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hq1, hq2], fun q hq => ?_⟩
      rcases List.mem_append.mp hq with h1 | h2; exact hMem1 q h1; exact hMem2 q h2
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound ψ env w hWF.2 hw
      rw [hψ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      rw [hφ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
    · obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env w hWF.1 hw
      rw [hφ] at hqs
      exact ⟨qs, by simp [evalModal, hφ, hψ, checkKripkeCert, hw, hqs], hMem⟩
  | .dia a φ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    unfold proveKripkeCert
    cases hAny : (M.neighbors a w).any (evalModal M env φ)
    · have hNone : firstTrueIdx (evalModal M env φ) (M.neighbors a w) = none := by
        cases hf : firstTrueIdx (evalModal M env φ) (M.neighbors a w) with
        | none => rfl
        | some p =>
          exfalso
          have hAllF := List.any_eq_false.mp hAny
          -- Wait: prove a quick converse for `firstTrueIdx`:
          have findMem : ∀ (l : List Nat) (i u : Nat),
              firstTrueIdx (evalModal M env φ) l = some (i, u) → u ∈ l ∧ evalModal M env φ u = true := by
            intro l; induction l with
            | nil => intros _ _ hc; simp [firstTrueIdx] at hc
            | cons v vs ih =>
              intro i u hc; simp only [firstTrueIdx] at hc
              cases hpv : evalModal M env φ v <;> rw [hpv] at hc
              · simp only [Bool.false_eq_true, ↓reduceIte] at hc
                cases hvs : firstTrueIdx (evalModal M env φ) vs <;> rw [hvs] at hc
                · simp at hc
                · rename_i p_vs
                  rcases p_vs with ⟨j, u'⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hc
                  obtain ⟨hm, hpu'⟩ := ih j u' hvs
                  exact ⟨List.mem_cons_of_mem v (hc.2 ▸ hm), hc.2 ▸ hpu'⟩
              · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                exact ⟨hc.2 ▸ List.mem_cons_self, hc.2 ▸ hpv⟩
          obtain ⟨huM, hpu⟩ := findMem _ p.1 p.2 hf
          exact hAllF p.2 huM hpu
      rw [hNone]
      obtain ⟨qs, hqs, hMem⟩ := proveIndexedPulls_complete M hM env a hWF.1 w hw φ false
        (proveKripkeCert M env φ) (fun u hu => by
          have huLt := (hM a hWF.1 w hw).2 u hu
          have hfu : evalModal M env φ u = false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp hAny u hu)
          obtain ⟨qu, hqu, hqMem⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
          rw [hfu] at hqu
          exact ⟨qu, hqu, hqMem⟩)
      exact ⟨qs, by simp [evalModal, hw, hAny, checkKripkeCert, KripkeFrame.outDeg, hqs], hMem⟩
    · obtain ⟨witIdx, u, hFi, hGet, hpu⟩ := firstTrueIdx_spec hAny
      rw [hFi]
      have huNb : u ∈ M.neighbors a w := List.mem_of_getElem? hGet
      have huLt : u < M.numWorlds := (hM a hWF.1 w hw).2 u huNb
      obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
      rw [hpu] at hqs
      refine ⟨[a, w, witIdx, u] :: qs,
        by simp [evalModal, hw, hAny, checkKripkeCert, huLt, hqs], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | htail
      · exact (mem_indexedEdgeRows_iff M a w witIdx u).mpr ⟨hWF.1, hw, hGet⟩
      · exact hMem q htail
  | .box a φ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hWF
    unfold proveKripkeCert
    cases hAll : (M.neighbors a w).all (evalModal M env φ)
    · have hAnyNot : (M.neighbors a w).any (fun u => !(evalModal M env φ u)) = true := by
        rcases List.all_eq_false.mp hAll with ⟨u, hu, hnu⟩
        exact List.any_eq_true.mpr ⟨u, hu, by simp [Bool.eq_false_iff.mpr hnu]⟩
      obtain ⟨witIdx, u, hFi, hGet, hpuNot⟩ := firstTrueIdx_spec hAnyNot
      rw [hFi]
      simp only [Bool.not_eq_true'] at hpuNot
      have huNb : u ∈ M.neighbors a w := List.mem_of_getElem? hGet
      have huLt : u < M.numWorlds := (hM a hWF.1 w hw).2 u huNb
      obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
      rw [hpuNot] at hqs
      refine ⟨[a, w, witIdx, u] :: qs,
        by simp [evalModal, hw, hAll, checkKripkeCert, huLt, hqs], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | htail
      · exact (mem_indexedEdgeRows_iff M a w witIdx u).mpr ⟨hWF.1, hw, hGet⟩
      · exact hMem q htail
    · have hNone : firstTrueIdx (fun u => !(evalModal M env φ u)) (M.neighbors a w) = none := by
        have aux : ∀ l : List Nat, l.all (evalModal M env φ) = true →
            firstTrueIdx (fun u => !(evalModal M env φ u)) l = none := by
          intro l hl; induction l with
          | nil => rfl
          | cons v vs ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hl
            simp [firstTrueIdx, hl.1, ih hl.2]
        exact aux _ hAll
      rw [hNone]
      obtain ⟨qs, hqs, hMem⟩ := proveIndexedPulls_complete M hM env a hWF.1 w hw φ true
        (proveKripkeCert M env φ) (fun u hu => by
          have huLt := (hM a hWF.1 w hw).2 u hu
          have hfu : evalModal M env φ u = true := List.all_eq_true.mp hAll u hu
          obtain ⟨qu, hqu, hqMem⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
          rw [hfu] at hqu
          exact ⟨qu, hqu, hqMem⟩)
      exact ⟨qs, by simp [evalModal, hw, hAll, checkKripkeCert, KripkeFrame.outDeg, hqs], hMem⟩
  | .everyone G φ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    unfold proveKripkeCert
    cases hAllG : G.all (fun a => (M.neighbors a w).all (evalModal M env φ))
    · have hAnyAg : G.any (fun a => !((M.neighbors a w).all (evalModal M env φ))) = true := by
        rcases List.all_eq_false.mp hAllG with ⟨a, ha, hna⟩
        exact List.any_eq_true.mpr ⟨a, ha, by simp [Bool.eq_false_iff.mpr hna]⟩
      obtain ⟨agPos, a, hFiAg, hGetAg, haNot⟩ := firstTrueIdx_spec hAnyAg
      simp only [Bool.not_eq_true'] at haNot
      have hAnyU : (M.neighbors a w).any (fun u => !(evalModal M env φ u)) = true := by
        rcases List.all_eq_false.mp haNot with ⟨u, hu, hnu⟩
        exact List.any_eq_true.mpr ⟨u, hu, by simp [Bool.eq_false_iff.mpr hnu]⟩
      obtain ⟨witIdx, u, hFiU, hGetU, huNot⟩ := firstTrueIdx_spec hAnyU
      simp only [Bool.not_eq_true'] at huNot
      rw [hFiAg]; dsimp only; rw [hFiU]
      have haLt : a < M.numAgents := hWF.1 a (List.mem_of_getElem? hGetAg)
      have huLt : u < M.numWorlds := (hM a haLt w hw).2 u (List.mem_of_getElem? hGetU)
      obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
      rw [huNot] at hqs
      refine ⟨[a, w, witIdx, u] :: qs,
        by simp [evalModal, hw, hAllG, checkKripkeCert, hGetAg, huLt, hqs], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | htail
      · exact (mem_indexedEdgeRows_iff M a w witIdx u).mpr ⟨haLt, hw, hGetU⟩
      · exact hMem q htail
    · have hNoneAg : firstTrueIdx (fun a => !((M.neighbors a w).all (evalModal M env φ))) G = none := by
        have aux : ∀ gs : List Nat, gs.all (fun a => (M.neighbors a w).all (evalModal M env φ)) = true →
            firstTrueIdx (fun a => !((M.neighbors a w).all (evalModal M env φ))) gs = none := by
          intro gs hgs; induction gs with
          | nil => rfl
          | cons g gs' ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hgs
            simp [firstTrueIdx, hgs.1, ih hgs.2]
        exact aux G hAllG
      rw [hNoneAg]
      have walkG : ∀ gs : List Nat, (∀ a ∈ gs, a < M.numAgents) →
          (∀ a ∈ gs, (M.neighbors a w).all (evalModal M env φ) = true) →
          ∃ qs, checkKripkeCert.checkEveryoneList M env gs φ w
              (gs.map fun a => .edgeAll ((M.neighbors a w).map fun u => (u, proveKripkeCert M env φ u))) = some qs ∧
            ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
        intro gs; induction gs with
        | nil => intros; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
        | cons a gs' ih =>
          intro hAg hBoxAll
          have haLt := hAg a List.mem_cons_self
          have haAll := hBoxAll a List.mem_cons_self
          obtain ⟨q1, hq1, hMem1⟩ := proveIndexedPulls_complete M hM env a haLt w hw φ true
            (proveKripkeCert M env φ) (fun u hu => by
              have huLt := (hM a haLt w hw).2 u hu
              obtain ⟨qu, hqu, hqM⟩ := proveKripkeCert_complete M hM hWBound φ env u hWF.2 huLt
              rw [List.all_eq_true.mp haAll u hu] at hqu
              exact ⟨qu, hqu, hqM⟩)
          obtain ⟨q2, hq2, hMem2⟩ := ih (fun b hb => hAg b (List.mem_cons_of_mem a hb))
            (fun b hb => hBoxAll b (List.mem_cons_of_mem a hb))
          refine ⟨q1 ++ q2, ?_, fun q hq => ?_⟩
          · simp [checkKripkeCert.checkEveryoneList, checkKripkeCert, KripkeFrame.outDeg, hw, hq1, hq2]
          · rcases List.mem_append.mp hq with h1 | h2; exact hMem1 q h1; exact hMem2 q h2
      obtain ⟨qs, hqs, hMem⟩ := walkG G hWF.1 (fun a ha => List.all_eq_true.mp hAllG a ha)
      exact ⟨qs, by simp [evalModal, hw, hAllG, checkKripkeCert, hqs], hMem⟩
  | .common G φ, env, w, hWF, hw => by
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWF
    let N := M.numWorlds
    let xFresh := φ.maxVar
    let body := ModalFormula.everyone G (.and φ (.var xFresh))
    let F : WorldPred → WorldPred := fun X z =>
      decide (z < N) && G.all (fun a => (M.neighbors a z).all (fun u => evalModal M env φ u && X u))
    have hFresh := maxVar_not_mem_freeVars φ
    have hFEqBody : ∀ (X : WorldPred), EqPred N (F X) (evalModal M (updateVarEnv env xFresh X) body) := by
      intro X z hz
      dsimp +zetaDelta only [N, xFresh, F, body, evalModal] at hz ⊢
      simp only [hz, decide_true, Bool.true_and]
      apply list_all_congr_mem; intro a ha
      apply list_all_congr_mem; intro u hu
      have huLt := (hM a (hWF.1 a ha) z hz).2 u hu
      have hCongr := evalModal_congr_freeVars M hM φ env (updateVarEnv env φ.maxVar X) hWF.2
        (fun y hy _ _ => by
          unfold updateVarEnv; have hne : y ≠ φ.maxVar := fun he => hFresh (he ▸ hy); simp [hne]) u huLt
      simp [huLt, hCongr, updateVarEnv]
    have hBodyWF : body.WF M = true := by
      dsimp +zetaDelta only [body]
      simp +contextual [ModalFormula.WF, List.all_eq_true, hWF.1, hWF.2]
    have hFMono : MonotoneOn N F := by
      refine ⟨?_, ?_⟩
      · intro P z hz
        dsimp +zetaDelta only [N, F] at hz ⊢
        simp only [hz, decide_true, Bool.true_and]
        apply list_all_congr_mem; intro a ha; apply list_all_congr_mem; intro u hu
        simp [(hM a (hWF.1 a ha) z hz).2 u hu]
      · intro P Q hSub z hz hf
        dsimp +zetaDelta only [N, F] at hz hf ⊢
        simp only [hz, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true] at hf ⊢
        exact fun a ha u hu => ⟨(hf a ha u hu).1, hSub u ((hM a (hWF.1 a ha) z hz).2 u hu) (hf a ha u hu).2⟩
    -- Helper proving the inline `proveEveryoneStep` matches `body`:
    have stepComplete : ∀ (envX : VarEnv) (z : Nat), z < N →
        let andCert (u : Nat) : KripkeCert :=
          if evalModal M envX φ u && envX xFresh u then
            .andBoth (proveKripkeCert M envX φ u) .leaf
          else if !(evalModal M envX φ u) then
            .orPick false (proveKripkeCert M envX φ u)
          else
            .orPick true .leaf
        let eCert : KripkeCert :=
          match firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) G with
          | none => .everyoneAll (G.map (fun a => .edgeAll ((M.neighbors a z).map (fun u => (u, andCert u)))))
          | some (agPos, a) =>
            match firstTrueIdx (fun u => !(evalModal M envX φ u && envX xFresh u)) (M.neighbors a z) with
            | some (witIdx, u) => .everyoneCounter agPos witIdx u (andCert u)
            | none => .leaf
        ∃ qs, checkKripkeCert M envX eCert body z (evalModal M envX body z) = some qs ∧
          ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
      intro envX z hz andCert eCert
      have andComplete : ∀ u, u < N →
          ∃ qs, checkKripkeCert M envX (andCert u) (.and φ (.var xFresh)) u
              (evalModal M envX φ u && envX xFresh u) = some qs ∧
            ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
        intro u hu
        have huM : u < M.numWorlds := hu
        obtain ⟨qp, hqp, hpMem⟩ := proveKripkeCert_complete M hM hWBound φ envX u hWF.2 huM
        unfold andCert
        cases h1 : evalModal M envX φ u <;> cases h2 : envX xFresh u <;> rw [h1] at hqp
        · exact ⟨qp, by simp [checkKripkeCert, huM, hqp], hpMem⟩
        · exact ⟨qp, by simp [checkKripkeCert, huM, hqp], hpMem⟩
        · exact ⟨[], by simp [checkKripkeCert, huM, h2], fun _ h => nomatch h⟩
        · exact ⟨qp, by simp [checkKripkeCert, huM, hqp, h2], hpMem⟩
      have hBodyEqZ : evalModal M envX body z =
          G.all (fun a => (M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u)) := by
        have hzM : z < M.numWorlds := hz
        dsimp +zetaDelta only [body, evalModal]
        simp only [hzM, decide_true, Bool.true_and]
        apply list_all_congr_mem; intro a ha; apply list_all_congr_mem; intro u hu
        simp [(hM a (hWF.1 a ha) z hzM).2 u hu]
      rw [hBodyEqZ]; unfold eCert
      cases hAllG : G.all (fun a => (M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))
      · have hAnyAg : G.any (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) = true := by
          rcases List.all_eq_false.mp hAllG with ⟨a, ha, hna⟩
          exact List.any_eq_true.mpr ⟨a, ha, by simp [Bool.eq_false_iff.mpr hna]⟩
        obtain ⟨agPos, a, hFiAg, hGetAg, haNot⟩ := firstTrueIdx_spec hAnyAg
        simp only [Bool.not_eq_true'] at haNot
        have hAnyU : (M.neighbors a z).any (fun u => !(evalModal M envX φ u && envX xFresh u)) = true := by
          rcases List.all_eq_false.mp haNot with ⟨u, hu, hnu⟩
          exact List.any_eq_true.mpr ⟨u, hu, by simp [Bool.eq_false_iff.mpr hnu]⟩
        obtain ⟨witIdx, u, hFiU, hGetU, huNot⟩ := firstTrueIdx_spec hAnyU
        simp only [Bool.not_eq_true'] at huNot
        rw [hFiAg]; dsimp only; rw [hFiU]
        have hzM : z < M.numWorlds := hz
        have haLt := hWF.1 a (List.mem_of_getElem? hGetAg)
        have huLt := (hM a haLt z hzM).2 u (List.mem_of_getElem? hGetU)
        obtain ⟨qu, hqu, huMem⟩ := andComplete u huLt
        rw [huNot] at hqu
        refine ⟨[a, z, witIdx, u] :: qu, ?_, fun q hq => ?_⟩
        · change checkKripkeCert M envX (.everyoneCounter agPos witIdx u (andCert u))
              (.everyone G (.and φ (.var xFresh))) z false = some ([a, z, witIdx, u] :: qu)
          unfold checkKripkeCert
          simp only [hGetAg, hzM, huLt, decide_true, Bool.and_self, ↓reduceIte, hqu]
        · rcases List.mem_cons.mp hq with rfl | ht
          · exact (mem_indexedEdgeRows_iff M a z witIdx u).mpr ⟨haLt, hzM, hGetU⟩
          · exact huMem q ht
      · have hNoneAg : firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) G = none := by
          have aux : ∀ gs : List Nat, gs.all (fun a => (M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u)) = true →
              firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) gs = none := by
            intro gs hgs; induction gs with
            | nil => rfl
            | cons g gs' ih =>
              simp only [List.all_cons, Bool.and_eq_true] at hgs
              simp [firstTrueIdx, hgs.1, ih hgs.2]
          exact aux G hAllG
        rw [hNoneAg]
        have hzM : z < M.numWorlds := hz
        have walkG : ∀ gs : List Nat, (∀ a ∈ gs, a < M.numAgents) →
            (∀ a ∈ gs, (M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u) = true) →
            ∃ qs, checkKripkeCert.checkEveryoneList M envX gs (.and φ (.var xFresh)) z
                (gs.map fun a => .edgeAll ((M.neighbors a z).map fun u => (u, andCert u))) = some qs ∧
              ∀ q ∈ qs, q ∈ indexedEdgeRows M := by
          intro gs; induction gs with
          | nil => intros; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
          | cons a gs' ih =>
            intro hAg hBox
            have haLt := hAg a List.mem_cons_self
            have haAll := hBox a List.mem_cons_self
            obtain ⟨q1, hq1, hM1⟩ := proveIndexedPulls_complete M hM envX a haLt z hzM
              (.and φ (.var xFresh)) true andCert (fun u hu => by
                have huLt := (hM a haLt z hzM).2 u hu
                obtain ⟨qu, hqu, huM⟩ := andComplete u huLt
                rw [List.all_eq_true.mp haAll u hu] at hqu
                exact ⟨qu, hqu, huM⟩)
            obtain ⟨q2, hq2, hM2⟩ := ih (fun b hb => hAg b (List.mem_cons_of_mem a hb))
              (fun b hb => hBox b (List.mem_cons_of_mem a hb))
            refine ⟨q1 ++ q2, ?_, fun q hq => ?_⟩
            · simp [checkKripkeCert.checkEveryoneList, checkKripkeCert, KripkeFrame.outDeg, hzM, hq1, hq2]
            · rcases List.mem_append.mp hq with h1 | h2; exact hM1 q h1; exact hM2 q h2
        obtain ⟨qs, hqs, hMem⟩ := walkG G hWF.1 (fun a ha => List.all_eq_true.mp hAllG a ha)
        refine ⟨qs, ?_, hMem⟩
        change checkKripkeCert M envX
            (.everyoneAll (G.map fun a => .edgeAll ((M.neighbors a z).map fun u => (u, andCert u))))
            (.everyone G (.and φ (.var xFresh))) z true = some qs
        unfold checkKripkeCert
        simp only [hzM, List.length_map, decide_true, Bool.and_self, ↓reduceIte, hqs]
    obtain ⟨hFFix, _⟩ := iterTop_is_greatest_fixpoint hFMono
    let S := iterTop F N N
    let setBits := (List.range N).map S
    have hSEq : EqPred N (bitsToPred N setBits) S := bitsToPred_map_range N S
    unfold proveKripkeCert
    change ∃ qs, checkKripkeCert M env (if S w then _ else _) (.common G φ) w (S w) = some qs ∧ _
    cases hSw : S w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hRankBnd : ∀ u, u < N → firstTopCoRank F N u < N := by
        intro u hu
        by_cases hSu : S u = false
        · exact (firstTopCoRank_spec hu hSu).1
        · unfold firstTopCoRank
          cases hf : (List.range N).find? (fun k => !(iterTop F N (k + 1) u)) with
          | none => exact Nat.zero_lt_of_lt hu
          | some k => exact List.mem_range.mp (list_find?_spec hf).1
      obtain ⟨qs, hqs, hMem⟩ := checkRankedWorlds_complete M hWBound env xFresh body false setBits
        (firstTopCoRank F N) (fun z => iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))
        (fun z =>
          let maskBits := (List.range N).map (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))
          let envX := updateVarEnv env xFresh (bitsToPred N maskBits)
          let andCert (u : Nat) : KripkeCert :=
            if evalModal M envX φ u && envX xFresh u then .andBoth (proveKripkeCert M envX φ u) .leaf
            else if !(evalModal M envX φ u) then .orPick false (proveKripkeCert M envX φ u)
            else .orPick true .leaf
          match firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) G with
          | none => .everyoneAll (G.map (fun a => .edgeAll ((M.neighbors a z).map (fun u => (u, andCert u)))))
          | some (agPos, a) =>
            match firstTrueIdx (fun u => !(evalModal M envX φ u && envX xFresh u)) (M.neighbors a z) with
            | some (witIdx, u) => .everyoneCounter agPos witIdx u (andCert u)
            | none => .leaf)
        hRankBnd
        (fun z hz hSz' u hu hMu' => by
          have hSz : S z = false := (hSEq z hz).symm.trans hSz'
          have hrzEq : ((List.range N).map (firstTopCoRank F N))[z]?.getD 0 = firstTopCoRank F N z :=
            range_map_getD (firstTopCoRank F N) 0 hz
          obtain ⟨hrzLt, _, hCoMin⟩ := firstTopCoRank_spec hz hSz
          have hMu : iterTop F N (firstTopCoRank F N z) u = false := by
            have heq := bitsToPred_map_range N (iterTop F N (firstTopCoRank F N z)) u hu
            rw [hrzEq] at hMu'; exact heq.symm.trans hMu'
          have hSu : S u = false := by
            cases hs : S u with
            | false => rfl
            | true =>
              have hle := iterTop_antitone_step hFMono (Nat.le_of_lt hrzLt) u hu hs
              rw [hMu] at hle; cases hle
          exact ⟨(hSEq u hu).trans hSu, hCoMin u hu hMu⟩)
        (fun z hz hSz' => by
          have hSz : S z = false := (hSEq z hz).symm.trans hSz'
          have hrzEq : ((List.range N).map (firstTopCoRank F N))[z]?.getD 0 = firstTopCoRank F N z :=
            range_map_getD (firstTopCoRank F N) 0 hz
          obtain ⟨_, hNextFalse, _⟩ := firstTopCoRank_spec hz hSz
          let maskBits := (List.range N).map (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))
          have hBodyVal : evalModal M (updateVarEnv env xFresh (bitsToPred N maskBits)) body z = false := by
            rw [← hFEqBody _ z hz]
            have hCongr := monotoneOn_congr hFMono
              (bitsToPred_map_range N (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))) z hz
            rw [hCongr, hrzEq]
            exact hNextFalse
          obtain ⟨qz, hqz, hqM⟩ := stepComplete (updateVarEnv env xFresh (bitsToPred N maskBits)) z hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hSwBits : bitsToPred N setBits w = false := (hSEq w hw).trans hSw
      have hFiltEq : ∀ pred : WorldPred,
          (List.range N).filter (fun u => !(pred u)) = (List.range N).filter (fun u => pred u == false) := by
        intro pred; apply List.filter_congr; intro u _; cases pred u <;> rfl
      dsimp +zetaDelta only [N, xFresh, body, F, S, setBits] at hSwBits hqs hFiltEq ⊢
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hSwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte, hFiltEq]
      exact hqs
    · simp only [↓reduceIte]
      obtain ⟨qs, hqs, hMem⟩ := checkClosureWorlds_complete M env xFresh body true setBits
        (fun z =>
          let envX := updateVarEnv env xFresh (bitsToPred N setBits)
          let andCert (u : Nat) : KripkeCert :=
            if evalModal M envX φ u && envX xFresh u then .andBoth (proveKripkeCert M envX φ u) .leaf
            else if !(evalModal M envX φ u) then .orPick false (proveKripkeCert M envX φ u)
            else .orPick true .leaf
          match firstTrueIdx (fun a => !((M.neighbors a z).all (fun u => evalModal M envX φ u && envX xFresh u))) G with
          | none => .everyoneAll (G.map (fun a => .edgeAll ((M.neighbors a z).map (fun u => (u, andCert u)))))
          | some (agPos, a) =>
            match firstTrueIdx (fun u => !(evalModal M envX φ u && envX xFresh u)) (M.neighbors a z) with
            | some (witIdx, u) => .everyoneCounter agPos witIdx u (andCert u)
            | none => .leaf)
        (fun z hz hSz' => by
          have hSz : S z = true := (hSEq z hz).symm.trans hSz'
          have hBodyVal : evalModal M (updateVarEnv env xFresh (bitsToPred N setBits)) body z = true := by
            rw [← hFEqBody _ z hz, monotoneOn_congr hFMono hSEq z hz, ← hFFix z hz]
            exact hSz
          obtain ⟨qz, hqz, hqM⟩ := stepComplete (updateVarEnv env xFresh (bitsToPred N setBits)) z hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hSwBits : bitsToPred N setBits w = true := (hSEq w hw).trans hSw
      dsimp +zetaDelta only [N, xFresh, body, F, S, setBits] at hSwBits hqs ⊢
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hSwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte]
      exact hqs
  | .mu x body, env, w, hWF, hw => by
    simp only [ModalFormula.WF] at hWF
    let N := M.numWorlds
    let F : WorldPred → WorldPred := fun X => evalModal M (updateVarEnv env x X) body
    have hFMono := body_monotoneOn M hM env x body hWF
    obtain ⟨hFFix, _⟩ := iterBot_is_least_fixpoint hFMono
    let L := iterBot F N
    let setBits := (List.range N).map L
    have hLEq : EqPred N (bitsToPred N setBits) L := bitsToPred_map_range N L
    unfold proveKripkeCert
    change ∃ qs, checkKripkeCert M env (if L w then _ else _) (.mu x body) w (L w) = some qs ∧ _
    cases hLw : L w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨qs, hqs, hMem⟩ := checkClosureWorlds_complete M env x body false setBits
        (proveKripkeCert M (updateVarEnv env x (bitsToPred N setBits)) body)
        (fun z hz hLz' => by
          have hLz : L z = false := (hLEq z hz).symm.trans hLz'
          have hBodyVal : evalModal M (updateVarEnv env x (bitsToPred N setBits)) body z = false := by
            have hCongr := monotoneOn_congr hFMono hLEq z hz
            exact hCongr.trans ((hFFix z hz).symm.trans hLz)
          obtain ⟨qz, hqz, hqM⟩ := proveKripkeCert_complete M hM hWBound body
            (updateVarEnv env x (bitsToPred N setBits)) z hWF hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hLwBits : bitsToPred N setBits w = false := (hLEq w hw).trans hLw
      dsimp +zetaDelta only [N, F, L, setBits] at hLwBits hqs ⊢
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hLwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte]
      exact hqs
    · simp only [↓reduceIte]
      have hRankBnd : ∀ u, u < N → firstBotRank F N u < N := by
        intro u hu
        by_cases hLu : L u = true
        · exact (firstBotRank_spec hu hLu).1
        · unfold firstBotRank
          cases hf : (List.range N).find? (fun k => iterBot F (k + 1) u) with
          | none => exact Nat.zero_lt_of_lt hu
          | some k => exact List.mem_range.mp (list_find?_spec hf).1
      obtain ⟨qs, hqs, hMem⟩ := checkRankedWorlds_complete M hWBound env x body true setBits
        (firstBotRank F N) (fun z => iterBot F (((List.range N).map (firstBotRank F N))[z]?.getD 0))
        (fun z => proveKripkeCert M
          (updateVarEnv env x (bitsToPred N ((List.range N).map
            (iterBot F (((List.range N).map (firstBotRank F N))[z]?.getD 0))))) body z)
        hRankBnd
        (fun z hz hLz' u hu hMu' => by
          have hLz : L z = true := (hLEq z hz).symm.trans hLz'
          have hrzEq : ((List.range N).map (firstBotRank F N))[z]?.getD 0 = firstBotRank F N z :=
            range_map_getD (firstBotRank F N) 0 hz
          obtain ⟨hrzLt, _, hMin⟩ := firstBotRank_spec hz hLz
          have hMu : iterBot F (firstBotRank F N z) u = true := by
            have heq := bitsToPred_map_range N (iterBot F (firstBotRank F N z)) u hu
            rw [hrzEq] at hMu'; exact heq.symm.trans hMu'
          have hLu : L u = true := iterBot_mono_step hFMono (Nat.le_of_lt hrzLt) u hu hMu
          exact ⟨(hLEq u hu).trans hLu, hMin u hMu⟩)
        (fun z hz hLz' => by
          have hLz : L z = true := (hLEq z hz).symm.trans hLz'
          have hrzEq : ((List.range N).map (firstBotRank F N))[z]?.getD 0 = firstBotRank F N z :=
            range_map_getD (firstBotRank F N) 0 hz
          obtain ⟨_, hNextTrue, _⟩ := firstBotRank_spec hz hLz
          let maskBits := (List.range N).map (iterBot F (((List.range N).map (firstBotRank F N))[z]?.getD 0))
          have hBodyVal : evalModal M (updateVarEnv env x (bitsToPred N maskBits)) body z = true := by
            have hCongr := monotoneOn_congr hFMono
              (bitsToPred_map_range N (iterBot F (((List.range N).map (firstBotRank F N))[z]?.getD 0))) z hz
            exact hCongr.trans ((congrArg (fun k => F (iterBot F k) z) hrzEq).trans hNextTrue)
          obtain ⟨qz, hqz, hqM⟩ := proveKripkeCert_complete M hM hWBound body
            (updateVarEnv env x (bitsToPred N maskBits)) z hWF hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hLwBits : bitsToPred N setBits w = true := (hLEq w hw).trans hLw
      have hBeqTrue (b : Bool) : (b == true) = b := by cases b <;> rfl
      dsimp +zetaDelta only [N, F, L, setBits] at hLwBits hqs ⊢
      simp only [hBeqTrue] at hqs
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hLwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte]
      exact hqs
  | .nu x body, env, w, hWF, hw => by
    simp only [ModalFormula.WF] at hWF
    let N := M.numWorlds
    let F : WorldPred → WorldPred := fun X => evalModal M (updateVarEnv env x X) body
    have hFMono := body_monotoneOn M hM env x body hWF
    obtain ⟨hFFix, _⟩ := iterTop_is_greatest_fixpoint hFMono
    let Gpred := iterTop F N N
    let setBits := (List.range N).map Gpred
    have hGEq : EqPred N (bitsToPred N setBits) Gpred := bitsToPred_map_range N Gpred
    unfold proveKripkeCert
    change ∃ qs, checkKripkeCert M env (if Gpred w then _ else _) (.nu x body) w (Gpred w) = some qs ∧ _
    cases hGw : Gpred w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hRankBnd : ∀ u, u < N → firstTopCoRank F N u < N := by
        intro u hu
        by_cases hGu : Gpred u = false
        · exact (firstTopCoRank_spec hu hGu).1
        · unfold firstTopCoRank
          cases hf : (List.range N).find? (fun k => !(iterTop F N (k + 1) u)) with
          | none => exact Nat.zero_lt_of_lt hu
          | some k => exact List.mem_range.mp (list_find?_spec hf).1
      obtain ⟨qs, hqs, hMem⟩ := checkRankedWorlds_complete M hWBound env x body false setBits
        (firstTopCoRank F N) (fun z => iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))
        (fun z => proveKripkeCert M
          (updateVarEnv env x (bitsToPred N ((List.range N).map
            (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))))) body z)
        hRankBnd
        (fun z hz hGz' u hu hMu' => by
          have hGz : Gpred z = false := (hGEq z hz).symm.trans hGz'
          have hrzEq : ((List.range N).map (firstTopCoRank F N))[z]?.getD 0 = firstTopCoRank F N z :=
            range_map_getD (firstTopCoRank F N) 0 hz
          obtain ⟨hrzLt, _, hCoMin⟩ := firstTopCoRank_spec hz hGz
          have hMu : iterTop F N (firstTopCoRank F N z) u = false := by
            have heq := bitsToPred_map_range N (iterTop F N (firstTopCoRank F N z)) u hu
            rw [hrzEq] at hMu'; exact heq.symm.trans hMu'
          have hGu : Gpred u = false := by
            cases hs : Gpred u with
            | false => rfl
            | true =>
              have hle := iterTop_antitone_step hFMono (Nat.le_of_lt hrzLt) u hu hs
              rw [hMu] at hle; cases hle
          exact ⟨(hGEq u hu).trans hGu, hCoMin u hu hMu⟩)
        (fun z hz hGz' => by
          have hGz : Gpred z = false := (hGEq z hz).symm.trans hGz'
          have hrzEq : ((List.range N).map (firstTopCoRank F N))[z]?.getD 0 = firstTopCoRank F N z :=
            range_map_getD (firstTopCoRank F N) 0 hz
          obtain ⟨_, hNextFalse, _⟩ := firstTopCoRank_spec hz hGz
          let maskBits := (List.range N).map (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))
          have hBodyVal : evalModal M (updateVarEnv env x (bitsToPred N maskBits)) body z = false := by
            have hCongr := monotoneOn_congr hFMono
              (bitsToPred_map_range N (iterTop F N (((List.range N).map (firstTopCoRank F N))[z]?.getD 0))) z hz
            exact hCongr.trans ((congrArg (fun k => F (iterTop F N k) z) hrzEq).trans hNextFalse)
          obtain ⟨qz, hqz, hqM⟩ := proveKripkeCert_complete M hM hWBound body
            (updateVarEnv env x (bitsToPred N maskBits)) z hWF hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hGwBits : bitsToPred N setBits w = false := (hGEq w hw).trans hGw
      have hFiltEq : ∀ pred : WorldPred,
          (List.range N).filter (fun u => !(pred u)) = (List.range N).filter (fun u => pred u == false) := by
        intro pred; apply List.filter_congr; intro u _; cases pred u <;> rfl
      dsimp +zetaDelta only [N, F, Gpred, setBits] at hGwBits hqs hFiltEq ⊢
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hGwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte, hFiltEq]
      exact hqs
    · simp only [↓reduceIte]
      obtain ⟨qs, hqs, hMem⟩ := checkClosureWorlds_complete M env x body true setBits
        (proveKripkeCert M (updateVarEnv env x (bitsToPred N setBits)) body)
        (fun z hz hGz' => by
          have hGz : Gpred z = true := (hGEq z hz).symm.trans hGz'
          have hBodyVal : evalModal M (updateVarEnv env x (bitsToPred N setBits)) body z = true := by
            have hCongr := monotoneOn_congr hFMono hGEq z hz
            exact hCongr.trans ((hFFix z hz).symm.trans hGz)
          obtain ⟨qz, hqz, hqM⟩ := proveKripkeCert_complete M hM hWBound body
            (updateVarEnv env x (bitsToPred N setBits)) z hWF hz
          rw [hBodyVal] at hqz
          exact ⟨qz, hqz, hqM⟩)
      have hGwBits : bitsToPred N setBits w = true := (hGEq w hw).trans hGw
      dsimp +zetaDelta only [N, F, Gpred, setBits] at hGwBits hqs ⊢
      refine ⟨qs, ?_, hMem⟩
      unfold checkKripkeCert
      simp only [hw, hGwBits, List.length_map, List.length_range, decide_true, Bool.and_self,
        beq_self_eq_true, ↓reduceIte]
      exact hqs

/-- **Every formula that holds has a certificate that is accepted.** -/
theorem verifyKripkeCert_complete (M : KripkeFrame) (hM : M.WF) (hRad : M.RadixSafe = true)
    (φ : ModalFormula) (hφWF : φ.WF M = true)
    (rootWorld : Nat) (hw : rootWorld < M.numWorlds)
    (hTrue : evalModal M emptyVarEnv φ rootWorld = true)
    (challenges : List Fp61)
    (hQLt : ((checkKripkeCert M emptyVarEnv (proveKripkeCert M emptyVarEnv φ rootWorld) φ rootWorld true).getD []).length < p61)
    (hDeg : (kripkeEdgeLookupTable M).entries.length +
      ((checkKripkeCert M emptyVarEnv (proveKripkeCert M emptyVarEnv φ rootWorld) φ rootWorld true).getD []).length <
      challenges.length) :
    verifyKripkeCert M φ rootWorld (proveKripkePiop M φ rootWorld) challenges = true := by
  have hWBound : M.numWorlds ≤ 2 ^ kripkeRankBits := by
    simp only [KripkeFrame.RadixSafe, Bool.and_eq_true, decide_eq_true_eq] at hRad
    have : kripkeTupleRadix ≤ 2 ^ kripkeRankBits := by decide
    omega
  obtain ⟨qs, hqs, hMem⟩ := proveKripkeCert_complete M hM hWBound φ emptyVarEnv rootWorld hφWF hw
  rw [hTrue] at hqs
  unfold verifyKripkeCert proveKripkePiop
  simp only [hqs, Option.getD_some] at hQLt hDeg ⊢
  have hEdgeBnd := indexedEdgeRows_bounds hM hRad
  have hRawAll : (qs.all fun q => decide (q.length = 4) && q.all (fun x => decide (x < kripkeTupleRadix))) = true := by
    rw [List.all_eq_true]; intro q hq
    obtain ⟨hl, hb⟩ := hEdgeBnd q (hMem q hq)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, List.all_eq_true.mpr fun x hx => decide_eq_true (hb x hx)⟩
  have hTblNd := kripkeEdgeLookupTable_nodup hM hRad
  have hSubPacked : ∀ p ∈ qs.map (packTupleFp61 kripkeTupleRadix), p ∈ (kripkeEdgeLookupTable M).entries := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact List.mem_map_of_mem (hMem q hq)
  have hChAll : challenges.all (fun γ =>
      checkShapeBAt (kripkeEdgeLookupTable M)
        (computeShapeBMult (kripkeEdgeLookupTable M) (qs.map (packTupleFp61 kripkeTupleRadix)))
        (qs.map (packTupleFp61 kripkeTupleRadix)) γ) = true := by
    rw [List.all_eq_true]; intro γ _
    exact shapeB_staticLookup_complete _ _ hTblNd (by simpa using hQLt) hSubPacked γ
  simp [hRad, hφWF, hRawAll, hQLt, hDeg, hChAll]

/-! ## 6. Refutations of planted mutants -/

/-- Test frame for $\Box_0 p$ omission & duplicate-pull exploits:
    World `0` has two neighbors `[1, 2]` under agent `0`, with `p(1) = true` and `p(2) = false`. -/
def twoBranchFrame : KripkeFrame where
  numWorlds := 3
  numAgents := 1
  numProps := 1
  neighbors := fun a w => if a == 0 && w == 0 then [1, 2] else []
  valProp := fun p w => p == 0 && w == 1

def testChallenges10 : List Fp61 :=
  (List.range 10).map (fun i => Fp61.ofNat (i + 100))

/-- Omitting falsifying neighbor `2` (supplying `pulls` of length `1 ≠ outDeg 0 0 = 2`) is rejected. -/
theorem falsifier_omitted_world_rejected :
    let omittedCert : KripkeCert := .edgeAll [(1, .leaf)]
    let badProof : KripkeProof := ⟨omittedCert, ⟨[1, 0]⟩⟩
    verifyKripkeCert twoBranchFrame (.box 0 (.atom 0)) 0 badProof testChallenges10 = false := by
  decide

/-- Naive unindexed Box checker: checks only `pulls.length == outDeg`,
    `u ∈ neighbors a w`, and `val(u, φ) = true`—allowing duplicate pulls of a single valid neighbor. -/
def naiveUnindexedBoxCheck (M : KripkeFrame) (a w p : Nat) (pulls : List Nat) : Bool :=
  decide (pulls.length = M.outDeg a w) &&
  pulls.all (fun u => decide (u ∈ M.neighbors a w) && M.valProp p u)

/-- The naive unindexed degree-count check **accepts** `[1, 1]` even though `evalModal` is `false`. -/
theorem falsifier_box_duplicate_pull_forges :
    evalModal twoBranchFrame emptyVarEnv (.box 0 (.atom 0)) 0 = false ∧
    naiveUnindexedBoxCheck twoBranchFrame 0 0 0 [1, 1] = true := by
  decide

/-- Our indexed `(a, w, idx, u)` `Shape B` `LogUp` verifier **rejects** pulling neighbor `1` twice
    (`[1, 1]`) under every multiplicity vector—because `(0, 0, 1, 1) ∉ indexedEdgeRows twoBranchFrame`. -/
theorem falsifier_duplicate_neighbor_pull_rejected (m0 m1 : Nat) :
    let dupCert : KripkeCert := .edgeAll [(1, .leaf), (1, .leaf)]
    let badProof : KripkeProof := ⟨dupCert, ⟨[m0, m1]⟩⟩
    [0, 0, 1, 1] ∉ indexedEdgeRows twoBranchFrame ∧
    verifyKripkeCert twoBranchFrame (.box 0 (.atom 0)) 0 badProof testChallenges10 = false := by
  have hM : twoBranchFrame.WF := by
    intro a ha w hw
    dsimp [twoBranchFrame] at ha hw
    match a, w with
    | 0, 0 | 0, 1 | 0, 2 => decide
    | a + 1, _ => omega
    | _, w + 3 => omega
  have hChNd : testChallenges10.Nodup := by decide
  have hFalse : evalModal twoBranchFrame emptyVarEnv (.box 0 (.atom 0)) 0 = false := by decide
  refine ⟨by decide, ?_⟩
  cases hV : verifyKripkeCert twoBranchFrame (.box 0 (.atom 0)) 0 ⟨.edgeAll [(1, .leaf), (1, .leaf)], ⟨[m0, m1]⟩⟩ testChallenges10
  · rfl
  · exfalso
    have hSound := (verifyKripkeCert_sound twoBranchFrame hM (.box 0 (.atom 0)) 0 _ testChallenges10 hChNd hV).2
    rw [hFalse] at hSound; cases hSound

/-- 2-world self-supporting cycle `0 ↔ 1` where atom `0` is `false` everywhere. -/
def twoCycleFrame : KripkeFrame where
  numWorlds := 2
  numAgents := 1
  numProps := 1
  neighbors := fun a w => if a == 0 then (if w == 0 then [1] else if w == 1 then [0] else []) else []
  valProp := fun _ _ => false

/-- On the unfounded 2-cycle `0 ↔ 1`, $\mu X.\, (p \vee \Diamond_0 X)$ evaluates to `false` and
    `verifyKripkeCert` rejects every witness (including forged self-supporting ranks). -/
theorem falsifier_unfounded_cycle_rejected (badProof : KripkeProof) :
    evalModal twoCycleFrame emptyVarEnv (.mu 0 (.or (.atom 0) (.dia 0 (.var 0)))) 0 = false ∧
    verifyKripkeCert twoCycleFrame (.mu 0 (.or (.atom 0) (.dia 0 (.var 0)))) 0 badProof testChallenges10 = false := by
  have hM : twoCycleFrame.WF := by
    intro a ha w hw
    dsimp [twoCycleFrame] at ha hw
    match a, w with
    | 0, 0 | 0, 1 => decide
    | a + 1, _ => omega
    | _, w + 2 => omega
  have hChNd : testChallenges10.Nodup := by decide
  have hFalse : evalModal twoCycleFrame emptyVarEnv (.mu 0 (.or (.atom 0) (.dia 0 (.var 0)))) 0 = false := by decide
  refine ⟨hFalse, ?_⟩
  cases hV : verifyKripkeCert twoCycleFrame (.mu 0 (.or (.atom 0) (.dia 0 (.var 0)))) 0 badProof testChallenges10
  · rfl
  · exfalso
    have hSound := (verifyKripkeCert_sound twoCycleFrame hM _ 0 badProof testChallenges10 hChNd hV).2
    rw [hFalse] at hSound; cases hSound

/-- On the 2-cycle `{0 ↔ 1}`, the post-fixpoint `S = [true, true]` (`S ⊆ ◇_0 S`) is accepted
    for greatest fixpoint `ν X. ◇_0 X` with **0 rank checks**, while least fixpoint `μ X. ◇_0 X`
    evaluates to `false` and **rejects** every proof. -/
theorem falsifier_mu_vs_nu_cycle_polarity (anyMuProof : KripkeProof) :
    let nuFormula : ModalFormula := .nu 0 (.dia 0 (.var 0))
    let muFormula : ModalFormula := .mu 0 (.dia 0 (.var 0))
    let nuProof := proveKripkePiop twoCycleFrame nuFormula 0
    verifyKripkeCert twoCycleFrame nuFormula 0 nuProof testChallenges10 = true ∧
    evalModal twoCycleFrame emptyVarEnv muFormula 0 = false ∧
    verifyKripkeCert twoCycleFrame muFormula 0 anyMuProof testChallenges10 = false := by
  have hM : twoCycleFrame.WF := by
    intro a ha w hw
    dsimp [twoCycleFrame] at ha hw
    match a, w with
    | 0, 0 | 0, 1 => decide
    | a + 1, _ => omega
    | _, w + 2 => omega
  have hChNd : testChallenges10.Nodup := by decide
  have hNuAcc : verifyKripkeCert twoCycleFrame (.nu 0 (.dia 0 (.var 0))) 0
      (proveKripkePiop twoCycleFrame (.nu 0 (.dia 0 (.var 0))) 0) testChallenges10 = true := by decide
  have hMuFalse : evalModal twoCycleFrame emptyVarEnv (.mu 0 (.dia 0 (.var 0))) 0 = false := by decide
  refine ⟨hNuAcc, hMuFalse, ?_⟩
  cases hV : verifyKripkeCert twoCycleFrame (.mu 0 (.dia 0 (.var 0))) 0 anyMuProof testChallenges10
  · rfl
  · exfalso
    have hSound := (verifyKripkeCert_sound twoCycleFrame hM _ 0 anyMuProof testChallenges10 hChNd hV).2
    rw [hMuFalse] at hSound; cases hSound

end Dsig.Kripke
