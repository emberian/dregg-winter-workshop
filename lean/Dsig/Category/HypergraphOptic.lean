import Dsig.Piop.Core
import Dsig.Tooth

/-! # `Dsig.Category.HypergraphOptic` — Open-Hypergraph Reverse-Adjoint / Optic Functor, GKR Layer Reduction, and Reverse-Time Recurrence Verification

Zero-Mathlib, constructive `catgrad`-style open-hypergraph reverse-mode adjoint calculus over any
`LawfulCommRing R`:

1. **Finite Dual Pairings (`Vec R n`, `dot`) & Typed Reverse-Adjoint Optics (`AdjointOptic R A B`)**:
   - Forward-with-tape and reverse-cotangent optics `(fwd : Vec R A → Tape × Vec R B, rev : Tape × Vec R B → Vec R A)`,
     equipped with sequential composition (`composeOptic`), monoidal product (`tensorOptic`),
     and contravariant reverse functoriality (`composeOptic_rev`, `tensorOptic_dot_conservation`),
     plus nonlinear/bilinear tangent optics (`mulGateOptic` for Hadamard multiplication).
2. **Flat CSR / Cospan Open Hypergraphs (`OpenHypergraph R W E I O`) & `toAdjointOptic`**:
   - Hyperedges `e : Fin E` with source/target wire maps `s, t : Fin E → Fin W`, weights `weight : Fin E → R`,
     and cospan boundary legs `I → W ← O` (`inPort : Fin I → Fin W`, `outPort : Fin O → Fin W`).
   - Proves exact scatter/gather port duality (`inject_gather_adjoint`, `readout_scatter_adjoint`),
     edge-transpose duality (`hyperedge_step_adjoint`), and $D$-stage layered DAG functoriality
     (`toAdjointOptic_exact_pairing`: `⟨q, evalFwd D G x⟩ = ⟨evalRev D G m q, x⟩`).
3. **GKR Layer Claim Reduction & Rank-1 Reverse-Time Recurrence Verification as Exact Optic Instances**:
   - `gkrWiringLayer_claim_reduction`: GKR wiring-matrix / multilinear layer claim reduction
     $\langle q, \text{evalFwd } 1 \, G \, x \rangle = \langle \text{evalRev } 1 \, G \, \langle\rangle \, q, x \rangle$.
   - `recurrence_reverse_adjoint_exact`: unrolling a $T$-step time-varying linear state-space recurrence
     $s_{t+1} = a_t s_t + b_t u_t, \; y_t = c_t s_{t+1}$ forward vs. sweeping the costate backward
     in $O(T)$ via `composeOptic` satisfies $\langle q, \text{recurrenceFwd } \text{sched } u \rangle = \langle \text{recurrenceRev } \text{sched } m \, q, u \rangle$.
   - `#tooth tooth_wrong_transpose_breaks_adjoint_pairing`: omitting `s ↔ t` reversal refutes pairing.
-/
namespace Dsig.Category

open Dsig.Piop
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Finite Vectors & Bilinear Pairing over Any `LawfulCommRing R` -/

abbrev Vec (R : Type) (n : Nat) := Fin n → R

def finSum {R : Type} [CommRingOps R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => zero
  | n + 1, f => add (f ⟨0, Nat.zero_lt_succ n⟩)
      (finSum n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

theorem finSum_zero {R : Type} [LawfulCommRing R] :
    ∀ (n : Nat), finSum (R := R) n (fun _ => zero) = zero
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_zero n, zero_add]

theorem finSum_congr {R : Type} [CommRingOps R] :
    ∀ {n : Nat} {f g : Fin n → R}, (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [finSum, h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1
    exact finSum_congr (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem finSum_add {R : Type} [LawfulCommRing R] :
    ∀ (n : Nat) (f g : Fin n → R),
      finSum n (fun i => add (f i) (g i)) = add (finSum n f) (finSum n g)
  | 0, _, _ => (zero_add zero).symm
  | n + 1, f, g => by
    simp only [finSum, finSum_add n, add_add_add_comm]

theorem finSum_mul_left {R : Type} [LawfulCommRing R] (c : R) :
    ∀ (n : Nat) (f : Fin n → R),
      finSum n (fun i => mul c (f i)) = mul c (finSum n f)
  | 0, _ => (mul_zero c).symm
  | n + 1, f => by
    simp only [finSum, finSum_mul_left c n, left_distrib]

theorem finSum_mul_right {R : Type} [LawfulCommRing R] (c : R) :
    ∀ (n : Nat) (f : Fin n → R),
      finSum n (fun i => mul (f i) c) = mul (finSum n f) c
  | 0, _ => (zero_mul c).symm
  | n + 1, f => by
    simp only [finSum, finSum_mul_right c n, right_distrib]

theorem finSum_comm {R : Type} [LawfulCommRing R] :
    ∀ (m n : Nat) (f : Fin m → Fin n → R),
      finSum m (fun i => finSum n (fun j => f i j)) =
        finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => (finSum_zero n).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm m n (fun i j => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j), ← finSum_add]

theorem finSum_ite_eq {R : Type} [LawfulCommRing R] :
    ∀ (n : Nat) (k : Fin n) (v : R),
      finSum n (fun i => if i = k then v else zero) = v
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, v => by
    simp only [finSum, ↓reduceIte]
    have hTail : finSum n (fun i : Fin n =>
        if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then v else zero) = zero := by
      rw [finSum_congr (g := fun _ => zero)]
      · exact finSum_zero n
      · intro i
        have hne : ¬ ((⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩) :=
          fun h => Nat.succ_ne_zero i.1 (congrArg Fin.val h)
        exact ite_eq_right hne
    rw [hTail, add_zero]
  | n + 1, ⟨k + 1, hk⟩, v => by
    simp only [finSum]
    have hHead : ¬ ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩) :=
      fun h => (Nat.succ_ne_zero k (congrArg Fin.val h).symm)
    simp only [hHead, ↓reduceIte, zero_add]
    rw [finSum_congr (g := fun i : Fin n => if i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then v else zero)]
    · exact finSum_ite_eq n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v
    · intro i
      by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · subst hi; simp
      · have hi' : ¬ ((⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩) :=
          fun h => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        simp [hi, hi']

theorem finSum_succ_last {R : Type} [LawfulCommRing R] :
    ∀ (n : Nat) (f : Fin (n + 1) → R),
      finSum (n + 1) f = add (finSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)
  | 0, f => by
    simp only [finSum, zero_add, add_zero]
  | n + 1, f => by
    change add (f ⟨0, _⟩) (finSum (n + 1) (fun i => f ⟨i.1 + 1, _⟩)) =
      add (add (f ⟨0, _⟩) (finSum n (fun i => f ⟨i.1 + 1, _⟩))) (f ⟨n + 1, _⟩)
    rw [finSum_succ_last n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩), add_assoc]

/-- Canonical dot-product pairing $\langle u, v \rangle = \sum_{i \in \text{Fin } n} u_i \cdot v_i$. -/
def dot {R : Type} [CommRingOps R] {n : Nat} (u v : Vec R n) : R :=
  finSum n (fun i => mul (u i) (v i))

theorem dot_comm {R : Type} [LawfulCommRing R] {n : Nat} (u v : Vec R n) :
    dot u v = dot v u :=
  finSum_congr fun i => mul_comm (u i) (v i)

def appendVec {R : Type} {m n : Nat} (u : Vec R m) (v : Vec R n) : Vec R (m + n) :=
  fun i =>
    if h : i.1 < m then u ⟨i.1, h⟩
    else v ⟨i.1 - m, by omega⟩

def fstVec {R : Type} {m n : Nat} (w : Vec R (m + n)) : Vec R m :=
  fun i => w ⟨i.1, by omega⟩

def sndVec {R : Type} {m n : Nat} (w : Vec R (m + n)) : Vec R n :=
  fun j => w ⟨m + j.1, by omega⟩

theorem fstVec_appendVec {R : Type} {m n : Nat} (u : Vec R m) (v : Vec R n) :
    fstVec (appendVec u v) = u := by
  funext i
  simp [fstVec, appendVec, i.2]

theorem sndVec_appendVec {R : Type} {m n : Nat} (u : Vec R m) (v : Vec R n) :
    sndVec (appendVec u v) = v := by
  funext j
  have hNot : ¬ (m + j.1 < m) := by omega
  simp [sndVec, appendVec, hNot, Nat.add_sub_cancel_left]

theorem finSum_split {R : Type} [LawfulCommRing R] (m : Nat) :
    ∀ (n : Nat) (f : Fin (m + n) → R),
      finSum (m + n) f = add (finSum m (fstVec f)) (finSum n (sndVec f))
  | 0, f => by
    change finSum m f = add (finSum m (fstVec f)) zero
    rw [add_zero]
    exact finSum_congr fun i => rfl
  | n + 1, f => by
    change finSum ((m + n) + 1) f = add (finSum m (fstVec f)) (finSum (n + 1) (sndVec f))
    rw [finSum_succ_last (m + n) f, finSum_succ_last n (sndVec f),
        finSum_split m n (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩), add_assoc]
    rfl

theorem dot_appendVec {R : Type} [LawfulCommRing R] {m n : Nat}
    (u₁ v₁ : Vec R m) (u₂ v₂ : Vec R n) :
    dot (appendVec u₁ u₂) (appendVec v₁ v₂) = add (dot u₁ v₁) (dot u₂ v₂) := by
  unfold dot
  rw [finSum_split m n]
  congr 1
  · exact finSum_congr fun i => by simp [fstVec, appendVec, i.2]
  · exact finSum_congr fun j => by
      have hNot : ¬ (m + j.1 < m) := by omega
      simp [sndVec, appendVec, hNot, Nat.add_sub_cancel_left]

/-! ## 2. Reverse-Adjoint / Optic Category (`AdjointOptic`) & Functoriality -/

/-- Paired forward-with-residual-tape and reverse-cotangent optic over `Vec R`. -/
structure AdjointOptic (R : Type) (A B : Nat) where
  Tape : Type
  fwd : Vec R A → Tape × Vec R B
  rev : Tape × Vec R B → Vec R A

def idOptic (R : Type) (A : Nat) : AdjointOptic R A A where
  Tape := PUnit
  fwd := fun x => (⟨⟩, x)
  rev := fun (_, dy) => dy

/-- Sequential composition of optics: runs `f.fwd` then `g.fwd` storing `(m₁, m₂)`,
    and runs `g.rev` then `f.rev` in contravariant reverse order. -/
def composeOptic {R : Type} {A B C : Nat}
    (f : AdjointOptic R A B) (g : AdjointOptic R B C) : AdjointOptic R A C where
  Tape := f.Tape × g.Tape
  fwd := fun x =>
    let (m₁, y) := f.fwd x
    let (m₂, z) := g.fwd y
    ((m₁, m₂), z)
  rev := fun ((m₁, m₂), dz) =>
    f.rev (m₁, g.rev (m₂, dz))

/-- Monoidal / parallel product of optics on `Vec R (A₁ + A₂) → Vec R (B₁ + B₂)`. -/
def tensorOptic {R : Type} {A₁ B₁ A₂ B₂ : Nat}
    (f : AdjointOptic R A₁ B₁) (g : AdjointOptic R A₂ B₂) :
    AdjointOptic R (A₁ + A₂) (B₁ + B₂) where
  Tape := f.Tape × g.Tape
  fwd := fun x =>
    let (m₁, y₁) := f.fwd (fstVec x)
    let (m₂, y₂) := g.fwd (sndVec x)
    ((m₁, m₂), appendVec y₁ y₂)
  rev := fun ((m₁, m₂), dy) =>
    appendVec (f.rev (m₁, fstVec dy)) (g.rev (m₂, sndVec dy))

/-- **Contravariant Functoriality of Reverse Evaluation (`composeOptic_rev`)**:
    `rev(g ∘ f) = rev(f) ∘ rev(g)`. -/
theorem composeOptic_rev {R : Type} {A B C : Nat}
    (f : AdjointOptic R A B) (g : AdjointOptic R B C)
    (m₁ : f.Tape) (m₂ : g.Tape) (dz : Vec R C) :
    (composeOptic f g).rev ((m₁, m₂), dz) = f.rev (m₁, g.rev (m₂, dz)) := rfl

/-- Exact linear adjoint law $\langle q, \text{fwd}(x) \rangle = \langle \text{rev}(m, q), x \rangle$. -/
def IsExactLinearAdjoint {R : Type} [CommRingOps R] {A B : Nat}
    (opt : AdjointOptic R A B) : Prop :=
  ∀ (x : Vec R A) (m : opt.Tape) (q : Vec R B),
    dot q (opt.fwd x).2 = dot (opt.rev (m, q)) x

theorem idOptic_isExactLinearAdjoint (R : Type) [CommRingOps R] (A : Nat) :
    IsExactLinearAdjoint (idOptic R A) :=
  fun _ _ _ => rfl

/-- **Sequential Preservation of Exact Adjoint Pairing (`composeOptic_preserves_adjoint`)**. -/
theorem composeOptic_preserves_adjoint {R : Type} [CommRingOps R] {A B C : Nat}
    {f : AdjointOptic R A B} {g : AdjointOptic R B C}
    (hf : IsExactLinearAdjoint f) (hg : IsExactLinearAdjoint g) :
    IsExactLinearAdjoint (composeOptic f g) := by
  intro x ⟨m₁, m₂⟩ q
  simp only [composeOptic]
  rw [hg (f.fwd x).2 m₂ q, hf x m₁ (g.rev (m₂, q))]

private theorem vec_eq_appendVec {R : Type} {m n : Nat} (w : Vec R (m + n)) :
    w = appendVec (fstVec w) (sndVec w) := by
  funext i
  by_cases h : i.1 < m
  · simp [appendVec, fstVec, h]
  · simp only [appendVec, h, ↓reduceDIte, sndVec]
    exact congrArg w (Fin.ext (by dsimp only; omega))

/-- **Monoidal / Tensor Conservation of Adjoint Pairing (`tensorOptic_preserves_adjoint`)**. -/
theorem tensorOptic_preserves_adjoint {R : Type} [LawfulCommRing R] {A₁ B₁ A₂ B₂ : Nat}
    {f : AdjointOptic R A₁ B₁} {g : AdjointOptic R A₂ B₂}
    (hf : IsExactLinearAdjoint f) (hg : IsExactLinearAdjoint g) :
    IsExactLinearAdjoint (tensorOptic f g) := by
  intro x ⟨m₁, m₂⟩ q
  simp only [tensorOptic]
  conv => lhs; rw [vec_eq_appendVec q]
  rw [dot_appendVec, hg (sndVec x) m₂ (sndVec q), hf (fstVec x) m₁ (fstVec q)]
  conv => rhs; rw [vec_eq_appendVec x]
  rw [dot_appendVec]

theorem tensorOptic_dot_conservation {R : Type} [LawfulCommRing R] {A₁ B₁ A₂ B₂ : Nat}
    (f : AdjointOptic R A₁ B₁) (g : AdjointOptic R A₂ B₂)
    (m₁ : f.Tape) (m₂ : g.Tape)
    (dy₁ : Vec R B₁) (dy₂ : Vec R B₂) (x₁ : Vec R A₁) (x₂ : Vec R A₂) :
    dot ((tensorOptic f g).rev ((m₁, m₂), appendVec dy₁ dy₂)) (appendVec x₁ x₂) =
      add (dot (f.rev (m₁, dy₁)) x₁) (dot (g.rev (m₂, dy₂)) x₂) := by
  simp only [tensorOptic, fstVec_appendVec, sndVec_appendVec, dot_appendVec]

/-- Nonlinear Hadamard multiplication gate optic (`(u, v) ↦ u ⊙ v`) recording `(u, v)` on its tape,
    satisfying the exact Jacobian-vector / vector-Jacobian pairing on tangent perturbations `(du, dv)`. -/
def mulGateOptic (R : Type) [CommRingOps R] (n : Nat) : AdjointOptic R (n + n) n where
  Tape := Vec R n × Vec R n
  fwd := fun uv =>
    let u := fstVec uv
    let v := sndVec uv
    ((u, v), fun i => mul (u i) (v i))
  rev := fun ((u, v), dq) =>
    appendVec (fun i => mul (dq i) (v i)) (fun i => mul (dq i) (u i))

theorem mulGateOptic_tangent_adjoint {R : Type} [LawfulCommRing R] (n : Nat)
    (uv duv : Vec R (n + n)) (q : Vec R n) :
    let u := fstVec uv
    let v := sndVec uv
    let du := fstVec duv
    let dv := sndVec duv
    let dfwd : Vec R n := fun i => add (mul (u i) (dv i)) (mul (v i) (du i))
    dot q dfwd = dot ((mulGateOptic R n).rev (((mulGateOptic R n).fwd uv).1, q)) duv := by
  simp only [mulGateOptic]
  conv => rhs; rw [vec_eq_appendVec duv]
  rw [dot_appendVec]
  unfold dot
  rw [← finSum_add]
  apply finSum_congr
  intro i
  dsimp only
  rw [left_distrib, add_comm, mul_assoc, mul_assoc]

/-! ## 3. Flat CSR / Cospan Open Hypergraphs (`OpenHypergraph`) & `toAdjointOptic` -/

/-- Flat CSR / cospan Open Hypergraph (`s, t : Fin E → Fin W` with boundary cospan `I → W ← O`). -/
structure OpenHypergraph (R : Type) (W E I O : Nat) where
  s : Fin E → Fin W
  t : Fin E → Fin W
  weight : Fin E → R
  inPort : Fin I → Fin W
  outPort : Fin O → Fin W

def injectInputs {R : Type} [CommRingOps R] {I W : Nat}
    (inPort : Fin I → Fin W) (x : Vec R I) : Vec R W :=
  fun w => finSum I (fun i => if inPort i = w then x i else zero)

def gatherInputs {R : Type} {I W : Nat}
    (inPort : Fin I → Fin W) (dw : Vec R W) : Vec R I :=
  fun i => dw (inPort i)

def readOutputs {R : Type} {W O : Nat}
    (outPort : Fin O → Fin W) (w : Vec R W) : Vec R O :=
  fun o => w (outPort o)

def scatterOutputs {R : Type} [CommRingOps R] {W O : Nat}
    (outPort : Fin O → Fin W) (q : Vec R O) : Vec R W :=
  fun w => finSum O (fun o => if outPort o = w then q o else zero)

def stepHyperedges {R : Type} [CommRingOps R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) (w : Vec R W) : Vec R W :=
  fun j => finSum E (fun e => if G.t e = j then mul (G.weight e) (w (G.s e)) else zero)

def revStepHyperedges {R : Type} [CommRingOps R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) (dw : Vec R W) : Vec R W :=
  fun k => finSum E (fun e => if G.s e = k then mul (G.weight e) (dw (G.t e)) else zero)

theorem inject_gather_adjoint {R : Type} [LawfulCommRing R] {I W : Nat}
    (inPort : Fin I → Fin W) (x : Vec R I) (dw : Vec R W) :
    dot dw (injectInputs inPort x) = dot (gatherInputs inPort dw) x := by
  unfold dot injectInputs gatherInputs
  have h1 : finSum W (fun w => mul (dw w) (finSum I (fun i => if inPort i = w then x i else zero))) =
      finSum W (fun w => finSum I (fun i => if w = inPort i then mul (dw (inPort i)) (x i) else zero)) := by
    apply finSum_congr; intro w
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    by_cases h : inPort i = w
    · subst h; simp
    · have h' : w ≠ inPort i := fun he => h he.symm
      simp [h, h', mul_zero]
  rw [h1, finSum_comm W I]
  exact finSum_congr fun i => finSum_ite_eq W (inPort i) (mul (dw (inPort i)) (x i))

theorem readout_scatter_adjoint {R : Type} [LawfulCommRing R] {W O : Nat}
    (outPort : Fin O → Fin W) (w : Vec R W) (q : Vec R O) :
    dot q (readOutputs outPort w) = dot (scatterOutputs outPort q) w := by
  change dot q (gatherInputs outPort w) = dot (injectInputs outPort q) w
  rw [dot_comm q (gatherInputs outPort w), ← inject_gather_adjoint outPort q w, dot_comm]

theorem hyperedge_step_adjoint {R : Type} [LawfulCommRing R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) (w dw : Vec R W) :
    dot dw (stepHyperedges G w) = dot (revStepHyperedges G dw) w := by
  unfold dot stepHyperedges revStepHyperedges
  have hL : finSum W (fun j => mul (dw j) (finSum E (fun e =>
        if G.t e = j then mul (G.weight e) (w (G.s e)) else zero))) =
      finSum E (fun e => mul (dw (G.t e)) (mul (G.weight e) (w (G.s e)))) := by
    have h1 : finSum W (fun j => mul (dw j) (finSum E (fun e =>
          if G.t e = j then mul (G.weight e) (w (G.s e)) else zero))) =
        finSum W (fun j => finSum E (fun e =>
          if j = G.t e then mul (dw (G.t e)) (mul (G.weight e) (w (G.s e))) else zero)) := by
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro e
      by_cases h : G.t e = j
      · subst h; simp
      · have h' : j ≠ G.t e := fun he => h he.symm
        simp [h, h', mul_zero]
    rw [h1, finSum_comm W E]
    exact finSum_congr fun e => finSum_ite_eq W (G.t e) _
  have hR : finSum W (fun k => mul (finSum E (fun e =>
        if G.s e = k then mul (G.weight e) (dw (G.t e)) else zero)) (w k)) =
      finSum E (fun e => mul (mul (G.weight e) (dw (G.t e))) (w (G.s e))) := by
    have h1 : finSum W (fun k => mul (finSum E (fun e =>
          if G.s e = k then mul (G.weight e) (dw (G.t e)) else zero)) (w k)) =
        finSum W (fun k => finSum E (fun e =>
          if k = G.s e then mul (mul (G.weight e) (dw (G.t e))) (w (G.s e)) else zero)) := by
      apply finSum_congr; intro k
      rw [← finSum_mul_right]
      apply finSum_congr; intro e
      by_cases h : G.s e = k
      · subst h; simp
      · have h' : k ≠ G.s e := fun he => h he.symm
        simp [h, h', zero_mul]
    rw [h1, finSum_comm W E]
    exact finSum_congr fun e => finSum_ite_eq W (G.s e) _
  rw [hL, hR]
  apply finSum_congr; intro e
  rw [← mul_assoc (dw (G.t e)) (G.weight e), mul_comm (dw (G.t e)) (G.weight e)]

def injectOptic {R : Type} [CommRingOps R] {I W : Nat} (inPort : Fin I → Fin W) : AdjointOptic R I W where
  Tape := PUnit
  fwd := fun x => (⟨⟩, injectInputs inPort x)
  rev := fun (_, dw) => gatherInputs inPort dw

def readoutOptic {R : Type} [CommRingOps R] {W O : Nat} (outPort : Fin O → Fin W) : AdjointOptic R W O where
  Tape := PUnit
  fwd := fun w => (⟨⟩, readOutputs outPort w)
  rev := fun (_, q) => scatterOutputs outPort q

def hyperedgeStepOptic {R : Type} [CommRingOps R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) : AdjointOptic R W W where
  Tape := PUnit
  fwd := fun w => (⟨⟩, stepHyperedges G w)
  rev := fun (_, dw) => revStepHyperedges G dw

def iterHyperedgeOptic {R : Type} [CommRingOps R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) : Nat → AdjointOptic R W W
  | 0 => idOptic R W
  | d + 1 => composeOptic (hyperedgeStepOptic G) (iterHyperedgeOptic G d)

/-- **The Reverse-Adjoint / Optic Functor (`toAdjointOptic`)** on $D$-stage Open Hypergraphs. -/
def toAdjointOptic {R : Type} [CommRingOps R] {W E I O : Nat}
    (D : Nat) (G : OpenHypergraph R W E I O) : AdjointOptic R I O :=
  composeOptic (injectOptic G.inPort) (composeOptic (iterHyperedgeOptic G D) (readoutOptic G.outPort))

def evalFwd {R : Type} [CommRingOps R] {W E I O : Nat}
    (D : Nat) (G : OpenHypergraph R W E I O) (x : Vec R I) : Vec R O :=
  ((toAdjointOptic D G).fwd x).2

def evalRev {R : Type} [CommRingOps R] {W E I O : Nat}
    (D : Nat) (G : OpenHypergraph R W E I O)
    (m : (toAdjointOptic D G).Tape) (q : Vec R O) : Vec R I :=
  (toAdjointOptic D G).rev (m, q)

private theorem iterHyperedgeOptic_adjoint {R : Type} [LawfulCommRing R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) :
    ∀ D : Nat, IsExactLinearAdjoint (iterHyperedgeOptic G D)
  | 0 => idOptic_isExactLinearAdjoint R W
  | d + 1 =>
    composeOptic_preserves_adjoint
      (fun w _ dw => hyperedge_step_adjoint G w dw)
      (iterHyperedgeOptic_adjoint G d)

/-- **Master Open-Hypergraph Adjoint Pairing Theorem (`toAdjointOptic_exact_pairing`)**:
    For every $D$-stage `OpenHypergraph`, input `x : Vec R I`, tape `m`, and output linear form `q : Vec R O`,
    $\langle q, \text{evalFwd } D \, G \, x \rangle = \langle \text{evalRev } D \, G \, m \, q, x \rangle$. -/
theorem toAdjointOptic_exact_pairing {R : Type} [LawfulCommRing R] {W E I O : Nat}
    (D : Nat) (G : OpenHypergraph R W E I O)
    (x : Vec R I) (m : (toAdjointOptic D G).Tape) (q : Vec R O) :
    dot q (evalFwd D G x) = dot (evalRev D G m q) x :=
  composeOptic_preserves_adjoint
    (fun x _ dw => inject_gather_adjoint G.inPort x dw)
    (composeOptic_preserves_adjoint
      (iterHyperedgeOptic_adjoint G D)
      (fun w _ q => readout_scatter_adjoint G.outPort w q))
    x m q

/-! ## 4. Concrete `dsig-v2` Instances: GKR Layer Reduction & Reverse-Time Recurrence Adjoint -/

/-- **Instance 1 — GKR Wiring Layer Reduction (`gkrWiringLayer_claim_reduction`)**. -/
theorem gkrWiringLayer_claim_reduction {R : Type} [LawfulCommRing R] {W E I O : Nat}
    (G : OpenHypergraph R W E I O) (x : Vec R I) (q : Vec R O) (v : R) :
    let m := ((toAdjointOptic 1 G).fwd x).1
    (dot q (evalFwd 1 G x) = v) ↔ (dot (evalRev 1 G m q) x = v) := by
  intro m
  rw [toAdjointOptic_exact_pairing 1 G x m q]

/-- Time-varying scalar recurrence step parameters $s_{t+1} = a_t s_t + b_t u_t, \; y_t = c_t s_{t+1}$. -/
structure RecurrenceStep (R : Type) where
  a : R
  b : R
  c : R

/-- Single-step state-update hypergraph on `1 + T` wires (`wire 0` = rolling state $s$,
    `wire (1 + idx)` = input $u_{\text{idx}}$ before step `idx` and output $y_{\text{idx}}$ after step `idx`),
    realized directly as an `OpenHypergraph R (1 + T) (3 + (T - 1)) (1 + T) (1 + T)` or linear optic! -/
def recurrenceStepAtOptic {R : Type} [CommRingOps R] (T : Nat) (idx : Fin T)
    (st : RecurrenceStep R) : AdjointOptic R (1 + T) (1 + T) :=
  let sPort : Fin (1 + T) := ⟨0, by omega⟩
  let uPort : Fin (1 + T) := ⟨1 + idx.1, by omega⟩
  { Tape := PUnit
    fwd := fun v =>
      let sNext := add (mul st.a (v sPort)) (mul st.b (v uPort))
      (⟨⟩, fun k =>
        if k = sPort then sNext
        else if k = uPort then mul st.c sNext
        else v k)
    rev := fun (_, dv) =>
      let lamNext := add (dv sPort) (mul (dv uPort) st.c)
      fun k =>
        if k = sPort then mul lamNext st.a
        else if k = uPort then mul lamNext st.b
        else dv k }

theorem recurrenceStepAtOptic_adjoint {R : Type} [LawfulCommRing R] (T : Nat) (idx : Fin T)
    (st : RecurrenceStep R) :
    IsExactLinearAdjoint (recurrenceStepAtOptic T idx st) := by
  intro v m dv
  let sPort : Fin (1 + T) := ⟨0, by omega⟩
  let uPort : Fin (1 + T) := ⟨1 + idx.1, by omega⟩
  have hNe : uPort ≠ sPort := fun h => by
    have hv := congrArg Fin.val h
    dsimp [uPort, sPort] at hv
    omega
  have hSplitSum : ∀ (f : Fin (1 + T) → R),
      finSum (1 + T) f = add (f sPort) (add (f uPort)
        (finSum (1 + T) (fun k => if k = sPort then zero else if k = uPort then zero else f k))) := by
    intro f
    have h1 : f = fun k =>
        add (if k = sPort then f sPort else zero)
          (add (if k = uPort then f uPort else zero)
               (if k = sPort then zero else if k = uPort then zero else f k)) := by
      funext k
      by_cases hs : k = sPort
      · subst hs; simp [hNe.symm, add_zero]
      · by_cases hu : k = uPort
        · subst hu; simp [hNe, zero_add, add_zero]
        · simp [hs, hu, zero_add]
    conv => lhs; rw [h1]
    rw [finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq]
  let fL : Fin (1 + T) → R := fun k => mul (dv k) (((recurrenceStepAtOptic T idx st).fwd v).2 k)
  let fR : Fin (1 + T) → R := fun k => mul ((recurrenceStepAtOptic T idx st).rev (m, dv) k) (v k)
  change finSum (1 + T) fL = finSum (1 + T) fR
  rw [hSplitSum fL, hSplitSum fR]
  let sNext := add (mul st.a (v sPort)) (mul st.b (v uPort))
  let lamNext := add (dv sPort) (mul (dv uPort) st.c)
  have hfLs : fL sPort = mul (dv sPort) sNext := by
    dsimp [fL, recurrenceStepAtOptic, sPort, uPort, sNext]
  have hfLu : fL uPort = mul (dv uPort) (mul st.c sNext) := by
    dsimp [fL, recurrenceStepAtOptic, sPort, uPort, sNext]; simp
  have hfRs : fR sPort = mul (mul lamNext st.a) (v sPort) := by
    dsimp [fR, recurrenceStepAtOptic, sPort, uPort, lamNext]
  have hfRu : fR uPort = mul (mul lamNext st.b) (v uPort) := by
    dsimp [fR, recurrenceStepAtOptic, sPort, uPort, lamNext]; simp
  have hRest : (finSum (1 + T) fun k => if k = sPort then zero else if k = uPort then zero else fL k) =
      (finSum (1 + T) fun k => if k = sPort then zero else if k = uPort then zero else fR k) := by
    apply finSum_congr; intro k
    by_cases hs : k = sPort
    · simp [hs]
    · by_cases hu : k = uPort
      · simp [hu]
      · dsimp [fL, fR, recurrenceStepAtOptic]
        have hs' : ¬ (k = ⟨0, by omega⟩) := hs
        have hu' : ¬ (k = ⟨1 + idx.1, by omega⟩) := hu
        simp [hs, hu, hs', hu']
  rw [hfLs, hfLu, hfRs, hfRu, hRest, ← add_assoc, ← add_assoc]
  congr 1
  have hFactor : add (mul (dv sPort) sNext) (mul (dv uPort) (mul st.c sNext)) = mul lamNext sNext := by
    dsimp [lamNext]
    rw [right_distrib, mul_assoc]
  rw [hFactor]
  dsimp [sNext]
  rw [left_distrib, ← mul_assoc, ← mul_assoc]

def recurrencePrefixOptic {R : Type} [CommRingOps R] (T : Nat) (sched : Fin T → RecurrenceStep R) :
    (steps : Nat) → steps ≤ T → AdjointOptic R (1 + T) (1 + T)
  | 0, _ => idOptic R (1 + T)
  | k + 1, hk =>
    composeOptic
      (recurrencePrefixOptic T sched k (by omega))
      (recurrenceStepAtOptic T ⟨k, hk⟩ (sched ⟨k, hk⟩))

private theorem recurrencePrefixOptic_adjoint {R : Type} [LawfulCommRing R]
    (T : Nat) (sched : Fin T → RecurrenceStep R) :
    ∀ (steps : Nat) (hk : steps ≤ T), IsExactLinearAdjoint (recurrencePrefixOptic T sched steps hk)
  | 0, _ => idOptic_isExactLinearAdjoint R (1 + T)
  | k + 1, hk =>
    composeOptic_preserves_adjoint
      (recurrencePrefixOptic_adjoint T sched k (by omega))
      (recurrenceStepAtOptic_adjoint T ⟨k, hk⟩ (sched ⟨k, hk⟩))

/-- Complete $O(T)$ state-space recurrence optic from $s_0 = 0$: injects `u : Vec R T` into `(0, u)`,
    sweeps `t = 0 .. T - 1` forward, and sweeps costates `t = T - 1 .. 0` backward via `composeOptic`! -/
def recurrenceAdjointOptic {R : Type} [CommRingOps R] {T : Nat}
    (sched : Fin T → RecurrenceStep R) : AdjointOptic R T T :=
  let padZeroState : AdjointOptic R T (1 + T) := injectOptic (fun i => ⟨1 + i.1, by omega⟩)
  let dropFinalState : AdjointOptic R (1 + T) T := readoutOptic (fun j => ⟨1 + j.1, by omega⟩)
  composeOptic padZeroState
    (composeOptic (recurrencePrefixOptic T sched T (Nat.le_refl T)) dropFinalState)

def recurrenceFwd {R : Type} [CommRingOps R] {T : Nat}
    (sched : Fin T → RecurrenceStep R) (u : Vec R T) : Vec R T :=
  ((recurrenceAdjointOptic sched).fwd u).2

def recurrenceRev {R : Type} [CommRingOps R] {T : Nat}
    (sched : Fin T → RecurrenceStep R) (m : (recurrenceAdjointOptic sched).Tape) (q : Vec R T) : Vec R T :=
  (recurrenceAdjointOptic sched).rev (m, q)

/-- **Instance 2 — Rank-1 Reverse-Time Recurrence Adjoint Verification (`recurrence_reverse_adjoint_exact`)**:
    Forward $O(T)$ unrolling vs. reverse-time $O(T)$ costate sweep satisfies exact inner-product pairing
    $\langle q, \text{recurrenceFwd } \text{sched } u \rangle = \langle \text{recurrenceRev } \text{sched } m \, q, u \rangle$
    over any `LawfulCommRing R`. -/
theorem recurrence_reverse_adjoint_exact {R : Type} [LawfulCommRing R] {T : Nat}
    (sched : Fin T → RecurrenceStep R) (u q : Vec R T)
    (m : (recurrenceAdjointOptic sched).Tape) :
    dot q (recurrenceFwd sched u) = dot (recurrenceRev sched m q) u :=
  composeOptic_preserves_adjoint
    (fun x _ dw => inject_gather_adjoint _ x dw)
    (composeOptic_preserves_adjoint
      (recurrencePrefixOptic_adjoint T sched T (Nat.le_refl T))
      (fun w _ q => readout_scatter_adjoint _ w q))
    u m q

/-- `#tooth`: Omitting the `s ↔ t` edge reversal in the backward pass breaks $\langle q, F(x) \rangle = \langle \tilde{F}(q), x \rangle$! -/
#tooth tooth_wrong_transpose_breaks_adjoint_pairing :
    let G : OpenHypergraph Fp61 2 1 2 2 := {
      s := fun _ => ⟨0, by decide⟩
      t := fun _ => ⟨1, by decide⟩
      weight := fun _ => Fp61.ofNat 5
      inPort := id
      outPort := id
    }
    let x : Vec Fp61 2 := fun i => if i.1 = 0 then Fp61.ofNat 3 else Fp61.zero
    let q : Vec Fp61 2 := fun i => if i.1 = 1 then Fp61.ofNat 7 else Fp61.zero
    let brokenRev : Vec Fp61 2 := stepHyperedges G q
    dot q (evalFwd 1 G x) = dot (evalRev 1 G ((toAdjointOptic 1 G).fwd x).1 q) x ∧
    dot q (evalFwd 1 G x) ≠ dot brokenRev x := by
  decide

end Dsig.Category
