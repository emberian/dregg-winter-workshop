import Dsig.Piop.Core
import Dsig.Tooth

/-! # `Dsig.Category.HypergraphOptic` — open-hypergraph adjoint optics, quadratic and Hadamard layers, and the layer sumcheck

Zero-Mathlib reverse-mode adjoint calculus over any `LawfulCommRing R`.

1. **Finite pairings and optics.** `Vec R n`, `dot`, and `AdjointOptic R A B` with a forward
   pass that records a tape and a backward pass on cotangents; sequential composition
   (`composeOptic`), monoidal product (`tensorOptic`), and preservation of the pairing law
   `IsExactLinearAdjoint` under both.
2. **Linear edges.** `OpenHypergraph R W E I O` has one source and one target per edge: a
   weighted digraph, i.e. a matrix `A`. `toAdjointOptic_exact_pairing` is
   `⟨q, A^D x⟩ = ⟨(Aᵀ)^D q, x⟩` with the boundary legs.
3. **Instances of the linear pairing.** `wiringLayer_adjoint_claim_iff` (one layer) and
   `recurrence_reverse_adjoint_exact` (a `T`-step scalar recurrence against its backward costate
   sweep), with `tooth_wrong_transpose_breaks_adjoint_pairing`.
4. **Multiplication gates.** `QuadGates R W G` has two input wires per gate. `stepMulGates` is
   the degree-2 map, `stepQuad` adds it to the linear edges (`stepQuad_no_gates` is the
   degree-1 case), `stepMulGates_add` is its second-order expansion and
   `mulGates_tangent_adjoint` / `quadLayer_tangent_adjoint` the pairing for its linear term.
5. **Hadamard layer.** `hadamard k` on `hadDim k = 2^k` wires by Sylvester's recursion, with
   `hadamard_selfAdjoint` (`Hᵀ = H`), `hadamard_hadamard` (`H * H = 2^k • I` for every `k`),
   and the matrix forms `hadMatrix_symm`, `hadMatrix_mul_self`.
6. **Layer sumcheck.** A claim `⟨q, stepMulGates Q w⟩ = c` on `2^m` wires is a sum over
   `{0,1}^(m+m)` of a product of three multilinear extensions (`mulClaim_hsum`) of degree at
   most 2 in each variable (`mulClaimSummand_indivDegLe`). `mulLayer_round_agreement_le` bounds
   the challenges at which a wrong round polynomial survives by 2, and
   `mulLayer_sumcheck_soundness` bounds the accepting fraction for a false claim by
   `2 * (m + m) / |S|`, over any integral domain and in particular `Fp61`.

Not modelled: lookup and outer-product layers, commitments to the wire values, and the
recursion of the final evaluation claim into the layer below.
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

/-! ## 4. Concrete Instances: One Linear Layer & Reverse-Time Recurrence Adjoint -/

/-- **Instance 1.** For one layer of linear edges, a claim `⟨q, A x⟩ = v` on the output is the
claim `⟨Aᵀ q, x⟩ = v` on the input. This is the adjoint identity and involves no interaction.
The sumcheck for multiplication layers is in section 7. -/
theorem wiringLayer_adjoint_claim_iff {R : Type} [LawfulCommRing R] {W E I O : Nat}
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

/-! ## 5. Quadratic (`Mul`) Gates alongside the Linear Edges -/

/-- `scatterSum t f` places `f e` on wire `t e` and adds up what lands on each wire. -/
def scatterSum {R : Type} [CommRingOps R] {E W : Nat} (t : Fin E → Fin W) (f : Fin E → R) :
    Vec R W :=
  fun j => finSum E (fun e => if t e = j then f e else zero)

section Ring
variable {R : Type} [LawfulCommRing R]

local instance : Std.Associative (α := R) mul := ⟨mul_assoc⟩
local instance : Std.Commutative (α := R) mul := ⟨mul_comm⟩
local instance : Std.Associative (α := R) add := ⟨add_assoc⟩
local instance : Std.Commutative (α := R) add := ⟨add_comm⟩

theorem dot_scatterSum {E W : Nat} (q : Vec R W) (t : Fin E → Fin W) (f : Fin E → R) :
    dot q (scatterSum t f) = finSum E (fun e => mul (q (t e)) (f e)) := by
  unfold dot scatterSum
  have h1 : finSum W (fun j => mul (q j) (finSum E (fun e => if t e = j then f e else zero))) =
      finSum W (fun j => finSum E (fun e => if j = t e then mul (q (t e)) (f e) else zero)) := by
    apply finSum_congr; intro j
    rw [← finSum_mul_left]
    apply finSum_congr; intro e
    by_cases h : t e = j
    · subst h; simp
    · have h' : j ≠ t e := fun he => h he.symm
      simp [h, h', mul_zero]
  rw [h1, finSum_comm W E]
  exact finSum_congr fun e => finSum_ite_eq W (t e) _

theorem finSum_sub : ∀ (n : Nat) (f g : Fin n → R),
    finSum n (fun i => sub (f i) (g i)) = sub (finSum n f) (finSum n g)
  | 0, _, _ => (sub_self zero).symm
  | n + 1, f, g => by
    simp only [finSum, finSum_sub n, add_sub_sub_comm]

theorem dot_add_right {n : Nat} (q a b : Vec R n) :
    dot q (fun i => add (a i) (b i)) = add (dot q a) (dot q b) := by
  unfold dot
  rw [← finSum_add]
  exact finSum_congr fun i => left_distrib _ _ _

theorem dot_sub_right {n : Nat} (q a b : Vec R n) :
    dot q (fun i => sub (a i) (b i)) = sub (dot q a) (dot q b) := by
  unfold dot
  rw [← finSum_sub]
  exact finSum_congr fun i => mul_sub _ _ _

theorem dot_add_left {n : Nat} (a b x : Vec R n) :
    dot (fun i => add (a i) (b i)) x = add (dot a x) (dot b x) := by
  rw [dot_comm, dot_add_right, dot_comm x a, dot_comm x b]

theorem dot_sub_left {n : Nat} (a b x : Vec R n) :
    dot (fun i => sub (a i) (b i)) x = sub (dot a x) (dot b x) := by
  rw [dot_comm, dot_sub_right, dot_comm x a, dot_comm x b]

/-- Multiplication gates on `W` wires. Gate `g` reads wires `left g` and `right g` and adds
`coeff g * w (left g) * w (right g)` to wire `out g`. Several gates may share an output wire and
a wire may feed any number of gates. -/
structure QuadGates (R : Type) (W G : Nat) where
  left : Fin G → Fin W
  right : Fin G → Fin W
  out : Fin G → Fin W
  coeff : Fin G → R

/-- The bilinear form of the gates: left inputs from `u`, right inputs from `v`. -/
def bilinMulGates {W G : Nat} (Q : QuadGates R W G) (u v : Vec R W) : Vec R W :=
  scatterSum Q.out (fun g => mul (Q.coeff g) (mul (u (Q.left g)) (v (Q.right g))))

/-- One layer of multiplication gates: output wire `j` carries
`Σ_{g : out g = j} coeff g * w (left g) * w (right g)`. -/
def stepMulGates {W G : Nat} (Q : QuadGates R W G) (w : Vec R W) : Vec R W :=
  bilinMulGates Q w w

/-- A layer with both kinds of gate: the linear edges of `G` and the multiplication gates `Q`. -/
def stepQuad {W E I O M : Nat} (G : OpenHypergraph R W E I O) (Q : QuadGates R W M)
    (w : Vec R W) : Vec R W :=
  fun j => add (stepHyperedges G w j) (stepMulGates Q w j)

/-- With no multiplication gates the layer is the linear edge step. -/
theorem stepQuad_no_gates {W E I O : Nat} (G : OpenHypergraph R W E I O) (Q : QuadGates R W 0)
    (w : Vec R W) : stepQuad G Q w = stepHyperedges G w := by
  funext j
  exact add_zero _

/-- The multiplication layer is homogeneous of degree two. -/
theorem stepMulGates_smul {W G : Nat} (Q : QuadGates R W G) (c : R) (w : Vec R W) :
    stepMulGates Q (fun i => mul c (w i)) = fun j => mul (mul c c) (stepMulGates Q w j) := by
  funext j
  unfold stepMulGates bilinMulGates scatterSum
  rw [← finSum_mul_left]
  apply finSum_congr; intro g
  by_cases h : Q.out g = j
  · simp only [h, ↓reduceIte]
    ac_rfl
  · simp [h, mul_zero]

/-- Second-order expansion: the value at `w + dw` is the value at `w`, plus the term linear in
`dw`, plus the value at `dw`. -/
theorem stepMulGates_add {W G : Nat} (Q : QuadGates R W G) (w dw : Vec R W) :
    stepMulGates Q (fun i => add (w i) (dw i)) =
      fun j => add (add (stepMulGates Q w j)
        (add (bilinMulGates Q w dw j) (bilinMulGates Q dw w j))) (stepMulGates Q dw j) := by
  funext j
  unfold stepMulGates bilinMulGates scatterSum
  rw [← finSum_add, ← finSum_add, ← finSum_add]
  apply finSum_congr; intro g
  by_cases h : Q.out g = j
  · simp only [h, ↓reduceIte, left_distrib, right_distrib]
    ac_rfl
  · simp [h, add_zero]

/-- Backward pass of the multiplication layer at the point `w`: the cotangent `q` on the output
wire of gate `g` flows to the left input scaled by the right input, and to the right input
scaled by the left input. -/
def revMulGates {W G : Nat} (Q : QuadGates R W G) (w q : Vec R W) : Vec R W :=
  fun k => add
    (scatterSum Q.left (fun g => mul (mul (Q.coeff g) (q (Q.out g))) (w (Q.right g))) k)
    (scatterSum Q.right (fun g => mul (mul (Q.coeff g) (q (Q.out g))) (w (Q.left g))) k)

/-- Adjoint pairing for the linear term of `stepMulGates_add`:
`⟨q, B(w, dw) + B(dw, w)⟩ = ⟨revMulGates Q w q, dw⟩`. -/
theorem mulGates_tangent_adjoint {W G : Nat} (Q : QuadGates R W G) (w dw q : Vec R W) :
    dot q (fun j => add (bilinMulGates Q w dw j) (bilinMulGates Q dw w j)) =
      dot (revMulGates Q w q) dw := by
  unfold revMulGates
  rw [dot_add_right, dot_add_left, dot_comm _ dw, dot_comm _ dw]
  unfold bilinMulGates
  rw [dot_scatterSum, dot_scatterSum, dot_scatterSum, dot_scatterSum, add_comm]
  congr 1 <;> apply finSum_congr <;> intro g <;> ac_rfl

/-- The mixed layer as an optic. The tape is the forward input, which the backward pass of the
multiplication gates needs. -/
def quadLayerOptic {W E I O M : Nat} (G : OpenHypergraph R W E I O) (Q : QuadGates R W M) :
    AdjointOptic R W W where
  Tape := Vec R W
  fwd := fun w => (w, stepQuad G Q w)
  rev := fun (w, q) => fun k => add (revStepHyperedges G q k) (revMulGates Q w q k)

/-- Adjoint pairing for the mixed layer: its derivative at `w` in direction `dw` is the linear
step applied to `dw` plus the linear term of the gates, and pairing it with `q` equals pairing
the backward pass with `dw`. -/
theorem quadLayer_tangent_adjoint {W E I O M : Nat} (G : OpenHypergraph R W E I O)
    (Q : QuadGates R W M) (w dw q : Vec R W) :
    dot q (fun j => add (stepHyperedges G dw j)
        (add (bilinMulGates Q w dw j) (bilinMulGates Q dw w j))) =
      dot ((quadLayerOptic G Q).rev (((quadLayerOptic G Q).fwd w).1, q)) dw := by
  simp only [quadLayerOptic]
  rw [dot_add_right, dot_add_left, mulGates_tangent_adjoint, hyperedge_step_adjoint]

/-! ## 6. The Walsh–Hadamard Layer -/

/-- Number of wires of the `k`-fold Hadamard layer, built as a sum so that a vector splits into
two halves. -/
def hadDim : Nat → Nat
  | 0 => 1
  | k + 1 => hadDim k + hadDim k

theorem hadDim_eq_two_pow : ∀ k : Nat, hadDim k = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [hadDim, hadDim_eq_two_pow k, Nat.pow_succ]
    omega

/-- One Sylvester doubling: from a map `H` on `n` wires, the map `[[H, H], [H, -H]]` on
`n + n` wires. -/
def hadStep {n : Nat} (H : Vec R n → Vec R n) (x : Vec R (n + n)) : Vec R (n + n) :=
  appendVec (fun i => add (H (fstVec x) i) (H (sndVec x) i))
    (fun i => sub (H (fstVec x) i) (H (sndVec x) i))

/-- Sylvester's recursion `H_{k+1} = [[H_k, H_k], [H_k, -H_k]]`, as a map on wire values. -/
def hadamard : (k : Nat) → Vec R (hadDim k) → Vec R (hadDim k)
  | 0, x => x
  | k + 1, x => hadStep (hadamard k) x

private theorem appendVec_add {m n : Nat} (a c : Vec R m) (b d : Vec R n) :
    appendVec (fun i => add (a i) (c i)) (fun i => add (b i) (d i)) =
      fun i => add (appendVec a b i) (appendVec c d i) := by
  funext i
  by_cases h : i.1 < m <;> simp [appendVec, h]

private theorem appendVec_sub {m n : Nat} (a c : Vec R m) (b d : Vec R n) :
    appendVec (fun i => sub (a i) (c i)) (fun i => sub (b i) (d i)) =
      fun i => sub (appendVec a b i) (appendVec c d i) := by
  funext i
  by_cases h : i.1 < m <;> simp [appendVec, h]

private theorem appendVec_smul {m n : Nat} (c : R) (a : Vec R m) (b : Vec R n) :
    appendVec (fun i => mul c (a i)) (fun i => mul c (b i)) =
      fun i => mul c (appendVec a b i) := by
  funext i
  by_cases h : i.1 < m <;> simp [appendVec, h]

private theorem sub_sub_sub_comm (a b c d : R) :
    sub (sub a b) (sub c d) = sub (sub a c) (sub b d) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  exact add_add_add_comm _ _ _ _

private theorem add_add_sub (a b : R) : add (add a b) (sub a b) = add a a := by
  rw [sub_eq_add_neg, add_add_add_comm, add_right_neg, add_zero]

private theorem add_sub_sub (a b : R) : sub (add a b) (sub a b) = add b b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_add_add_comm, add_right_neg,
    zero_add]

private theorem hadStep_add {n : Nat} (H : Vec R n → Vec R n)
    (hH : ∀ x y, H (fun i => add (x i) (y i)) = fun i => add (H x i) (H y i))
    (x y : Vec R (n + n)) :
    hadStep H (fun i => add (x i) (y i)) = fun i => add (hadStep H x i) (hadStep H y i) := by
  unfold hadStep
  rw [← appendVec_add]
  have hf := hH (fstVec x) (fstVec y)
  have hs := hH (sndVec x) (sndVec y)
  change appendVec
      (fun i => add (H (fun i => add (fstVec x i) (fstVec y i)) i)
        (H (fun i => add (sndVec x i) (sndVec y i)) i))
      (fun i => sub (H (fun i => add (fstVec x i) (fstVec y i)) i)
        (H (fun i => add (sndVec x i) (sndVec y i)) i)) = _
  rw [hf, hs]
  congr 1
  · funext i; exact add_add_add_comm _ _ _ _
  · funext i; exact (add_sub_sub_comm _ _ _ _).symm

private theorem hadStep_sub {n : Nat} (H : Vec R n → Vec R n)
    (hH : ∀ x y, H (fun i => sub (x i) (y i)) = fun i => sub (H x i) (H y i))
    (x y : Vec R (n + n)) :
    hadStep H (fun i => sub (x i) (y i)) = fun i => sub (hadStep H x i) (hadStep H y i) := by
  unfold hadStep
  rw [← appendVec_sub]
  have hf := hH (fstVec x) (fstVec y)
  have hs := hH (sndVec x) (sndVec y)
  change appendVec
      (fun i => add (H (fun i => sub (fstVec x i) (fstVec y i)) i)
        (H (fun i => sub (sndVec x i) (sndVec y i)) i))
      (fun i => sub (H (fun i => sub (fstVec x i) (fstVec y i)) i)
        (H (fun i => sub (sndVec x i) (sndVec y i)) i)) = _
  rw [hf, hs]
  congr 1
  · funext i; exact add_sub_sub_comm _ _ _ _
  · funext i; exact sub_sub_sub_comm _ _ _ _

private theorem hadStep_selfAdjoint {n : Nat} (H : Vec R n → Vec R n)
    (hH : ∀ q x, dot q (H x) = dot (H q) x) (q x : Vec R (n + n)) :
    dot q (hadStep H x) = dot (hadStep H q) x := by
  unfold hadStep
  conv => lhs; rw [vec_eq_appendVec q]
  conv => rhs; rw [vec_eq_appendVec x]
  rw [dot_appendVec, dot_appendVec, dot_add_right, dot_sub_right, dot_add_left, dot_sub_left,
    hH, hH, hH, hH, sub_eq_add_neg, sub_eq_add_neg]
  exact add_add_add_comm _ _ _ _

private theorem hadStep_hadStep {n : Nat} (H : Vec R n → Vec R n) (c : R)
    (hAdd : ∀ x y, H (fun i => add (x i) (y i)) = fun i => add (H x i) (H y i))
    (hSub : ∀ x y, H (fun i => sub (x i) (y i)) = fun i => sub (H x i) (H y i))
    (hH : ∀ x, H (H x) = fun i => mul c (x i)) (x : Vec R (n + n)) :
    hadStep H (hadStep H x) = fun i => mul (mul (add one one) c) (x i) := by
  have hx : (fun i => mul (mul (add one one) c) (x i)) =
      fun i => mul (mul (add one one) c) (appendVec (fstVec x) (sndVec x) i) := by
    rw [← vec_eq_appendVec x]
  rw [hx, ← appendVec_smul]
  unfold hadStep
  rw [fstVec_appendVec, sndVec_appendVec, hAdd, hSub, hH, hH]
  congr 1
  · funext i
    rw [add_add_sub, right_distrib, one_mul]
    exact (right_distrib _ _ _).symm
  · funext i
    rw [add_sub_sub, right_distrib, one_mul]
    exact (right_distrib _ _ _).symm

theorem hadamard_add : ∀ (k : Nat) (x y : Vec R (hadDim k)),
    hadamard k (fun i => add (x i) (y i)) = fun i => add (hadamard k x i) (hadamard k y i)
  | 0, _, _ => rfl
  | k + 1, x, y => hadStep_add (hadamard k) (hadamard_add k) x y

theorem hadamard_sub : ∀ (k : Nat) (x y : Vec R (hadDim k)),
    hadamard k (fun i => sub (x i) (y i)) = fun i => sub (hadamard k x i) (hadamard k y i)
  | 0, _, _ => rfl
  | k + 1, x, y => hadStep_sub (hadamard k) (hadamard_sub k) x y

/-- **`Hᵀ = H`.** The Hadamard layer is its own adjoint: `⟨q, H x⟩ = ⟨H q, x⟩`. -/
theorem hadamard_selfAdjoint : ∀ (k : Nat) (q x : Vec R (hadDim k)),
    dot q (hadamard k x) = dot (hadamard k q) x
  | 0, _, _ => rfl
  | k + 1, q, x => hadStep_selfAdjoint (hadamard k) (hadamard_selfAdjoint k) q x

/-- **`H * H = 2^k • I`** for every `k`: applying the layer twice scales by `(1 + 1)^k`. -/
theorem hadamard_hadamard : ∀ (k : Nat) (x : Vec R (hadDim k)),
    hadamard k (hadamard k x) = fun i => mul (ringPow (add one one) k) (x i)
  | 0, x => by
    funext i
    exact (one_mul _).symm
  | k + 1, x =>
    hadStep_hadStep (hadamard k) (ringPow (add one one) k) (hadamard_add k) (hadamard_sub k)
      (hadamard_hadamard k) x

/-- The Hadamard layer as an optic whose backward pass is the forward map. -/
def hadamardOptic (R : Type) [LawfulCommRing R] (k : Nat) :
    AdjointOptic R (hadDim k) (hadDim k) where
  Tape := PUnit
  fwd := fun x => (⟨⟩, hadamard k x)
  rev := fun (_, q) => hadamard k q

theorem hadamardOptic_isExactLinearAdjoint (k : Nat) :
    IsExactLinearAdjoint (hadamardOptic R k) :=
  fun x _ q => hadamard_selfAdjoint k q x

/-- The unit vector on wire `j`. -/
def basisVec {n : Nat} (j : Fin n) : Vec R n := fun i => if i = j then one else zero

theorem dot_basisVec_left {n : Nat} (i : Fin n) (v : Vec R n) : dot (basisVec i) v = v i := by
  unfold dot basisVec
  rw [finSum_congr (g := fun a => if a = i then v i else zero)]
  · exact finSum_ite_eq n i (v i)
  · intro a
    by_cases h : a = i
    · subst h; simp [one_mul]
    · simp [h, zero_mul]

/-- Entry `(i, j)` of the Hadamard matrix: the response on wire `i` to a unit input on wire `j`. -/
def hadMatrix (R : Type) [LawfulCommRing R] (k : Nat) (i j : Fin (hadDim k)) : R :=
  hadamard k (basisVec j) i

/-- The Hadamard matrix is symmetric. -/
theorem hadMatrix_symm (k : Nat) (i j : Fin (hadDim k)) :
    hadMatrix R k i j = hadMatrix R k j i := by
  have h := hadamard_selfAdjoint k (basisVec i) (basisVec (R := R) j)
  rw [dot_basisVec_left, dot_comm, dot_basisVec_left] at h
  exact h

/-- The layer is multiplication by its matrix. -/
theorem hadamard_eq_matrix (k : Nat) (x : Vec R (hadDim k)) (i : Fin (hadDim k)) :
    hadamard k x i = dot (fun m => hadMatrix R k i m) x := by
  rw [← dot_basisVec_left i (hadamard k x), hadamard_selfAdjoint]
  exact congrArg (fun v => dot v x) (funext fun m => hadMatrix_symm k m i)

/-- Entrywise `H * H = 2^k • I`: `Σ_m H i m * H m j` is `(1 + 1)^k` on the diagonal and zero
elsewhere. -/
theorem hadMatrix_mul_self (k : Nat) (i j : Fin (hadDim k)) :
    finSum (hadDim k) (fun m => mul (hadMatrix R k i m) (hadMatrix R k m j)) =
      if i = j then ringPow (add one one) k else zero := by
  have h := hadamard_eq_matrix k (hadamard k (basisVec (R := R) j)) i
  rw [hadamard_hadamard] at h
  change _ = finSum (hadDim k) (fun m => mul (hadMatrix R k i m) (hadMatrix R k m j)) at h
  rw [← h]
  by_cases hij : i = j
  · simp [basisVec, hij, mul_one]
  · simp [basisVec, hij, mul_zero]

end Ring

/-- The sign in the lower-right block matters. With the lower half computed as
`H v - H u` in place of `H u - H v` on two wires, the map is no longer its own adjoint, while
the Hadamard layer is, on the same vectors. -/
#tooth tooth_wrong_hadamard_sign_breaks_self_adjoint :
    let broken : Vec Fp61 (hadDim 1) → Vec Fp61 (hadDim 1) := fun x =>
      appendVec (m := 1) (n := 1) (fun i => Fp61.add (fstVec x i) (sndVec x i))
        (fun i => Fp61.sub (sndVec x i) (fstVec x i))
    let x : Vec Fp61 (hadDim 1) := fun i => if i.1 = 0 then Fp61.ofNat 3 else Fp61.ofNat 5
    let q : Vec Fp61 (hadDim 1) := fun i => if i.1 = 0 then Fp61.ofNat 7 else Fp61.ofNat 11
    dot q (hadamard 1 x) = dot (hadamard 1 q) x ∧
    dot q (broken x) ≠ dot (broken q) x := by
  decide

/-- The multiplication layer is not linear: one gate squaring wire `0`, at `w = 3` and at
`2 * w`, gives `9` and `36`, not `18`. -/
#tooth tooth_mul_layer_not_linear :
    let Q : QuadGates Fp61 1 1 := {
      left := fun _ => ⟨0, by decide⟩
      right := fun _ => ⟨0, by decide⟩
      out := fun _ => ⟨0, by decide⟩
      coeff := fun _ => Fp61.one
    }
    let w : Vec Fp61 1 := fun _ => Fp61.ofNat 3
    let w2 : Vec Fp61 1 := fun _ => Fp61.ofNat 6
    stepMulGates Q w ⟨0, by decide⟩ = Fp61.ofNat 9 ∧
    stepMulGates Q w2 ⟨0, by decide⟩ = Fp61.ofNat 36 ∧
    stepMulGates Q w2 ⟨0, by decide⟩ ≠ Fp61.ofNat 18 := by
  decide

/-! ## 7. Degree-2 Sumcheck for the Claim of a Multiplication Layer

A claim `⟨q, stepMulGates Q w⟩ = c` about a layer on `hadDim m = 2^m` wires is the sum over
`(x, y) ∈ {0,1}^m × {0,1}^m` of `M(x, y) * w(x) * w(y)`, where `M` is the wiring table of the
gates weighted by `q`. The summand extends to field points as a product of three multilinear
extensions, of degree at most 2 in each variable, and sumcheck over the `m + m` variables
reduces the claim to one evaluation of that product: one value of the wiring extension and two
values of the extension of `w`.

The verifier here evaluates the final product itself. Opening the two values of the extension of
`w` against a commitment, or recursing into the layer below, is outside this section. -/

section Sumcheck
variable {R : Type}

/-- `g` agrees everywhere with a polynomial having at most `d + 1` coefficients. -/
def DegLe [CommRingOps R] (d : Nat) (g : R → R) : Prop :=
  ∃ p : UniPoly R, p.coeffs.length ≤ d + 1 ∧ ∀ X, g X = p.eval X

/-- `F` has degree at most `d` in each variable separately. -/
def IndivDegLe [CommRingOps R] (d : Nat) (F : List R → R) : Prop :=
  ∀ pre suf, DegLe d (fun X => F (pre ++ X :: suf))

/-- The field element of a bit. -/
def bit [CommRingOps R] (b : Bool) : R := if b then one else zero

/-- Multilinear extension of a table on bit strings, evaluated at a list of field points. -/
def mle [CommRingOps R] : List R → (List Bool → R) → R
  | [], t => t []
  | r :: rs, t =>
    add (mle rs (fun bs => t (false :: bs)))
      (mul r (sub (mle rs (fun bs => t (true :: bs))) (mle rs (fun bs => t (false :: bs)))))

/-- Sum of `f` over all bit strings of length `n`. -/
def boolSum [CommRingOps R] : (n : Nat) → (List Bool → R) → R
  | 0, f => f []
  | n + 1, f => add (boolSum n (fun bs => f (false :: bs))) (boolSum n (fun bs => f (true :: bs)))

/-- Sum of `F` over the Boolean points `{0,1}^n`. -/
def hsum [CommRingOps R] (n : Nat) (F : List R → R) : R :=
  boolSum n (fun bs => F (bs.map bit))

/-- All challenge vectors of length `n` with entries from `S`. -/
def challengeVectors (S : List R) : Nat → List (List R)
  | 0 => [[]]
  | n + 1 => S.flatMap (fun r => (challengeVectors S n).map (fun rs => r :: rs))

/-- The sumcheck verifier for the claim `c = Σ F` over the variables after `pre`, against a
prover `P` that answers each challenge prefix with a round polynomial. Each round checks the
coefficient count and `s(0) + s(1) = c`, then continues with the claim `s(r)`. After the last
challenge it compares the claim with `F` at the challenge point. -/
def sumcheckAccepts [CommRingOps R] [DecidableEq R] (d : Nat) (F : List R → R)
    (P : List R → UniPoly R) : R → List R → List R → Bool
  | c, pre, [] => decide (c = F pre)
  | c, pre, r :: rs =>
    decide ((P pre).coeffs.length ≤ d + 1) &&
      decide (add ((P pre).eval zero) ((P pre).eval one) = c) &&
      sumcheckAccepts d F P ((P pre).eval r) (pre ++ [r]) rs

section Lawful
variable [LawfulCommRing R]

theorem DegLe.const (d : Nat) (c : R) : DegLe d (fun _ => c) :=
  ⟨⟨[c]⟩, Nat.succ_le_succ (Nat.zero_le d), fun X => by
    simp [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero]⟩

theorem DegLe.affine (c₀ c₁ : R) :
    DegLe 1 (fun X => CommRingOps.add c₀ (CommRingOps.mul X c₁)) :=
  ⟨⟨[c₀, c₁]⟩, Nat.le_refl 2, fun X => by
    simp [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero]⟩

theorem DegLe.add {d : Nat} {f g : R → R} (hf : DegLe d f) (hg : DegLe d g) :
    DegLe d (fun X => CommRingOps.add (f X) (g X)) := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p.add q, Nat.le_trans (UniPoly.addCoeffs_length_le _ _) (Nat.max_le.mpr ⟨hp, hq⟩),
    fun X => by
      show CommRingOps.add (f X) (g X) = _
      rw [hpe X, hqe X, UniPoly.eval_add]⟩

theorem DegLe.sub {d : Nat} {f g : R → R} (hf : DegLe d f) (hg : DegLe d g) :
    DegLe d (fun X => CommRingOps.sub (f X) (g X)) := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p.sub q, Nat.le_trans (UniPoly.subCoeffs_length_le _ _) (Nat.max_le.mpr ⟨hp, hq⟩),
    fun X => by
      show CommRingOps.sub (f X) (g X) = _
      rw [hpe X, hqe X, UniPoly.eval_sub]⟩

theorem DegLe.smul {d : Nat} {f : R → R} (c : R) (hf : DegLe d f) :
    DegLe d (fun X => CommRingOps.mul c (f X)) := by
  obtain ⟨p, hp, hpe⟩ := hf
  exact ⟨p.scale c, by simpa [UniPoly.scale] using hp,
    fun X => by
      show CommRingOps.mul c (f X) = _
      rw [hpe X, UniPoly.eval_scale]⟩

theorem DegLe.mul {a b : Nat} {f g : R → R} (hf : DegLe a f) (hg : DegLe b g) :
    DegLe (a + b) (fun X => CommRingOps.mul (f X) (g X)) := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  have h := UniPoly.mulCoeffs_length_le hp hq
  exact ⟨p.mul q, by change (UniPoly.mulCoeffs p.coeffs q.coeffs).length ≤ _; omega,
    fun X => by
      show CommRingOps.mul (f X) (g X) = _
      rw [hpe X, hqe X, UniPoly.eval_mul]⟩

/-- On a Boolean point the multilinear extension returns the table entry. -/
theorem mle_bits : ∀ (bs : List Bool) (t : List Bool → R), mle (bs.map bit) t = t bs
  | [], _ => rfl
  | false :: bs, t => by
    simp only [List.map_cons, mle, mle_bits bs, bit, Bool.false_eq_true, ↓reduceIte, zero_mul,
      add_zero]
  | true :: bs, t => by
    simp only [List.map_cons, mle, mle_bits bs, bit, ↓reduceIte, one_mul, add_sub_cancel_left]

/-- A multilinear extension has degree at most 1 in each variable. -/
theorem mle_indivDegLe (t : List Bool → R) : IndivDegLe 1 (fun z => mle z t) := by
  intro pre
  induction pre generalizing t with
  | nil => exact fun suf => DegLe.affine _ _
  | cons p pre ih =>
    exact fun suf => (ih _ suf).add (((ih _ suf).sub (ih _ suf)).smul p)

theorem boolSum_congr_len : ∀ (n : Nat) {f g : List Bool → R},
    (∀ bs, bs.length = n → f bs = g bs) → boolSum n f = boolSum n g
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => by
    simp only [boolSum]
    rw [boolSum_congr_len n (fun bs hb => h (false :: bs) (by simp [hb])),
      boolSum_congr_len n (fun bs hb => h (true :: bs) (by simp [hb]))]

/-- A sum over `m' + m` bits is an iterated sum over the first `m` bits and the last `m'`. -/
theorem boolSum_append (m' : Nat) : ∀ (m : Nat) (f : List Bool → R),
    boolSum (m' + m) f = boolSum m (fun x => boolSum m' (fun y => f (x ++ y)))
  | 0, _ => rfl
  | m + 1, f => by
    change add (boolSum (m' + m) (fun bs => f (false :: bs)))
      (boolSum (m' + m) (fun bs => f (true :: bs))) = _
    rw [boolSum_append m' m, boolSum_append m' m]
    rfl

theorem degLe_boolSum (d : Nat) : ∀ (n : Nat) (H : R → List Bool → R),
    (∀ bs, DegLe d (fun X => H X bs)) → DegLe d (fun X => boolSum n (H X))
  | 0, _, h => h []
  | n + 1, H, h =>
    (degLe_boolSum d n (fun X bs => H X (false :: bs)) (fun bs => h (false :: bs))).add
      (degLe_boolSum d n (fun X bs => H X (true :: bs)) (fun bs => h (true :: bs)))

/-- For `F` of degree at most `d` in each variable, the round polynomial
`X ↦ Σ_{b ∈ {0,1}^n} F (pre, X, b)` has degree at most `d`. -/
theorem degLe_roundPoly {d : Nat} {F : List R → R} (hF : IndivDegLe d F) (n : Nat)
    (pre : List R) : DegLe d (fun X => hsum n (fun z => F (pre ++ X :: z))) :=
  degLe_boolSum d n (fun X bs => F (pre ++ X :: bs.map bit)) (fun bs => hF pre (bs.map bit))

end Lawful

private theorem flatMap_map_length {α β : Type} (S : List α) (L : List β) (f : α → β → β) :
    (S.flatMap (fun r => L.map (f r))).length = S.length * L.length := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]
    omega

theorem challengeVectors_length (S : List R) : ∀ n : Nat,
    (challengeVectors S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [challengeVectors, flatMap_map_length, challengeVectors_length S n, Nat.pow_succ,
      Nat.mul_comm]

private theorem filter_cons_map_length {α : Type} (p : List α → Bool) (r : α)
    (L : List (List α)) :
    ((L.map (fun rs => r :: rs)).filter p).length = (L.filter (fun rs => p (r :: rs))).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

private theorem filter_flatMap_cons_length {α : Type} (p : List α → Bool) (S : List α)
    (L : List (List α)) :
    ((S.flatMap (fun r => L.map (fun rs => r :: rs))).filter p).length =
      (S.map (fun r => (L.filter (fun rs => p (r :: rs))).length)).sum := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih, filter_cons_map_length]

private theorem filter_nil_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filter_cons, h x List.mem_cons_self]
    exact filter_nil_of_all_false fun y hy => h y (List.mem_cons_of_mem x hy)

/-- Split a sum by a predicate: terms at `bad` points are bounded by `A`, the others satisfy
`f r * K ≤ B`. -/
private theorem sum_split_bound {α : Type} (bad : α → Bool) (f : α → Nat) (A B K : Nat) :
    ∀ S : List α,
      (∀ r ∈ S, if bad r then f r ≤ A else f r * K ≤ B) →
      (S.map f).sum * K ≤ (S.filter bad).length * (A * K) + S.length * B
  | [], _ => by simp
  | a :: S, h => by
    have ih := sum_split_bound bad f A B K S (fun r hr => h r (List.mem_cons_of_mem a hr))
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, Nat.add_mul,
      Nat.succ_mul]
    by_cases hb : bad a = true
    · simp only [hb, ↓reduceIte] at ha
      have hK := Nat.mul_le_mul_right K ha
      simp only [hb, ↓reduceIte, List.length_cons, Nat.succ_mul]
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      omega

section Domain
variable [LawfulIntegralDomain R] [DecidableEq R]

/-- **One round.** If the prover's polynomial `s` has at most `d + 1` coefficients and its
value `s(0) + s(1)` differs from that of a function `g` of degree at most `d`, then `s` and
`g` agree on at most `d` of any distinct challenges. -/
theorem sumcheck_round_agreement_le (d : Nat) (g : R → R) (hg : DegLe d g) (s : UniPoly R)
    (hs : s.coeffs.length ≤ d + 1)
    (hne : add (s.eval zero) (s.eval one) ≠ add (g zero) (g one))
    (S : List R) (hS : S.Nodup) :
    (S.filter fun r => decide (s.eval r = g r)).length ≤ d := by
  obtain ⟨pg, hlen, hpg⟩ := hg
  have hD : (s.sub pg).coeffs.length ≤ d + 1 :=
    Nat.le_trans (UniPoly.subCoeffs_length_le _ _) (Nat.max_le.mpr ⟨hs, hlen⟩)
  have hfilter : (S.filter fun r => decide (s.eval r = g r)) =
      S.filter fun r => decide ((s.sub pg).eval r = zero) :=
    List.filter_congr fun r _ => decide_eq_decide.mpr (by
      rw [UniPoly.eval_sub, LawfulIntegralDomain.sub_eq_zero_iff, hpg r])
  rw [hfilter]
  cases hb : (s.sub pg).coeffs.all (fun c => decide (c = zero)) with
  | false =>
    exact schwartzZippel_roots_le_deg d (s.sub pg) S hS hD (exists_ne_zero_of_all_false _ hb)
  | true =>
    exfalso
    have hz (x : R) : s.eval x = g x := by
      have h0 := UniPoly.evalCoeffs_eq_zero_of_all_zero x (s.sub pg).coeffs
        (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
      change (s.sub pg).eval x = zero at h0
      rw [UniPoly.eval_sub] at h0
      rw [hpg x]
      exact eq_of_sub_eq_zero h0
    exact hne (by rw [hz zero, hz one])

/-- **Sumcheck soundness, counting form.** Let `F` have degree at most `d` in each variable
and let `c` differ from the true sum of `F` over the `n` Boolean variables after `pre`. For
any prover `P`, the challenge vectors in `S^n` on which the verifier accepts number at most
`n * d * |S|^(n-1)`, stated as `accepting * |S| ≤ n * d * |S|^n`: the accepting fraction is at
most `n * d / |S|`. -/
theorem sumcheck_false_claim_accept_bound (d : Nat) (F : List R → R) (hF : IndivDegLe d F)
    (S : List R) (hS : S.Nodup) (P : List R → UniPoly R) :
    ∀ (n : Nat) (pre : List R) (c : R), c ≠ hsum n (fun z => F (pre ++ z)) →
      ((challengeVectors S n).filter fun rs => sumcheckAccepts d F P c pre rs).length * S.length
        ≤ n * d * S.length ^ n
  | 0, pre, c, hc => by
    have hc' : c ≠ F pre := by simpa [hsum, boolSum] using hc
    simp [challengeVectors, sumcheckAccepts, hc']
  | n + 1, pre, c, hc => by
    by_cases hchk : (P pre).coeffs.length ≤ d + 1 ∧
        add ((P pre).eval zero) ((P pre).eval one) = c
    · have hg := degLe_roundPoly hF n pre
      have hne : add ((P pre).eval zero) ((P pre).eval one) ≠
          add (hsum n (fun z => F (pre ++ zero :: z))) (hsum n (fun z => F (pre ++ one :: z))) :=
        fun h => hc (hchk.2.symm.trans h)
      have hroots := sumcheck_round_agreement_le d _ hg (P pre) hchk.1 hne S hS
      rw [challengeVectors, filter_flatMap_cons_length]
      have hterm : ∀ r ∈ S,
          if (decide ((P pre).eval r = hsum n (fun z => F (pre ++ r :: z)))) = true then
            ((challengeVectors S n).filter fun rs =>
              sumcheckAccepts d F P c pre (r :: rs)).length ≤ S.length ^ n
          else
            ((challengeVectors S n).filter fun rs =>
              sumcheckAccepts d F P c pre (r :: rs)).length * S.length ≤ n * d * S.length ^ n := by
        intro r _
        have hacc : (fun rs => sumcheckAccepts d F P c pre (r :: rs)) =
            fun rs => sumcheckAccepts d F P ((P pre).eval r) (pre ++ [r]) rs := by
          funext rs
          simp [sumcheckAccepts, hchk.1, hchk.2]
        rw [hacc]
        split
        · exact Nat.le_trans (List.length_filter_le _ _)
            (Nat.le_of_eq (challengeVectors_length S n))
        · rename_i hr
          have hr' : (P pre).eval r ≠ hsum n (fun z => F ((pre ++ [r]) ++ z)) := by
            simpa using hr
          exact sumcheck_false_claim_accept_bound d F hF S hS P n (pre ++ [r]) _ hr'
      have hbound := sum_split_bound _ _ _ _ S.length S hterm
      have h1 : (S.filter fun r => decide ((P pre).eval r =
            hsum n (fun z => F (pre ++ r :: z)))).length * (S.length ^ n * S.length) ≤
          d * (S.length ^ n * S.length) := Nat.mul_le_mul_right _ hroots
      have h2 : S.length * (n * d * S.length ^ n) = n * d * (S.length ^ n * S.length) := by
        ac_rfl
      have h3 : (n + 1) * d * (S.length ^ n * S.length) =
          d * (S.length ^ n * S.length) + n * d * (S.length ^ n * S.length) := by
        rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
      rw [Nat.pow_succ, h3, ← h2]
      exact Nat.le_trans hbound (Nat.add_le_add_right h1 _)
    · have hnil : ((challengeVectors S (n + 1)).filter fun rs =>
          sumcheckAccepts d F P c pre rs) = [] := by
        apply filter_nil_of_all_false
        intro rs hrs
        rw [challengeVectors, List.mem_flatMap] at hrs
        obtain ⟨r, _, hrs⟩ := hrs
        obtain ⟨rs', _, rfl⟩ := List.mem_map.mp hrs
        have hchk' : ¬ ((P pre).coeffs.length ≤ d + 1) ∨
            ¬ (add ((P pre).eval zero) ((P pre).eval one) = c) := by
          by_cases h : (P pre).coeffs.length ≤ d + 1
          · exact Or.inr fun h' => hchk ⟨h, h'⟩
          · exact Or.inl h
        rcases hchk' with h | h <;> simp [sumcheckAccepts, h]
      rw [hnil, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _

end Domain

/-! ### The claim of a multiplication layer -/

/-- Wire address of a bit string: the first bit selects the half, as in `appendVec`. -/
def bitAddr : (m : Nat) → List Bool → Fin (hadDim m)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 1, bs =>
    if bs.headD false then
      ⟨hadDim m + (bitAddr m bs.tail).1,
        show _ < hadDim m + hadDim m from Nat.add_lt_add_left (bitAddr m bs.tail).2 _⟩
    else
      ⟨(bitAddr m bs.tail).1,
        show _ < hadDim m + hadDim m from Nat.lt_add_right _ (bitAddr m bs.tail).2⟩

/-- The wiring table of the gates weighted by the output form `q`:
`Σ_g [left g = a] [right g = b] q (out g) * coeff g`. -/
def gateMatrix [CommRingOps R] {W G : Nat} (Q : QuadGates R W G) (q : Vec R W)
    (a b : Fin W) : R :=
  finSum G (fun g =>
    if Q.left g = a then (if Q.right g = b then mul (q (Q.out g)) (Q.coeff g) else zero)
    else zero)

/-- The sumcheck summand for the claim `⟨q, stepMulGates Q w⟩` on `2^m` wires, at a point `z` of
`m + m` field elements: the wiring extension at `z` times the extension of `w` at the first `m`
coordinates times the extension of `w` at the remaining coordinates. -/
def mulClaimSummand [CommRingOps R] (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) (z : List R) : R :=
  mul (mle z (fun bits => gateMatrix Q q (bitAddr m (bits.take m)) (bitAddr m (bits.drop m))))
    (mul (mle (z.take m) (fun bits => w (bitAddr m bits)))
      (mle (z.drop m) (fun bits => w (bitAddr m bits))))

private theorem take_append_cons_lt {α : Type} : ∀ (pre : List α) (X : α) (suf : List α)
    (m : Nat), pre.length < m →
      (pre ++ X :: suf).take m = pre ++ X :: suf.take (m - pre.length - 1)
  | _, _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], _, _, m + 1, _ => by simp
  | p :: pre, X, suf, m + 1, h => by
    have ih := take_append_cons_lt pre X suf m (Nat.lt_of_succ_lt_succ h)
    simp only [List.cons_append, List.take_succ_cons, List.length_cons, ih,
      Nat.add_sub_add_right]

private theorem drop_append_cons_lt {α : Type} : ∀ (pre : List α) (X : α) (suf : List α)
    (m : Nat), pre.length < m → (pre ++ X :: suf).drop m = suf.drop (m - pre.length - 1)
  | _, _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], _, _, m + 1, _ => by simp
  | p :: pre, X, suf, m + 1, h => by
    have ih := drop_append_cons_lt pre X suf m (Nat.lt_of_succ_lt_succ h)
    simp only [List.cons_append, List.drop_succ_cons, List.length_cons, ih,
      Nat.add_sub_add_right]

private theorem take_append_cons_ge {α : Type} : ∀ (pre : List α) (X : α) (suf : List α)
    (m : Nat), m ≤ pre.length → (pre ++ X :: suf).take m = pre.take m
  | _, _, _, 0, _ => by simp
  | [], _, _, m + 1, h => absurd h (Nat.not_succ_le_zero _)
  | p :: pre, X, suf, m + 1, h => by
    have ih := take_append_cons_ge pre X suf m (Nat.le_of_succ_le_succ h)
    simp only [List.cons_append, List.take_succ_cons, ih]

private theorem drop_append_cons_ge {α : Type} : ∀ (pre : List α) (X : α) (suf : List α)
    (m : Nat), m ≤ pre.length → (pre ++ X :: suf).drop m = pre.drop m ++ X :: suf
  | _, _, _, 0, _ => by simp
  | [], _, _, m + 1, h => absurd h (Nat.not_succ_le_zero _)
  | p :: pre, X, suf, m + 1, h => by
    have ih := drop_append_cons_ge pre X suf m (Nat.le_of_succ_le_succ h)
    simp only [List.cons_append, List.drop_succ_cons, ih]

section Lawful
variable [LawfulCommRing R]

/-- A sum over bit strings of a function of the wire address is the sum over the wires. -/
theorem boolSum_bitAddr : ∀ (m : Nat) (f : Fin (hadDim m) → R),
    boolSum m (fun bs => f (bitAddr m bs)) = finSum (hadDim m) f
  | 0, f => (add_zero (f ⟨0, Nat.zero_lt_one⟩)).symm
  | m + 1, f => by
    have h := finSum_split (hadDim m) (hadDim m) f
    change _ = finSum (hadDim m + hadDim m) f
    rw [h, ← boolSum_bitAddr m (fstVec f), ← boolSum_bitAddr m (sndVec f)]
    rfl

private theorem finSum_ite_mul (n : Nat) (k : Fin n) (c : R) (v : Fin n → R) :
    finSum n (fun i => mul (if k = i then c else zero) (v i)) = mul c (v k) := by
  rw [finSum_congr (g := fun i => if i = k then mul c (v k) else zero)]
  · exact finSum_ite_eq n k _
  · intro i
    by_cases h : k = i
    · subst h; simp
    · have h' : ¬ i = k := fun e => h e.symm
      simp [h, h', zero_mul]

/-- The pairing of `q` with the layer output is the double sum of the wiring table against two
copies of the wire values. -/
theorem dot_stepMulGates_eq_gateMatrix_sum {W G : Nat} (Q : QuadGates R W G) (q w : Vec R W) :
    finSum W (fun a => finSum W (fun b => mul (gateMatrix Q q a b) (mul (w a) (w b)))) =
      dot q (stepMulGates Q w) := by
  have inner (g : Fin G) (a : Fin W) :
      finSum W (fun b => mul (if Q.left g = a then
          (if Q.right g = b then mul (q (Q.out g)) (Q.coeff g) else zero) else zero)
          (mul (w a) (w b))) =
        mul (if Q.left g = a then mul (q (Q.out g)) (Q.coeff g) else zero)
          (mul (w a) (w (Q.right g))) := by
    by_cases h : Q.left g = a
    · simp only [h, ↓reduceIte]
      exact finSum_ite_mul W (Q.right g) _ (fun b => mul (w a) (w b))
    · simp only [h, ↓reduceIte, zero_mul]
      exact finSum_zero W
  have step1 : finSum W (fun a => finSum W (fun b => mul (gateMatrix Q q a b) (mul (w a) (w b)))) =
      finSum W (fun a => finSum G (fun g => mul (if Q.left g = a then
        mul (q (Q.out g)) (Q.coeff g) else zero) (mul (w a) (w (Q.right g))))) := by
    apply finSum_congr; intro a
    unfold gateMatrix
    rw [finSum_congr (g := fun b => finSum G (fun g => mul (if Q.left g = a then
        (if Q.right g = b then mul (q (Q.out g)) (Q.coeff g) else zero) else zero)
        (mul (w a) (w b))))
      (fun b => (finSum_mul_right _ G _).symm), finSum_comm W G]
    exact finSum_congr fun g => inner g a
  rw [step1, finSum_comm W G, stepMulGates, bilinMulGates, dot_scatterSum]
  apply finSum_congr; intro g
  rw [finSum_ite_mul W (Q.left g) _ (fun a => mul (w a) (w (Q.right g))), mul_assoc]

/-- **The layer claim is the sumcheck sum.** Over the Boolean points of `m + m` variables the
summand adds up to `⟨q, stepMulGates Q w⟩`. -/
theorem mulClaim_hsum (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) :
    hsum (m + m) (mulClaimSummand m Q q w) = dot q (stepMulGates Q w) := by
  rw [← dot_stepMulGates_eq_gateMatrix_sum, hsum, boolSum_append m m]
  rw [← boolSum_bitAddr m (fun a => finSum (hadDim m) (fun b =>
    mul (gateMatrix Q q a b) (mul (w a) (w b))))]
  apply boolSum_congr_len; intro x hx
  rw [← boolSum_bitAddr m (fun b => mul (gateMatrix Q q (bitAddr m x) b)
    (mul (w (bitAddr m x)) (w b)))]
  apply boolSum_congr_len; intro y _
  simp only [mulClaimSummand, ← List.map_take, ← List.map_drop, mle_bits,
    List.take_left' hx, List.drop_left' hx]

/-- The summand has degree at most 2 in each variable: the wiring extension contributes degree
1, and of the two copies of the extension of `w` only one depends on any given variable. -/
theorem mulClaimSummand_indivDegLe (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) : IndivDegLe 2 (mulClaimSummand m Q q w) := by
  intro pre suf
  have hA := mle_indivDegLe (fun bits =>
    gateMatrix Q q (bitAddr m (bits.take m)) (bitAddr m (bits.drop m))) pre suf
  have hBC : DegLe 1 (fun X =>
      mul (mle ((pre ++ X :: suf).take m) (fun bits => w (bitAddr m bits)))
        (mle ((pre ++ X :: suf).drop m) (fun bits => w (bitAddr m bits)))) := by
    rcases Nat.lt_or_ge pre.length m with h | h
    · have e : (fun X =>
          mul (mle ((pre ++ X :: suf).take m) (fun bits => w (bitAddr m bits)))
            (mle ((pre ++ X :: suf).drop m) (fun bits => w (bitAddr m bits)))) =
          fun X => mul (mle (pre ++ X :: suf.take (m - pre.length - 1))
              (fun bits => w (bitAddr m bits)))
            (mle (suf.drop (m - pre.length - 1)) (fun bits => w (bitAddr m bits))) :=
        funext fun X => by rw [take_append_cons_lt _ _ _ _ h, drop_append_cons_lt _ _ _ _ h]
      rw [e]
      exact (mle_indivDegLe _ pre _).mul (DegLe.const 0 _)
    · have e : (fun X =>
          mul (mle ((pre ++ X :: suf).take m) (fun bits => w (bitAddr m bits)))
            (mle ((pre ++ X :: suf).drop m) (fun bits => w (bitAddr m bits)))) =
          fun X => mul (mle (pre.take m) (fun bits => w (bitAddr m bits)))
            (mle (pre.drop m ++ X :: suf) (fun bits => w (bitAddr m bits))) :=
        funext fun X => by rw [take_append_cons_ge _ _ _ _ h, drop_append_cons_ge _ _ _ _ h]
      rw [e]
      exact (DegLe.const 0 _).mul (mle_indivDegLe _ (pre.drop m) _)
  exact hA.mul hBC

/-- **Claim reduction.** At a challenge point `rx ++ ry` with `rx` of length `m`, the final
check needs the wiring extension at the point and the extension of `w` at `rx` and at `ry`. -/
theorem mulClaimSummand_append (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) (rx ry : List R) (hx : rx.length = m) :
    mulClaimSummand m Q q w (rx ++ ry) =
      mul (mle (rx ++ ry) (fun bits =>
          gateMatrix Q q (bitAddr m (bits.take m)) (bitAddr m (bits.drop m))))
        (mul (mle rx (fun bits => w (bitAddr m bits))) (mle ry (fun bits => w (bitAddr m bits)))) := by
  rw [mulClaimSummand, List.take_left' hx, List.drop_left' hx]

end Lawful

section Domain
variable [LawfulIntegralDomain R] [DecidableEq R]

/-- **One round of the layer sumcheck.** With `n` variables still to be summed after the
prefix `pre`, a prover polynomial with at most 3 coefficients whose value `s(0) + s(1)` is not
the true partial sum of the layer summand agrees with the true round polynomial on at most 2
of any distinct challenges. -/
theorem mulLayer_round_agreement_le (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) (n : Nat) (pre : List R) (s : UniPoly R)
    (hs : s.coeffs.length ≤ 3)
    (hne : add (s.eval zero) (s.eval one) ≠
      hsum (n + 1) (fun z => mulClaimSummand m Q q w (pre ++ z)))
    (S : List R) (hS : S.Nodup) :
    (S.filter fun r => decide (s.eval r =
      hsum n (fun z => mulClaimSummand m Q q w (pre ++ r :: z)))).length ≤ 2 :=
  sumcheck_round_agreement_le 2 _ (degLe_roundPoly (mulClaimSummand_indivDegLe m Q q w) n pre)
    s hs hne S hS

/-- **Soundness of the layer sumcheck.** If `c` is not the value `⟨q, stepMulGates Q w⟩`, then
for any prover the verifier accepts on at most a `2 * (m + m) / |S|` fraction of the challenge
vectors in `S^(m + m)`: `accepting * |S| ≤ (m + m) * 2 * |S|^(m + m)`. -/
theorem mulLayer_sumcheck_soundness (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) (S : List R) (hS : S.Nodup) (P : List R → UniPoly R) (c : R)
    (hfalse : c ≠ dot q (stepMulGates Q w)) :
    ((challengeVectors S (m + m)).filter fun rs =>
        sumcheckAccepts 2 (mulClaimSummand m Q q w) P c [] rs).length * S.length
      ≤ (m + m) * 2 * S.length ^ (m + m) :=
  sumcheck_false_claim_accept_bound 2 _ (mulClaimSummand_indivDegLe m Q q w) S hS P (m + m) [] c
    (fun h => hfalse (h.trans (mulClaim_hsum m Q q w)))

/-- The same bound as an exact rational comparison:
`accepting / |S|^(m + m) ≤ 2 * (m + m) / |S|`. -/
theorem mulLayer_sumcheck_soundness_ratProb (m : Nat) {G : Nat} (Q : QuadGates R (hadDim m) G)
    (q w : Vec R (hadDim m)) (S : List R) (hS : S.Nodup) (hpos : 0 < S.length)
    (P : List R → UniPoly R) (c : R) (hfalse : c ≠ dot q (stepMulGates Q w)) :
    RatProb.le
      ⟨((challengeVectors S (m + m)).filter fun rs =>
          sumcheckAccepts 2 (mulClaimSummand m Q q w) P c [] rs).length,
        S.length ^ (m + m), Nat.pow_pos hpos⟩
      ⟨(m + m) * 2, S.length, hpos⟩ :=
  mulLayer_sumcheck_soundness m Q q w S hS P c hfalse

end Domain
end Sumcheck

/-- The layer sumcheck over the prime field `Fp61`, whose absence of zero divisors is the
primality of `p61` proved in `Dsig.Piop.Core`. -/
theorem mulLayer_sumcheck_soundness_fp61 (m : Nat) {G : Nat} (Q : QuadGates Fp61 (hadDim m) G)
    (q w : Vec Fp61 (hadDim m)) (S : List Fp61) (hS : S.Nodup) (P : List Fp61 → UniPoly Fp61)
    (c : Fp61) (hfalse : c ≠ dot q (stepMulGates Q w)) :
    ((challengeVectors S (m + m)).filter fun rs =>
        sumcheckAccepts 2 (mulClaimSummand m Q q w) P c [] rs).length * S.length
      ≤ (m + m) * 2 * S.length ^ (m + m) :=
  mulLayer_sumcheck_soundness m Q q w S hS P c hfalse

/-- One gate `out₀ = w₀ * w₁` on two wires with `w = (3, 5)`, claim on output wire `0`, true
value `15`. The honest prover is accepted at the challenges `(7, 11)`. A prover claiming `16`
with first message `16 - 6 X - 10 X²` is rejected there, and is accepted at `(1, 11)`: its
message agrees with the true round polynomial `15 - 5 X - 10 X²` exactly at `X = 1`, so the
bound of `mulLayer_sumcheck_soundness` cannot be replaced by zero. -/
#tooth tooth_mulLayer_sumcheck_honest_accepts_cheat_caught :
    let Q : QuadGates Fp61 (hadDim 1) 1 := {
      left := fun _ => ⟨0, by decide⟩
      right := fun _ => ⟨1, by decide⟩
      out := fun _ => ⟨0, by decide⟩
      coeff := fun _ => Fp61.one
    }
    let q : Vec Fp61 (hadDim 1) := fun i => if i.1 = 0 then Fp61.one else Fp61.zero
    let w : Vec Fp61 (hadDim 1) := fun i => if i.1 = 0 then Fp61.ofNat 3 else Fp61.ofNat 5
    let second : Fp61 → UniPoly Fp61 := fun r =>
      let K := Fp61.mul (Fp61.sub Fp61.one r) (Fp61.add (Fp61.ofNat 3) (Fp61.mul (Fp61.ofNat 2) r))
      ⟨[Fp61.zero, Fp61.mul (Fp61.ofNat 3) K, Fp61.mul (Fp61.ofNat 2) K]⟩
    let honest : List Fp61 → UniPoly Fp61 := fun pre =>
      match pre with
      | [] => ⟨[Fp61.ofNat 15, Fp61.neg (Fp61.ofNat 5), Fp61.neg (Fp61.ofNat 10)]⟩
      | r :: _ => second r
    let cheat : List Fp61 → UniPoly Fp61 := fun pre =>
      match pre with
      | [] => ⟨[Fp61.ofNat 16, Fp61.neg (Fp61.ofNat 6), Fp61.neg (Fp61.ofNat 10)]⟩
      | r :: _ => second r
    dot q (stepMulGates Q w) = Fp61.ofNat 15 ∧
    sumcheckAccepts 2 (mulClaimSummand 1 Q q w) honest (Fp61.ofNat 15) []
      [Fp61.ofNat 7, Fp61.ofNat 11] = true ∧
    sumcheckAccepts 2 (mulClaimSummand 1 Q q w) cheat (Fp61.ofNat 16) []
      [Fp61.ofNat 7, Fp61.ofNat 11] = false ∧
    sumcheckAccepts 2 (mulClaimSummand 1 Q q w) cheat (Fp61.ofNat 16) []
      [Fp61.ofNat 1, Fp61.ofNat 11] = true := by
  decide

end Dsig.Category
