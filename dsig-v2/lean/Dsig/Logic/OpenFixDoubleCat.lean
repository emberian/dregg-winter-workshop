import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Logic.OpenFixDoubleCat` — The Double Category `OpenFix` of Open Parity Systems

A mechanized pseudo double category `OpenFix` of open finite parity / fixpoint systems,
equipped with symmetric monoidal tensor, horizontal pasting of interval-dominated
single-rank parity certificates in linear time, and guarded coalgebraic (even-apex)
feedback trace.

## Structure
1. **0-cells (`PortSig`) and vertical 1-morphisms (`PortHom`)**:
   Typed finite port interfaces carrying priorities (`prio : Fin n → Nat`) and owners
   (`owner : Fin n → Bool`, where `false` = Even/∃ and `true` = Odd/∀), together with
   priority- and owner-preserving port maps (`idV`, `compV`, symmetric monoidal `tensorObj` / `⊕ₚ`).
2. **Horizontal 1-cells / proarrows (`OpenParitySys I O`)**:
   Open parity systems with `k` internal states over disjoint-plus-glued node spaces
   `Node I O k` (`inp | mid | out`). Horizontal composition `hcomp M₁ M₂` glues `M₁`'s
   outputs to `M₂`'s inputs onto canonical state space `k₁ + K.n + k₂`, with horizontal
   identity `hid I` and symmetric monoidal tensor `tensorSys`.
3. **2-cells (`SimSquare`)**:
   Lax boundary-commuting priority- and owner-preserving simulation squares with vertical
   composition `vcomp2`, horizontal composition `hcomp2`, horizontal identity `idH2`,
   canonical associators (`assocL`, `assocR`), unitors (`leftUnitor`, `rightUnitor`),
   monoidal tensor `tensorSq`, braiding `swapSys`, and the strict 2-dimensional
   **Middle-Four Interchange Law** (`middle_four_interchange`).
4. **Interval-dominated single-rank parity certificates (`OpenParityCert`)**:
   - **Max-parity soundness**: On every closed system (`O = emptyPort`), every cycle in the
     certified strategy subgraph has even maximum priority (`cert_every_cycle_even_max`), and
     no infinite play consistent with the strategy has an odd limsup priority
     (`cert_no_odd_limsup`).
   - **Categorical invariance**: Certificates pull back along 2-cell isomorphisms
     (`cert_pullback_iso`).
   - **Linear horizontal pasting (`cert_hcomp_linear`)**: Feed-forward composition pastes
     certificates in `O(|M₁| + |M₂|)` time by shifting one module's ranks, with zero
     re-solving (`pasteRanksCounted_steps_eq`).
   - **Guarded coalgebraic trace (`cert_trace_guarded`)**: Tracing feedback ports `F` placed
     at an even-priority apex dominating the certified region descends directly to a valid
     certificate on `traceSys F I O M`.
   - **Necessity refutations (`#tooth`)**: Tracing across an odd feedback port fails
     (`odd_trace_refutation`), and relaxing either the even-apex condition (`odd_apex_unsound`)
     or strict rank descent (`nonstrict_descent_unsound`) admits spurious circular truth.
-/

namespace Dsig.Logic.OpenFixDoubleCat

set_option autoImplicit false

/-! ## 1. Objects (`PortSig`) and Vertical 1-Morphisms (`PortHom`) -/

/-- A finite typed port interface (0-cell of `OpenFix`).
`owner = false` denotes Even (∃ / Prover); `owner = true` denotes Odd (∀ / Refuter). -/
structure PortSig where
  n : Nat
  prio : Fin n → Nat
  owner : Fin n → Bool

/-- The empty interface (monoidal unit of `⊕ₚ`). -/
@[reducible] def emptyPort : PortSig where
  n := 0
  prio := Fin.elim0
  owner := Fin.elim0

/-- Disjoint sum (symmetric monoidal tensor) of two port interfaces. -/
@[reducible] def tensorObj (I J : PortSig) : PortSig where
  n := I.n + J.n
  prio := fun p =>
    if h : p.val < I.n then I.prio ⟨p.val, h⟩
    else J.prio ⟨p.val - I.n, by omega⟩
  owner := fun p =>
    if h : p.val < I.n then I.owner ⟨p.val, h⟩
    else J.owner ⟨p.val - I.n, by omega⟩

infixl:65 " ⊕ₚ " => tensorObj

/-- A vertical 1-morphism of `OpenFix`: a port map preserving priority and owner. -/
@[ext]
structure PortHom (I J : PortSig) where
  fn : Fin I.n → Fin J.n
  pres_prio : ∀ i, J.prio (fn i) = I.prio i
  pres_owner : ∀ i, J.owner (fn i) = I.owner i

/-- Vertical identity morphism on an interface. -/
def idV (I : PortSig) : PortHom I I where
  fn := id
  pres_prio := fun _ => rfl
  pres_owner := fun _ => rfl

/-- Vertical composition of interface morphisms (`f` followed by `g`). -/
def compV {I J K : PortSig} (f : PortHom I J) (g : PortHom J K) : PortHom I K where
  fn := fun i => g.fn (f.fn i)
  pres_prio := fun i => (g.pres_prio (f.fn i)).trans (f.pres_prio i)
  pres_owner := fun i => (g.pres_owner (f.fn i)).trans (f.pres_owner i)

theorem compV_idL {I J : PortSig} (f : PortHom I J) : compV (idV I) f = f := by
  ext i; rfl

theorem compV_idR {I J : PortSig} (f : PortHom I J) : compV f (idV J) = f := by
  ext i; rfl

theorem compV_assoc {I J K L : PortSig}
    (f : PortHom I J) (g : PortHom J K) (h : PortHom K L) :
    compV (compV f g) h = compV f (compV g h) := by
  ext i; rfl

/-- Left injection into a monoidal product of interfaces. -/
def inlPort (I J : PortSig) : PortHom I (I ⊕ₚ J) where
  fn := fun i => ⟨i.val, by simp only [tensorObj]; omega⟩
  pres_prio := fun i => by simp [tensorObj, i.isLt]
  pres_owner := fun i => by simp [tensorObj, i.isLt]

/-- Right injection into a monoidal product of interfaces. -/
def inrPort (I J : PortSig) : PortHom J (I ⊕ₚ J) where
  fn := fun j => ⟨I.n + j.val, by simp only [tensorObj]; omega⟩
  pres_prio := fun j => by
    have hlt : ¬ (I.n + j.val < I.n) := by omega
    simp [tensorObj, hlt]
  pres_owner := fun j => by
    have hlt : ¬ (I.n + j.val < I.n) := by omega
    simp [tensorObj, hlt]

/-- Symmetric monoidal tensor of vertical 1-morphisms. -/
def tensorHom {I₁ I₂ J₁ J₂ : PortSig}
    (f : PortHom I₁ I₂) (g : PortHom J₁ J₂) : PortHom (I₁ ⊕ₚ J₁) (I₂ ⊕ₚ J₂) where
  fn := fun p =>
    if h : p.val < I₁.n then
      ⟨(f.fn ⟨p.val, h⟩).val, by simp only [tensorObj]; omega⟩
    else
      ⟨I₂.n + (g.fn ⟨p.val - I₁.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩).val, by
        simp only [tensorObj]; omega⟩
  pres_prio := fun p => by
    by_cases h : p.val < I₁.n
    · simp only [h, ↓reduceDIte, tensorObj, Fin.isLt, f.pres_prio]
    · have h2 : ¬ (I₂.n + (g.fn ⟨p.val - I₁.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩).val < I₂.n) := by omega
      simp only [h, ↓reduceDIte, tensorObj, h2, Nat.add_sub_cancel_left, g.pres_prio]
  pres_owner := fun p => by
    by_cases h : p.val < I₁.n
    · simp only [h, ↓reduceDIte, tensorObj, Fin.isLt, f.pres_owner]
    · have h2 : ¬ (I₂.n + (g.fn ⟨p.val - I₁.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩).val < I₂.n) := by omega
      simp only [h, ↓reduceDIte, tensorObj, h2, Nat.add_sub_cancel_left, g.pres_owner]

theorem tensorHom_id (I J : PortSig) : tensorHom (idV I) (idV J) = idV (I ⊕ₚ J) := by
  ext p
  simp only [tensorHom, idV, id]
  by_cases h : p.val < I.n
  · simp [h]
  · simp [h]; omega

theorem tensorHom_comp {I₁ I₂ I₃ J₁ J₂ J₃ : PortSig}
    (f₁ : PortHom I₁ I₂) (f₂ : PortHom I₂ I₃)
    (g₁ : PortHom J₁ J₂) (g₂ : PortHom J₂ J₃) :
    compV (tensorHom f₁ g₁) (tensorHom f₂ g₂) = tensorHom (compV f₁ f₂) (compV g₁ g₂) := by
  ext p
  simp only [compV, tensorHom]
  by_cases h : p.val < I₁.n
  · simp only [h, ↓reduceDIte, Fin.isLt]
  · have h2 : ¬ (I₂.n + (g₁.fn ⟨p.val - I₁.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩).val < I₂.n) := by omega
    simp only [h, ↓reduceDIte, h2, Nat.add_sub_cancel_left]

/-- Symmetric braiding isomorphism `I ⊕ₚ J → J ⊕ₚ I`. -/
def swapPort (I J : PortSig) : PortHom (I ⊕ₚ J) (J ⊕ₚ I) where
  fn := fun p =>
    if h : p.val < I.n then
      ⟨J.n + p.val, by simp only [tensorObj]; omega⟩
    else
      ⟨p.val - I.n, by have := p.isLt; simp only [tensorObj] at this ⊢; omega⟩
  pres_prio := fun p => by
    by_cases h : p.val < I.n
    · have h2 : ¬ (J.n + p.val < J.n) := by omega
      simp only [h, ↓reduceDIte, tensorObj, h2, Nat.add_sub_cancel_left]
    · have h2 : p.val - I.n < J.n := by have := p.isLt; simp only [tensorObj] at this; omega
      simp only [h, ↓reduceDIte, tensorObj, h2]
  pres_owner := fun p => by
    by_cases h : p.val < I.n
    · have h2 : ¬ (J.n + p.val < J.n) := by omega
      simp only [h, ↓reduceDIte, tensorObj, h2, Nat.add_sub_cancel_left]
    · have h2 : p.val - I.n < J.n := by have := p.isLt; simp only [tensorObj] at this; omega
      simp only [h, ↓reduceDIte, tensorObj, h2]

theorem swapPort_involutive (I J : PortSig) :
    compV (swapPort I J) (swapPort J I) = idV (I ⊕ₚ J) := by
  ext p
  simp only [compV, swapPort, idV, id]
  by_cases h : p.val < I.n
  · have h2 : ¬ (J.n + p.val < J.n) := by omega
    simp [h, h2]
  · have h2 : p.val - I.n < J.n := by have := p.isLt; simp only [tensorObj] at this; omega
    simp [h, h2]; omega

/-! ## 2. Horizontal 1-Cells / Proarrows (`OpenParitySys`) -/

/-- Canonical node space of an open parity system with input interface `I`, output interface `O`,
and `k` internal states. -/
inductive Node (I O : PortSig) (k : Nat) where
  | inp (i : Fin I.n)
  | mid (x : Fin k)
  | out (o : Fin O.n)
  deriving DecidableEq, Repr

/-- Whether a node is an open exit port (output boundary). -/
def Node.isExit {I O : PortSig} {k : Nat} : Node I O k → Bool
  | .out _ => true
  | _ => false

/-- An open parity / fixpoint system (horizontal 1-cell `I ↛ O` in `OpenFix`). -/
structure OpenParitySys (I O : PortSig) where
  k : Nat
  intPrio : Fin k → Nat
  intOwner : Fin k → Bool
  edge : Node I O k → Node I O k → Bool

/-- Priority of any node (boundary or internal). -/
def OpenParitySys.prio {I O : PortSig} (M : OpenParitySys I O) : Node I O M.k → Nat
  | .inp i => I.prio i
  | .mid x => M.intPrio x
  | .out o => O.prio o

/-- Owner of any node (boundary or internal). -/
def OpenParitySys.owner {I O : PortSig} (M : OpenParitySys I O) : Node I O M.k → Bool
  | .inp i => I.owner i
  | .mid x => M.intOwner x
  | .out o => O.owner o

/-- Horizontal unit `hid I : I ↛ I`: direct forwarding wires from `inp i` to `out i`. -/
@[reducible] def hid (I : PortSig) : OpenParitySys I I where
  k := 0
  intPrio := Fin.elim0
  intOwner := Fin.elim0
  edge := fun u v =>
    match u, v with
    | .inp i, .out j => decide (i = j)
    | _, _ => false

/-! ### Horizontal Composition (`hcomp`) -/

/-- Canonical embedding of the left factor `M₁ : I ↛ K` into `hcomp M₁ M₂`.
Its outputs `out j` are identified with the glued middle states `mid (k₁ + j)`. -/
def embedLeft {I K O : PortSig} {k₁ k₂ : Nat} : Node I K k₁ → Node I O (k₁ + K.n + k₂)
  | .inp i => .inp i
  | .mid x => .mid ⟨x.val, by omega⟩
  | .out j => .mid ⟨k₁ + j.val, by omega⟩

/-- Canonical embedding of the right factor `M₂ : K ↛ O` into `hcomp M₁ M₂`.
Its inputs `inp j` are identified with the glued middle states `mid (k₁ + j)`. -/
def embedRight {I K O : PortSig} {k₁ k₂ : Nat} : Node K O k₂ → Node I O (k₁ + K.n + k₂)
  | .inp j => .mid ⟨k₁ + j.val, by omega⟩
  | .mid y => .mid ⟨k₁ + K.n + y.val, by omega⟩
  | .out o => .out o

theorem embedLeft_out_eq_embedRight_inp {I K O : PortSig} {k₁ k₂ : Nat} (j : Fin K.n) :
    embedLeft (I := I) (O := O) (k₁ := k₁) (k₂ := k₂) (.out j) =
    embedRight (I := I) (O := O) (k₁ := k₁) (k₂ := k₂) (.inp j) := rfl

/-- Partial inverse projection onto the left factor `M₁`. -/
def projLeft? {I K O : PortSig} {k₁ k₂ : Nat} :
    Node I O (k₁ + K.n + k₂) → Option (Node I K k₁)
  | .inp i => some (.inp i)
  | .mid x =>
    if h₁ : x.val < k₁ then some (.mid ⟨x.val, h₁⟩)
    else if h₂ : x.val < k₁ + K.n then some (.out ⟨x.val - k₁, by omega⟩)
    else none
  | .out _ => none

/-- Partial inverse projection onto the right factor `M₂`. -/
def projRight? {I K O : PortSig} {k₁ k₂ : Nat} :
    Node I O (k₁ + K.n + k₂) → Option (Node K O k₂)
  | .inp _ => none
  | .mid x =>
    if _ : x.val < k₁ then none
    else if h₂ : x.val < k₁ + K.n then some (.inp ⟨x.val - k₁, by omega⟩)
    else some (.mid ⟨x.val - (k₁ + K.n), by omega⟩)
  | .out o => some (.out o)

theorem projLeft?_embedLeft {I K O : PortSig} {k₁ k₂ : Nat} (u : Node I K k₁) :
    projLeft? (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂) (embedLeft u) = some u := by
  cases u with
  | inp i => rfl
  | mid x => simp [embedLeft, projLeft?, x.isLt]
  | out j =>
    have h1 : ¬ (k₁ + j.val < k₁) := by omega
    have h2 : k₁ + j.val < k₁ + K.n := by omega
    simp [embedLeft, projLeft?, h1, h2]

theorem projRight?_embedRight {I K O : PortSig} {k₁ k₂ : Nat} (v : Node K O k₂) :
    projRight? (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂) (embedRight v) = some v := by
  cases v with
  | inp j =>
    have h1 : ¬ (k₁ + j.val < k₁) := by omega
    have h2 : k₁ + j.val < k₁ + K.n := by omega
    simp [embedRight, projRight?, h1, h2]
  | mid y =>
    have h1 : ¬ (k₁ + K.n + y.val < k₁) := by omega
    have h2 : ¬ (k₁ + K.n + y.val < k₁ + K.n) := by omega
    simp [embedRight, projRight?, h1, h2]
  | out o => rfl

theorem eq_embedLeft_of_projLeft? {I K O : PortSig} {k₁ k₂ : Nat}
    {u : Node I O (k₁ + K.n + k₂)} {u₁ : Node I K k₁}
    (h : projLeft? u = some u₁) : u = embedLeft u₁ := by
  cases u with
  | inp i =>
    simp [projLeft?] at h; subst h; rfl
  | mid x =>
    simp only [projLeft?] at h
    split at h
    · rename_i h1
      cases h; rfl
    · split at h
      · rename_i h1 h2
        cases h
        simp only [embedLeft, Node.mid.injEq, Fin.ext_iff]
        omega
      · cases h
  | out o => cases h

theorem eq_embedRight_of_projRight? {I K O : PortSig} {k₁ k₂ : Nat}
    {u : Node I O (k₁ + K.n + k₂)} {u₂ : Node K O k₂}
    (h : projRight? u = some u₂) : u = embedRight u₂ := by
  cases u with
  | inp i => cases h
  | mid x =>
    simp only [projRight?] at h
    split at h
    · cases h
    · split at h
      · rename_i h1 h2
        cases h
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]
        omega
      · rename_i h1 h2
        cases h
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]
        omega
  | out o =>
    simp [projRight?] at h; subst h; rfl

theorem projLeft?_eq_some_iff {I K O : PortSig} {k₁ k₂ : Nat}
    (u : Node I O (k₁ + K.n + k₂)) (u₁ : Node I K k₁) :
    projLeft? u = some u₁ ↔ u = embedLeft u₁ :=
  ⟨eq_embedLeft_of_projLeft?, fun h => h ▸ projLeft?_embedLeft u₁⟩

theorem projRight?_eq_some_iff {I K O : PortSig} {k₁ k₂ : Nat}
    (u : Node I O (k₁ + K.n + k₂)) (u₂ : Node K O k₂) :
    projRight? u = some u₂ ↔ u = embedRight u₂ :=
  ⟨eq_embedRight_of_projRight?, fun h => h ▸ projRight?_embedRight u₂⟩

theorem embedLeft_injective {I K O : PortSig} {k₁ k₂ : Nat}
    {u v : Node I K k₁} (h : embedLeft (O := O) (k₂ := k₂) u = embedLeft v) : u = v := by
  have := congrArg (projLeft? (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂)) h
  rw [projLeft?_embedLeft, projLeft?_embedLeft] at this
  exact Option.some.inj this

theorem embedRight_injective {I K O : PortSig} {k₁ k₂ : Nat}
    {u v : Node K O k₂} (h : embedRight (I := I) (k₁ := k₁) u = embedRight v) : u = v := by
  have := congrArg (projRight? (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂)) h
  rw [projRight?_embedRight, projRight?_embedRight] at this
  exact Option.some.inj this

/-- Horizontal composition `hcomp M₁ M₂ : I ↛ O` along the shared middle interface `K`.
Internal states are canonically `k₁ + K.n + k₂`: `M₁`'s internal states, followed by the
glued interface `K`, followed by `M₂`'s internal states. -/
@[reducible] def hcomp {I K O : PortSig} (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) :
    OpenParitySys I O where
  k := M₁.k + K.n + M₂.k
  intPrio := fun x =>
    if h₁ : x.val < M₁.k then M₁.intPrio ⟨x.val, h₁⟩
    else if h₂ : x.val < M₁.k + K.n then K.prio ⟨x.val - M₁.k, by omega⟩
    else M₂.intPrio ⟨x.val - (M₁.k + K.n), by omega⟩
  intOwner := fun x =>
    if h₁ : x.val < M₁.k then M₁.intOwner ⟨x.val, h₁⟩
    else if h₂ : x.val < M₁.k + K.n then K.owner ⟨x.val - M₁.k, by omega⟩
    else M₂.intOwner ⟨x.val - (M₁.k + K.n), by omega⟩
  edge := fun u v =>
    (match projLeft? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) u,
           projLeft? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) v with
     | some u₁, some v₁ => M₁.edge u₁ v₁
     | _, _ => false) ||
    (match projRight? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) u,
           projRight? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) v with
     | some u₂, some v₂ => M₂.edge u₂ v₂
     | _, _ => false)

theorem hcomp_prio_embedLeft {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) (u : Node I K M₁.k) :
    (hcomp M₁ M₂).prio (embedLeft u) = M₁.prio u := by
  cases u with
  | inp i => rfl
  | mid x => simp [hcomp, OpenParitySys.prio, embedLeft, x.isLt]
  | out j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K.n := by omega
    simp [hcomp, OpenParitySys.prio, embedLeft, h1, h2]

theorem hcomp_owner_embedLeft {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) (u : Node I K M₁.k) :
    (hcomp M₁ M₂).owner (embedLeft u) = M₁.owner u := by
  cases u with
  | inp i => rfl
  | mid x => simp [hcomp, OpenParitySys.owner, embedLeft, x.isLt]
  | out j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K.n := by omega
    simp [hcomp, OpenParitySys.owner, embedLeft, h1, h2]

theorem hcomp_prio_embedRight {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) (v : Node K O M₂.k) :
    (hcomp M₁ M₂).prio (embedRight v) = M₂.prio v := by
  cases v with
  | inp j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K.n := by omega
    simp [hcomp, OpenParitySys.prio, embedRight, h1, h2]
  | mid y =>
    have h1 : ¬ (M₁.k + K.n + y.val < M₁.k) := by omega
    have h2 : ¬ (M₁.k + K.n + y.val < M₁.k + K.n) := by omega
    simp [hcomp, OpenParitySys.prio, embedRight, h1, h2]
  | out o => rfl

theorem hcomp_owner_embedRight {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) (v : Node K O M₂.k) :
    (hcomp M₁ M₂).owner (embedRight v) = M₂.owner v := by
  cases v with
  | inp j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K.n := by omega
    simp [hcomp, OpenParitySys.owner, embedRight, h1, h2]
  | mid y =>
    have h1 : ¬ (M₁.k + K.n + y.val < M₁.k) := by omega
    have h2 : ¬ (M₁.k + K.n + y.val < M₁.k + K.n) := by omega
    simp [hcomp, OpenParitySys.owner, embedRight, h1, h2]
  | out o => rfl

theorem hcomp_edge_iff {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O)
    (u v : Node I O (M₁.k + K.n + M₂.k)) :
    (hcomp M₁ M₂).edge u v = true ↔
      (∃ u₁ v₁, u = embedLeft u₁ ∧ v = embedLeft v₁ ∧ M₁.edge u₁ v₁ = true) ∨
      (∃ u₂ v₂, u = embedRight u₂ ∧ v = embedRight v₂ ∧ M₂.edge u₂ v₂ = true) := by
  simp only [hcomp, Bool.or_eq_true]
  constructor
  · rintro (hL | hR)
    · cases hu : projLeft? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) u with
      | none => simp [hu] at hL
      | some u₁ =>
        cases hv : projLeft? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) v with
        | none => simp [hu, hv] at hL
        | some v₁ =>
          simp only [hu, hv] at hL
          exact Or.inl ⟨u₁, v₁, eq_embedLeft_of_projLeft? hu, eq_embedLeft_of_projLeft? hv, hL⟩
    · cases hu : projRight? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) u with
      | none => simp [hu] at hR
      | some u₂ =>
        cases hv : projRight? (K := K) (k₁ := M₁.k) (k₂ := M₂.k) v with
        | none => simp [hu, hv] at hR
        | some v₂ =>
          simp only [hu, hv] at hR
          exact Or.inr ⟨u₂, v₂, eq_embedRight_of_projRight? hu, eq_embedRight_of_projRight? hv, hR⟩
  · rintro (⟨u₁, v₁, rfl, rfl, hL⟩ | ⟨u₂, v₂, rfl, rfl, hR⟩)
    · exact Or.inl (by simp [projLeft?_embedLeft, hL])
    · exact Or.inr (by simp [projRight?_embedRight, hR])

theorem hcomp_edge_embedLeft {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) {u₁ v₁ : Node I K M₁.k}
    (h : M₁.edge u₁ v₁ = true) :
    (hcomp M₁ M₂).edge (embedLeft u₁) (embedLeft v₁) = true :=
  (hcomp_edge_iff M₁ M₂ _ _).mpr (Or.inl ⟨u₁, v₁, rfl, rfl, h⟩)

theorem hcomp_edge_embedRight {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) {u₂ v₂ : Node K O M₂.k}
    (h : M₂.edge u₂ v₂ = true) :
    (hcomp M₁ M₂).edge (embedRight u₂) (embedRight v₂) = true :=
  (hcomp_edge_iff M₁ M₂ _ _).mpr (Or.inr ⟨u₂, v₂, rfl, rfl, h⟩)

/-! ### Symmetric Monoidal Tensor of Open Parity Systems (`tensorSys`) -/

def tensorInl {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} :
    Node I₁ O₁ k₁ → Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂)
  | .inp i => .inp ((inlPort I₁ I₂).fn i)
  | .mid x => .mid ⟨x.val, by omega⟩
  | .out o => .out ((inlPort O₁ O₂).fn o)

def tensorInr {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} :
    Node I₂ O₂ k₂ → Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂)
  | .inp i => .inp ((inrPort I₁ I₂).fn i)
  | .mid y => .mid ⟨k₁ + y.val, by omega⟩
  | .out o => .out ((inrPort O₁ O₂).fn o)

def tensorProjL? {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} :
    Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂) → Option (Node I₁ O₁ k₁)
  | .inp p => if h : p.val < I₁.n then some (.inp ⟨p.val, h⟩) else none
  | .mid x => if h : x.val < k₁ then some (.mid ⟨x.val, h⟩) else none
  | .out q => if h : q.val < O₁.n then some (.out ⟨q.val, h⟩) else none

def tensorProjR? {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} :
    Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂) → Option (Node I₂ O₂ k₂)
  | .inp p =>
    if _ : p.val < I₁.n then none
    else some (.inp ⟨p.val - I₁.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩)
  | .mid x =>
    if _ : x.val < k₁ then none
    else some (.mid ⟨x.val - k₁, by omega⟩)
  | .out q =>
    if _ : q.val < O₁.n then none
    else some (.out ⟨q.val - O₁.n, by have := q.isLt; simp only [tensorObj] at this; omega⟩)

theorem tensorProjL?_inl {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} (u : Node I₁ O₁ k₁) :
    tensorProjL? (I₂ := I₂) (O₂ := O₂) (k₂ := k₂) (tensorInl u) = some u := by
  cases u with
  | inp i => simp [tensorInl, inlPort, tensorProjL?, i.isLt]
  | mid x => simp [tensorInl, tensorProjL?, x.isLt]
  | out o => simp [tensorInl, inlPort, tensorProjL?, o.isLt]

theorem tensorProjR?_inr {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} (v : Node I₂ O₂ k₂) :
    tensorProjR? (I₁ := I₁) (O₁ := O₁) (k₁ := k₁) (tensorInr v) = some v := by
  cases v with
  | inp i =>
    have h : ¬ (I₁.n + i.val < I₁.n) := by omega
    simp [tensorInr, inrPort, tensorProjR?, h]
  | mid y =>
    have h : ¬ (k₁ + y.val < k₁) := by omega
    simp [tensorInr, tensorProjR?, h]
  | out o =>
    have h : ¬ (O₁.n + o.val < O₁.n) := by omega
    simp [tensorInr, inrPort, tensorProjR?, h]

theorem eq_tensorInl_of_projL? {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat}
    {u : Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂)} {u₁ : Node I₁ O₁ k₁}
    (h : tensorProjL? u = some u₁) : u = tensorInl u₁ := by
  cases u with
  | inp p =>
    simp only [tensorProjL?] at h; split at h
    · cases h; rfl
    · cases h
  | mid x =>
    simp only [tensorProjL?] at h; split at h
    · cases h; rfl
    · cases h
  | out q =>
    simp only [tensorProjL?] at h; split at h
    · cases h; rfl
    · cases h

theorem eq_tensorInr_of_projR? {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat}
    {u : Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂)} {u₂ : Node I₂ O₂ k₂}
    (h : tensorProjR? u = some u₂) : u = tensorInr u₂ := by
  cases u with
  | inp p =>
    simp only [tensorProjR?] at h; split at h
    · cases h
    · cases h; simp only [tensorInr, inrPort, Node.inp.injEq, Fin.ext_iff]; omega
  | mid x =>
    simp only [tensorProjR?] at h; split at h
    · cases h
    · cases h; simp only [tensorInr, Node.mid.injEq, Fin.ext_iff]; omega
  | out q =>
    simp only [tensorProjR?] at h; split at h
    · cases h
    · cases h; simp only [tensorInr, inrPort, Node.out.injEq, Fin.ext_iff]; omega

/-- Symmetric monoidal tensor (parallel composition) of two open parity systems. -/
@[reducible] def tensorSys {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) :
    OpenParitySys (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) where
  k := M₁.k + M₂.k
  intPrio := fun x =>
    if h : x.val < M₁.k then M₁.intPrio ⟨x.val, h⟩
    else M₂.intPrio ⟨x.val - M₁.k, by omega⟩
  intOwner := fun x =>
    if h : x.val < M₁.k then M₁.intOwner ⟨x.val, h⟩
    else M₂.intOwner ⟨x.val - M₁.k, by omega⟩
  edge := fun u v =>
    (match tensorProjL? (k₁ := M₁.k) (k₂ := M₂.k) u,
           tensorProjL? (k₁ := M₁.k) (k₂ := M₂.k) v with
     | some u₁, some v₁ => M₁.edge u₁ v₁
     | _, _ => false) ||
    (match tensorProjR? (k₁ := M₁.k) (k₂ := M₂.k) u,
           tensorProjR? (k₁ := M₁.k) (k₂ := M₂.k) v with
     | some u₂, some v₂ => M₂.edge u₂ v₂
     | _, _ => false)

infixl:65 " ⊗ₛ " => tensorSys

theorem tensorSys_prio_inl {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) (u : Node I₁ O₁ M₁.k) :
    (M₁ ⊗ₛ M₂).prio (tensorInl u) = M₁.prio u := by
  cases u with
  | inp i => exact (inlPort I₁ I₂).pres_prio i
  | mid x => simp [OpenParitySys.prio, tensorInl, x.isLt]
  | out o => exact (inlPort O₁ O₂).pres_prio o

theorem tensorSys_owner_inl {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) (u : Node I₁ O₁ M₁.k) :
    (M₁ ⊗ₛ M₂).owner (tensorInl u) = M₁.owner u := by
  cases u with
  | inp i => exact (inlPort I₁ I₂).pres_owner i
  | mid x => simp [OpenParitySys.owner, tensorInl, x.isLt]
  | out o => exact (inlPort O₁ O₂).pres_owner o

theorem tensorSys_prio_inr {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) (v : Node I₂ O₂ M₂.k) :
    (M₁ ⊗ₛ M₂).prio (tensorInr v) = M₂.prio v := by
  cases v with
  | inp i => exact (inrPort I₁ I₂).pres_prio i
  | mid y =>
    have h : ¬ (M₁.k + y.val < M₁.k) := by omega
    simp [OpenParitySys.prio, tensorInr, h]
  | out o => exact (inrPort O₁ O₂).pres_prio o

theorem tensorSys_owner_inr {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) (v : Node I₂ O₂ M₂.k) :
    (M₁ ⊗ₛ M₂).owner (tensorInr v) = M₂.owner v := by
  cases v with
  | inp i => exact (inrPort I₁ I₂).pres_owner i
  | mid y =>
    have h : ¬ (M₁.k + y.val < M₁.k) := by omega
    simp [OpenParitySys.owner, tensorInr, h]
  | out o => exact (inrPort O₁ O₂).pres_owner o

theorem tensorSys_edge_iff {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂)
    (u v : Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (M₁.k + M₂.k)) :
    (M₁ ⊗ₛ M₂).edge u v = true ↔
      (∃ u₁ v₁, u = tensorInl u₁ ∧ v = tensorInl v₁ ∧ M₁.edge u₁ v₁ = true) ∨
      (∃ u₂ v₂, u = tensorInr u₂ ∧ v = tensorInr v₂ ∧ M₂.edge u₂ v₂ = true) := by
  simp only [tensorSys, Bool.or_eq_true]
  constructor
  · rintro (hL | hR)
    · cases hu : tensorProjL? (k₁ := M₁.k) (k₂ := M₂.k) u with
      | none => simp [hu] at hL
      | some u₁ =>
        cases hv : tensorProjL? (k₁ := M₁.k) (k₂ := M₂.k) v with
        | none => simp [hu, hv] at hL
        | some v₁ =>
          simp only [hu, hv] at hL
          exact Or.inl ⟨u₁, v₁, eq_tensorInl_of_projL? hu, eq_tensorInl_of_projL? hv, hL⟩
    · cases hu : tensorProjR? (k₁ := M₁.k) (k₂ := M₂.k) u with
      | none => simp [hu] at hR
      | some u₂ =>
        cases hv : tensorProjR? (k₁ := M₁.k) (k₂ := M₂.k) v with
        | none => simp [hu, hv] at hR
        | some v₂ =>
          simp only [hu, hv] at hR
          exact Or.inr ⟨u₂, v₂, eq_tensorInr_of_projR? hu, eq_tensorInr_of_projR? hv, hR⟩
  · rintro (⟨u₁, v₁, rfl, rfl, hL⟩ | ⟨u₂, v₂, rfl, rfl, hR⟩)
    · exact Or.inl (by simp [tensorProjL?_inl, hL])
    · exact Or.inr (by simp [tensorProjR?_inr, hR])

/-! ## 3. Square 2-Cells (`SimSquare`) and Double-Category Laws -/

/-- A 2-cell (lax simulation square) in `OpenFix`:
```
  I₁ --M₁--> O₁
  | f_in     | f_out
  v    α     v
  I₂ --M₂--> O₂
```
commuting with vertical boundary maps, preserving priorities and owners, and mapping
every transition of `M₁` to either a stutter (`map u = map v`) or a transition of `M₂`. -/
@[ext]
structure SimSquare {I₁ I₂ O₁ O₂ : PortSig}
    (f_in : PortHom I₁ I₂) (f_out : PortHom O₁ O₂)
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) where
  map : Node I₁ O₁ M₁.k → Node I₂ O₂ M₂.k
  map_inp : ∀ i, map (.inp i) = .inp (f_in.fn i)
  map_out : ∀ o, map (.out o) = .out (f_out.fn o)
  pres_prio : ∀ u, M₂.prio (map u) = M₁.prio u
  pres_owner : ∀ u, M₂.owner (map u) = M₁.owner u
  pres_edge : ∀ u v, M₁.edge u v = true → map u = map v ∨ M₂.edge (map u) (map v) = true

/-- Vertical identity 2-cell on a proarrow `M`. -/
def idV2 {I O : PortSig} (M : OpenParitySys I O) : SimSquare (idV I) (idV O) M M where
  map := id
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun _ => rfl
  pres_owner := fun _ => rfl
  pres_edge := fun _ _ h => Or.inr h

/-- Vertical composition of 2-cells (`α` on top of `γ`). -/
def vcomp2 {I₁ I₂ I₃ O₁ O₂ O₃ : PortSig}
    {f_in : PortHom I₁ I₂} {g_in : PortHom I₂ I₃}
    {f_out : PortHom O₁ O₂} {g_out : PortHom O₂ O₃}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂} {M₃ : OpenParitySys I₃ O₃}
    (α : SimSquare f_in f_out M₁ M₂) (γ : SimSquare g_in g_out M₂ M₃) :
    SimSquare (compV f_in g_in) (compV f_out g_out) M₁ M₃ where
  map := fun u => γ.map (α.map u)
  map_inp := fun i => by rw [α.map_inp, γ.map_inp]; rfl
  map_out := fun o => by rw [α.map_out, γ.map_out]; rfl
  pres_prio := fun u => (γ.pres_prio (α.map u)).trans (α.pres_prio u)
  pres_owner := fun u => (γ.pres_owner (α.map u)).trans (α.pres_owner u)
  pres_edge := fun u v h => by
    rcases α.pres_edge u v h with heq | he
    · exact Or.inl (congrArg γ.map heq)
    · exact γ.pres_edge (α.map u) (α.map v) he

theorem vcomp2_idL {I₁ I₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    (α : SimSquare f_in f_out M₁ M₂) :
    vcomp2 (idV2 M₁) α = α := by
  ext u; rfl

theorem vcomp2_idR {I₁ I₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    (α : SimSquare f_in f_out M₁ M₂) :
    vcomp2 α (idV2 M₂) = α := by
  ext u; rfl

theorem vcomp2_assoc {I₁ I₂ I₃ I₄ O₁ O₂ O₃ O₄ : PortSig}
    {f₁ : PortHom I₁ I₂} {f₂ : PortHom I₂ I₃} {f₃ : PortHom I₃ I₄}
    {g₁ : PortHom O₁ O₂} {g₂ : PortHom O₂ O₃} {g₃ : PortHom O₃ O₄}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    {M₃ : OpenParitySys I₃ O₃} {M₄ : OpenParitySys I₄ O₄}
    (α : SimSquare f₁ g₁ M₁ M₂) (β : SimSquare f₂ g₂ M₂ M₃) (γ : SimSquare f₃ g₃ M₃ M₄) :
    vcomp2 (vcomp2 α β) γ = vcomp2 α (vcomp2 β γ) := by
  ext u; rfl

/-- Horizontal identity 2-cell lifting a vertical morphism `f : I → J` to `hid I ⇒ hid J`. -/
def idH2 {I J : PortSig} (f : PortHom I J) : SimSquare f f (hid I) (hid J) where
  map := fun u =>
    match u with
    | .inp i => .inp (f.fn i)
    | .mid x => Fin.elim0 x
    | .out o => .out (f.fn o)
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp i => exact f.pres_prio i
    | mid x => exact Fin.elim0 x
    | out o => exact f.pres_prio o
  pres_owner := fun u => by
    cases u with
    | inp i => exact f.pres_owner i
    | mid x => exact Fin.elim0 x
    | out o => exact f.pres_owner o
  pres_edge := fun u v h => by
    cases u <;> cases v <;> simp [hid] at h ⊢
    · exact congrArg f.fn h

theorem idH2_idV (I : PortSig) : idH2 (idV I) = idV2 (hid I) := by
  ext u
  cases u with
  | inp i => rfl
  | mid x => exact Fin.elim0 x
  | out o => rfl

theorem idH2_compV {I J K : PortSig} (f : PortHom I J) (g : PortHom J K) :
    vcomp2 (idH2 f) (idH2 g) = idH2 (compV f g) := by
  ext u
  cases u with
  | inp i => rfl
  | mid x => exact Fin.elim0 x
  | out o => rfl

/-! ### Horizontal Composition of 2-Cells (`hcomp2`) and Middle-Four Interchange -/

/-- Underlying node map of horizontal 2-cell composition `hcomp2 α β`. -/
def hcomp2Map {I₁ I₂ K₁ K₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_mid : PortHom K₁ K₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ K₁} {N₁ : OpenParitySys I₂ K₂}
    {M₂ : OpenParitySys K₁ O₁} {N₂ : OpenParitySys K₂ O₂}
    (α : SimSquare f_in f_mid M₁ N₁) (β : SimSquare f_mid f_out M₂ N₂) :
    Node I₁ O₁ (M₁.k + K₁.n + M₂.k) → Node I₂ O₂ (N₁.k + K₂.n + N₂.k)
  | .inp i => .inp (f_in.fn i)
  | .mid x =>
    if h₁ : x.val < M₁.k then
      embedLeft (α.map (.mid ⟨x.val, h₁⟩))
    else if h₂ : x.val < M₁.k + K₁.n then
      .mid ⟨N₁.k + (f_mid.fn ⟨x.val - M₁.k, by omega⟩).val, by omega⟩
    else
      embedRight (β.map (.mid ⟨x.val - (M₁.k + K₁.n), by omega⟩))
  | .out o => .out (f_out.fn o)

theorem hcomp2Map_embedLeft {I₁ I₂ K₁ K₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_mid : PortHom K₁ K₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ K₁} {N₁ : OpenParitySys I₂ K₂}
    {M₂ : OpenParitySys K₁ O₁} {N₂ : OpenParitySys K₂ O₂}
    (α : SimSquare f_in f_mid M₁ N₁) (β : SimSquare f_mid f_out M₂ N₂)
    (u : Node I₁ K₁ M₁.k) :
    hcomp2Map α β (embedLeft u) = embedLeft (α.map u) := by
  cases u with
  | inp i => simp [embedLeft, hcomp2Map, α.map_inp]
  | mid x => simp [embedLeft, hcomp2Map, x.isLt]
  | out j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K₁.n := by omega
    simp [embedLeft, hcomp2Map, h1, h2, α.map_out]

theorem hcomp2Map_embedRight {I₁ I₂ K₁ K₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_mid : PortHom K₁ K₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ K₁} {N₁ : OpenParitySys I₂ K₂}
    {M₂ : OpenParitySys K₁ O₁} {N₂ : OpenParitySys K₂ O₂}
    (α : SimSquare f_in f_mid M₁ N₁) (β : SimSquare f_mid f_out M₂ N₂)
    (v : Node K₁ O₁ M₂.k) :
    hcomp2Map α β (embedRight v) = embedRight (β.map v) := by
  cases v with
  | inp j =>
    have h1 : ¬ (M₁.k + j.val < M₁.k) := by omega
    have h2 : M₁.k + j.val < M₁.k + K₁.n := by omega
    simp [embedRight, hcomp2Map, h1, h2, β.map_inp]
  | mid y =>
    have h1 : ¬ (M₁.k + K₁.n + y.val < M₁.k) := by omega
    have h2 : ¬ (M₁.k + K₁.n + y.val < M₁.k + K₁.n) := by omega
    simp [embedRight, hcomp2Map, h1, h2]
  | out o => simp [embedRight, hcomp2Map, β.map_out]

/-- Horizontal composition of 2-cells `α` and `β` sharing vertical middle map `f_mid`. -/
def hcomp2 {I₁ I₂ K₁ K₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_mid : PortHom K₁ K₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ K₁} {N₁ : OpenParitySys I₂ K₂}
    {M₂ : OpenParitySys K₁ O₁} {N₂ : OpenParitySys K₂ O₂}
    (α : SimSquare f_in f_mid M₁ N₁) (β : SimSquare f_mid f_out M₂ N₂) :
    SimSquare f_in f_out (hcomp M₁ M₂) (hcomp N₁ N₂) where
  map := hcomp2Map α β
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp i => exact f_in.pres_prio i
    | out o => exact f_out.pres_prio o
    | mid x =>
      have hxlt : x.val < M₁.k + K₁.n + M₂.k := x.isLt
      by_cases h1 : x.val < M₁.k
      · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.mid ⟨x.val, h1⟩) := rfl
        rw [hx, hcomp2Map_embedLeft, hcomp_prio_embedLeft, hcomp_prio_embedLeft, α.pres_prio]
      · by_cases h2 : x.val < M₁.k + K₁.n
        · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
              (.out ⟨x.val - M₁.k, by omega⟩) := by
            simp only [embedLeft, Node.mid.injEq, Fin.ext_iff]; omega
          rw [hx, hcomp2Map_embedLeft, hcomp_prio_embedLeft, hcomp_prio_embedLeft, α.pres_prio]
        · have hx : Node.mid x = embedRight (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
              (.mid ⟨x.val - (M₁.k + K₁.n), by omega⟩) := by
            simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
          rw [hx, hcomp2Map_embedRight, hcomp_prio_embedRight, hcomp_prio_embedRight, β.pres_prio]
  pres_owner := fun u => by
    cases u with
    | inp i => exact f_in.pres_owner i
    | out o => exact f_out.pres_owner o
    | mid x =>
      have hxlt : x.val < M₁.k + K₁.n + M₂.k := x.isLt
      by_cases h1 : x.val < M₁.k
      · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.mid ⟨x.val, h1⟩) := rfl
        rw [hx, hcomp2Map_embedLeft, hcomp_owner_embedLeft, hcomp_owner_embedLeft, α.pres_owner]
      · by_cases h2 : x.val < M₁.k + K₁.n
        · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
              (.out ⟨x.val - M₁.k, by omega⟩) := by
            simp only [embedLeft, Node.mid.injEq, Fin.ext_iff]; omega
          rw [hx, hcomp2Map_embedLeft, hcomp_owner_embedLeft, hcomp_owner_embedLeft, α.pres_owner]
        · have hx : Node.mid x = embedRight (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
              (.mid ⟨x.val - (M₁.k + K₁.n), by omega⟩) := by
            simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
          rw [hx, hcomp2Map_embedRight, hcomp_owner_embedRight, hcomp_owner_embedRight, β.pres_owner]
  pres_edge := fun u v h => by
    rcases (hcomp_edge_iff M₁ M₂ u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
    · rw [hcomp2Map_embedLeft, hcomp2Map_embedLeft]
      rcases α.pres_edge u₁ v₁ h1 with heq | he
      · exact Or.inl (congrArg embedLeft heq)
      · exact Or.inr (hcomp_edge_embedLeft N₁ N₂ he)
    · rw [hcomp2Map_embedRight, hcomp2Map_embedRight]
      rcases β.pres_edge u₂ v₂ h2 with heq | he
      · exact Or.inl (congrArg embedRight heq)
      · exact Or.inr (hcomp_edge_embedRight N₁ N₂ he)

theorem hcomp2_idV2 {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) :
    hcomp2 (idV2 M₁) (idV2 M₂) = idV2 (hcomp M₁ M₂) := by
  ext u
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    have hxlt : x.val < M₁.k + K.n + M₂.k := x.isLt
    simp only [hcomp2, hcomp2Map, idV2, idV, id]
    by_cases h1 : x.val < M₁.k
    · simp only [h1, ↓reduceDIte, embedLeft]
    · by_cases h2 : x.val < M₁.k + K.n
      · simp only [h1, h2, ↓reduceDIte, Node.mid.injEq, Fin.ext_iff]; omega
      · simp only [h1, h2, ↓reduceDIte, embedRight, Node.mid.injEq, Fin.ext_iff]; omega

/-- **The 2-Dimensional Middle-Four Interchange Law** for the double category `OpenFix`:
horizontal composition of 2-cells strictly distributes over vertical composition. -/
theorem middle_four_interchange
    {I₁ I₂ I₃ K₁ K₂ K₃ O₁ O₂ O₃ : PortSig}
    {f_in : PortHom I₁ I₂} {g_in : PortHom I₂ I₃}
    {f_mid : PortHom K₁ K₂} {g_mid : PortHom K₂ K₃}
    {f_out : PortHom O₁ O₂} {g_out : PortHom O₂ O₃}
    {M₁ : OpenParitySys I₁ K₁} {N₁ : OpenParitySys I₂ K₂} {P₁ : OpenParitySys I₃ K₃}
    {M₂ : OpenParitySys K₁ O₁} {N₂ : OpenParitySys K₂ O₂} {P₂ : OpenParitySys K₃ O₃}
    (α : SimSquare f_in f_mid M₁ N₁) (β : SimSquare f_mid f_out M₂ N₂)
    (γ : SimSquare g_in g_mid N₁ P₁) (δ : SimSquare g_mid g_out N₂ P₂) :
    vcomp2 (hcomp2 α β) (hcomp2 γ δ) = hcomp2 (vcomp2 α γ) (vcomp2 β δ) := by
  ext u
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    have hxlt : x.val < M₁.k + K₁.n + M₂.k := x.isLt
    by_cases h1 : x.val < M₁.k
    · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
          (.mid ⟨x.val, h1⟩) := rfl
      simp only [vcomp2, hcomp2]
      rw [hx, hcomp2Map_embedLeft, hcomp2Map_embedLeft, hcomp2Map_embedLeft]
    · by_cases h2 : x.val < M₁.k + K₁.n
      · have hx : Node.mid x = embedLeft (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.out ⟨x.val - M₁.k, by omega⟩) := by
          simp only [embedLeft, Node.mid.injEq, Fin.ext_iff]; omega
        simp only [vcomp2, hcomp2]
        rw [hx, hcomp2Map_embedLeft, hcomp2Map_embedLeft, hcomp2Map_embedLeft]
      · have hx : Node.mid x = embedRight (I := I₁) (K := K₁) (O := O₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.mid ⟨x.val - (M₁.k + K₁.n), by omega⟩) := by
          simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
        simp only [vcomp2, hcomp2]
        rw [hx, hcomp2Map_embedRight, hcomp2Map_embedRight, hcomp2Map_embedRight]

/-! ### Canonical Associators, Unitors, and Monoidal 2-Cell Structure -/

def assocLMap {I K L O : PortSig} {k₁ k₂ k₃ : Nat} :
    Node I O ((k₁ + K.n + k₂) + L.n + k₃) → Node I O (k₁ + K.n + (k₂ + L.n + k₃))
  | .inp i => .inp i
  | .mid x => .mid ⟨x.val, by omega⟩
  | .out o => .out o

def assocRMap {I K L O : PortSig} {k₁ k₂ k₃ : Nat} :
    Node I O (k₁ + K.n + (k₂ + L.n + k₃)) → Node I O ((k₁ + K.n + k₂) + L.n + k₃)
  | .inp i => .inp i
  | .mid x => .mid ⟨x.val, by omega⟩
  | .out o => .out o

/-- Left-to-right horizontal associator `(M₁ ∘ M₂) ∘ M₃ ⇒ M₁ ∘ (M₂ ∘ M₃)`.
Since both composites index internal states identically as `[M₁ | K | M₂ | L | M₃]`,
this is a canonical bijection of nodes. -/
def assocL {I K L O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K L) (M₃ : OpenParitySys L O) :
    SimSquare (idV I) (idV O) (hcomp (hcomp M₁ M₂) M₃) (hcomp M₁ (hcomp M₂ M₃)) where
  map := assocLMap (K := K) (L := L)
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      have hxlt : x.val < M₁.k + K.n + M₂.k + L.n + M₃.k := x.isLt
      simp only [hcomp, OpenParitySys.prio, assocLMap]
      by_cases h1 : x.val < M₁.k
      · have h12 : x.val < M₁.k + K.n + M₂.k := by omega
        simp [h1, h12]
      · by_cases h2 : x.val < M₁.k + K.n
        · have h12 : x.val < M₁.k + K.n + M₂.k := by omega
          simp [h1, h2, h12]
        · by_cases h3 : x.val < M₁.k + K.n + M₂.k
          · have h4 : x.val - (M₁.k + K.n) < M₂.k := by omega
            simp [h1, h2, h3, h4]
          · by_cases h5 : x.val < M₁.k + K.n + M₂.k + L.n
            · have h4 : ¬ (x.val - (M₁.k + K.n) < M₂.k) := by omega
              have h6 : x.val - (M₁.k + K.n) < M₂.k + L.n := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            · have h4 : ¬ (x.val - (M₁.k + K.n) < M₂.k) := by omega
              have h6 : ¬ (x.val - (M₁.k + K.n) < M₂.k + L.n) := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
  pres_owner := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      have hxlt : x.val < M₁.k + K.n + M₂.k + L.n + M₃.k := x.isLt
      simp only [hcomp, OpenParitySys.owner, assocLMap]
      by_cases h1 : x.val < M₁.k
      · have h12 : x.val < M₁.k + K.n + M₂.k := by omega
        simp [h1, h12]
      · by_cases h2 : x.val < M₁.k + K.n
        · have h12 : x.val < M₁.k + K.n + M₂.k := by omega
          simp [h1, h2, h12]
        · by_cases h3 : x.val < M₁.k + K.n + M₂.k
          · have h4 : x.val - (M₁.k + K.n) < M₂.k := by omega
            simp [h1, h2, h3, h4]
          · by_cases h5 : x.val < M₁.k + K.n + M₂.k + L.n
            · have h4 : ¬ (x.val - (M₁.k + K.n) < M₂.k) := by omega
              have h6 : x.val - (M₁.k + K.n) < M₂.k + L.n := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            · have h4 : ¬ (x.val - (M₁.k + K.n) < M₂.k) := by omega
              have h6 : ¬ (x.val - (M₁.k + K.n) < M₂.k + L.n) := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
  pres_edge := fun u v h => by
    right
    rcases (hcomp_edge_iff (hcomp M₁ M₂) M₃ u v).mp h with
      ⟨u₁₂, v₁₂, rfl, rfl, h12⟩ | ⟨u₃, v₃, rfl, rfl, h3⟩
    · rcases (hcomp_edge_iff M₁ M₂ u₁₂ v₁₂).mp h12 with
        ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
      · have hcast (w : Node I K M₁.k) :
            assocLMap (K := K) (L := L)
              (embedLeft (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k)
                (embedLeft (I := I) (K := K) (O := L) (k₁ := M₁.k) (k₂ := M₂.k) w)) =
            embedLeft (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k) w := by
          cases w <;> rfl
        rw [hcast u₁, hcast v₁]
        exact hcomp_edge_embedLeft M₁ (hcomp M₂ M₃) h1
      · have hcast (w : Node K L M₂.k) :
            assocLMap (K := K) (L := L)
              (embedLeft (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k)
                (embedRight (I := I) (K := K) (O := L) (k₁ := M₁.k) (k₂ := M₂.k) w)) =
            embedRight (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k)
              (embedLeft (I := K) (K := L) (O := O) (k₁ := M₂.k) (k₂ := M₃.k) w) := by
          cases w <;> simp [assocLMap, embedLeft, embedRight, Fin.ext_iff] <;> omega
        rw [hcast u₂, hcast v₂]
        exact hcomp_edge_embedRight M₁ (hcomp M₂ M₃) (hcomp_edge_embedLeft M₂ M₃ h2)
    · have hcast (w : Node L O M₃.k) :
          assocLMap (K := K) (L := L)
            (embedRight (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k) w) =
          embedRight (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k)
            (embedRight (I := K) (K := L) (O := O) (k₁ := M₂.k) (k₂ := M₃.k) w) := by
        cases w <;> simp [assocLMap, embedRight, Fin.ext_iff] <;> omega
      rw [hcast u₃, hcast v₃]
      exact hcomp_edge_embedRight M₁ (hcomp M₂ M₃) (hcomp_edge_embedRight M₂ M₃ h3)

/-- Right-to-left horizontal associator `M₁ ∘ (M₂ ∘ M₃) ⇒ (M₁ ∘ M₂) ∘ M₃` (strict inverse of `assocL`). -/
def assocR {I K L O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K L) (M₃ : OpenParitySys L O) :
    SimSquare (idV I) (idV O) (hcomp M₁ (hcomp M₂ M₃)) (hcomp (hcomp M₁ M₂) M₃) where
  map := assocRMap (K := K) (L := L)
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    have h := (assocL M₁ M₂ M₃).pres_prio (assocRMap (K := K) (L := L) u)
    cases u <;> simpa [assocL, assocLMap, assocRMap] using h.symm
  pres_owner := fun u => by
    have h := (assocL M₁ M₂ M₃).pres_owner (assocRMap (K := K) (L := L) u)
    cases u <;> simpa [assocL, assocLMap, assocRMap] using h.symm
  pres_edge := fun u v h => by
    right
    rcases (hcomp_edge_iff M₁ (hcomp M₂ M₃) u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂₃, v₂₃, rfl, rfl, h23⟩
    · have hcast (w : Node I K M₁.k) :
          assocRMap (K := K) (L := L)
            (embedLeft (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k) w) =
          embedLeft (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k)
            (embedLeft (I := I) (K := K) (O := L) (k₁ := M₁.k) (k₂ := M₂.k) w) := by
        cases w <;> rfl
      rw [hcast u₁, hcast v₁]
      exact hcomp_edge_embedLeft (hcomp M₁ M₂) M₃ (hcomp_edge_embedLeft M₁ M₂ h1)
    · rcases (hcomp_edge_iff M₂ M₃ u₂₃ v₂₃).mp h23 with
        ⟨u₂, v₂, rfl, rfl, h2⟩ | ⟨u₃, v₃, rfl, rfl, h3⟩
      · have hcast (w : Node K L M₂.k) :
            assocRMap (K := K) (L := L)
              (embedRight (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k)
                (embedLeft (I := K) (K := L) (O := O) (k₁ := M₂.k) (k₂ := M₃.k) w)) =
            embedLeft (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k)
              (embedRight (I := I) (K := K) (O := L) (k₁ := M₁.k) (k₂ := M₂.k) w) := by
          cases w <;> simp [assocRMap, embedLeft, embedRight, Fin.ext_iff] <;> omega
        rw [hcast u₂, hcast v₂]
        exact hcomp_edge_embedLeft (hcomp M₁ M₂) M₃ (hcomp_edge_embedRight M₁ M₂ h2)
      · have hcast (w : Node L O M₃.k) :
            assocRMap (K := K) (L := L)
              (embedRight (I := I) (K := K) (O := O) (k₁ := M₁.k) (k₂ := M₂.k + L.n + M₃.k)
                (embedRight (I := K) (K := L) (O := O) (k₁ := M₂.k) (k₂ := M₃.k) w)) =
            embedRight (I := I) (K := L) (O := O) (k₁ := M₁.k + K.n + M₂.k) (k₂ := M₃.k) w := by
          cases w <;> simp [assocRMap, embedRight, Fin.ext_iff] <;> omega
        rw [hcast u₃, hcast v₃]
        exact hcomp_edge_embedRight (hcomp M₁ M₂) M₃ h3

theorem assocL_assocR {I K L O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K L) (M₃ : OpenParitySys L O) :
    vcomp2 (assocL M₁ M₂ M₃) (assocR M₁ M₂ M₃) = idV2 (hcomp (hcomp M₁ M₂) M₃) := by
  ext u; cases u <;> rfl

theorem assocR_assocL {I K L O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K L) (M₃ : OpenParitySys L O) :
    vcomp2 (assocR M₁ M₂ M₃) (assocL M₁ M₂ M₃) = idV2 (hcomp M₁ (hcomp M₂ M₃)) := by
  ext u; cases u <;> rfl

def leftUnitorMap {I O : PortSig} {k : Nat} : Node I O (0 + I.n + k) → Node I O k
  | .inp i => .inp i
  | .mid x =>
    if h : x.val < I.n then .inp ⟨x.val, h⟩
    else .mid ⟨x.val - I.n, by omega⟩
  | .out o => .out o

def rightUnitorMap {I O : PortSig} {k : Nat} : Node I O (k + O.n + 0) → Node I O k
  | .inp i => .inp i
  | .mid x =>
    if h : x.val < k then .mid ⟨x.val, h⟩
    else .out ⟨x.val - k, by omega⟩
  | .out o => .out o

theorem leftUnitorMap_embedRight {I O : PortSig} {k : Nat} (w : Node I O k) :
    leftUnitorMap (embedRight (I := I) (K := I) (O := O) (k₁ := 0) (k₂ := k) w) = w := by
  cases w with
  | inp i => simp [leftUnitorMap, embedRight, i.isLt]
  | mid y =>
    have hlt : ¬ (0 + I.n + y.val < I.n) := by omega
    simp only [leftUnitorMap, embedRight, hlt, ↓reduceDIte, Node.mid.injEq, Fin.ext_iff]; omega
  | out o => rfl

theorem rightUnitorMap_embedLeft {I O : PortSig} {k : Nat} (w : Node I O k) :
    rightUnitorMap (embedLeft (I := I) (K := O) (O := O) (k₁ := k) (k₂ := 0) w) = w := by
  cases w with
  | inp i => rfl
  | mid y => simp [rightUnitorMap, embedLeft, y.isLt]
  | out o =>
    have hlt : ¬ (k + o.val < k) := by omega
    simp only [rightUnitorMap, embedLeft, hlt, ↓reduceDIte, Node.out.injEq, Fin.ext_iff]; omega

/-- Left unitor `hcomp (hid I) M ⇒ M` collapsing the identity entry wire. -/
def leftUnitor {I O : PortSig} (M : OpenParitySys I O) :
    SimSquare (idV I) (idV O) (hcomp (hid I) M) M where
  map := leftUnitorMap
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      simp only [hcomp, hid, OpenParitySys.prio, leftUnitorMap]
      by_cases h : x.val < I.n
      · simp [h]
      · simp [h]
  pres_owner := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      simp only [hcomp, hid, OpenParitySys.owner, leftUnitorMap]
      by_cases h : x.val < I.n
      · simp [h]
      · simp [h]
  pres_edge := fun u v h => by
    rcases (hcomp_edge_iff (hid I) M u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
    · cases u₁ <;> cases v₁ <;> simp [hid] at h1
      subst h1
      left
      simp [leftUnitorMap, embedLeft, hid, Fin.isLt]
    · right
      rw [leftUnitorMap_embedRight u₂, leftUnitorMap_embedRight v₂]
      exact h2

/-- Right unitor `hcomp M (hid O) ⇒ M` collapsing the identity exit wire. -/
def rightUnitor {I O : PortSig} (M : OpenParitySys I O) :
    SimSquare (idV I) (idV O) (hcomp M (hid O)) M where
  map := rightUnitorMap
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      simp only [hcomp, hid, OpenParitySys.prio, rightUnitorMap]
      by_cases h : x.val < M.k
      · simp [h]
      · have h2 : x.val < M.k + O.n := by have := x.isLt; simp only [hcomp, hid] at this; omega
        simp [h, h2]
  pres_owner := fun u => by
    cases u with
    | inp i => rfl
    | out o => rfl
    | mid x =>
      simp only [hcomp, hid, OpenParitySys.owner, rightUnitorMap]
      by_cases h : x.val < M.k
      · simp [h]
      · have h2 : x.val < M.k + O.n := by have := x.isLt; simp only [hcomp, hid] at this; omega
        simp [h, h2]
  pres_edge := fun u v h => by
    rcases (hcomp_edge_iff M (hid O) u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
    · right
      rw [rightUnitorMap_embedLeft u₁, rightUnitorMap_embedLeft v₁]
      exact h1
    · cases u₂ with
      | inp i =>
        cases v₂ with
        | out j =>
          simp only [hid, decide_eq_true_eq] at h2
          subst h2
          left
          have hlt : ¬ (M.k + i.val < M.k) := by omega
          simp [rightUnitorMap, embedRight, hlt]
        | inp _ => simp [hid] at h2
        | mid x => exact Fin.elim0 x
      | mid x => exact Fin.elim0 x
      | out _ => simp [hid] at h2

theorem leftUnitor_natural {I₁ I₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    (α : SimSquare f_in f_out M₁ M₂) :
    vcomp2 (hcomp2 (idH2 f_in) α) (leftUnitor M₂) = vcomp2 (leftUnitor M₁) α := by
  ext u
  cases u with
  | inp i =>
    simp [vcomp2, hcomp2, hcomp2Map, leftUnitor, leftUnitorMap, α.map_inp]
  | out o =>
    simp [vcomp2, hcomp2, hcomp2Map, leftUnitor, leftUnitorMap, α.map_out]
  | mid x =>
    have hxlt : x.val < 0 + I₁.n + M₁.k := x.isLt
    by_cases h : x.val < I₁.n
    · have hx : Node.mid x = embedRight (I := I₁) (K := I₁) (O := O₁) (k₁ := 0) (k₂ := M₁.k)
          (.inp ⟨x.val, h⟩) := by
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
      simp only [vcomp2, hcomp2, leftUnitor]
      rw [hx, hcomp2Map_embedRight (idH2 f_in) α, leftUnitorMap_embedRight, leftUnitorMap_embedRight]
    · have hx : Node.mid x = embedRight (I := I₁) (K := I₁) (O := O₁) (k₁ := 0) (k₂ := M₁.k)
          (.mid ⟨x.val - I₁.n, by omega⟩) := by
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
      simp only [vcomp2, hcomp2, leftUnitor]
      rw [hx, hcomp2Map_embedRight (idH2 f_in) α, leftUnitorMap_embedRight, leftUnitorMap_embedRight]

theorem rightUnitor_natural {I₁ I₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {f_out : PortHom O₁ O₂}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    (α : SimSquare f_in f_out M₁ M₂) :
    vcomp2 (hcomp2 α (idH2 f_out)) (rightUnitor M₂) = vcomp2 (rightUnitor M₁) α := by
  ext u
  cases u with
  | inp i =>
    simp [vcomp2, hcomp2, hcomp2Map, rightUnitor, rightUnitorMap, α.map_inp]
  | out o =>
    simp [vcomp2, hcomp2, hcomp2Map, rightUnitor, rightUnitorMap, α.map_out]
  | mid x =>
    have hxlt : x.val < M₁.k + O₁.n + 0 := x.isLt
    by_cases h : x.val < M₁.k
    · have hx : Node.mid x = embedLeft (I := I₁) (K := O₁) (O := O₁) (k₁ := M₁.k) (k₂ := 0)
          (.mid ⟨x.val, h⟩) := rfl
      simp only [vcomp2, hcomp2, rightUnitor]
      rw [hx, hcomp2Map_embedLeft α (idH2 f_out), rightUnitorMap_embedLeft, rightUnitorMap_embedLeft]
    · have hx : Node.mid x = embedLeft (I := I₁) (K := O₁) (O := O₁) (k₁ := M₁.k) (k₂ := 0)
          (.out ⟨x.val - M₁.k, by omega⟩) := by
        simp only [embedLeft, Node.mid.injEq, Fin.ext_iff]; omega
      simp only [vcomp2, hcomp2, rightUnitor]
      rw [hx, hcomp2Map_embedLeft α (idH2 f_out), rightUnitorMap_embedLeft, rightUnitorMap_embedLeft]

/-- Symmetric monoidal tensor on 2-cells (`α ⊗₂ β`). -/
def tensorSqMap {I₁ I₂ J₁ J₂ O₁ O₂ P₁ P₂ : PortSig}
    {f₁ : PortHom I₁ I₂} {g₁ : PortHom J₁ J₂}
    {f₂ : PortHom O₁ O₂} {g₂ : PortHom P₁ P₂}
    {M₁ : OpenParitySys I₁ O₁} {N₁ : OpenParitySys I₂ O₂}
    {M₂ : OpenParitySys J₁ P₁} {N₂ : OpenParitySys J₂ P₂}
    (α : SimSquare f₁ f₂ M₁ N₁) (β : SimSquare g₁ g₂ M₂ N₂) :
    Node (I₁ ⊕ₚ J₁) (O₁ ⊕ₚ P₁) (M₁.k + M₂.k) → Node (I₂ ⊕ₚ J₂) (O₂ ⊕ₚ P₂) (N₁.k + N₂.k)
  | .inp p => .inp ((tensorHom f₁ g₁).fn p)
  | .mid x =>
    if h : x.val < M₁.k then tensorInl (α.map (.mid ⟨x.val, h⟩))
    else tensorInr (β.map (.mid ⟨x.val - M₁.k, by omega⟩))
  | .out q => .out ((tensorHom f₂ g₂).fn q)

theorem tensorSqMap_inl {I₁ I₂ J₁ J₂ O₁ O₂ P₁ P₂ : PortSig}
    {f₁ : PortHom I₁ I₂} {g₁ : PortHom J₁ J₂}
    {f₂ : PortHom O₁ O₂} {g₂ : PortHom P₁ P₂}
    {M₁ : OpenParitySys I₁ O₁} {N₁ : OpenParitySys I₂ O₂}
    {M₂ : OpenParitySys J₁ P₁} {N₂ : OpenParitySys J₂ P₂}
    (α : SimSquare f₁ f₂ M₁ N₁) (β : SimSquare g₁ g₂ M₂ N₂)
    (u : Node I₁ O₁ M₁.k) :
    tensorSqMap α β (tensorInl u) = tensorInl (α.map u) := by
  cases u with
  | inp i => simp [tensorInl, tensorSqMap, tensorHom, inlPort, i.isLt, α.map_inp]
  | mid x => simp [tensorInl, tensorSqMap, x.isLt]
  | out o => simp [tensorInl, tensorSqMap, tensorHom, inlPort, o.isLt, α.map_out]

theorem tensorSqMap_inr {I₁ I₂ J₁ J₂ O₁ O₂ P₁ P₂ : PortSig}
    {f₁ : PortHom I₁ I₂} {g₁ : PortHom J₁ J₂}
    {f₂ : PortHom O₁ O₂} {g₂ : PortHom P₁ P₂}
    {M₁ : OpenParitySys I₁ O₁} {N₁ : OpenParitySys I₂ O₂}
    {M₂ : OpenParitySys J₁ P₁} {N₂ : OpenParitySys J₂ P₂}
    (α : SimSquare f₁ f₂ M₁ N₁) (β : SimSquare g₁ g₂ M₂ N₂)
    (v : Node J₁ P₁ M₂.k) :
    tensorSqMap α β (tensorInr v) = tensorInr (β.map v) := by
  cases v with
  | inp i =>
    have h : ¬ (I₁.n + i.val < I₁.n) := by omega
    simp [tensorInr, tensorSqMap, tensorHom, inrPort, h, β.map_inp]
  | mid y =>
    have h : ¬ (M₁.k + y.val < M₁.k) := by omega
    simp [tensorInr, tensorSqMap, h]
  | out o =>
    have h : ¬ (O₁.n + o.val < O₁.n) := by omega
    simp [tensorInr, tensorSqMap, tensorHom, inrPort, h, β.map_out]

def tensorSq {I₁ I₂ J₁ J₂ O₁ O₂ P₁ P₂ : PortSig}
    {f₁ : PortHom I₁ I₂} {g₁ : PortHom J₁ J₂}
    {f₂ : PortHom O₁ O₂} {g₂ : PortHom P₁ P₂}
    {M₁ : OpenParitySys I₁ O₁} {N₁ : OpenParitySys I₂ O₂}
    {M₂ : OpenParitySys J₁ P₁} {N₂ : OpenParitySys J₂ P₂}
    (α : SimSquare f₁ f₂ M₁ N₁) (β : SimSquare g₁ g₂ M₂ N₂) :
    SimSquare (tensorHom f₁ g₁) (tensorHom f₂ g₂) (M₁ ⊗ₛ M₂) (N₁ ⊗ₛ N₂) where
  map := tensorSqMap α β
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp p => exact (tensorHom f₁ g₁).pres_prio p
    | out q => exact (tensorHom f₂ g₂).pres_prio q
    | mid x =>
      have hxlt : x.val < M₁.k + M₂.k := x.isLt
      by_cases h : x.val < M₁.k
      · have hx : Node.mid x = tensorInl (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k) (.mid ⟨x.val, h⟩) := rfl
        rw [hx, tensorSqMap_inl, tensorSys_prio_inl, tensorSys_prio_inl, α.pres_prio]
      · have hx : Node.mid x = tensorInr (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.mid ⟨x.val - M₁.k, by omega⟩) := by
          simp only [tensorInr, Node.mid.injEq, Fin.ext_iff]; omega
        rw [hx, tensorSqMap_inr, tensorSys_prio_inr, tensorSys_prio_inr, β.pres_prio]
  pres_owner := fun u => by
    cases u with
    | inp p => exact (tensorHom f₁ g₁).pres_owner p
    | out q => exact (tensorHom f₂ g₂).pres_owner q
    | mid x =>
      have hxlt : x.val < M₁.k + M₂.k := x.isLt
      by_cases h : x.val < M₁.k
      · have hx : Node.mid x = tensorInl (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k) (.mid ⟨x.val, h⟩) := rfl
        rw [hx, tensorSqMap_inl, tensorSys_owner_inl, tensorSys_owner_inl, α.pres_owner]
      · have hx : Node.mid x = tensorInr (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k)
            (.mid ⟨x.val - M₁.k, by omega⟩) := by
          simp only [tensorInr, Node.mid.injEq, Fin.ext_iff]; omega
        rw [hx, tensorSqMap_inr, tensorSys_owner_inr, tensorSys_owner_inr, β.pres_owner]
  pres_edge := fun u v h => by
    rcases (tensorSys_edge_iff M₁ M₂ u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
    · rw [tensorSqMap_inl, tensorSqMap_inl]
      rcases α.pres_edge u₁ v₁ h1 with heq | he
      · exact Or.inl (congrArg tensorInl heq)
      · exact Or.inr ((tensorSys_edge_iff N₁ N₂ _ _).mpr (Or.inl ⟨_, _, rfl, rfl, he⟩))
    · rw [tensorSqMap_inr, tensorSqMap_inr]
      rcases β.pres_edge u₂ v₂ h2 with heq | he
      · exact Or.inl (congrArg tensorInr heq)
      · exact Or.inr ((tensorSys_edge_iff N₁ N₂ _ _).mpr (Or.inr ⟨_, _, rfl, rfl, he⟩))

theorem tensorSq_vcomp2 {I₁ I₂ I₃ J₁ J₂ J₃ O₁ O₂ O₃ P₁ P₂ P₃ : PortSig}
    {f₁ : PortHom I₁ I₂} {f₂ : PortHom I₂ I₃} {g₁ : PortHom J₁ J₂} {g₂ : PortHom J₂ J₃}
    {h₁ : PortHom O₁ O₂} {h₂ : PortHom O₂ O₃} {l₁ : PortHom P₁ P₂} {l₂ : PortHom P₂ P₃}
    {M₁ : OpenParitySys I₁ O₁} {N₁ : OpenParitySys I₂ O₂} {Q₁ : OpenParitySys I₃ O₃}
    {M₂ : OpenParitySys J₁ P₁} {N₂ : OpenParitySys J₂ P₂} {Q₂ : OpenParitySys J₃ P₃}
    (α : SimSquare f₁ h₁ M₁ N₁) (β : SimSquare g₁ l₁ M₂ N₂)
    (γ : SimSquare f₂ h₂ N₁ Q₁) (δ : SimSquare g₂ l₂ N₂ Q₂)
    (u : Node (I₁ ⊕ₚ J₁) (O₁ ⊕ₚ P₁) (M₁ ⊗ₛ M₂).k) :
    (vcomp2 (tensorSq α β) (tensorSq γ δ)).map u =
      (tensorSq (vcomp2 α γ) (vcomp2 β δ)).map u := by
  cases u with
  | inp p =>
    simp only [vcomp2, tensorSq, tensorSqMap]
    have := congrArg (fun h => h.fn p) (tensorHom_comp f₁ f₂ g₁ g₂)
    exact congrArg Node.inp this
  | out q =>
    simp only [vcomp2, tensorSq, tensorSqMap]
    have := congrArg (fun h => h.fn q) (tensorHom_comp h₁ h₂ l₁ l₂)
    exact congrArg Node.out this
  | mid x =>
    have hxlt : x.val < M₁.k + M₂.k := x.isLt
    by_cases hx : x.val < M₁.k
    · have hnode : Node.mid x = tensorInl (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k) (.mid ⟨x.val, hx⟩) := rfl
      simp only [vcomp2, tensorSq]
      rw [hnode, tensorSqMap_inl, tensorSqMap_inl, tensorSqMap_inl]
    · have hnode : Node.mid x = tensorInr (I₁ := I₁) (I₂ := J₁) (O₁ := O₁) (O₂ := P₁) (k₁ := M₁.k) (k₂ := M₂.k)
          (.mid ⟨x.val - M₁.k, by omega⟩) := by
        simp only [tensorInr, Node.mid.injEq, Fin.ext_iff]; omega
      simp only [vcomp2, tensorSq]
      rw [hnode, tensorSqMap_inr, tensorSqMap_inr, tensorSqMap_inr]

def swapSysMap {I₁ I₂ O₁ O₂ : PortSig} {k₁ k₂ : Nat} :
    Node (I₁ ⊕ₚ I₂) (O₁ ⊕ₚ O₂) (k₁ + k₂) → Node (I₂ ⊕ₚ I₁) (O₂ ⊕ₚ O₁) (k₂ + k₁)
  | .inp p => .inp ((swapPort I₁ I₂).fn p)
  | .mid x =>
    if h : x.val < k₁ then .mid ⟨k₂ + x.val, by omega⟩
    else .mid ⟨x.val - k₁, by omega⟩
  | .out q => .out ((swapPort O₁ O₂).fn q)

/-- Symmetric braiding 2-cell `M₁ ⊗ₛ M₂ ⇒ M₂ ⊗ₛ M₁`. -/
def swapSys {I₁ I₂ O₁ O₂ : PortSig}
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) :
    SimSquare (swapPort I₁ I₂) (swapPort O₁ O₂) (M₁ ⊗ₛ M₂) (M₂ ⊗ₛ M₁) where
  map := swapSysMap
  map_inp := fun _ => rfl
  map_out := fun _ => rfl
  pres_prio := fun u => by
    cases u with
    | inp p => exact (swapPort I₁ I₂).pres_prio p
    | out q => exact (swapPort O₁ O₂).pres_prio q
    | mid x =>
      have hxlt : x.val < M₁.k + M₂.k := x.isLt
      by_cases h : x.val < M₁.k
      · have h2 : ¬ (M₂.k + x.val < M₂.k) := by omega
        simp [OpenParitySys.prio, swapSysMap, h, h2]
      · have h2 : x.val - M₁.k < M₂.k := by omega
        simp [OpenParitySys.prio, swapSysMap, h, h2]
  pres_owner := fun u => by
    cases u with
    | inp p => exact (swapPort I₁ I₂).pres_owner p
    | out q => exact (swapPort O₁ O₂).pres_owner q
    | mid x =>
      have hxlt : x.val < M₁.k + M₂.k := x.isLt
      by_cases h : x.val < M₁.k
      · have h2 : ¬ (M₂.k + x.val < M₂.k) := by omega
        simp [OpenParitySys.owner, swapSysMap, h, h2]
      · have h2 : x.val - M₁.k < M₂.k := by omega
        simp [OpenParitySys.owner, swapSysMap, h, h2]
  pres_edge := fun u v h => by
    right
    rcases (tensorSys_edge_iff M₁ M₂ u v).mp h with
      ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
    · have hs (w : Node I₁ O₁ M₁.k) :
          swapSysMap (tensorInl (I₂ := I₂) (O₂ := O₂) (k₂ := M₂.k) w) =
          tensorInr (I₁ := I₂) (O₁ := O₂) (k₁ := M₂.k) w := by
        cases w with
        | inp i => simp [swapSysMap, tensorInl, tensorInr, inlPort, inrPort, swapPort, i.isLt]
        | mid x => simp [swapSysMap, tensorInl, tensorInr, x.isLt]
        | out o => simp [swapSysMap, tensorInl, tensorInr, inlPort, inrPort, swapPort, o.isLt]
      rw [hs u₁, hs v₁]
      exact (tensorSys_edge_iff M₂ M₁ _ _).mpr (Or.inr ⟨u₁, v₁, rfl, rfl, h1⟩)
    · have hs (w : Node I₂ O₂ M₂.k) :
          swapSysMap (tensorInr (I₁ := I₁) (O₁ := O₁) (k₁ := M₁.k) w) =
          tensorInl (I₂ := I₁) (O₂ := O₁) (k₂ := M₁.k) w := by
        cases w with
        | inp i =>
          have hlt : ¬ (I₁.n + i.val < I₁.n) := by omega
          simp [swapSysMap, tensorInl, tensorInr, inlPort, inrPort, swapPort, hlt]
        | mid y =>
          have hlt : ¬ (M₁.k + y.val < M₁.k) := by omega
          simp [swapSysMap, tensorInl, tensorInr, hlt]
        | out o =>
          have hlt : ¬ (O₁.n + o.val < O₁.n) := by omega
          simp [swapSysMap, tensorInl, tensorInr, inlPort, inrPort, swapPort, hlt]
      rw [hs u₂, hs v₂]
      exact (tensorSys_edge_iff M₂ M₁ _ _).mpr (Or.inl ⟨u₂, v₂, rfl, rfl, h2⟩)

/-! ## 4. Interval-Dominated Single-Rank Parity Certificates & Max-Parity Soundness -/

/-- Local interval-dominance progress condition on an edge `u → v` in the winning region `W`:
either the single scalar rank strictly descends (`rank v < rank u`), or the edge ascends
(`rank u ≤ rank v`) to an **even** priority `M.prio v` dominating every vertex of `W` in the
closed rank interval `[rank u, rank v]`. -/
def IntervalStep {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool) (rank : Node I O M.k → Nat)
    (u v : Node I O M.k) : Prop :=
  rank v < rank u ∨
  (rank u ≤ rank v ∧ M.prio v % 2 = 0 ∧
    ∀ w, W w = true → rank u ≤ rank w → rank w ≤ rank v → M.prio w ≤ M.prio v)

/-- A single-rank interval-dominated parity certificate on an open system `M : I ↛ O`.
Non-exit nodes (`inp` and `mid`) carry active transitions and strategy moves; exit ports
(`out`) act as open assumptions discharged upon composition or trace. -/
structure OpenParityCert {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool)
    (σ : Node I O M.k → Node I O M.k)
    (rank : Node I O M.k → Nat) : Prop where
  even_move : ∀ u, W u = true → u.isExit = false → M.owner u = false →
    M.edge u (σ u) = true ∧ W (σ u) = true
  odd_closed : ∀ u v, W u = true → u.isExit = false → M.owner u = true →
    M.edge u v = true → W v = true
  even_progress : ∀ u, W u = true → u.isExit = false → M.owner u = false →
    IntervalStep M W rank u (σ u)
  odd_progress : ∀ u v, W u = true → u.isExit = false → M.owner u = true →
    M.edge u v = true → IntervalStep M W rank u v

/-- A transition `u → v` is consistent with Eve's memoryless strategy `σ` on `W`. -/
def StratStep {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool) (σ : Node I O M.k → Node I O M.k)
    (u v : Node I O M.k) : Prop :=
  W u = true ∧ u.isExit = false ∧ M.edge u v = true ∧
  (M.owner u = false → v = σ u)

theorem OpenParityCert.stratStep_props {I O : PortSig} {M : OpenParitySys I O}
    {W : Node I O M.k → Bool} {σ : Node I O M.k → Node I O M.k} {rank : Node I O M.k → Nat}
    (cert : OpenParityCert M W σ rank) {u v : Node I O M.k}
    (h : StratStep M W σ u v) :
    W v = true ∧ IntervalStep M W rank u v := by
  obtain ⟨hw, hne, hedge, hσ⟩ := h
  cases ho : M.owner u with
  | false =>
    have hv := hσ ho
    subst hv
    exact ⟨(cert.even_move u hw hne ho).2, cert.even_progress u hw hne ho⟩
  | true =>
    exact ⟨cert.odd_closed u v hw hne ho hedge, cert.odd_progress u v hw hne ho hedge⟩

/-- Closed systems (`O = emptyPort`) have no exit ports. -/
theorem closed_not_exit {I : PortSig} {k : Nat} (u : Node I emptyPort k) :
    u.isExit = false := by
  cases u with
  | inp _ => rfl
  | mid _ => rfl
  | out o => exact Fin.elim0 o

/-- An infinite play `π : Nat → Node` is consistent with `σ` on `W` if it starts in `W`
and every transition is a `StratStep`. -/
def ConsistentPlay {I : PortSig} (M : OpenParitySys I emptyPort)
    (W : Node I emptyPort M.k → Bool) (σ : Node I emptyPort M.k → Node I emptyPort M.k)
    (π : Nat → Node I emptyPort M.k) : Prop :=
  W (π 0) = true ∧ ∀ t, StratStep M W σ (π t) (π (t + 1))

/-- **Max-Parity Infinite-Play Soundness (`cert_no_odd_limsup`)**:
In any closed system certified by `OpenParityCert`, no odd priority `p` can be the limsup
of any infinite play consistent with Eve's strategy `σ` (if `p` is odd and occurs infinitely
often, some strictly higher priority must occur infinitely often). -/
theorem cert_no_odd_limsup {I : PortSig} {M : OpenParitySys I emptyPort}
    {W : Node I emptyPort M.k → Bool} {σ : Node I emptyPort M.k → Node I emptyPort M.k}
    {rank : Node I emptyPort M.k → Nat}
    (cert : OpenParityCert M W σ rank)
    (π : Nat → Node I emptyPort M.k) (hplay : ConsistentPlay M W σ π)
    (p : Nat) (hodd : p % 2 = 1) :
    ¬ (∃ T₀, (∀ t, T₀ ≤ t → M.prio (π t) ≤ p) ∧ (∀ T, ∃ t, T ≤ t ∧ M.prio (π t) = p)) := by
  rintro ⟨T₀, hle, hinf⟩
  have noHit : ∀ r t, T₀ ≤ t → M.prio (π t) = p → rank (π t) = r → False := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro t ht hp hr
      have stepDown : ∀ k, rank (π (t + k + 1)) < r := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.add_zero]
          have hst := (cert.stratStep_props (hplay.2 t)).2
          rcases hst with hlt | ⟨hle_r, heven, hdom⟩
          · omega
          · have hp1 : M.prio (π t) ≤ M.prio (π (t + 1)) :=
              hdom (π t) (hplay.2 t).1 (Nat.le_refl _) hle_r
            have hp2 : M.prio (π (t + 1)) ≤ p := hle (t + 1) (by omega)
            omega
        | succ k ihk =>
          have hidx : t + (k + 1) + 1 = t + k + 1 + 1 := by omega
          rw [hidx]
          have hst := (cert.stratStep_props (hplay.2 (t + k + 1))).2
          rcases hst with hlt | ⟨hle_r, heven, hdom⟩
          · omega
          · by_cases hcross : r ≤ rank (π (t + k + 1 + 1))
            · have hp1 : M.prio (π t) ≤ M.prio (π (t + k + 1 + 1)) :=
                hdom (π t) (hplay.2 t).1 (by omega) (by omega)
              have hp2 : M.prio (π (t + k + 1 + 1)) ≤ p := hle (t + k + 1 + 1) (by omega)
              omega
            · omega
      obtain ⟨t', ht', hp'⟩ := hinf (t + 1)
      have hlt : rank (π t') < r := by
        have heq : t' = t + (t' - (t + 1)) + 1 := by omega
        rw [heq]
        exact stepDown (t' - (t + 1))
      exact ih (rank (π t')) hlt t' (by omega) hp' rfl
  obtain ⟨t, ht, hp⟩ := hinf T₀
  exact noHit (rank (π t)) t ht hp rfl

/-- **Max-Parity Cycle Soundness (`cert_every_cycle_even_max`)**:
Every nonempty directed cycle in the strategy subgraph of a certified system has an even
maximum priority. -/
theorem cert_every_cycle_even_max {I O : PortSig} {M : OpenParitySys I O}
    {W : Node I O M.k → Bool} {σ : Node I O M.k → Node I O M.k} {rank : Node I O M.k → Nat}
    (cert : OpenParityCert M W σ rank)
    (m : Nat) (c : Fin (m + 1) → Node I O M.k)
    (hcyc : ∀ i : Fin (m + 1), StratStep M W σ (c i) (c ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) :
    ∃ i : Fin (m + 1), M.prio (c i) % 2 = 0 ∧ ∀ j : Fin (m + 1), M.prio (c j) ≤ M.prio (c i) := by
  -- Find an index achieving the maximum priority on the cycle.
  have exMax : ∀ n (hn : n ≤ m + 1) (hpos : 0 < n),
      ∃ i : Fin (m + 1), i.val < n ∧ ∀ j : Fin (m + 1), j.val < n → M.prio (c j) ≤ M.prio (c i) := by
    intro n
    induction n with
    | zero => intro _ hpos; omega
    | succ n ih =>
      intro hn _
      by_cases h0 : n = 0
      · subst h0
        exact ⟨⟨0, Nat.succ_pos m⟩, Nat.zero_lt_one, fun j hj => by
          have : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact Nat.le_refl _⟩
      · obtain ⟨i, hi, hmax⟩ := ih (by omega) (by omega)
        let last : Fin (m + 1) := ⟨n, by omega⟩
        by_cases hcmp : M.prio (c i) ≤ M.prio (c last)
        · refine ⟨last, Nat.lt_succ_self n, fun j hj => ?_⟩
          by_cases hjn : j.val < n
          · exact Nat.le_trans (hmax j hjn) hcmp
          · have : j = last := Fin.ext (by dsimp [last]; omega)
            rw [this]; exact Nat.le_refl _
        · refine ⟨i, by omega, fun j hj => ?_⟩
          by_cases hjn : j.val < n
          · exact hmax j hjn
          · have : j = last := Fin.ext (by dsimp [last]; omega)
            rw [this]; omega
  obtain ⟨imax, _, hmax⟩ := exMax (m + 1) (Nat.le_refl _) (Nat.succ_pos m)
  refine ⟨imax, ?_, fun j => hmax j j.isLt⟩
  apply Classical.byContradiction; intro hnotEven
  have hodd : M.prio (c imax) % 2 = 1 := by omega
  let next (i : Fin (m + 1)) : Fin (m + 1) :=
    ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let walk (k : Nat) : Fin (m + 1) :=
    ⟨(imax.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have walk_step (k : Nat) : walk (k + 1) = next (walk k) := by
    apply Fin.ext
    simp only [walk, next]
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have below : ∀ k, rank (c (walk (k + 1))) < rank (c imax) := by
    intro k
    induction k with
    | zero =>
      have h0 : walk 0 = imax := Fin.ext (by simp [walk, Nat.mod_eq_of_lt imax.isLt])
      have h1 : walk 1 = next imax := by rw [walk_step, h0]
      rw [h1]
      have hst : IntervalStep M W rank (c imax) (c (next imax)) :=
        (cert.stratStep_props (hcyc imax)).2
      rcases hst with hlt | ⟨hle_r, heven, hdom⟩
      · exact hlt
      · have hp1 := hdom (c imax) (hcyc imax).1 (Nat.le_refl _) hle_r
        have hp2 := hmax (next imax) (next imax).isLt
        omega
    | succ k ihk =>
      rw [walk_step (k + 1)]
      have hst : IntervalStep M W rank (c (walk (k + 1))) (c (next (walk (k + 1)))) :=
        (cert.stratStep_props (hcyc (walk (k + 1)))).2
      rcases hst with hlt | ⟨hle_r, heven, hdom⟩
      · omega
      · by_cases hcross : rank (c imax) ≤ rank (c (next (walk (k + 1))))
        · have hp1 := hdom (c imax) (hcyc imax).1 (by omega) hcross
          have hp2 := hmax (next (walk (k + 1))) (next (walk (k + 1))).isLt
          omega
        · omega
  have hwrap : walk (m + 1) = imax := by
    apply Fin.ext
    simp only [walk]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
  have hlt := below m
  rw [hwrap] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ### Categorical Invariance: Certificate Pullback along 2-Cell Isomorphisms -/

/-- A 2-cell isomorphism (invertible strict `SimSquare` pair). -/
structure SimIso {I₁ I₂ O₁ O₂ : PortSig}
    (f_in : PortHom I₁ I₂) (g_in : PortHom I₂ I₁)
    (f_out : PortHom O₁ O₂) (g_out : PortHom O₂ O₁)
    (M₁ : OpenParitySys I₁ O₁) (M₂ : OpenParitySys I₂ O₂) where
  fwd : SimSquare f_in f_out M₁ M₂
  bwd : SimSquare g_in g_out M₂ M₁
  fwd_bwd : ∀ u, bwd.map (fwd.map u) = u
  bwd_fwd : ∀ v, fwd.map (bwd.map v) = v
  strict_edge : ∀ u v, M₁.edge u v = true ↔ M₂.edge (fwd.map u) (fwd.map v) = true
  pres_exit : ∀ u, (fwd.map u).isExit = u.isExit

/-- Certificates pull back along any 2-cell isomorphism `SimIso`. -/
theorem cert_pullback_iso {I₁ I₂ O₁ O₂ : PortSig}
    {f_in : PortHom I₁ I₂} {g_in : PortHom I₂ I₁}
    {f_out : PortHom O₁ O₂} {g_out : PortHom O₂ O₁}
    {M₁ : OpenParitySys I₁ O₁} {M₂ : OpenParitySys I₂ O₂}
    (iso : SimIso f_in g_in f_out g_out M₁ M₂)
    {W₂ : Node I₂ O₂ M₂.k → Bool}
    {σ₂ : Node I₂ O₂ M₂.k → Node I₂ O₂ M₂.k}
    {rank₂ : Node I₂ O₂ M₂.k → Nat}
    (cert₂ : OpenParityCert M₂ W₂ σ₂ rank₂) :
    OpenParityCert M₁
      (fun u => W₂ (iso.fwd.map u))
      (fun u => iso.bwd.map (σ₂ (iso.fwd.map u)))
      (fun u => rank₂ (iso.fwd.map u)) := by
  have stepPB : ∀ u v, IntervalStep M₂ W₂ rank₂ (iso.fwd.map u) (iso.fwd.map v) →
      IntervalStep M₁ (fun x => W₂ (iso.fwd.map x)) (fun x => rank₂ (iso.fwd.map x)) u v := by
    intro u v h
    rcases h with hlt | ⟨hle, heven, hdom⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, ?_, fun w hw h1 h2 => ?_⟩
      · rw [← iso.fwd.pres_prio]; exact heven
      · rw [← iso.fwd.pres_prio w, ← iso.fwd.pres_prio v]
        exact hdom (iso.fwd.map w) hw h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hw hne ho
    have hne' : (iso.fwd.map u).isExit = false := (iso.pres_exit u).trans hne
    have ho' : M₂.owner (iso.fwd.map u) = false := (iso.fwd.pres_owner u).trans ho
    obtain ⟨he, hw'⟩ := cert₂.even_move (iso.fwd.map u) hw hne' ho'
    refine ⟨(iso.strict_edge u _).mpr ?_, ?_⟩
    · rwa [iso.bwd_fwd]
    · rwa [iso.bwd_fwd]
  · intro u v hw hne ho he
    have hne' : (iso.fwd.map u).isExit = false := (iso.pres_exit u).trans hne
    have ho' : M₂.owner (iso.fwd.map u) = true := (iso.fwd.pres_owner u).trans ho
    exact cert₂.odd_closed (iso.fwd.map u) (iso.fwd.map v) hw hne' ho' ((iso.strict_edge u v).mp he)
  · intro u hw hne ho
    have hne' : (iso.fwd.map u).isExit = false := (iso.pres_exit u).trans hne
    have ho' : M₂.owner (iso.fwd.map u) = false := (iso.fwd.pres_owner u).trans ho
    have hp := cert₂.even_progress (iso.fwd.map u) hw hne' ho'
    apply stepPB
    rwa [iso.bwd_fwd]
  · intro u v hw hne ho he
    have hne' : (iso.fwd.map u).isExit = false := (iso.pres_exit u).trans hne
    have ho' : M₂.owner (iso.fwd.map u) = true := (iso.fwd.pres_owner u).trans ho
    exact stepPB u v (cert₂.odd_progress (iso.fwd.map u) (iso.fwd.map v) hw hne' ho'
      ((iso.strict_edge u v).mp he))

/-! ## 5. Compositional Certificate Theorem I: Linear Horizontal Pasting (`cert_hcomp_linear`) -/

/-- A system `M : I ↛ K` is **feed-forward** (exit-sink) if its output ports `out j` have
no outgoing edges back into `M`. In `hcomp M₁ M₂`, this directs inter-module flow cleanly
from `M₁` across the shared interface `K` into `M₂`. -/
def FeedForward {I K : PortSig} (M : OpenParitySys I K) : Prop :=
  ∀ (j : Fin K.n) (v : Node I K M.k), M.edge (.out j) v = false

/-- Winning regions `W₁` on `M₁ : I ↛ K` and `W₂` on `M₂ : K ↛ O` are interface-compatible
when every certified output port of `M₁` is certified as an input port of `M₂`. -/
def InterfaceCompat {I K O : PortSig} {k₁ k₂ : Nat}
    (W₁ : Node I K k₁ → Bool) (W₂ : Node K O k₂ → Bool) : Prop :=
  ∀ j : Fin K.n, W₁ (.out j) = true → W₂ (.inp j) = true

/-- Pasted winning region on `hcomp M₁ M₂`: uses `W₁` on `M₁ \ K` and `W₂` on `M₂` (including `K`). -/
def pastedRegion {I K O : PortSig} {k₁ k₂ : Nat}
    (W₁ : Node I K k₁ → Bool) (W₂ : Node K O k₂ → Bool) :
    Node I O (k₁ + K.n + k₂) → Bool
  | .inp i => W₁ (.inp i)
  | .mid x =>
    if h₁ : x.val < k₁ then W₁ (.mid ⟨x.val, h₁⟩)
    else if h₂ : x.val < k₁ + K.n then W₂ (.inp ⟨x.val - k₁, by omega⟩)
    else W₂ (.mid ⟨x.val - (k₁ + K.n), by omega⟩)
  | .out o => W₂ (.out o)

/-- Pasted memoryless strategy on `hcomp M₁ M₂`. -/
def pastedStrategy {I K O : PortSig} {k₁ k₂ : Nat}
    (σ₁ : Node I K k₁ → Node I K k₁) (σ₂ : Node K O k₂ → Node K O k₂) :
    Node I O (k₁ + K.n + k₂) → Node I O (k₁ + K.n + k₂)
  | .inp i => embedLeft (σ₁ (.inp i))
  | .mid x =>
    if h₁ : x.val < k₁ then embedLeft (σ₁ (.mid ⟨x.val, h₁⟩))
    else if h₂ : x.val < k₁ + K.n then embedRight (σ₂ (.inp ⟨x.val - k₁, by omega⟩))
    else embedRight (σ₂ (.mid ⟨x.val - (k₁ + K.n), by omega⟩))
  | .out o => embedRight (σ₂ (.out o))

/-- Pasted single-rank function on `hcomp M₁ M₂`: keeps `rank₂` on `M₂` (`< R₂`) and shifts
`rank₁` on `M₁ \ K` up by `+ R₂`, so every cross-interface edge `M₁ → K` descends strictly! -/
def pastedRank {I K O : PortSig} {k₁ k₂ : Nat}
    (rank₁ : Node I K k₁ → Nat) (rank₂ : Node K O k₂ → Nat) (R₂ : Nat) :
    Node I O (k₁ + K.n + k₂) → Nat
  | .inp i => rank₁ (.inp i) + R₂
  | .mid x =>
    if h₁ : x.val < k₁ then rank₁ (.mid ⟨x.val, h₁⟩) + R₂
    else if h₂ : x.val < k₁ + K.n then rank₂ (.inp ⟨x.val - k₁, by omega⟩)
    else rank₂ (.mid ⟨x.val - (k₁ + K.n), by omega⟩)
  | .out o => rank₂ (.out o)

theorem pastedRegion_embedRight {I K O : PortSig} {k₁ k₂ : Nat}
    (W₁ : Node I K k₁ → Bool) (W₂ : Node K O k₂ → Bool) (v : Node K O k₂) :
    pastedRegion W₁ W₂ (embedRight v) = W₂ v := by
  cases v with
  | inp j =>
    have h1 : ¬ (k₁ + j.val < k₁) := by omega
    have h2 : k₁ + j.val < k₁ + K.n := by omega
    simp [pastedRegion, embedRight, h1, h2]
  | mid y =>
    have h1 : ¬ (k₁ + K.n + y.val < k₁) := by omega
    have h2 : ¬ (k₁ + K.n + y.val < k₁ + K.n) := by omega
    simp [pastedRegion, embedRight, h1, h2]
  | out o => rfl

theorem pastedRegion_embedLeft_nonExit {I K O : PortSig} {k₁ k₂ : Nat}
    (W₁ : Node I K k₁ → Bool) (W₂ : Node K O k₂ → Bool)
    {u : Node I K k₁} (hne : u.isExit = false) :
    pastedRegion W₁ W₂ (embedLeft u) = W₁ u := by
  cases u with
  | inp i => rfl
  | mid x => simp [pastedRegion, embedLeft, x.isLt]
  | out j => cases hne

theorem pastedStrategy_embedRight {I K O : PortSig} {k₁ k₂ : Nat}
    (σ₁ : Node I K k₁ → Node I K k₁) (σ₂ : Node K O k₂ → Node K O k₂) (v : Node K O k₂) :
    pastedStrategy σ₁ σ₂ (embedRight v) = embedRight (σ₂ v) := by
  cases v with
  | inp j =>
    have h1 : ¬ (k₁ + j.val < k₁) := by omega
    have h2 : k₁ + j.val < k₁ + K.n := by omega
    simp [pastedStrategy, embedRight, h1, h2]
  | mid y =>
    have h1 : ¬ (k₁ + K.n + y.val < k₁) := by omega
    have h2 : ¬ (k₁ + K.n + y.val < k₁ + K.n) := by omega
    simp [pastedStrategy, embedRight, h1, h2]
  | out o => rfl

theorem pastedStrategy_embedLeft_nonExit {I K O : PortSig} {k₁ k₂ : Nat}
    (σ₁ : Node I K k₁ → Node I K k₁) (σ₂ : Node K O k₂ → Node K O k₂)
    {u : Node I K k₁} (hne : u.isExit = false) :
    pastedStrategy σ₁ σ₂ (embedLeft u) = embedLeft (σ₁ u) := by
  cases u with
  | inp i => rfl
  | mid x => simp [pastedStrategy, embedLeft, x.isLt]
  | out j => cases hne

theorem pastedRank_embedRight {I K O : PortSig} {k₁ k₂ : Nat}
    (rank₁ : Node I K k₁ → Nat) (rank₂ : Node K O k₂ → Nat) (R₂ : Nat) (v : Node K O k₂) :
    pastedRank rank₁ rank₂ R₂ (embedRight v) = rank₂ v := by
  cases v with
  | inp j =>
    have h1 : ¬ (k₁ + j.val < k₁) := by omega
    have h2 : k₁ + j.val < k₁ + K.n := by omega
    simp [pastedRank, embedRight, h1, h2]
  | mid y =>
    have h1 : ¬ (k₁ + K.n + y.val < k₁) := by omega
    have h2 : ¬ (k₁ + K.n + y.val < k₁ + K.n) := by omega
    simp [pastedRank, embedRight, h1, h2]
  | out o => rfl

theorem pastedRank_embedLeft_nonExit {I K O : PortSig} {k₁ k₂ : Nat}
    (rank₁ : Node I K k₁ → Nat) (rank₂ : Node K O k₂ → Nat) (R₂ : Nat)
    {u : Node I K k₁} (hne : u.isExit = false) :
    pastedRank rank₁ rank₂ R₂ (embedLeft u) = rank₁ u + R₂ := by
  cases u with
  | inp i => rfl
  | mid x => simp [pastedRank, embedLeft, x.isLt]
  | out j => cases hne

/-- Decomposition of every node in `hcomp M₁ M₂` into either a non-exit node of `M₁`
or a node of `M₂` (covering the shared middle interface `K`). -/
private theorem node_hcomp_cases {I K O : PortSig} {k₁ k₂ : Nat}
    (w : Node I O (k₁ + K.n + k₂)) :
    (∃ u : Node I K k₁, u.isExit = false ∧ w = embedLeft u) ∨
    (∃ v : Node K O k₂, w = embedRight v) := by
  cases w with
  | inp i => exact Or.inl ⟨.inp i, rfl, rfl⟩
  | out o => exact Or.inr ⟨.out o, rfl⟩
  | mid x =>
    by_cases h1 : x.val < k₁
    · exact Or.inl ⟨.mid ⟨x.val, h1⟩, rfl, rfl⟩
    · by_cases h2 : x.val < k₁ + K.n
      · refine Or.inr ⟨.inp ⟨x.val - k₁, by omega⟩, ?_⟩
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega
      · refine Or.inr ⟨.mid ⟨x.val - (k₁ + K.n), by omega⟩, ?_⟩
        simp only [embedRight, Node.mid.injEq, Fin.ext_iff]; omega

/-- **Horizontal Certificate Pasting (`cert_hcomp_linear`)**:
Given certified open systems `M₁ : I ↛ K` and `M₂ : K ↛ O` with feed-forward wiring on `M₁`
(all inter-module edges go from `M₁ \ K` into `K`, then into `M₂`), compatible interface
winning regions, and any upper bound `R₂` on `M₂`'s ranks, shifting `M₁`'s non-exit ranks
by `+ R₂` pastes `(cert₁, cert₂)` into a valid single-rank interval-dominated certificate
for `hcomp M₁ M₂` with ZERO re-solving. -/
theorem cert_hcomp_linear {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O)
    {W₁ : Node I K M₁.k → Bool} {σ₁ : Node I K M₁.k → Node I K M₁.k} {rank₁ : Node I K M₁.k → Nat}
    {W₂ : Node K O M₂.k → Bool} {σ₂ : Node K O M₂.k → Node K O M₂.k} {rank₂ : Node K O M₂.k → Nat}
    (R₂ : Nat)
    (hff : FeedForward M₁)
    (hcompat : InterfaceCompat W₁ W₂)
    (hbound : ∀ v, W₂ v = true → rank₂ v < R₂)
    (cert₁ : OpenParityCert M₁ W₁ σ₁ rank₁)
    (cert₂ : OpenParityCert M₂ W₂ σ₂ rank₂) :
    OpenParityCert (hcomp M₁ M₂)
      (pastedRegion W₁ W₂) (pastedStrategy σ₁ σ₂) (pastedRank rank₁ rank₂ R₂) := by
  have regionLeft : ∀ v₁, W₁ v₁ = true → pastedRegion W₁ W₂ (embedLeft (O := O) (k₂ := M₂.k) v₁) = true := by
    intro v₁ hv₁
    cases v₁ with
    | inp i => exact hv₁
    | mid x => simpa [pastedRegion, embedLeft, x.isLt] using hv₁
    | out j =>
      rw [embedLeft_out_eq_embedRight_inp, pastedRegion_embedRight]
      exact hcompat j hv₁
  have stepLeft : ∀ u₁ v₁, u₁.isExit = false → W₁ v₁ = true →
      IntervalStep M₁ W₁ rank₁ u₁ v₁ →
      IntervalStep (hcomp M₁ M₂) (pastedRegion W₁ W₂) (pastedRank rank₁ rank₂ R₂)
        (embedLeft u₁) (embedLeft v₁) := by
    intro u₁ v₁ hu₁ hv₁ hstep
    cases v₁ with
    | out j =>
      left
      rw [pastedRank_embedLeft_nonExit _ _ _ hu₁,
          embedLeft_out_eq_embedRight_inp, pastedRank_embedRight]
      have := hbound (.inp j) (hcompat j hv₁)
      omega
    | inp i =>
      unfold IntervalStep
      rw [pastedRank_embedLeft_nonExit _ _ _ hu₁, pastedRank_embedLeft_nonExit _ _ _ rfl]
      rcases hstep with hlt | ⟨hle, heven, hdom⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_, fun w hw h1 h2 => ?_⟩
        · rw [hcomp_prio_embedLeft]; exact heven
        · rcases node_hcomp_cases w with ⟨w₁, hne₁, rfl⟩ | ⟨w₂, rfl⟩
          · rw [pastedRank_embedLeft_nonExit _ _ _ hne₁] at h1 h2
            rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
            rw [hcomp_prio_embedLeft, hcomp_prio_embedLeft]
            exact hdom w₁ hw (by omega) (by omega)
          · rw [pastedRegion_embedRight] at hw
            rw [pastedRank_embedRight] at h1
            have := hbound w₂ hw
            omega
    | mid y =>
      unfold IntervalStep
      rw [pastedRank_embedLeft_nonExit _ _ _ hu₁, pastedRank_embedLeft_nonExit _ _ _ rfl]
      rcases hstep with hlt | ⟨hle, heven, hdom⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_, fun w hw h1 h2 => ?_⟩
        · rw [hcomp_prio_embedLeft]; exact heven
        · rcases node_hcomp_cases w with ⟨w₁, hne₁, rfl⟩ | ⟨w₂, rfl⟩
          · rw [pastedRank_embedLeft_nonExit _ _ _ hne₁] at h1 h2
            rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
            rw [hcomp_prio_embedLeft, hcomp_prio_embedLeft]
            exact hdom w₁ hw (by omega) (by omega)
          · rw [pastedRegion_embedRight] at hw
            rw [pastedRank_embedRight] at h1
            have := hbound w₂ hw
            omega
  have stepRight : ∀ u₂ v₂, W₂ v₂ = true →
      IntervalStep M₂ W₂ rank₂ u₂ v₂ →
      IntervalStep (hcomp M₁ M₂) (pastedRegion W₁ W₂) (pastedRank rank₁ rank₂ R₂)
        (embedRight u₂) (embedRight v₂) := by
    intro u₂ v₂ hv₂ hstep
    unfold IntervalStep
    rw [pastedRank_embedRight, pastedRank_embedRight]
    rcases hstep with hlt | ⟨hle, heven, hdom⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, ?_, fun w hw h1 h2 => ?_⟩
      · rw [hcomp_prio_embedRight]; exact heven
      · rcases node_hcomp_cases w with ⟨w₁, hne₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [pastedRank_embedLeft_nonExit _ _ _ hne₁] at h2
          have := hbound v₂ hv₂
          omega
        · rw [pastedRegion_embedRight] at hw
          rw [pastedRank_embedRight] at h1 h2
          rw [hcomp_prio_embedRight, hcomp_prio_embedRight]
          exact hdom w₂ hw h1 h2
  have edgeFromRight : ∀ u₂ v, (hcomp M₁ M₂).edge (embedRight u₂) v = true →
      ∃ v₂, v = embedRight v₂ ∧ M₂.edge u₂ v₂ = true := by
    intro u₂ v hedge
    rcases (hcomp_edge_iff M₁ M₂ _ _).mp hedge with
      ⟨u₁, v₁, huEq, rfl, h1⟩ | ⟨u₂', v₂, huEq, rfl, h2⟩
    · cases u₁ with
      | inp i => cases u₂ <;> cases huEq
      | mid x =>
        cases u₂ with
        | inp j => simp [embedLeft, embedRight, Fin.ext_iff] at huEq; omega
        | mid y => simp [embedLeft, embedRight, Fin.ext_iff] at huEq; omega
        | out o => cases huEq
      | out j => exact absurd h1 (by simp [hff j v₁])
    · have := embedRight_injective huEq
      subst this
      exact ⟨v₂, rfl, h2⟩
  have edgeFromLeft : ∀ u₁ v, u₁.isExit = false →
      (hcomp M₁ M₂).edge (embedLeft u₁) v = true →
      ∃ v₁, v = embedLeft v₁ ∧ M₁.edge u₁ v₁ = true := by
    intro u₁ v hne hedge
    rcases (hcomp_edge_iff M₁ M₂ _ _).mp hedge with
      ⟨u₁', v₁, huEq, rfl, h1⟩ | ⟨u₂, v₂, huEq, rfl, h2⟩
    · have := embedLeft_injective huEq
      subst this
      exact ⟨v₁, rfl, h1⟩
    · cases u₁ with
      | inp i => cases u₂ <;> cases huEq
      | mid x =>
        cases u₂ with
        | inp j => simp [embedLeft, embedRight, Fin.ext_iff] at huEq; omega
        | mid y => simp [embedLeft, embedRight, Fin.ext_iff] at huEq; omega
        | out o => cases huEq
      | out j => cases hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hw hne ho
    rcases node_hcomp_cases u with ⟨u₁, hne₁, rfl⟩ | ⟨u₂, rfl⟩
    · rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
      rw [hcomp_owner_embedLeft] at ho
      rw [pastedStrategy_embedLeft_nonExit _ _ hne₁]
      obtain ⟨he, hw'⟩ := cert₁.even_move u₁ hw hne₁ ho
      exact ⟨hcomp_edge_embedLeft M₁ M₂ he, regionLeft _ hw'⟩
    · have hne₂ : u₂.isExit = false := by cases u₂ <;> simp [embedRight, Node.isExit] at hne ⊢
      rw [pastedRegion_embedRight] at hw
      rw [hcomp_owner_embedRight] at ho
      rw [pastedStrategy_embedRight]
      obtain ⟨he, hw'⟩ := cert₂.even_move u₂ hw hne₂ ho
      exact ⟨hcomp_edge_embedRight M₁ M₂ he, by rw [pastedRegion_embedRight]; exact hw'⟩
  · intro u v hw hne ho hedge
    rcases node_hcomp_cases u with ⟨u₁, hne₁, rfl⟩ | ⟨u₂, rfl⟩
    · rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
      rw [hcomp_owner_embedLeft] at ho
      obtain ⟨v₁, rfl, h1⟩ := edgeFromLeft u₁ v hne₁ hedge
      exact regionLeft v₁ (cert₁.odd_closed u₁ v₁ hw hne₁ ho h1)
    · have hne₂ : u₂.isExit = false := by cases u₂ <;> simp [embedRight, Node.isExit] at hne ⊢
      rw [pastedRegion_embedRight] at hw
      rw [hcomp_owner_embedRight] at ho
      obtain ⟨v₂, rfl, h2⟩ := edgeFromRight u₂ v hedge
      rw [pastedRegion_embedRight]
      exact cert₂.odd_closed u₂ v₂ hw hne₂ ho h2
  · intro u hw hne ho
    rcases node_hcomp_cases u with ⟨u₁, hne₁, rfl⟩ | ⟨u₂, rfl⟩
    · rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
      rw [hcomp_owner_embedLeft] at ho
      rw [pastedStrategy_embedLeft_nonExit _ _ hne₁]
      exact stepLeft u₁ (σ₁ u₁) hne₁ (cert₁.even_move u₁ hw hne₁ ho).2
        (cert₁.even_progress u₁ hw hne₁ ho)
    · have hne₂ : u₂.isExit = false := by cases u₂ <;> simp [embedRight, Node.isExit] at hne ⊢
      rw [pastedRegion_embedRight] at hw
      rw [hcomp_owner_embedRight] at ho
      rw [pastedStrategy_embedRight]
      exact stepRight u₂ (σ₂ u₂) (cert₂.even_move u₂ hw hne₂ ho).2
        (cert₂.even_progress u₂ hw hne₂ ho)
  · intro u v hw hne ho hedge
    rcases node_hcomp_cases u with ⟨u₁, hne₁, rfl⟩ | ⟨u₂, rfl⟩
    · rw [pastedRegion_embedLeft_nonExit _ _ hne₁] at hw
      rw [hcomp_owner_embedLeft] at ho
      obtain ⟨v₁, rfl, h1⟩ := edgeFromLeft u₁ v hne₁ hedge
      exact stepLeft u₁ v₁ hne₁ (cert₁.odd_closed u₁ v₁ hw hne₁ ho h1)
        (cert₁.odd_progress u₁ v₁ hw hne₁ ho h1)
    · have hne₂ : u₂.isExit = false := by cases u₂ <;> simp [embedRight, Node.isExit] at hne ⊢
      rw [pastedRegion_embedRight] at hw
      rw [hcomp_owner_embedRight] at ho
      obtain ⟨v₂, rfl, h2⟩ := edgeFromRight u₂ v hedge
      exact stepRight u₂ v₂ (cert₂.odd_closed u₂ v₂ hw hne₂ ho h2)
        (cert₂.odd_progress u₂ v₂ hw hne₂ ho h2)

/-- Executable linear-time rank-pasting pass over materialized rank arrays `(ranks₁, ranks₂)`.
Computes `R₂ = 1 + max(ranks₂)` in one pass over `ranks₂`, then emits the pasted rank array
in one pass over `ranks₁` and `ranks₂`, tracking exact step count. -/
def pasteRanksCounted (ranks₁ ranks₂ : Array Nat) : Array Nat × Nat :=
  let (maxR₂, s₁) := ranks₂.foldl (fun (acc : Nat × Nat) r => (Nat.max acc.1 r, acc.2 + 1)) (0, 0)
  let R₂ := maxR₂ + 1
  let (out₁, s₂) := ranks₁.foldl
    (fun (acc : Array Nat × Nat) r => (acc.1.push (r + R₂), acc.2 + 1))
    (Array.emptyWithCapacity (ranks₁.size + ranks₂.size), s₁)
  ranks₂.foldl
    (fun (acc : Array Nat × Nat) r => (acc.1.push r, acc.2 + 1))
    (out₁, s₂)

/-- Exact linear complexity `O(|M₁| + |M₂|)` of `pasteRanksCounted`: zero re-solving,
strictly `ranks₁.size + 2 * ranks₂.size` arithmetic operations. -/
theorem pasteRanksCounted_steps_eq (ranks₁ ranks₂ : Array Nat) :
    (pasteRanksCounted ranks₁ ranks₂).2 = ranks₁.size + 2 * ranks₂.size ∧
    (pasteRanksCounted ranks₁ ranks₂).1.size = ranks₁.size + ranks₂.size := by
  have hmax : ∀ (xs : List Nat) (m s : Nat),
      (xs.foldl (fun (acc : Nat × Nat) r => (Nat.max acc.1 r, acc.2 + 1)) (m, s)).2 = s + xs.length := by
    intro xs
    induction xs with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro m s; rw [List.foldl_cons, ih]; simp; omega
  have hpush : ∀ (f : Nat → Nat) (xs : List Nat) (arr : Array Nat) (s : Nat),
      let res := xs.foldl (fun (acc : Array Nat × Nat) r => (acc.1.push (f r), acc.2 + 1)) (arr, s)
      res.1.size = arr.size + xs.length ∧ res.2 = s + xs.length := by
    intro f xs
    induction xs with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro arr s
      rw [List.foldl_cons]
      have h := ih (arr.push (f x)) (s + 1)
      simp only [Array.size_push, List.length_cons] at h ⊢
      exact ⟨by omega, by omega⟩
  unfold pasteRanksCounted
  simp only [← Array.foldl_toList]
  have hm := hmax ranks₂.toList 0 0
  let p1 := ranks₂.toList.foldl (fun (acc : Nat × Nat) r => (Nat.max acc.1 r, acc.2 + 1)) (0, 0)
  have hemp : (Array.emptyWithCapacity (α := Nat) (ranks₁.size + ranks₂.size)).size = 0 := rfl
  have hp1 := hpush (fun r => r + (p1.1 + 1)) ranks₁.toList
    (Array.emptyWithCapacity (ranks₁.size + ranks₂.size)) p1.2
  let p2 := ranks₁.toList.foldl (fun (acc : Array Nat × Nat) r => (acc.1.push (r + (p1.1 + 1)), acc.2 + 1))
    (Array.emptyWithCapacity (ranks₁.size + ranks₂.size), p1.2)
  have hp2 := hpush (fun r => r) ranks₂.toList p2.1 p2.2
  simp only [Array.length_toList, hemp] at hm hp1 hp2
  have hp1_1 : p2.1.size = 0 + ranks₁.size := hp1.1
  have hp1_2 : p2.2 = p1.2 + ranks₁.size := hp1.2
  have hm' : p1.2 = 0 + ranks₂.size := hm
  change (ranks₂.toList.foldl (fun (acc : Array Nat × Nat) r => (acc.1.push r, acc.2 + 1)) (p2.1, p2.2)).2 =
      ranks₁.size + 2 * ranks₂.size ∧
    (ranks₂.toList.foldl (fun (acc : Array Nat × Nat) r => (acc.1.push r, acc.2 + 1)) (p2.1, p2.2)).1.size =
      ranks₁.size + ranks₂.size
  have hp2_1 := hp2.1
  have hp2_2 := hp2.2
  exact ⟨by omega, by omega⟩

/-! ## 6. Compositional Certificate Theorem II: Guarded Coalgebraic Feedback Trace (`cert_trace_guarded`) -/

/-- Quotient map identifying feedback output ports `out (inr f)` with feedback input ports
`inp (inr f)` as internal states `mid (k + f)` in `traceSys F I O M`. -/
def foldTrace {F I O : PortSig} {k : Nat} :
    Node (I ⊕ₚ F) (O ⊕ₚ F) k → Node I O (k + F.n)
  | .inp p =>
    if h : p.val < I.n then .inp ⟨p.val, h⟩
    else .mid ⟨k + (p.val - I.n), by have := p.isLt; simp only [tensorObj] at this; omega⟩
  | .mid x => .mid ⟨x.val, by omega⟩
  | .out q =>
    if h : q.val < O.n then .out ⟨q.val, h⟩
    else .mid ⟨k + (q.val - O.n), by have := q.isLt; simp only [tensorObj] at this; omega⟩

/-- Finite list of preimages under `foldTrace` (singleton for non-feedback nodes,
two-element list `[inp (inr f), out (inr f)]` for traced feedback nodes). -/
def preimageTrace {F I O : PortSig} {k : Nat} :
    Node I O (k + F.n) → List (Node (I ⊕ₚ F) (O ⊕ₚ F) k)
  | .inp i => [.inp ((inlPort I F).fn i)]
  | .mid x =>
    if h : x.val < k then [.mid ⟨x.val, h⟩]
    else [.inp ((inrPort I F).fn ⟨x.val - k, by omega⟩),
          .out ((inrPort O F).fn ⟨x.val - k, by omega⟩)]
  | .out o => [.out ((inlPort O F).fn o)]

theorem mem_preimageTrace_iff {F I O : PortSig} {k : Nat}
    (u : Node I O (k + F.n)) (u₀ : Node (I ⊕ₚ F) (O ⊕ₚ F) k) :
    u₀ ∈ preimageTrace u ↔ foldTrace u₀ = u := by
  constructor
  · intro h
    cases u with
    | inp i =>
      simp only [preimageTrace, List.mem_singleton] at h
      subst h
      simp [foldTrace, inlPort, i.isLt]
    | out o =>
      simp only [preimageTrace, List.mem_singleton] at h
      subst h
      simp [foldTrace, inlPort, o.isLt]
    | mid x =>
      simp only [preimageTrace] at h
      split at h
      · rename_i hx
        simp only [List.mem_singleton] at h; rw [h]; rfl
      · rename_i hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · have h1 : ¬ (I.n + (x.val - k) < I.n) := by omega
          simp only [foldTrace, inrPort, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Node.mid.injEq, Fin.ext_iff]
          omega
        · have h1 : ¬ (O.n + (x.val - k) < O.n) := by omega
          simp only [foldTrace, inrPort, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Node.mid.injEq, Fin.ext_iff]
          omega
  · intro h
    subst h
    cases u₀ with
    | inp p =>
      by_cases h1 : p.val < I.n
      · simp [foldTrace, h1, preimageTrace, inlPort]
      · have h2 : ¬ (k + (p.val - I.n) < k) := by omega
        simp only [foldTrace, h1, ↓reduceDIte, preimageTrace, h2, List.mem_cons]
        left
        simp only [inrPort, Node.inp.injEq, Fin.ext_iff]
        omega
    | mid x =>
      simp [foldTrace, preimageTrace, x.isLt]
    | out q =>
      by_cases h1 : q.val < O.n
      · simp [foldTrace, h1, preimageTrace, inlPort]
      · have h2 : ¬ (k + (q.val - O.n) < k) := by omega
        simp only [foldTrace, h1, ↓reduceDIte, preimageTrace, h2, List.mem_cons, List.mem_singleton]
        right
        simp only [inrPort, Node.out.injEq, Fin.ext_iff]
        omega

/-- Feedback trace operator `traceSys F I O : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F) → OpenParitySys I O`.
Wires each feedback output `out (inr f)` back into the corresponding feedback input `inp (inr f)`
as internal state `mid (k + f)`. -/
@[reducible] def traceSys (F I O : PortSig) (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F)) : OpenParitySys I O where
  k := M.k + F.n
  intPrio := fun x =>
    if h : x.val < M.k then M.intPrio ⟨x.val, h⟩
    else F.prio ⟨x.val - M.k, by omega⟩
  intOwner := fun x =>
    if h : x.val < M.k then M.intOwner ⟨x.val, h⟩
    else F.owner ⟨x.val - M.k, by omega⟩
  edge := fun u v =>
    (preimageTrace (F := F) (I := I) (O := O) (k := M.k) u).any fun u₀ =>
      (preimageTrace (F := F) (I := I) (O := O) (k := M.k) v).any fun v₀ => M.edge u₀ v₀

theorem traceSys_edge_iff {F I O : PortSig} (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F))
    (u v : Node I O (M.k + F.n)) :
    (traceSys F I O M).edge u v = true ↔
      ∃ u₀ v₀, foldTrace u₀ = u ∧ foldTrace v₀ = v ∧ M.edge u₀ v₀ = true := by
  simp only [traceSys, List.any_eq_true, mem_preimageTrace_iff]
  constructor
  · rintro ⟨u₀, hu, v₀, hv, he⟩; exact ⟨u₀, v₀, hu, hv, he⟩
  · rintro ⟨u₀, v₀, hu, hv, he⟩; exact ⟨u₀, hu, v₀, hv, he⟩

theorem traceSys_prio_foldTrace {F I O : PortSig} (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F))
    (u₀ : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k) :
    (traceSys F I O M).prio (foldTrace u₀) = M.prio u₀ := by
  cases u₀ with
  | inp p =>
    by_cases h : p.val < I.n
    · simp [foldTrace, h, OpenParitySys.prio, tensorObj]
    · have h2 : ¬ (M.k + (p.val - I.n) < M.k) := by omega
      simp [foldTrace, h, h2, traceSys, OpenParitySys.prio, tensorObj]
  | mid x => simp [foldTrace, traceSys, OpenParitySys.prio, x.isLt]
  | out q =>
    by_cases h : q.val < O.n
    · simp [foldTrace, h, OpenParitySys.prio, tensorObj]
    · have h2 : ¬ (M.k + (q.val - O.n) < M.k) := by omega
      simp [foldTrace, h, h2, traceSys, OpenParitySys.prio, tensorObj]

theorem traceSys_owner_foldTrace {F I O : PortSig} (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F))
    (u₀ : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k) :
    (traceSys F I O M).owner (foldTrace u₀) = M.owner u₀ := by
  cases u₀ with
  | inp p =>
    by_cases h : p.val < I.n
    · simp [foldTrace, h, OpenParitySys.owner, tensorObj]
    · have h2 : ¬ (M.k + (p.val - I.n) < M.k) := by omega
      simp [foldTrace, h, h2, traceSys, OpenParitySys.owner, tensorObj]
  | mid x => simp [foldTrace, traceSys, OpenParitySys.owner, x.isLt]
  | out q =>
    by_cases h : q.val < O.n
    · simp [foldTrace, h, OpenParitySys.owner, tensorObj]
    · have h2 : ¬ (M.k + (q.val - O.n) < M.k) := by omega
      simp [foldTrace, h, h2, traceSys, OpenParitySys.owner, tensorObj]

/-- Canonical representative in `M` for each node of `traceSys F I O M`, choosing the
active feedback input `inp (inr f)` at traced feedback nodes. -/
def liftTrace {F I O : PortSig} {k : Nat} :
    Node I O (k + F.n) → Node (I ⊕ₚ F) (O ⊕ₚ F) k
  | .inp i => .inp ((inlPort I F).fn i)
  | .mid x =>
    if h : x.val < k then .mid ⟨x.val, h⟩
    else .inp ((inrPort I F).fn ⟨x.val - k, by omega⟩)
  | .out o => .out ((inlPort O F).fn o)

theorem foldTrace_liftTrace {F I O : PortSig} {k : Nat} (u : Node I O (k + F.n)) :
    foldTrace (liftTrace u) = u := by
  cases u with
  | inp i => simp [liftTrace, foldTrace, inlPort, i.isLt]
  | out o => simp [liftTrace, foldTrace, inlPort, o.isLt]
  | mid x =>
    by_cases h : x.val < k
    · simp [liftTrace, foldTrace, h]
    · have h2 : ¬ (I.n + (x.val - k) < I.n) := by omega
      simp only [liftTrace, h, ↓reduceDIte, foldTrace, inrPort, h2, Nat.add_sub_cancel_left,
        Node.mid.injEq, Fin.ext_iff]
      omega

/-- Descended winning region on `traceSys F I O M`. -/
def tracedRegion {F I O : PortSig} {k : Nat}
    (W : Node (I ⊕ₚ F) (O ⊕ₚ F) k → Bool) (u : Node I O (k + F.n)) : Bool :=
  W (liftTrace u)

/-- Descended strategy on `traceSys F I O M`. -/
def tracedStrategy {F I O : PortSig} {k : Nat}
    (σ : Node (I ⊕ₚ F) (O ⊕ₚ F) k → Node (I ⊕ₚ F) (O ⊕ₚ F) k)
    (u : Node I O (k + F.n)) : Node I O (k + F.n) :=
  foldTrace (σ (liftTrace u))

/-- Descended rank function on `traceSys F I O M`: retains `rank` on all non-feedback nodes
(`< R`) and places the even-apex feedback ports `F` at the top `[R, R + F.n)`. -/
def tracedRank {F I O : PortSig} {k : Nat}
    (rank : Node (I ⊕ₚ F) (O ⊕ₚ F) k → Nat) (R : Nat) :
    Node I O (k + F.n) → Nat
  | .inp i => rank (.inp ((inlPort I F).fn i))
  | .mid x =>
    if h : x.val < k then rank (.mid ⟨x.val, h⟩)
    else R + (x.val - k)
  | .out o => rank (.out ((inlPort O F).fn o))

/-- Feedback outputs of `M` have no outgoing edges inside `M`. -/
def FeedbackSink {F I O : PortSig} (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F)) : Prop :=
  ∀ (f : Fin F.n) (v : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k), M.edge (.out ((inrPort O F).fn f)) v = false

/-- Every certified feedback output feeds into a certified feedback input. -/
def FeedbackCompat {F I O : PortSig} {k : Nat}
    (W : Node (I ⊕ₚ F) (O ⊕ₚ F) k → Bool) : Prop :=
  ∀ f : Fin F.n, W (.out ((inrPort O F).fn f)) = true → W (.inp ((inrPort I F).fn f)) = true

/-- **Even-Apex Guarded Feedback Condition** (coalgebraic / $\nu$-apex condition):
every active feedback port `f` carries an even priority dominating all certified states of `M`. -/
def EvenApexGuarded {F I O : PortSig} (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F))
    (W : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k → Bool) : Prop :=
  ∀ f : Fin F.n, W (.inp ((inrPort I F).fn f)) = true →
    F.prio f % 2 = 0 ∧ ∀ u, W u = true → M.prio u ≤ F.prio f

/-- **Coalgebraic / Even-Apex Traced Feedback Theorem (`cert_trace_guarded`)**:
Whenever the feedback ports `F` lie at an even-priority ($\nu$) apex dominating the certified
region `W` of `M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F)`, any interval-dominated single-rank
certificate on `M` descends directly to a valid certificate on `traceSys F I O M`. -/
theorem cert_trace_guarded {F I O : PortSig}
    (M : OpenParitySys (I ⊕ₚ F) (O ⊕ₚ F))
    {W : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k → Bool}
    {σ : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k → Node (I ⊕ₚ F) (O ⊕ₚ F) M.k}
    {rank : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k → Nat}
    (R : Nat)
    (hsink : FeedbackSink M)
    (hcompat : FeedbackCompat W)
    (hguard : EvenApexGuarded M W)
    (hbound : ∀ u, W u = true → rank u < R)
    (cert : OpenParityCert M W σ rank) :
    OpenParityCert (traceSys F I O M)
      (tracedRegion W) (tracedStrategy σ) (tracedRank rank R) := by
  have regionFold : ∀ v₀, W v₀ = true → tracedRegion W (foldTrace v₀) = true := by
    intro v₀ hv₀
    cases v₀ with
    | inp p =>
      by_cases h : p.val < I.n
      · have hfn : (inlPort I F).fn ⟨p.val, h⟩ = p := Fin.ext rfl
        simpa [tracedRegion, foldTrace, liftTrace, h, hfn] using hv₀
      · have h2 : ¬ (M.k + (p.val - I.n) < M.k) := by omega
        have hfn : (inrPort I F).fn ⟨p.val - I.n, by have := p.isLt; simp only [tensorObj] at this; omega⟩ = p :=
          Fin.ext (by simp [inrPort]; omega)
        simpa [tracedRegion, foldTrace, liftTrace, h, h2, hfn] using hv₀
    | mid x => simpa [tracedRegion, foldTrace, liftTrace, x.isLt] using hv₀
    | out q =>
      by_cases h : q.val < O.n
      · have hfn : (inlPort O F).fn ⟨q.val, h⟩ = q := Fin.ext rfl
        simpa [tracedRegion, foldTrace, liftTrace, h, hfn] using hv₀
      · have h2 : ¬ (M.k + (q.val - O.n) < M.k) := by omega
        have hfn : (inrPort O F).fn ⟨q.val - O.n, by have := q.isLt; simp only [tensorObj] at this; omega⟩ = q :=
          Fin.ext (by simp [inrPort]; omega)
        simp only [tracedRegion, foldTrace, h, ↓reduceDIte, liftTrace, h2, Nat.add_sub_cancel_left]
        exact hcompat ⟨q.val - O.n, by have := q.isLt; simp only [tensorObj] at this; omega⟩ (by rwa [hfn])
  have liftNotExit : ∀ u : Node I O (M.k + F.n), u.isExit = false → (liftTrace u).isExit = false := by
    intro u hne
    cases u with
    | inp _ => rfl
    | mid x => by_cases h : x.val < M.k <;> simp [liftTrace, h, Node.isExit]
    | out _ => cases hne
  have uniqueSrc : ∀ (u : Node I O (M.k + F.n)) (u₀ v₀ : Node (I ⊕ₚ F) (O ⊕ₚ F) M.k),
      foldTrace u₀ = u → M.edge u₀ v₀ = true → u₀ = liftTrace u := by
    intro u u₀ v₀ hfold hedge
    have hmem := (mem_preimageTrace_iff u u₀).mpr hfold
    cases u with
    | inp i =>
      simp only [preimageTrace, List.mem_singleton] at hmem
      exact hmem
    | out o =>
      simp only [preimageTrace, List.mem_singleton] at hmem
      exact hmem
    | mid x =>
      by_cases hx : x.val < M.k
      · simp only [preimageTrace, hx, ↓reduceDIte, List.mem_singleton] at hmem
        simp [liftTrace, hx, hmem]
      · simp only [preimageTrace, hx, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | hmem
        · simp [liftTrace, hx]
        · rw [hmem] at hedge; exact absurd hedge (by simp [hsink ⟨x.val - M.k, by omega⟩ v₀])
  have stepDescend : ∀ u v₀, W (liftTrace u) = true → W v₀ = true →
      IntervalStep M W rank (liftTrace u) v₀ →
      IntervalStep (traceSys F I O M) (tracedRegion W) (tracedRank rank R) u (foldTrace v₀) := by
    intro u v₀ hwu hwv hstep
    -- Helper: classify whether a node of `traceSys` is a feedback node (`mid x` with `x ≥ M.k`).
    have nonFbRank : ∀ w : Node I O (M.k + F.n),
        (∀ x : Fin (M.k + F.n), w = .mid x → x.val < M.k) →
        tracedRank rank R w = rank (liftTrace w) := by
      intro w hnf
      cases w with
      | inp _ => rfl
      | out _ => rfl
      | mid x => simp [tracedRank, liftTrace, hnf x rfl]
    -- Case split on whether `foldTrace v₀` is a feedback node!
    by_cases hvFb : ∃ x : Fin (M.k + F.n), foldTrace v₀ = .mid x ∧ ¬ x.val < M.k
    · obtain ⟨x, hfx, hge⟩ := hvFb
      let f : Fin F.n := ⟨x.val - M.k, by omega⟩
      have hwf : W (.inp ((inrPort I F).fn f)) = true := by
        have := regionFold v₀ hwv
        rw [hfx] at this
        simpa [tracedRegion, liftTrace, hge, f] using this
      obtain ⟨heven, hdomAll⟩ := hguard f hwf
      rw [hfx]
      by_cases hlt : tracedRank rank R (.mid x) < tracedRank rank R u
      · exact Or.inl hlt
      · refine Or.inr ⟨by omega, ?_, fun w hw _ _ => ?_⟩
        · simp [traceSys, OpenParitySys.prio, hge, f, heven]
        · have hpw : (traceSys F I O M).prio w = M.prio (liftTrace w) := by
            have hfl := foldTrace_liftTrace (F := F) (I := I) (O := O) (k := M.k) w
            exact (congrArg (traceSys F I O M).prio hfl.symm).trans (traceSys_prio_foldTrace M (liftTrace w))
          rw [hpw]
          simp only [traceSys, OpenParitySys.prio, hge, ↓reduceDIte]
          exact hdomAll (liftTrace w) hw
    · -- `foldTrace v₀` is NOT a feedback node, so `v₀ = liftTrace (foldTrace v₀)` and `tracedRank v' = rank v₀ < R`!
      have hvNonFb : ∀ x : Fin (M.k + F.n), foldTrace v₀ = .mid x → x.val < M.k := by
        intro x hx; apply Classical.byContradiction; intro hge; exact hvFb ⟨x, hx, hge⟩
      have hvLift : liftTrace (foldTrace v₀) = v₀ := by
        cases v₀ with
        | inp p =>
          by_cases h : p.val < I.n
          · simp [foldTrace, h, liftTrace, inlPort]
          · exfalso
            have hp : p.val < I.n + F.n := p.isLt
            have hge := hvNonFb ⟨M.k + (p.val - I.n), by omega⟩ (by simp [foldTrace, h])
            dsimp at hge; omega
        | mid y => simp [foldTrace, liftTrace, y.isLt]
        | out q =>
          by_cases h : q.val < O.n
          · simp [foldTrace, h, liftTrace, inlPort]
          · exfalso
            have hq : q.val < O.n + F.n := q.isLt
            have hge := hvNonFb ⟨M.k + (q.val - O.n), by omega⟩ (by simp [foldTrace, h])
            dsimp at hge; omega
      have hvRank : tracedRank rank R (foldTrace v₀) = rank v₀ := by
        rw [nonFbRank (foldTrace v₀) hvNonFb, hvLift]
      -- Now split on whether `u` is a feedback node!
      by_cases huFb : ∃ x : Fin (M.k + F.n), u = .mid x ∧ ¬ x.val < M.k
      · obtain ⟨x, rfl, hge⟩ := huFb
        left
        rw [hvRank]
        simp only [tracedRank, hge, ↓reduceDIte]
        have := hbound v₀ hwv
        omega
      · have huNonFb : ∀ x : Fin (M.k + F.n), u = .mid x → x.val < M.k := by
          intro x hx; apply Classical.byContradiction; intro hge; exact huFb ⟨x, hx, hge⟩
        have huRank : tracedRank rank R u = rank (liftTrace u) := nonFbRank u huNonFb
        unfold IntervalStep
        rw [huRank, hvRank]
        rcases hstep with hlt | ⟨hle, heven, hdom⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨hle, ?_, fun w hw h1 h2 => ?_⟩
          · rw [traceSys_prio_foldTrace]; exact heven
          · -- Any `w` with `tracedRank rank R w ≤ rank v₀ < R` cannot be a feedback node!
            have hwNonFb : ∀ x : Fin (M.k + F.n), w = .mid x → x.val < M.k := by
              intro x hx
              subst hx
              apply Classical.byContradiction; intro hge
              simp only [tracedRank, hge, ↓reduceDIte] at h2
              have := hbound v₀ hwv
              omega
            rw [nonFbRank w hwNonFb] at h1 h2
            have hpw : (traceSys F I O M).prio w = M.prio (liftTrace w) := by
              have hfl := foldTrace_liftTrace (F := F) (I := I) (O := O) (k := M.k) w
              exact (congrArg (traceSys F I O M).prio hfl.symm).trans (traceSys_prio_foldTrace M (liftTrace w))
            rw [hpw, traceSys_prio_foldTrace]
            exact hdom (liftTrace w) hw h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hw hne ho
    have ho' : M.owner (liftTrace u) = false := by
      rw [← foldTrace_liftTrace u, traceSys_owner_foldTrace] at ho; exact ho
    obtain ⟨he, hw'⟩ := cert.even_move (liftTrace u) hw (liftNotExit u hne) ho'
    refine ⟨(traceSys_edge_iff M u (tracedStrategy σ u)).mpr
      ⟨liftTrace u, σ (liftTrace u), foldTrace_liftTrace u, rfl, he⟩, regionFold _ hw'⟩
  · intro u v hw hne ho hedge
    obtain ⟨u₀, v₀, hu, hv, he⟩ := (traceSys_edge_iff M u v).mp hedge
    have heq := uniqueSrc u u₀ v₀ hu he
    subst heq; subst hv
    have ho' : M.owner (liftTrace u) = true := by
      rw [← foldTrace_liftTrace u, traceSys_owner_foldTrace] at ho; exact ho
    exact regionFold v₀ (cert.odd_closed (liftTrace u) v₀ hw (liftNotExit u hne) ho' he)
  · intro u hw hne ho
    have ho' : M.owner (liftTrace u) = false := by
      rw [← foldTrace_liftTrace u, traceSys_owner_foldTrace] at ho; exact ho
    exact stepDescend u (σ (liftTrace u)) hw (cert.even_move (liftTrace u) hw (liftNotExit u hne) ho').2
      (cert.even_progress (liftTrace u) hw (liftNotExit u hne) ho')
  · intro u v hw hne ho hedge
    obtain ⟨u₀, v₀, hu, hv, he⟩ := (traceSys_edge_iff M u v).mp hedge
    have heq := uniqueSrc u u₀ v₀ hu he
    subst heq; subst hv
    have ho' : M.owner (liftTrace u) = true := by
      rw [← foldTrace_liftTrace u, traceSys_owner_foldTrace] at ho; exact ho
    exact stepDescend u v₀ hw (cert.odd_closed (liftTrace u) v₀ hw (liftNotExit u hne) ho' he)
      (cert.odd_progress (liftTrace u) v₀ hw (liftNotExit u hne) ho' he)

/-! ## 7. Concrete Instantiations and `#tooth` Necessity Refutations -/

/-- A single-port interface with priority `p` and owner `o`. -/
def singletonPort (p : Nat) (o : Bool) : PortSig where
  n := 1
  prio := fun _ => p
  owner := fun _ => o

/-- Example module 1 (`empty ↛ [prio 2, Even]`): one internal state of priority `1` (Odd)
forwarding to the output port. Acyclic, feed-forward, certified with rank `mid 0 ↦ 1, out 0 ↦ 0`. -/
def exFeedLeft : OpenParitySys emptyPort (singletonPort 2 false) where
  k := 1
  intPrio := fun _ => 1
  intOwner := fun _ => false
  edge := fun u v =>
    match u, v with
    | .mid _, .out _ => true
    | _, _ => false

/-- Example module 2 (`[prio 2, Even] ↛ empty`): input loops to itself (`prio 2`, Even). -/
def exFeedRight : OpenParitySys (singletonPort 2 false) emptyPort where
  k := 0
  intPrio := Fin.elim0
  intOwner := Fin.elim0
  edge := fun u v =>
    match u, v with
    | .inp _, .inp _ => true
    | _, _ => false

/-- Concrete witness for `cert_hcomp_linear` and `cert_no_odd_limsup` on a non-trivial
two-module horizontal composition (`1 → 2 → 2 → ...`). -/
theorem exFeed_hcomp_certified :
    ∃ (W : Node emptyPort emptyPort (hcomp exFeedLeft exFeedRight).k → Bool)
      (σ : Node emptyPort emptyPort (hcomp exFeedLeft exFeedRight).k →
           Node emptyPort emptyPort (hcomp exFeedLeft exFeedRight).k)
      (rank : Node emptyPort emptyPort (hcomp exFeedLeft exFeedRight).k → Nat),
      W (.mid ⟨0, by decide⟩) = true ∧
      OpenParityCert (hcomp exFeedLeft exFeedRight) W σ rank := by
  let W₁ : Node emptyPort (singletonPort 2 false) 1 → Bool := fun _ => true
  let σ₁ : Node emptyPort (singletonPort 2 false) 1 → Node emptyPort (singletonPort 2 false) 1 :=
    fun _ => .out ⟨0, by decide⟩
  let rank₁ : Node emptyPort (singletonPort 2 false) 1 → Nat
    | .mid _ => 1
    | _ => 0
  let W₂ : Node (singletonPort 2 false) emptyPort 0 → Bool := fun _ => true
  let σ₂ : Node (singletonPort 2 false) emptyPort 0 → Node (singletonPort 2 false) emptyPort 0 :=
    fun _ => .inp ⟨0, by decide⟩
  let rank₂ : Node (singletonPort 2 false) emptyPort 0 → Nat := fun _ => 0
  have c1 : OpenParityCert exFeedLeft W₁ σ₁ rank₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hne _; cases u with
      | inp i => exact Fin.elim0 i
      | mid _ => simp [exFeedLeft, σ₁, W₁]
      | out _ => cases hne
    · intro u _ _ hne ho; cases u with
      | inp i => exact Fin.elim0 i
      | mid _ => simp [exFeedLeft, OpenParitySys.owner] at ho
      | out _ => cases hne
    · intro u _ hne _; cases u with
      | inp i => exact Fin.elim0 i
      | mid _ => exact Or.inl (by dsimp [rank₁, σ₁]; omega)
      | out _ => cases hne
    · intro u _ _ hne ho; cases u with
      | inp i => exact Fin.elim0 i
      | mid _ => simp [exFeedLeft, OpenParitySys.owner] at ho
      | out _ => cases hne
  have c2 : OpenParityCert exFeedRight W₂ σ₂ rank₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hne _; cases u with
      | inp _ => simp [exFeedRight, σ₂, W₂]
      | mid x => exact Fin.elim0 x
      | out o => exact Fin.elim0 o
    · intro u _ _ hne ho; cases u with
      | inp _ => simp [exFeedRight, OpenParitySys.owner, singletonPort] at ho
      | mid x => exact Fin.elim0 x
      | out o => exact Fin.elim0 o
    · intro u _ hne _; cases u with
      | inp _ =>
        refine Or.inr ⟨Nat.le_refl _, by decide, fun w _ _ _ => ?_⟩
        cases w with
        | inp _ => exact Nat.le_refl _
        | mid x => exact Fin.elim0 x
        | out o => exact Fin.elim0 o
      | mid x => exact Fin.elim0 x
      | out o => exact Fin.elim0 o
    · intro u _ _ hne ho; cases u with
      | inp _ => simp [exFeedRight, OpenParitySys.owner, singletonPort] at ho
      | mid x => exact Fin.elim0 x
      | out o => exact Fin.elim0 o
  refine ⟨pastedRegion W₁ W₂, pastedStrategy σ₁ σ₂, pastedRank rank₁ rank₂ 1, rfl, ?_⟩
  exact cert_hcomp_linear exFeedLeft exFeedRight 1
    (fun j v => by cases v <;> rfl)
    (fun _ _ => rfl)
    (fun _ _ => Nat.zero_lt_one)
    c1 c2

/-- Open feedback body with an **even-apex** feedback port (`prio = 2`) and an odd internal
state (`prio = 1`), wired `inp (inr 0) → mid 0 → out (inr 0)`. Tracing forms the cycle
`2 → 1 → 2 → ...` whose maximum priority `2` is even. -/
def exEvenFeedbackBody :
    OpenParitySys (emptyPort ⊕ₚ singletonPort 2 false) (emptyPort ⊕ₚ singletonPort 2 false) where
  k := 1
  intPrio := fun _ => 1
  intOwner := fun _ => true
  edge := fun u v =>
    match u, v with
    | .inp _, .mid _ => true
    | .mid _, .out _ => true
    | _, _ => false

/-- Concrete witness for `cert_trace_guarded`: tracing `exEvenFeedbackBody` yields a
certified parity loop (`2 → 1 → 2 → ...`). -/
theorem exEvenFeedback_trace_certified :
    ∃ (W : Node emptyPort emptyPort (traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody).k → Bool)
      (σ : Node emptyPort emptyPort (traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody).k →
           Node emptyPort emptyPort (traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody).k)
      (rank : Node emptyPort emptyPort (traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody).k → Nat),
      W (.mid ⟨1, by decide⟩) = true ∧
      OpenParityCert (traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody) W σ rank := by
  let F := singletonPort 2 false
  let W : Node (emptyPort ⊕ₚ F) (emptyPort ⊕ₚ F) 1 → Bool := fun _ => true
  let σ : Node (emptyPort ⊕ₚ F) (emptyPort ⊕ₚ F) 1 → Node (emptyPort ⊕ₚ F) (emptyPort ⊕ₚ F) 1 :=
    fun _ => .mid ⟨0, by decide⟩
  let rank : Node (emptyPort ⊕ₚ F) (emptyPort ⊕ₚ F) 1 → Nat
    | .inp _ => 2
    | .mid _ => 1
    | .out _ => 0
  have c : OpenParityCert exEvenFeedbackBody W σ rank := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hne ho; cases u with
      | inp _ => simp [exEvenFeedbackBody, σ, W]
      | mid _ => simp [exEvenFeedbackBody, OpenParitySys.owner] at ho
      | out _ => cases hne
    · intro _ _ _ _ _ _; rfl
    · intro u _ hne ho; cases u with
      | inp _ => exact Or.inl (by dsimp [rank, σ]; omega)
      | mid _ => simp [exEvenFeedbackBody, OpenParitySys.owner] at ho
      | out _ => cases hne
    · intro u v _ hne ho he; cases u with
      | inp p =>
        simp [exEvenFeedbackBody, OpenParitySys.owner, tensorObj, emptyPort, F, singletonPort] at ho
      | mid _ =>
        cases v with
        | inp _ => simp [exEvenFeedbackBody] at he
        | mid _ => simp [exEvenFeedbackBody] at he
        | out _ => exact Or.inl (by dsimp [rank]; omega)
      | out _ => cases hne
  refine ⟨tracedRegion W, tracedStrategy σ, tracedRank rank 3, rfl, ?_⟩
  exact cert_trace_guarded exEvenFeedbackBody 3
    (fun _ v => by cases v <;> rfl)
    (fun _ _ => rfl)
    (fun f _ => ⟨by simp [F, singletonPort], fun u _ => by
      cases u with
      | inp p => simp [exEvenFeedbackBody, OpenParitySys.prio, tensorObj, emptyPort, F, singletonPort]
      | mid _ => simp [exEvenFeedbackBody, OpenParitySys.prio, F, singletonPort]
      | out q => simp [exEvenFeedbackBody, OpenParitySys.prio, tensorObj, emptyPort, F, singletonPort]⟩)
    (fun u _ => by cases u <;> (dsimp [rank]; omega))
    c

/-- Concrete joint witness discharging `OpenParityCert`, `StratStep`, `ConsistentPlay`,
and `cert_no_odd_limsup` on the alternating infinite play `2 → 1 → 2 → 1 → ...`
of the traced even-apex feedback loop. -/
theorem exEvenFeedback_consistentPlay_witness :
    let M := traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody
    let W : Node emptyPort emptyPort M.k → Bool := fun _ => true
    let σ : Node emptyPort emptyPort M.k → Node emptyPort emptyPort M.k :=
      fun _ => .mid ⟨0, by decide⟩
    let rank : Node emptyPort emptyPort M.k → Nat
      | .mid ⟨0, _⟩ => 1
      | _ => 3
    let π : Nat → Node emptyPort emptyPort M.k :=
      fun t => if t % 2 = 0 then .mid ⟨1, by decide⟩ else .mid ⟨0, by decide⟩
    OpenParityCert M W σ rank ∧
    StratStep M W σ (π 0) (π 1) ∧
    ConsistentPlay M W σ π ∧
    ¬ (∃ T₀, (∀ t, T₀ ≤ t → M.prio (π t) ≤ 1) ∧ (∀ T, ∃ t, T ≤ t ∧ M.prio (π t) = 1)) := by
  let M := traceSys (singletonPort 2 false) emptyPort emptyPort exEvenFeedbackBody
  let W : Node emptyPort emptyPort M.k → Bool := fun _ => true
  let σ : Node emptyPort emptyPort M.k → Node emptyPort emptyPort M.k :=
    fun _ => .mid ⟨0, by decide⟩
  let rank : Node emptyPort emptyPort M.k → Nat
    | .mid ⟨0, _⟩ => 1
    | _ => 3
  let π : Nat → Node emptyPort emptyPort M.k :=
    fun t => if t % 2 = 0 then .mid ⟨1, by decide⟩ else .mid ⟨0, by decide⟩
  have hcert : OpenParityCert M W σ rank := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hne ho
      cases u with
      | inp i => exact Fin.elim0 i
      | out o => exact Fin.elim0 o
      | mid x =>
        have hx : x.val < 2 := x.isLt
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
        · have hx' : x = ⟨0, by decide⟩ := Fin.ext h0; subst hx'
          simp [M, exEvenFeedbackBody, OpenParitySys.owner] at ho
        · have hx' : x = ⟨1, by decide⟩ := Fin.ext h1; subst hx'
          exact ⟨by decide, rfl⟩
    · intro _ _ _ _ _ _; rfl
    · intro u _ hne ho
      cases u with
      | inp i => exact Fin.elim0 i
      | out o => exact Fin.elim0 o
      | mid x =>
        have hx : x.val < 2 := x.isLt
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
        · have hx' : x = ⟨0, by decide⟩ := Fin.ext h0; subst hx'
          simp [M, exEvenFeedbackBody, OpenParitySys.owner] at ho
        · have hx' : x = ⟨1, by decide⟩ := Fin.ext h1; subst hx'
          exact Or.inl (by simp [rank, σ])
    · intro u v _ hne ho he
      cases u with
      | inp i => exact Fin.elim0 i
      | out o => exact Fin.elim0 o
      | mid x =>
        cases v with
        | inp i => exact Fin.elim0 i
        | out o => exact Fin.elim0 o
        | mid y =>
          have hx : x.val < 2 := x.isLt
          have hy : y.val < 2 := y.isLt
          rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
          · have hx' : x = ⟨0, by decide⟩ := Fin.ext h0; subst hx'
            rcases (show y.val = 0 ∨ y.val = 1 by omega) with hy0 | hy1
            · have hy' : y = ⟨0, by decide⟩ := Fin.ext hy0; subst hy'
              exact absurd he (by decide)
            · have hy' : y = ⟨1, by decide⟩ := Fin.ext hy1; subst hy'
              refine Or.inr ⟨by simp [rank], by decide, fun w _ _ _ => ?_⟩
              cases w with
              | inp i => exact Fin.elim0 i
              | out o => exact Fin.elim0 o
              | mid z =>
                have hz : z.val < 2 := z.isLt
                rcases (show z.val = 0 ∨ z.val = 1 by omega) with hz0 | hz1
                · have hz' : z = ⟨0, by decide⟩ := Fin.ext hz0; subst hz'; decide
                · have hz' : z = ⟨1, by decide⟩ := Fin.ext hz1; subst hz'; decide
          · have hx' : x = ⟨1, by decide⟩ := Fin.ext h1; subst hx'
            simp [M, exEvenFeedbackBody, singletonPort, OpenParitySys.owner] at ho
  have hstep : ∀ t, StratStep M W σ (π t) (π (t + 1)) := by
    intro t
    by_cases he : t % 2 = 0
    · have ho : (t + 1) % 2 ≠ 0 := by omega
      simp only [π, he, ho, ↓reduceIte]
      exact ⟨rfl, rfl, by decide, fun _ => rfl⟩
    · have ho : (t + 1) % 2 = 0 := by omega
      simp only [π, he, ho, ↓reduceIte]
      exact ⟨rfl, rfl, by decide, fun h => by simp [M, exEvenFeedbackBody, OpenParitySys.owner] at h⟩
  have hplay : ConsistentPlay M W σ π := ⟨rfl, hstep⟩
  exact ⟨hcert, hstep 0, hplay, cert_no_odd_limsup hcert π hplay 1 (by decide)⟩

/-- Concrete `SimIso` witness on `assocL`/`assocR` for `exFeedLeft`, `hid`, `exFeedRight`. -/
theorem exAssoc_iso_witness :
    Nonempty (SimIso (idV emptyPort) (idV emptyPort) (idV emptyPort) (idV emptyPort)
      (hcomp (hcomp exFeedLeft (hid (singletonPort 2 false))) exFeedRight)
      (hcomp exFeedLeft (hcomp (hid (singletonPort 2 false)) exFeedRight))) := by
  let M₁ := exFeedLeft
  let M₂ := hid (singletonPort 2 false)
  let M₃ := exFeedRight
  refine ⟨⟨assocL M₁ M₂ M₃, assocR M₁ M₂ M₃, ?_, ?_, ?_, ?_⟩⟩
  · intro u; cases u <;> rfl
  · intro v; cases v <;> rfl
  · intro u v
    cases u with
    | inp i => exact Fin.elim0 i
    | out o => exact Fin.elim0 o
    | mid x =>
      cases v with
      | inp i => exact Fin.elim0 i
      | out o => exact Fin.elim0 o
      | mid y =>
        have hx : x.val < 3 := by have := x.isLt; exact this
        have hy : y.val < 3 := by have := y.isLt; exact this
        rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by omega) with hxv | hxv | hxv <;>
        rcases (show y.val = 0 ∨ y.val = 1 ∨ y.val = 2 by omega) with hyv | hyv | hyv
        · rw [show x = ⟨0, by decide⟩ from Fin.ext hxv, show y = ⟨0, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨0, by decide⟩ from Fin.ext hxv, show y = ⟨1, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨0, by decide⟩ from Fin.ext hxv, show y = ⟨2, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨1, by decide⟩ from Fin.ext hxv, show y = ⟨0, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨1, by decide⟩ from Fin.ext hxv, show y = ⟨1, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨1, by decide⟩ from Fin.ext hxv, show y = ⟨2, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨2, by decide⟩ from Fin.ext hxv, show y = ⟨0, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨2, by decide⟩ from Fin.ext hxv, show y = ⟨1, by decide⟩ from Fin.ext hyv]; decide
        · rw [show x = ⟨2, by decide⟩ from Fin.ext hxv, show y = ⟨2, by decide⟩ from Fin.ext hyv]; decide
  · intro u; cases u <;> rfl

/-- Open single-wire feedback body on an **odd** ($\mu$ / inductive) port of priority `1`:
`inp (inr 0) → out (inr 0)`. Acyclic before tracing; tracing forms the odd self-loop `p ← p`. -/
def exOddWireBody :
    OpenParitySys (emptyPort ⊕ₚ singletonPort 1 false) (emptyPort ⊕ₚ singletonPort 1 false) where
  k := 0
  intPrio := Fin.elim0
  intOwner := Fin.elim0
  edge := fun u v =>
    match u, v with
    | .inp _, .out _ => true
    | _, _ => false

/-- The traced odd wire `p ← p` has one internal node of priority `1` with a self-loop. -/
def tracedOddLoop : OpenParitySys emptyPort emptyPort :=
  traceSys (singletonPort 1 false) emptyPort emptyPort exOddWireBody

/-- **Necessity of the Even-Apex Guard (`#tooth`)**:
The acyclic open wire `exOddWireBody` on an **odd** ($\mu$) port of priority `1` admits a
valid interval-dominated certificate covering all nodes, YET its trace `tracedOddLoop`
(`p ← p`) admits NO valid `OpenParityCert` containing the feedback node. -/
#tooth odd_trace_refutation :
    (∃ W σ rank, W (.inp ⟨0, by decide⟩) = true ∧ OpenParityCert exOddWireBody W σ rank) ∧
    (¬ ∃ W σ rank, W (.mid ⟨0, by decide⟩) = true ∧ OpenParityCert tracedOddLoop W σ rank) := by
  constructor
  · let W : Node (emptyPort ⊕ₚ singletonPort 1 false) (emptyPort ⊕ₚ singletonPort 1 false) 0 → Bool :=
      fun _ => true
    let σ : Node (emptyPort ⊕ₚ singletonPort 1 false) (emptyPort ⊕ₚ singletonPort 1 false) 0 →
            Node (emptyPort ⊕ₚ singletonPort 1 false) (emptyPort ⊕ₚ singletonPort 1 false) 0 :=
      fun _ => .out ⟨0, by decide⟩
    let rank : Node (emptyPort ⊕ₚ singletonPort 1 false) (emptyPort ⊕ₚ singletonPort 1 false) 0 → Nat
      | .inp _ => 1
      | _ => 0
    refine ⟨W, σ, rank, rfl, ?_, ?_, ?_, ?_⟩
    · intro u _ hne _; cases u with
      | inp _ => simp [exOddWireBody, σ, W]
      | mid x => exact Fin.elim0 x
      | out _ => cases hne
    · intro _ _ _ _ _ _; rfl
    · intro u _ hne _; cases u with
      | inp _ => exact Or.inl (by dsimp [rank, σ]; omega)
      | mid x => exact Fin.elim0 x
      | out _ => cases hne
    · intro u _ _ hne ho; cases u with
      | inp p =>
        simp [exOddWireBody, OpenParitySys.owner, tensorObj, emptyPort, singletonPort] at ho
      | mid x => exact Fin.elim0 x
      | out _ => cases hne
  · rintro ⟨W, σ, rank, hw, cert⟩
    let node0 : Node emptyPort emptyPort tracedOddLoop.k := .mid ⟨0, by decide⟩
    have ho : tracedOddLoop.owner node0 = false := rfl
    obtain ⟨hedge, _⟩ := cert.even_move node0 hw rfl ho
    have hσ0 : σ node0 = node0 := by
      cases h : σ node0 with
      | inp i => exact Fin.elim0 i
      | out o => exact Fin.elim0 o
      | mid x =>
        have : x.val = 0 := by have := x.isLt; simp [tracedOddLoop, traceSys, exOddWireBody, singletonPort] at this; omega
        exact congrArg Node.mid (Fin.ext this)
    have hprog := cert.even_progress node0 hw rfl ho
    rw [hσ0] at hprog
    rcases hprog with hlt | ⟨_, heven, _⟩
    · exact Nat.lt_irrefl _ hlt
    · simp [tracedOddLoop, traceSys, OpenParitySys.prio, exOddWireBody, singletonPort, node0] at heven

/-- Weakened interval step dropping the even-parity requirement (`M.prio v % 2 = 0`). -/
def WeakOddApexStep {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool) (rank : Node I O M.k → Nat)
    (u v : Node I O M.k) : Prop :=
  rank v < rank u ∨
  (rank u ≤ rank v ∧
    ∀ w, W w = true → rank u ≤ rank w → rank w ≤ rank v → M.prio w ≤ M.prio v)

/-- **Unsoundness of Dropping Even-Apex Parity (`#tooth`)**:
Weakening `IntervalStep` by removing `M.prio v % 2 = 0` accepts the odd self-loop
`tracedOddLoop` (`p ← p`, priority `1`) even though its unique cycle has odd maximum priority `1`. -/
#tooth odd_apex_unsound :
    let node0 : Node emptyPort emptyPort tracedOddLoop.k := .mid ⟨0, by decide⟩
    WeakOddApexStep tracedOddLoop (fun _ => true) (fun _ => 0) node0 node0 ∧
    tracedOddLoop.edge node0 node0 = true ∧
    tracedOddLoop.prio node0 = 1 := by
  refine ⟨Or.inr ⟨Nat.le_refl 0, fun w _ _ _ => ?_⟩, by decide, rfl⟩
  cases w with
  | inp i => exact Fin.elim0 i
  | out o => exact Fin.elim0 o
  | mid x =>
    have : x.val = 0 := by have := x.isLt; simp [tracedOddLoop, traceSys, exOddWireBody, singletonPort] at this; omega
    have hx : x = ⟨0, by decide⟩ := Fin.ext this
    rw [hx]; exact Nat.le_refl _

/-- Weakened progress step replacing strict rank descent `<` with non-strict `≤`. -/
def WeakNonStrictStep {I O : PortSig} (M : OpenParitySys I O) (rank : Node I O M.k → Nat)
    (u v : Node I O M.k) : Prop :=
  rank v ≤ rank u

/-- **Unsoundness of Non-Strict Rank Descent (`#tooth`)**:
Replacing strict descent `rank v < rank u` with `rank v ≤ rank u` admits the odd self-loop
`tracedOddLoop` (`p ← p`, priority `1`) at constant rank `0`. -/
#tooth nonstrict_descent_unsound :
    let node0 : Node emptyPort emptyPort tracedOddLoop.k := .mid ⟨0, by decide⟩
    WeakNonStrictStep tracedOddLoop (fun _ => 0) node0 node0 ∧
    tracedOddLoop.edge node0 node0 = true ∧
    tracedOddLoop.prio node0 % 2 = 1 :=
  ⟨Nat.le_refl 0, by decide, rfl⟩

#assert_std_axioms
  compV_idL compV_idR compV_assoc tensorHom_id tensorHom_comp swapPort_involutive
  vcomp2_idL vcomp2_idR vcomp2_assoc idH2_idV idH2_compV hcomp2_idV2
  middle_four_interchange assocL_assocR assocR_assocL leftUnitor_natural rightUnitor_natural
  tensorSq_vcomp2 cert_no_odd_limsup cert_every_cycle_even_max cert_pullback_iso
  cert_hcomp_linear pasteRanksCounted_steps_eq cert_trace_guarded
  exFeed_hcomp_certified exEvenFeedback_trace_certified exEvenFeedback_consistentPlay_witness
  exAssoc_iso_witness odd_trace_refutation odd_apex_unsound nonstrict_descent_unsound

end Dsig.Logic.OpenFixDoubleCat
