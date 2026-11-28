import Dsig.Piop.Ir

/-! An open module denotes the relation on valuations induced by its two port
maps and its private constraints. Gluing the port maps forms a cospan of wires.
On valuations the same operation is a pullback. Boundaries are lists so repeated
queries and overlapping supply tables survive composition. -/
namespace Dsig.Category

open Dsig.Piop
open CommRingOps LawfulCommRing
set_option autoImplicit false

inductive BusInteraction where
  | query (key : Fp61)
  | table (key : Fp61) (multiplicity : Nat)
  deriving DecidableEq, Repr

namespace BusInteraction

def key : BusInteraction → Fp61
  | .query x | .table x _ => x

def demand : BusInteraction → Nat
  | .query _ => 1
  | .table _ _ => 0

def supply : BusInteraction → Nat
  | .query _ => 0
  | .table _ m => m

end BusInteraction

abbrev Boundary := List BusInteraction

/-- Each term uses the denominator D(X) = ∏ (X-k) over the common pole list.
Its numerator basis at k is D(X)/(X-k), formed without division. -/
def basis (poles : List Fp61) (k : Fp61) := charPoly (poles.erase k)

theorem basis_clears (poles : List Fp61) {k : Fp61} (hk : k ∈ poles) :
    mulLinFactor k (basis poles k) = charPoly poles :=
  (charPoly_perm (perm_extract hk)).symm

def numerator (poles : List Fp61) (weight : BusInteraction → Nat) :
    Boundary → UniPoly Fp61
  | [] => ⟨[]⟩
  | e :: es => ((basis poles e.key).scale (Fp61.ofNat (weight e))).add
      (numerator poles weight es)

def cleared (poles : List Fp61) (es : Boundary) : UniPoly Fp61 :=
  (numerator poles BusInteraction.demand es).sub (numerator poles BusInteraction.supply es)

def mass (weight : BusInteraction → Nat) (k : Fp61) : Boundary → Nat
  | [] => 0
  | e :: es => (if k = e.key then weight e else 0) + mass weight k es

private theorem numerator_append (p : List Fp61) (w : BusInteraction → Nat)
    (a b : Boundary) (i : Nat) :
    (numerator p w (a ++ b)).coeff i =
      add ((numerator p w a).coeff i) ((numerator p w b).coeff i) := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons e es ih => simp only [List.cons_append, numerator, UniPoly.coeff_add, ih, add_assoc]

/-- Coefficient identity over the polynomial ring, even for degrees above
the cardinality of the evaluation field. Both fractions use D(X). -/
theorem kirchhoff_formal (p : List Fp61) (a b : Boundary) :
    PolyZeroEq (cleared p (a ++ b)) ((cleared p a).add (cleared p b)) := by
  apply (polyZeroEq_iff_getCoeff ..).2
  intro i
  change (cleared p (a ++ b)).coeff i = ((cleared p a).add (cleared p b)).coeff i
  simp only [cleared, UniPoly.coeff_add, UniPoly.coeff_sub, numerator_append, add_sub_sub_comm]

theorem kirchhoff_add (p : List Fp61) (a b : Boundary) (γ : Fp61) :
    (cleared p (a ++ b)).eval γ = add ((cleared p a).eval γ) ((cleared p b).eval γ) :=
  (polyZeroEq_eval (kirchhoff_formal p a b) γ).trans (UniPoly.eval_add ..)

private theorem numerator_at_pole {p : List Fp61} {k : Fp61} (hk : k ∈ p)
    (w : BusInteraction → Nat) (es : Boundary) :
    (numerator p w es).eval k = mul (Fp61.ofNat (mass w k es)) ((basis p k).eval k) := by
  induction es with
  | nil => exact (zero_mul _).symm
  | cons e es ih =>
    simp only [numerator, UniPoly.eval_add, UniPoly.eval_scale, mass, ih]
    by_cases he : k = e.key
    · rw [ite_eq_left he, Fp61.ofNat_add_ring, right_distrib, he]
    · have hz := (charPoly_eval_eq_zero_iff k (p.erase e.key)).2
          ((mem_erase_other he).2 hk)
      simp only [basis, hz, mul_zero, zero_add, ite_eq_right he, Nat.zero_add]

/-- Remove high zero coefficients so cancellation can lower the degree used
by the root bound. Coefficients are stored in ascending order. -/
def trimZeros : List Fp61 → List Fp61
  | [] => []
  | a :: as =>
    match trimZeros as with
    | [] => if a = zero then [] else [a]
    | b :: bs => a :: b :: bs

private theorem trimZeros_length (cs : List Fp61) : (trimZeros cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons a cs ih =>
    cases ht : trimZeros cs with
    | nil => simp only [trimZeros, ht]; split <;> simp
    | cons b bs =>
      rw [ht] at ih
      simpa only [trimZeros,ht,List.length_cons] using Nat.succ_le_succ ih

private theorem trimZeros_eval (cs : List Fp61) (x : Fp61) :
    UniPoly.evalCoeffs (trimZeros cs) x = UniPoly.evalCoeffs cs x := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    cases ht : trimZeros cs with
    | nil =>
      rw [ht] at ih
      simp only [trimZeros,ht,UniPoly.evalCoeffs,← ih,UniPoly.evalCoeffs,mul_zero,add_zero]
      split
      · rename_i ha; exact ha.symm
      · simp only [UniPoly.evalCoeffs,mul_zero,add_zero]
    | cons b bs =>
      rw [ht] at ih
      simp only [trimZeros, ht, UniPoly.evalCoeffs] at ih ⊢
      rw [ih]

def degree (p : UniPoly Fp61) : Nat := (trimZeros p.coeffs).length - 1

/-- The numeric bounds apply to aggregate multiplicities at a pole, including
overlaps between modules. A full field characteristic of unmatched queries
would otherwise disappear. The degree may be any verified coefficient bound. -/
theorem openPiop_kirchhoff_sound (left right : Boundary) (p S : List Fp61) (d : Nat)
    (unique : p.Nodup) (cover : ∀ e ∈ left ++ right, e.key ∈ p)
    (samples : S.Nodup) (degreeBound : degree (cleared p (left ++ right)) ≤ d)
    (enough : d < S.length)
    (bounded : ∀ k ∈ p, mass BusInteraction.demand k (left ++ right) < p61 ∧
      mass BusInteraction.supply k (left ++ right) < p61)
    (balanced : ∀ γ ∈ S, (cleared p (left ++ right)).eval γ = zero) :
    ∀ k, mass BusInteraction.demand k (left ++ right) =
      mass BusInteraction.supply k (left ++ right) := by
  let es := left ++ right
  let normalized : UniPoly Fp61 := ⟨trimZeros (cleared p es).coeffs⟩
  have normalize (x : Fp61) : normalized.eval x = (cleared p es).eval x := trimZeros_eval _ x
  have hall : S.filter (fun γ => decide (normalized.eval γ = zero)) = S :=
    List.filter_eq_self.mpr fun γ h => decide_eq_true ((normalize γ).trans (balanced γ h))
  have len : normalized.coeffs.length ≤ d + 1 := by
    change normalized.coeffs.length - 1 ≤ d at degreeBound
    omega
  have hz := all_zero_of_roots_gt_deg d normalized S samples len (by rw [hall]; exact enough)
  intro k
  by_cases hk : k ∈ p
  · have h := (normalize k).symm.trans (UniPoly.evalCoeffs_eq_zero_of_all_zero k _ hz)
    rw [cleared, UniPoly.eval_sub, numerator_at_pole hk, numerator_at_pole hk] at h
    have eq := LawfulIntegralDomain.mul_right_cancel
      (charPoly_eval_ne_zero_of_not_mem (List.nodup_cons.mp ((perm_extract hk).nodup_iff.mp unique)).1) (eq_of_sub_eq_zero h)
    have hv := congrArg Fp61.val eq
    simpa only [Fp61.ofNat, Nat.mod_eq_of_lt (bounded k hk).1,
      Nat.mod_eq_of_lt (bounded k hk).2, es] using hv
  · have absent (xs : Boundary) (w : BusInteraction → Nat) (h : ∀ e ∈ xs, e.key ∈ p) :
        mass w k xs = 0 := by
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        have ne : k ≠ e.key := fun he => hk (he ▸ h e (.head _))
        simp [mass, ne, ih (fun t ht => h t (.tail _ ht))]
    rw [absent _ _ cover, absent _ _ cover]

private theorem cleared_length (p : List Fp61) (es : Boundary) (cover : ∀ e ∈ es, e.key ∈ p) :
    (cleared p es).coeffs.length ≤ p.length := by
  have bound (w : BusInteraction → Nat) : (numerator p w es).coeffs.length ≤ p.length := by
    induction es with
    | nil => exact Nat.zero_le _
    | cons e es ih =>
      have hk := cover e (.head _)
      have ht := ih fun a ha => cover a (.tail _ ha)
      have h := UniPoly.addCoeffs_length_le
        (((basis p e.key).scale (Fp61.ofNat (w e))).coeffs) (numerator p w es).coeffs
      have hp := (perm_extract hk).length_eq
      simp only [UniPoly.scale, List.length_map, basis, charPoly_length] at h
      simp only [List.length_cons] at hp
      exact Nat.le_trans h (Nat.max_le.mpr ⟨by omega,ht⟩)
  exact Nat.le_trans (UniPoly.subCoeffs_length_le ..) (Nat.max_le.mpr ⟨bound _,bound _⟩)

/-- The verifier derives its degree budget from the common pole list.
Omitting a key, repeating a challenge or wrapping a residue rejects. -/
def checkBoundary (p S : List Fp61) (es : Boundary) : Bool :=
  decide p.Nodup && es.all (fun e => decide (e.key ∈ p)) && decide S.Nodup &&
  decide (p.length - 1 < S.length) && p.all (fun k =>
    decide (mass BusInteraction.demand k es < p61 ∧ mass BusInteraction.supply k es < p61)) &&
  S.all (fun γ => decide ((cleared p es).eval γ = zero))

theorem checkBoundary_sound {p S : List Fp61} {a b : Boundary}
    (h : checkBoundary p S (a ++ b) = true) : ∀ k,
    mass BusInteraction.demand k (a ++ b) = mass BusInteraction.supply k (a ++ b) := by
  simp only [checkBoundary, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨nd,cover⟩,samples⟩,size⟩,bounds⟩,balance⟩ := h
  have len := cleared_length p _ cover
  have trim := trimZeros_length (cleared p (a ++ b)).coeffs
  exact openPiop_kirchhoff_sound a b p S _ nd cover samples (by unfold degree; omega) size bounds balance

private theorem mass_pos_iff (w : BusInteraction → Nat) (k : Fp61) (es : Boundary) :
    0 < mass w k es ↔ ∃ e ∈ es, k = e.key ∧ 0 < w e := by
  induction es with
  | nil =>
    exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun ⟨_,mem,_⟩ => nomatch mem⟩
  | cons e es ih =>
    have pos (x y : Nat) : 0 < x + y ↔ 0 < x ∨ 0 < y := by
      cases x with
      | zero => simp only [Nat.zero_add, Nat.lt_irrefl, false_or]
      | succ n => exact ⟨fun _ => .inl (Nat.zero_lt_succ n),
          fun _ => Nat.add_pos_left (Nat.zero_lt_succ n) y⟩
    simp only [mass, pos]
    constructor
    · rintro (head | tail)
      · split at head
        · rename_i he; exact ⟨e,.head _,he,head⟩
        · exact False.elim (Nat.not_lt_zero _ head)
      · obtain ⟨t,hm,ht⟩ := ih.mp tail
        exact ⟨t,.tail _ hm,ht⟩
    · rintro ⟨t,mem,he,hw⟩
      rcases List.mem_cons.mp mem with rfl | hm
      · exact .inl (by rwa [ite_eq_left he])
      · exact .inr (ih.mpr ⟨t,hm,he,hw⟩)

theorem query_has_supplier {a b : Boundary} {p S : List Fp61} {k : Fp61}
    (h : checkBoundary p S (a ++ b) = true) (hq : .query k ∈ a ++ b) :
    ∃ m, .table k m ∈ a ++ b ∧ 0 < m := by
  have pos := (mass_pos_iff BusInteraction.demand k (a ++ b)).2 ⟨.query k,hq,rfl,Nat.zero_lt_one⟩
  rw [checkBoundary_sound h k] at pos
  obtain ⟨e,mem,he,hm⟩ := (mass_pos_iff ..).1 pos
  cases e with
  | query _ => exact False.elim (Nat.not_lt_zero _ hm)
  | table x m => exact ⟨m,he ▸ mem,hm⟩

structure OpenPiop (L R : Type) where
  accepts : L → R → Boundary → Prop

namespace OpenPiop

variable {L M N R : Type}

/-- Existentially hide the internal port and retain the signed boundary. -/
def compose (a : OpenPiop L M) (b : OpenPiop M R) : OpenPiop L R where
  accepts l r bus := ∃ mid u v, a.accepts l mid u ∧ b.accepts mid r v ∧ bus = u ++ v

def parallel (a : OpenPiop L M) (b : OpenPiop N R) : OpenPiop (L × N) (M × R) where
  accepts l r bus := ∃ u v, a.accepts l.1 r.1 u ∧ b.accepts l.2 r.2 v ∧ bus = u ++ v

theorem parallel_conservation (a : OpenPiop L M) (b : OpenPiop N R) {l r bus}
    (h : (a.parallel b).accepts l r bus) (p : List Fp61) :
    ∃ u v, a.accepts l.1 r.1 u ∧ b.accepts l.2 r.2 v ∧
      ∀ γ, (cleared p bus).eval γ = add ((cleared p u).eval γ) ((cleared p v).eval γ) := by
  obtain ⟨u, v, ha, hb, rfl⟩ := h
  exact ⟨u, v, ha, hb, kirchhoff_add p u v⟩

/-- Closing the bus after parallel composition pins the combined demand and
supply at every key, even when neither component balances in isolation. -/
theorem parallel_closed_sound (a : OpenPiop L M) (b : OpenPiop N R) {l r bus p S}
    (runs : (a.parallel b).accepts l r bus) (closed : checkBoundary p S bus = true) :
    ∃ u v, a.accepts l.1 r.1 u ∧ b.accepts l.2 r.2 v ∧ bus = u ++ v ∧
      ∀ k, mass BusInteraction.demand k (u ++ v) = mass BusInteraction.supply k (u ++ v) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := runs
  exact ⟨u,v,ha,hb,rfl,checkBoundary_sound closed⟩

end OpenPiop

theorem openPiop_compose_assoc {L M N R : Type} (a : OpenPiop L M)
    (b : OpenPiop M N) (c : OpenPiop N R) (l : L) (r : R) (bus : Boundary) :
    ((a.compose b).compose c).accepts l r bus ↔ (a.compose (b.compose c)).accepts l r bus := by
  constructor
  · rintro ⟨n, _, w, ⟨m, u, v, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨m, u, v ++ w, ha, ⟨n, v, w, hb, hc, rfl⟩, List.append_assoc ..⟩
  · rintro ⟨m, u, _, ha, ⟨n, v, w, hb, hc, rfl⟩, rfl⟩
    exact ⟨n, u ++ v, w, ⟨m, u, v, ha, hb, rfl⟩, hc, (List.append_assoc ..).symm⟩

theorem openPiop_parallel_assoc {L M N P Q R : Type} (a : OpenPiop L P)
    (b : OpenPiop M Q) (c : OpenPiop N R) (l : L) (m : M) (n : N)
    (p : P) (q : Q) (r : R) (es : Boundary) :
    ((a.parallel b).parallel c).accepts ((l,m),n) ((p,q),r) es ↔
      (a.parallel (b.parallel c)).accepts (l,(m,n)) (p,(q,r)) es := by
  constructor
  · rintro ⟨_,w,⟨u,v,ha,hb,rfl⟩,hc,rfl⟩
    exact ⟨u,v ++ w,ha,⟨v,w,hb,hc,rfl⟩,List.append_assoc ..⟩
  · rintro ⟨u,_,ha,⟨v,w,hb,hc,rfl⟩,rfl⟩
    exact ⟨u ++ v,w,⟨u,v,ha,hb,rfl⟩,hc,(List.append_assoc ..).symm⟩

/-- A decorated cospan of wire names. Private columns are wires outside the
images of the two legs. The decoration may hide further local witnesses. -/
structure WireCospan (L R : Type) where
  Wire : Type
  inlet : L → Wire
  outlet : R → Wire
  localRun : (Wire → Fp61) → Boundary → Prop

namespace WireCospan
variable {L M R : Type}

def denote (a : WireCospan L R) : OpenPiop (L → Fp61) (R → Fp61) where
  accepts l r es := ∃ v, v ∘ a.inlet = l ∧ v ∘ a.outlet = r ∧ a.localRun v es

inductive Seam (a : WireCospan L M) (b : WireCospan M R) :
    Sum a.Wire b.Wire → Sum a.Wire b.Wire → Prop where
  | port (m : M) : Seam a b (.inl (a.outlet m)) (.inr (b.inlet m))

def leftWire (a : WireCospan L M) (b : WireCospan M R) (i : a.Wire) :
    Quot (Seam a b) := Quot.mk _ (.inl i)

def rightWire (a : WireCospan L M) (b : WireCospan M R) (i : b.Wire) :
    Quot (Seam a b) := Quot.mk _ (.inr i)

theorem shared_wire (a : WireCospan L M) (b : WireCospan M R) (m : M) :
    leftWire a b (a.outlet m) = rightWire a b (b.inlet m) := Quot.sound (.port m)

def descend {X : Type} (a : WireCospan L M) (b : WireCospan M R)
    (f : a.Wire → X) (g : b.Wire → X) (agree : ∀ m, f (a.outlet m) = g (b.inlet m)) :
    Quot (Seam a b) → X :=
  Quot.lift (Sum.elim f g) (fun _ _ edge => by cases edge with | port m => exact agree m)

/-- The extension along the glued legs is unique for every codomain. -/
theorem pushout_unique {X : Type} (a : WireCospan L M) (b : WireCospan M R)
    (f : a.Wire → X) (g : b.Wire → X) (agree : ∀ m, f (a.outlet m) = g (b.inlet m))
    (h : Quot (Seam a b) → X) (hl : ∀ w, h (leftWire a b w) = f w)
    (hr : ∀ w, h (rightWire a b w) = g w) :
    h = descend a b f g agree := by
  funext w
  induction w using Quot.ind with
  | _ s => cases s with
           | inl x => exact hl x
           | inr y => exact hr y

def glue (a : WireCospan L M) (b : WireCospan M R) : WireCospan L R where
  Wire := Quot (Seam a b)
  inlet := leftWire a b ∘ a.inlet
  outlet := rightWire a b ∘ b.outlet
  localRun v es := ∃ u w, a.localRun (v ∘ leftWire a b) u ∧
    b.localRun (v ∘ rightWire a b) w ∧ es = u ++ w

/-- Valuations of the wire pushout are precisely the compatible local runs.
This identifies relational composition with actual sharing of wire names. -/
theorem denote_glue (a : WireCospan L M) (b : WireCospan M R) (l : L → Fp61)
    (r : R → Fp61) (es : Boundary) :
    (a.glue b).denote.accepts l r es ↔ (a.denote.compose b.denote).accepts l r es := by
  constructor
  · rintro ⟨v,hl,hr,u,w,ha,hb,hbus⟩
    refine ⟨(v ∘ leftWire a b) ∘ a.outlet,u,w,⟨_,hl,rfl,ha⟩,⟨_,?_,hr,hb⟩,hbus⟩
    exact funext fun m => congrArg v (shared_wire a b m).symm
  · rintro ⟨mid,u,w,⟨f,hl,h₁,ha⟩,⟨g,h₂,hr,hb⟩,hbus⟩
    have agree := congrFun (h₁.trans h₂.symm)
    exact ⟨descend a b f g agree,hl,hr,u,w,ha,hb,hbus⟩

end WireCospan

abbrev WitnessPort (n : Nat) := Fin n → Fp61

/-- Attach a public commitment at the output port before hiding the wire. -/
def sealOutput {L Y : Type} (a : OpenPiop L Y) (commit : Y → WideAnchor)
    (anchor : WideAnchor) : OpenPiop L Y where
  accepts l y u := commit y = anchor ∧ a.accepts l y u

theorem sharedPort_compose_zero_bindAdv {L R : Type} {n : Nat}
    (a : OpenPiop L (WitnessPort n)) (b : OpenPiop (WitnessPort n) R)
    (commit : WitnessPort n → WideAnchor) (anchor : WideAnchor) {l r bus}
    (h : ((sealOutput a commit anchor).compose b).accepts l r bus) :
    ∃ y u v, commit y = anchor ∧ a.accepts l y u ∧ b.accepts y r v ∧ bus = u ++ v := by
  obtain ⟨y,u,v,⟨hc,ha⟩,hb,he⟩ := h
  exact ⟨y,u,v,hc,ha,hb,he⟩

theorem tooth_disjoint_commits_without_port_allows_splice :
    let commit := fun b : Bool => WideAnchor.mk [if b then 1 else 0]
    let a : OpenPiop Unit Bool := ⟨fun _ y u => y = true ∧ u = []⟩
    let b : OpenPiop Bool Unit := ⟨fun y _ v => y = false ∧ v = []⟩
    (sealOutput a commit (commit true)).accepts () true [] ∧
    commit false ≠ commit true ∧ b.accepts false () [] ∧ ¬ (a.compose b).accepts () () [] := by
  refine ⟨⟨rfl,rfl,rfl⟩, by decide, ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨_,_,_,⟨rfl,_⟩,⟨h,_⟩,_⟩
  contradiction

theorem tooth_open_bus_unbalanced_rejected :
    let p := [Fp61.ofNat 7]
    let a := [BusInteraction.query (Fp61.ofNat 7), .query (Fp61.ofNat 7)]
    let b := [BusInteraction.table (Fp61.ofNat 7) 1]
    let S := [Fp61.ofNat 11]
    checkBoundary p S (a ++ b) = false ∧
    checkBoundary p S (a ++ b ++ b) = true := by decide

/-- **Layer-1 Ideal Anchor Interpolant Soundness (`frameA_to_frameB_interpolant_ideal`)**:
    Against an ideal / value-binding commitment oracle, two frames agreeing on `anchor` unconditionally
    discharge `A x y₁ ∧ B y₂ z → Goal` via Craig/port interpolant `I` (zero collision disjunct). -/
theorem frameA_to_frameB_interpolant_ideal {X Y Z Salt : Type}
    (commit : Y × Salt → WideAnchor)
    (hValInj : ∀ y₁ y₂ r₁ r₂, commit (y₁, r₁) = commit (y₂, r₂) → y₁ = y₂)
    (anchor : WideAnchor)
    (A : X → Y → Prop) (I : Y → Prop) (B : Y → Z → Prop) (Goal : Prop)
    (legA : ∀ x y r, commit (y, r) = anchor → A x y → I y)
    (legB : ∀ y z r, commit (y, r) = anchor → I y → B y z → Goal)
    {x : X} {y₁ y₂ : Y} {z : Z} {r₁ r₂ : Salt}
    (h₁ : commit (y₁, r₁) = anchor) (h₂ : commit (y₂, r₂) = anchor) :
    A x y₁ ∧ B y₂ z → Goal := by
  have hy : y₁ = y₂ := hValInj y₁ y₂ r₁ r₂ (h₁.trans h₂.symm)
  subst hy
  exact fun ⟨ha, hb⟩ => legB y₁ z r₂ h₂ (legA x y₁ r₁ h₁ ha) hb

/-- **Layer-2 Computable `Type`-Valued Interpolant / Collision Extractor (`extractFrameInterpolant`)**:
    Deterministically returns either the composed goal witness `PLift (A x y₁ ∧ B y₂ z → Goal)` or
    an explicit `ConcreteCollision commit` pair in `Type` (different salts for `y₁ = y₂` are harmless). -/
def extractFrameInterpolant {X Y Z Salt : Type} [DecidableEq Y]
    (commit : Y × Salt → WideAnchor) (anchor : WideAnchor)
    (A : X → Y → Prop) (I : Y → Prop) (B : Y → Z → Prop) (Goal : Prop)
    (legA : ∀ x y r, commit (y, r) = anchor → A x y → I y)
    (legB : ∀ y z r, commit (y, r) = anchor → I y → B y z → Goal)
    {x : X} {y₁ y₂ : Y} {z : Z} {r₁ r₂ : Salt}
    (h₁ : commit (y₁, r₁) = anchor) (h₂ : commit (y₂, r₂) = anchor) :
    Sum (PLift (A x y₁ ∧ B y₂ z → Goal)) (ConcreteCollision commit) :=
  if he : y₁ = y₂ then
    .inl ⟨by subst he; exact fun ⟨ha, hb⟩ => legB y₁ z r₂ h₂ (legA x y₁ r₁ h₁ ha) hb⟩
  else
    .inr ⟨(y₁, r₁), (y₂, r₂), fun h => he (congrArg Prod.fst h), h₁.trans h₂.symm⟩

/-! ## Partial Commutative Monoid (`PCM`) Resource & Overflow Grading on OpenPIOPs

Following Earnshaw, Nester & Román (*Resource Theory of Graded Monoidal Categories*, Nov 2026,
`arXiv:2603.16375`), `OpenPiop` morphisms carry a Partial Commutative Monoid (`PCM`) grade
combining:
1. Bounded `LogUp` pole mass (`demandCap < p61 ∧ supplyCap < p61`), statically discharging the
   no-wraparound side-condition of `openPiop_kirchhoff_sound` whenever `paddResourceGrade` is defined, and
2. Disjoint one-shot nullifier sets (`nullifiers₁ ∩ nullifiers₂ = ∅`).
-/

/-- Constructive Partial Commutative Monoid (`PCM`) with `Option`-valued partial addition `padd`,
    encoding static resource disjointness and modular-overflow bounds on open monoidal diagrams. -/
structure PartialCommMonoid (G : Type) where
  zero : G
  padd : G → G → Option G
  padd_zero_left : ∀ g : G, padd zero g = some g
  padd_comm_defined : ∀ a b : G, (padd a b).isSome = (padd b a).isSome
  padd_assoc : ∀ a b c : G,
    (padd a b).bind (fun ab => padd ab c) = (padd b c).bind (fun bc => padd a bc)

/-- Combined bounded-mass (`< p61`) and disjoint-nullifier grade for `OpenPiop` modules:
    composition is statically defined iff aggregate demand/supply stay strictly below `p61`
    (discharging the modular wraparound side-condition of `openPiop_kirchhoff_sound`) AND
    one-shot nullifier sets are pairwise disjoint. -/
structure ResourceGrade where
  demandCap : Nat
  supplyCap : Nat
  nullifiers : List Nat
  hDemand : demandCap < p61
  hSupply : supplyCap < p61
  deriving DecidableEq

def paddResourceGrade (g₁ g₂ : ResourceGrade) : Option ResourceGrade :=
  if hCap : g₁.demandCap + g₂.demandCap < p61 ∧ g₁.supplyCap + g₂.supplyCap < p61 then
    if g₁.nullifiers.all (fun n => decide (n ∉ g₂.nullifiers)) then
      some ⟨g₁.demandCap + g₂.demandCap, g₁.supplyCap + g₂.supplyCap,
            g₁.nullifiers ++ g₂.nullifiers, hCap.1, hCap.2⟩
    else
      none
  else
    none

private theorem disjoint_all_symm (xs ys : List Nat) :
    xs.all (fun n => decide (n ∉ ys)) = ys.all (fun m => decide (m ∉ xs)) := by
  by_cases h : xs.all (fun n => decide (n ∉ ys)) = true
  · rw [h]
    symm
    rw [List.all_eq_true]
    intro m hm
    rw [List.all_eq_true] at h
    exact decide_eq_true fun hmx => of_decide_eq_true (h m hmx) hm
  · have hf : xs.all (fun n => decide (n ∉ ys)) = false := Bool.eq_false_iff.mpr h
    rw [hf]
    symm
    cases hr : ys.all (fun m => decide (m ∉ xs))
    · rfl
    · exfalso
      rw [List.all_eq_true] at hr
      have hTrue : xs.all (fun n => decide (n ∉ ys)) = true := by
        rw [List.all_eq_true]
        intro n hn
        exact decide_eq_true fun hny => of_decide_eq_true (hr n hny) hn
      rw [hf] at hTrue; cases hTrue

private theorem disjoint_three_iff (xs ys zs : List Nat) :
    (xs.all (fun n => decide (n ∉ ys)) && (xs ++ ys).all (fun n => decide (n ∉ zs))) =
    (ys.all (fun n => decide (n ∉ zs)) && xs.all (fun n => decide (n ∉ ys ++ zs))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_append, List.all_eq_true, decide_eq_true_eq, List.mem_append, not_or]
  exact ⟨fun ⟨hxy, hxz, hyz⟩ => ⟨hyz, fun n hn => ⟨hxy n hn, hxz n hn⟩⟩,
         fun ⟨hyz, hx⟩ => ⟨fun n hn => (hx n hn).1, fun n hn => (hx n hn).2, hyz⟩⟩

def resourceGradePcm : PartialCommMonoid ResourceGrade where
  zero := ⟨0, 0, [], by decide, by decide⟩
  padd := paddResourceGrade
  padd_zero_left := fun g => by
    cases g with
    | mk d s ns hd hs =>
      simp [paddResourceGrade, hd, hs]
  padd_comm_defined := fun a b => by
    unfold paddResourceGrade
    by_cases h1 : a.demandCap + b.demandCap < p61 ∧ a.supplyCap + b.supplyCap < p61
    · have h2 : b.demandCap + a.demandCap < p61 ∧ b.supplyCap + a.supplyCap < p61 := by omega
      rw [dite_eq_left h1, dite_eq_left h2, disjoint_all_symm]
      cases b.nullifiers.all (fun m => decide (m ∉ a.nullifiers)) <;> rfl
    · have h2 : ¬ (b.demandCap + a.demandCap < p61 ∧ b.supplyCap + a.supplyCap < p61) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
  padd_assoc := fun a b c => by
    by_cases hAllCap : a.demandCap + b.demandCap + c.demandCap < p61 ∧
                       a.supplyCap + b.supplyCap + c.supplyCap < p61
    · have hab : a.demandCap + b.demandCap < p61 ∧ a.supplyCap + b.supplyCap < p61 := by omega
      have hbc : b.demandCap + c.demandCap < p61 ∧ b.supplyCap + c.supplyCap < p61 := by omega
      have hAllR : a.demandCap + (b.demandCap + c.demandCap) < p61 ∧
                   a.supplyCap + (b.supplyCap + c.supplyCap) < p61 := by omega
      have hDisj := disjoint_three_iff a.nullifiers b.nullifiers c.nullifiers
      unfold paddResourceGrade
      rw [dite_eq_left hab, dite_eq_left hbc]
      cases h1 : a.nullifiers.all (fun n => decide (n ∉ b.nullifiers))
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind]
        cases h3 : b.nullifiers.all (fun n => decide (n ∉ c.nullifiers))
        · rfl
        · simp only [↓reduceIte, dite_eq_left hAllR]
          simp only [h1, h3, Bool.false_and, Bool.true_and] at hDisj
          rw [← hDisj]
          rfl
      · simp only [↓reduceIte, Option.bind]
        rw [dite_eq_left hAllCap]
        cases h3 : b.nullifiers.all (fun n => decide (n ∉ c.nullifiers))
        · simp only [h1, h3, Bool.true_and, Bool.false_and] at hDisj
          rw [hDisj]
          rfl
        · simp only [↓reduceIte, dite_eq_left hAllR]
          simp only [h1, h3, Bool.true_and] at hDisj
          rw [hDisj]
          cases a.nullifiers.all (fun n => decide (n ∉ b.nullifiers ++ c.nullifiers))
          · rfl
          · cases a; cases b; cases c
            simp only [↓reduceIte, Nat.add_assoc, List.append_assoc]
    · unfold paddResourceGrade
      by_cases hab : a.demandCap + b.demandCap < p61 ∧ a.supplyCap + b.supplyCap < p61
      · rw [dite_eq_left hab]
        cases a.nullifiers.all (fun n => decide (n ∉ b.nullifiers))
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind]
          by_cases hbc : b.demandCap + c.demandCap < p61 ∧ b.supplyCap + c.supplyCap < p61
          · rw [dite_eq_left hbc]
            cases b.nullifiers.all (fun n => decide (n ∉ c.nullifiers))
            · rfl
            · have hAllR : ¬ (a.demandCap + (b.demandCap + c.demandCap) < p61 ∧
                              a.supplyCap + (b.supplyCap + c.supplyCap) < p61) := by omega
              simp only [↓reduceIte, dite_eq_right hAllR]
          · rw [dite_eq_right hbc]
        · simp only [↓reduceIte, Option.bind, dite_eq_right hAllCap]
          by_cases hbc : b.demandCap + c.demandCap < p61 ∧ b.supplyCap + c.supplyCap < p61
          · rw [dite_eq_left hbc]
            cases b.nullifiers.all (fun n => decide (n ∉ c.nullifiers))
            · rfl
            · have hAllR : ¬ (a.demandCap + (b.demandCap + c.demandCap) < p61 ∧
                              a.supplyCap + (b.supplyCap + c.supplyCap) < p61) := by omega
              simp only [↓reduceIte, dite_eq_right hAllR]
          · rw [dite_eq_right hbc]
      · rw [dite_eq_right hab]; dsimp only [Option.bind]
        by_cases hbc : b.demandCap + c.demandCap < p61 ∧ b.supplyCap + c.supplyCap < p61
        · rw [dite_eq_left hbc]
          cases b.nullifiers.all (fun n => decide (n ∉ c.nullifiers))
          · rfl
          · have hAllR : ¬ (a.demandCap + (b.demandCap + c.demandCap) < p61 ∧
                            a.supplyCap + (b.supplyCap + c.supplyCap) < p61) := by omega
            simp only [↓reduceIte, dite_eq_right hAllR]
        · rw [dite_eq_right hbc]

private theorem mass_append (w : BusInteraction → Nat) (k : Fp61) (u v : Boundary) :
    mass w k (u ++ v) = mass w k u + mass w k v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih => simp only [List.cons_append, mass, ih, Nat.add_assoc]

/-- PCM-graded open PIOP morphism whose `ResourceGrade` upper-bounds per-pole bus demand/supply
    and confines emitted nullifiers. -/
structure GradedOpenPiop (L R : Type) where
  mod : OpenPiop L R
  grade : ResourceGrade
  emittedNullifiers : L → R → Boundary → List Nat
  grade_sound : ∀ l r bus, mod.accepts l r bus →
    (∀ k : Fp61, mass BusInteraction.demand k bus ≤ grade.demandCap ∧
                 mass BusInteraction.supply k bus ≤ grade.supplyCap) ∧
    (∀ n ∈ emittedNullifiers l r bus, n ∈ grade.nullifiers)

/-- **PCM-Graded Composition Soundness (`gradedOpenPiop_compose_kirchhoff_safe`)**:
    Whenever `paddResourceGrade a.grade b.grade = some g`, every composed execution of `a.mod` and `b.mod`
    statically satisfies `mass < p61` at every pole (discharging `openPiop_kirchhoff_sound`'s wraparound
    hypothesis without runtime mass checks!) AND guarantees disjoint nullifier sets across the seam. -/
theorem gradedOpenPiop_compose_kirchhoff_safe {L M R : Type}
    (a : GradedOpenPiop L M) (b : GradedOpenPiop M R) {g : ResourceGrade}
    (hPadd : paddResourceGrade a.grade b.grade = some g)
    {l : L} {mid : M} {r : R} {u v : Boundary}
    (ha : a.mod.accepts l mid u) (hb : b.mod.accepts mid r v) :
    (∀ k : Fp61, mass BusInteraction.demand k (u ++ v) < p61 ∧
                 mass BusInteraction.supply k (u ++ v) < p61) ∧
    (∀ n, n ∈ a.emittedNullifiers l mid u → n ∉ b.emittedNullifiers mid r v) := by
  unfold paddResourceGrade at hPadd
  split at hPadd
  · rename_i hCap
    split at hPadd
    · rename_i hDisj
      simp only [Option.some.injEq] at hPadd
      obtain ⟨hMassA, hNullA⟩ := a.grade_sound l mid u ha
      obtain ⟨hMassB, hNullB⟩ := b.grade_sound mid r v hb
      refine ⟨fun k => ?_, fun n hnA hnB => ?_⟩
      · rw [mass_append, mass_append]
        have := hMassA k; have := hMassB k
        omega
      · rw [List.all_eq_true] at hDisj
        have hNotInB := of_decide_eq_true (hDisj n (hNullA n hnA))
        exact hNotInB (hNullB n hnB)
    · cases hPadd
  · cases hPadd

/-- `#tooth` (`tooth_pcm_overflow_or_nullifier_reuse_blocked`):
    `paddResourceGrade` statically rejects BOTH modular `p61` mass wraparound (`(p61 - 1) + 1 = p61`)
    AND duplicate nullifier replay (`[7]` composed with `[7]`), while accepting valid disjoint budgets. -/
theorem tooth_pcm_overflow_or_nullifier_reuse_blocked :
    let nearMax : ResourceGrade := ⟨p61 - 1, 0, [1], by decide, by decide⟩
    let oneMore : ResourceGrade := ⟨1, 0, [2], by decide, by decide⟩
    let dupNull : ResourceGrade := ⟨1, 0, [1], by decide, by decide⟩
    let okRight : ResourceGrade := ⟨10, 10, [2], by decide, by decide⟩
    let okLeft  : ResourceGrade := ⟨10, 10, [1], by decide, by decide⟩
    paddResourceGrade nearMax oneMore = none ∧
    paddResourceGrade okLeft dupNull = none ∧
    (paddResourceGrade okLeft okRight).isSome = true := by decide

end Dsig.Category
