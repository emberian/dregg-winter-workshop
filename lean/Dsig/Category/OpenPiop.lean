import Dsig.Piop.Ir

/-! An open module denotes the relation on valuations induced by its two port
maps and its private constraints. Gluing the port maps forms a cospan of wires.
On valuations the same operation is a pullback. Boundaries are lists so repeated
queries and overlapping supply tables survive composition.

The fractional bus is treated at three levels. `balance` is the signed net flow at a
key, additive under concatenation (`balance_append`). A bus is balanced at every key
exactly when its demanded keys are a permutation of its supplied keys
(`balanced_iff_perm`). Interactions tagged with a port give the shared-port laws
(`sharedPort_kirchhoff`, `sharedPort_internal_cancels`, `sharedPort_closed_perm`).
The verifier's cleared polynomial is `D(γ)` times the difference of the two
fractional sums `Σ m / (γ - k)` off the poles (`cleared_eval_eq_zero_iff_fracSum`),
and an unbalanced bus passes at no more than `|poles| - 1` distinct challenges
(`unbalanced_bus_fracSum_agreement_le`). -/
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

/-- Unfolding of `compose` after `sealOutput`: the hidden port value is one that
opens the anchor. This says nothing about how hard it is to open an anchor twice. -/
theorem sealOutput_compose_accepts_iff {L R : Type} {n : Nat}
    (a : OpenPiop L (WitnessPort n)) (b : OpenPiop (WitnessPort n) R)
    (commit : WitnessPort n → WideAnchor) (anchor : WideAnchor) {l r bus} :
    ((sealOutput a commit anchor).compose b).accepts l r bus ↔
      ∃ y u v, commit y = anchor ∧ a.accepts l y u ∧ b.accepts y r v ∧ bus = u ++ v :=
  ⟨fun ⟨y,u,v,⟨hc,ha⟩,hb,he⟩ => ⟨y,u,v,hc,ha,hb,he⟩,
   fun ⟨y,u,v,hc,ha,hb,he⟩ => ⟨y,u,v,⟨hc,ha⟩,hb,he⟩⟩

/-- Two runs made without sharing the port, each opening the same anchor at its own
port value, either compose along a common port value or hand back two distinct port
values with one commitment. -/
def sealedRunsComposeOrCollision {L Y R : Type} [DecidableEq Y]
    (a : OpenPiop L Y) (b : OpenPiop Y R) (commit : Y → WideAnchor) (anchor : WideAnchor)
    {l : L} {r : R} {y₁ y₂ : Y} {u v : Boundary}
    (ha : (sealOutput a commit anchor).accepts l y₁ u)
    (hb : b.accepts y₂ r v) (h₂ : commit y₂ = anchor) :
    Sum (PLift ((a.compose b).accepts l r (u ++ v))) (ConcreteCollision commit) :=
  if he : y₁ = y₂ then
    .inl ⟨⟨y₁, u, v, ha.2, he ▸ hb, rfl⟩⟩
  else
    .inr ⟨y₁, y₂, he, ha.1.trans h₂.symm⟩

theorem falsifier_disjoint_commits_without_port_allows_splice :
    let commit := fun b : Bool => WideAnchor.mk [if b then 1 else 0]
    let a : OpenPiop Unit Bool := ⟨fun _ y u => y = true ∧ u = []⟩
    let b : OpenPiop Bool Unit := ⟨fun y _ v => y = false ∧ v = []⟩
    (sealOutput a commit (commit true)).accepts () true [] ∧
    commit false ≠ commit true ∧ b.accepts false () [] ∧ ¬ (a.compose b).accepts () () [] := by
  refine ⟨⟨rfl,rfl,rfl⟩, by decide, ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨_,_,_,⟨rfl,_⟩,⟨h,_⟩,_⟩
  contradiction

theorem falsifier_open_bus_unbalanced_rejected :
    let p := [Fp61.ofNat 7]
    let a := [BusInteraction.query (Fp61.ofNat 7), .query (Fp61.ofNat 7)]
    let b := [BusInteraction.table (Fp61.ofNat 7) 1]
    let S := [Fp61.ofNat 11]
    checkBoundary p S (a ++ b) = false ∧
    checkBoundary p S (a ++ b ++ b) = true := by decide

/-- Cut along the port for a commitment assumed injective in its value component
(`hValInj`): two openings of `anchor` carry the same value, so the interpolant `I`
established by frame `A` feeds frame `B`. The injectivity is a hypothesis here.
`extractFrameInterpolant` is the form without it. -/
theorem frame_cut_of_value_injective_commit {X Y Z Salt : Type}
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

/-- **Computable `Type`-Valued Interpolant / Collision Extractor (`extractFrameInterpolant`)**:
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

/-- `theorem` (`falsifier_pcm_overflow_or_nullifier_reuse_blocked`):
    `paddResourceGrade` statically rejects BOTH modular `p61` mass wraparound (`(p61 - 1) + 1 = p61`)
    AND duplicate nullifier replay (`[7]` composed with `[7]`), while accepting valid disjoint budgets. -/
theorem falsifier_pcm_overflow_or_nullifier_reuse_blocked :
    let nearMax : ResourceGrade := ⟨p61 - 1, 0, [1], by decide, by decide⟩
    let oneMore : ResourceGrade := ⟨1, 0, [2], by decide, by decide⟩
    let dupNull : ResourceGrade := ⟨1, 0, [1], by decide, by decide⟩
    let okRight : ResourceGrade := ⟨10, 10, [2], by decide, by decide⟩
    let okLeft  : ResourceGrade := ⟨10, 10, [1], by decide, by decide⟩
    paddResourceGrade nearMax oneMore = none ∧
    paddResourceGrade okLeft dupNull = none ∧
    (paddResourceGrade okLeft okRight).isSome = true := by decide

/-! ## Fractional-bus Kirchhoff conservation

`query k` receives one copy of `k` from the bus and `table k m` sends `m` copies. -/

/-- Net flow at key `k`: copies received minus copies sent. -/
def balance (k : Fp61) (es : Boundary) : Int :=
  (mass BusInteraction.demand k es : Int) - (mass BusInteraction.supply k es : Int)

/-- Composition concatenates boundaries, and balances add. -/
theorem balance_append (k : Fp61) (u v : Boundary) :
    balance k (u ++ v) = balance k u + balance k v := by
  unfold balance
  rw [mass_append, mass_append]
  omega

/-- The multiset of received keys, one entry per query. -/
def demandKeys : Boundary → List Fp61
  | [] => []
  | .query k :: es => k :: demandKeys es
  | .table _ _ :: es => demandKeys es

/-- The multiset of sent keys, `m` entries per `table k m`. -/
def supplyKeys : Boundary → List Fp61
  | [] => []
  | .query _ :: es => supplyKeys es
  | .table k m :: es => List.replicate m k ++ supplyKeys es

theorem count_demandKeys (k : Fp61) (es : Boundary) :
    (demandKeys es).count k = mass BusInteraction.demand k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | query x =>
      by_cases h : k = x
      · subst h
        simp [demandKeys, mass, BusInteraction.key, BusInteraction.demand, ih, Nat.add_comm]
      · have h' : ¬ x = k := fun e => h e.symm
        simp [demandKeys, mass, BusInteraction.key, ih, h, h']
    | table x m => simp [demandKeys, mass, BusInteraction.demand, ih]

theorem count_supplyKeys (k : Fp61) (es : Boundary) :
    (supplyKeys es).count k = mass BusInteraction.supply k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | query x => simp [supplyKeys, mass, BusInteraction.supply, ih]
    | table x m =>
      by_cases h : k = x
      · subst h
        simp [supplyKeys, mass, BusInteraction.key, BusInteraction.supply, ih]
      · have h' : ¬ x = k := fun e => h e.symm
        simp [supplyKeys, mass, BusInteraction.key, ih, h, h', List.count_replicate]

private theorem perm_of_count_eq {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), (∀ a, l₁.count a = l₂.count a) → l₁.Perm l₂
  | [], [], _ => .nil
  | [], b :: l, h => by
    have hb := h b
    rw [List.count_cons_self] at hb
    exact absurd hb.symm (Nat.succ_ne_zero _)
  | a :: l₁, l₂, h => by
    have hm : a ∈ l₂ := List.count_pos_iff.mp (by
      rw [← h a, List.count_cons_self]
      exact Nat.succ_pos _)
    have hp := perm_extract hm
    have ih := perm_of_count_eq l₁ (l₂.erase a) (fun k => by
      have h1 := h k
      have h2 := hp.count_eq k
      rw [List.count_cons] at h1 h2
      generalize (if (a == k) = true then 1 else 0) = t at h1 h2
      omega)
    exact (ih.cons a).trans hp.symm

/-- A bus has zero net flow at every key exactly when the received keys are a
rearrangement of the sent keys, counted with multiplicity. -/
theorem balanced_iff_perm (es : Boundary) :
    (∀ k, balance k es = 0) ↔ (demandKeys es).Perm (supplyKeys es) := by
  constructor
  · intro h
    apply perm_of_count_eq
    intro k
    have hk := h k
    unfold balance at hk
    rw [count_demandKeys, count_supplyKeys]
    omega
  · intro h k
    have hk := h.count_eq k
    rw [count_demandKeys, count_supplyKeys] at hk
    unfold balance
    omega

/-- A passing boundary check yields equality of the received and sent multisets. -/
theorem checkBoundary_perm {p S : List Fp61} {es : Boundary}
    (h : checkBoundary p S es = true) : (demandKeys es).Perm (supplyKeys es) :=
  (balanced_iff_perm es).1 fun k => by
    have hk := checkBoundary_sound (a := []) (b := es) h k
    unfold balance
    exact Int.sub_eq_zero.mpr (congrArg Int.ofNat hk)

/-! ### Ports -/

/-- Interactions tagged with the port they travel on. -/
abbrev PortBus (P : Type) := List (P × BusInteraction)

section Ports
variable {P : Type} [DecidableEq P]

/-- The interactions of `es` on port `π`. -/
def onPort (π : P) (es : PortBus P) : Boundary :=
  (es.filter fun e => decide (e.1 = π)).map Prod.snd

/-- `es` with port `π` made internal: its interactions are dropped from the interface. -/
def hidePort (π : P) (es : PortBus P) : PortBus P :=
  es.filter fun e => decide (e.1 ≠ π)

/-- Every interaction of `es`, whatever its port. -/
def untag (es : PortBus P) : Boundary := es.map Prod.snd

theorem onPort_append (π : P) (u v : PortBus P) :
    onPort π (u ++ v) = onPort π u ++ onPort π v := by
  simp only [onPort, List.filter_append, List.map_append]

theorem hidePort_append (π : P) (u v : PortBus P) :
    hidePort π (u ++ v) = hidePort π u ++ hidePort π v := by
  simp only [hidePort, List.filter_append]

omit [DecidableEq P] in
theorem untag_append (u v : PortBus P) : untag (u ++ v) = untag u ++ untag v := by
  simp only [untag, List.map_append]

omit [DecidableEq P] in
private theorem filter_nil_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filter_cons, h x List.mem_cons_self]
    exact filter_nil_of_all_false fun y hy => h y (List.mem_cons_of_mem x hy)

/-- A hidden port carries nothing on the interface, and the other ports are untouched. -/
theorem onPort_hidePort (ρ π : P) (es : PortBus P) :
    onPort ρ (hidePort π es) = if ρ = π then [] else onPort ρ es := by
  unfold onPort hidePort
  rw [List.filter_filter]
  by_cases h : ρ = π
  · subst h
    rw [ite_eq_left rfl, filter_nil_of_all_false (fun e _ => by
      by_cases he : e.1 = ρ <;> simp [he])]
    rfl
  · rw [ite_eq_right h]
    congr 1
    apply List.filter_congr
    intro e _
    by_cases he : e.1 = ρ
    · simp [he, h]
    · simp [he]

/-- The total net flow of a component splits into its flow on port `π` and its flow
on the remaining ports. -/
theorem balance_untag_split (π : P) (k : Fp61) (es : PortBus P) :
    balance k (untag es) = balance k (untag (hidePort π es)) + balance k (onPort π es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hcons (x : BusInteraction) (xs : Boundary) :
        balance k (x :: xs) = balance k [x] + balance k xs := balance_append k [x] xs
    simp only [untag, hidePort, onPort] at ih ⊢
    by_cases h : e.1 = π
    · simp only [List.filter_cons, List.map_cons, h, decide_true, ↓reduceIte, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true] at ih ⊢
      rw [hcons, hcons e.2 (List.map _ _), ih]
      omega
    · simp only [List.filter_cons, List.map_cons, h, decide_false, ↓reduceIte, ne_eq,
        not_false_eq_true, decide_true, Bool.false_eq_true] at ih ⊢
      rw [hcons, hcons e.2 (List.map _ _), ih]
      omega

/-- **Kirchhoff's law on a shared port.** The port is closed in the composite (zero
net flow at every key) exactly when, at every key, what `u` sends beyond what it
receives is what `v` receives beyond what it sends. -/
theorem sharedPort_kirchhoff (π : P) (u v : PortBus P) :
    (∀ k, balance k (onPort π (u ++ v)) = 0) ↔
      ∀ k, (mass BusInteraction.supply k (onPort π u) : Int)
            - mass BusInteraction.demand k (onPort π u) =
          (mass BusInteraction.demand k (onPort π v) : Int)
            - mass BusInteraction.supply k (onPort π v) := by
  constructor <;> intro h k <;> have hk := h k
  · rw [onPort_append, balance_append] at hk
    unfold balance at hk
    omega
  · rw [onPort_append, balance_append]
    unfold balance
    omega

/-- The interface of a composite, with the shared port hidden, has the sum of the two
components' interface balances. -/
theorem hidePort_balance_append (π : P) (k : Fp61) (u v : PortBus P) :
    balance k (untag (hidePort π (u ++ v))) =
      balance k (untag (hidePort π u)) + balance k (untag (hidePort π v)) := by
  rw [hidePort_append, untag_append, balance_append]

/-- **Exact cancellation on a closed shared port.** When port `π` is closed in the
composite, the flows the two components exchange on it drop out: the composite's
interface balance equals the sum of the components' total balances, port `π`
included. -/
theorem sharedPort_internal_cancels (π : P) (u v : PortBus P)
    (closed : ∀ k, balance k (onPort π (u ++ v)) = 0) (k : Fp61) :
    balance k (untag (hidePort π (u ++ v))) = balance k (untag u) + balance k (untag v) := by
  have hk := closed k
  rw [onPort_append, balance_append] at hk
  rw [hidePort_balance_append, balance_untag_split π k u, balance_untag_split π k v]
  omega

/-- A passing fractional check on the shared port gives multiset equality across the
seam: the keys the two components receive on the port are a rearrangement of the keys
they send on it. -/
theorem sharedPort_closed_perm (π : P) (u v : PortBus P) {p S : List Fp61}
    (h : checkBoundary p S (onPort π (u ++ v)) = true) :
    (demandKeys (onPort π u) ++ demandKeys (onPort π v)).Perm
      (supplyKeys (onPort π u) ++ supplyKeys (onPort π v)) := by
  have hb := (balanced_iff_perm _).2 (checkBoundary_perm h)
  apply perm_of_count_eq
  intro k
  have hk := hb k
  rw [onPort_append, balance_append] at hk
  unfold balance at hk
  rw [List.count_append, List.count_append, count_demandKeys, count_demandKeys,
    count_supplyKeys, count_supplyKeys]
  omega

end Ports

/-! ### The fractional sum and its cleared form -/

/-- `Σ weight(e) / (γ - key(e))` over the interactions of a boundary. -/
def fracSum (weight : BusInteraction → Nat) (γ : Fp61) : Boundary → Fp61
  | [] => zero
  | e :: es => add (mul (Fp61.ofNat (weight e)) (LawfulField.inv (sub γ e.key)))
      (fracSum weight γ es)

/-- Off the pole `k`, the numerator basis is `D(γ) / (γ - k)`. -/
theorem basis_eval_off_pole {p : List Fp61} {k γ : Fp61} (hk : k ∈ p) (hγ : γ ≠ k) :
    (basis p k).eval γ = mul ((charPoly p).eval γ) (LawfulField.inv (sub γ k)) := by
  have hne : sub γ k ≠ zero := fun h => hγ ((LawfulIntegralDomain.sub_eq_zero_iff γ k).1 h)
  rw [← basis_clears p hk, eval_mulLinFactor, mul_comm (sub γ k), mul_assoc,
    LawfulField.mul_inv_cancel _ hne, mul_one]

theorem numerator_eval_off_poles (p : List Fp61) (w : BusInteraction → Nat) (es : Boundary)
    (cover : ∀ e ∈ es, e.key ∈ p) {γ : Fp61} (hγ : γ ∉ p) :
    (numerator p w es).eval γ = mul ((charPoly p).eval γ) (fracSum w γ es) := by
  induction es with
  | nil => exact (mul_zero _).symm
  | cons e es ih =>
    have hk := cover e (.head _)
    have hne : γ ≠ e.key := fun h => hγ (h ▸ hk)
    simp only [numerator, fracSum, UniPoly.eval_add, UniPoly.eval_scale,
      ih (fun t ht => cover t (.tail _ ht)), basis_eval_off_pole hk hne, left_distrib]
    rw [← mul_assoc, mul_comm (Fp61.ofNat (w e)), mul_assoc]

/-- Off the poles the cleared polynomial vanishes exactly when the two fractional
sums `Σ demand / (γ - k)` and `Σ supply / (γ - k)` agree. -/
theorem cleared_eval_eq_zero_iff_fracSum (p : List Fp61) (es : Boundary)
    (cover : ∀ e ∈ es, e.key ∈ p) {γ : Fp61} (hγ : γ ∉ p) :
    (cleared p es).eval γ = zero ↔
      fracSum BusInteraction.demand γ es = fracSum BusInteraction.supply γ es := by
  rw [cleared, UniPoly.eval_sub, numerator_eval_off_poles p _ es cover hγ,
    numerator_eval_off_poles p _ es cover hγ, ← mul_sub,
    LawfulIntegralDomain.mul_eq_zero_iff, LawfulIntegralDomain.sub_eq_zero_iff]
  exact ⟨fun h => h.resolve_left (charPoly_eval_ne_zero_of_not_mem hγ), Or.inr⟩

/-- **Detection of an unbalanced bus, cleared form.** If some key has nonzero net
flow, the cleared polynomial vanishes on at most `|poles| - 1` of any list of
distinct challenges. -/
theorem unbalanced_bus_cleared_roots_le (p S : List Fp61) (es : Boundary)
    (unique : p.Nodup) (cover : ∀ e ∈ es, e.key ∈ p)
    (bounded : ∀ k ∈ p, mass BusInteraction.demand k es < p61 ∧
      mass BusInteraction.supply k es < p61)
    (samples : S.Nodup) {k : Fp61} (unbalanced : balance k es ≠ 0) :
    (S.filter fun γ => decide ((cleared p es).eval γ = zero)).length ≤ p.length - 1 := by
  apply Nat.le_of_not_lt
  intro hgt
  have len := cleared_length p es cover
  have trim := trimZeros_length (cleared p es).coeffs
  have hbal := openPiop_kirchhoff_sound [] es p
    (S.filter fun γ => decide ((cleared p es).eval γ = zero)) (p.length - 1) unique cover
    (nodup_filter _ samples) (by unfold degree; change (trimZeros (cleared p es).coeffs).length - 1 ≤ _; omega) hgt bounded
    (fun γ hγ => of_decide_eq_true (List.mem_filter.mp hγ).2) k
  apply unbalanced
  unfold balance
  exact Int.sub_eq_zero.mpr (congrArg Int.ofNat hbal)

/-- **Detection of an unbalanced bus, fractional form.** If some key has nonzero net
flow, then among any distinct challenges avoiding the poles, the LogUp identity
`Σ demand / (γ - k) = Σ supply / (γ - k)` holds for at most `|poles| - 1` of them. -/
theorem unbalanced_bus_fracSum_agreement_le (p S : List Fp61) (es : Boundary)
    (unique : p.Nodup) (cover : ∀ e ∈ es, e.key ∈ p)
    (bounded : ∀ k ∈ p, mass BusInteraction.demand k es < p61 ∧
      mass BusInteraction.supply k es < p61)
    (samples : S.Nodup) (offPoles : ∀ γ ∈ S, γ ∉ p)
    {k : Fp61} (unbalanced : balance k es ≠ 0) :
    (S.filter fun γ => decide (fracSum BusInteraction.demand γ es =
        fracSum BusInteraction.supply γ es)).length ≤ p.length - 1 := by
  have hfilter : (S.filter fun γ => decide (fracSum BusInteraction.demand γ es =
        fracSum BusInteraction.supply γ es)) =
      S.filter fun γ => decide ((cleared p es).eval γ = zero) :=
    List.filter_congr fun γ hγ =>
      decide_eq_decide.mpr (cleared_eval_eq_zero_iff_fracSum p es cover (offPoles γ hγ)).symm
  rw [hfilter]
  exact unbalanced_bus_cleared_roots_le p S es unique cover bounded samples unbalanced

/-- Two components share port `0`, where the first sends one copy of key `7` and the
second receives two. The port has net flow `1` at that key, the boundary check on it
rejects at challenge `11`, the fractional sums differ there, and the received keys are
not a rearrangement of the sent keys. Port `1`, where one copy of key `9` is sent and
received, passes. -/
theorem falsifier_shared_port_unbalanced_rejected :
    let u : PortBus Nat := [(0, .table (Fp61.ofNat 7) 1), (1, .query (Fp61.ofNat 9))]
    let v : PortBus Nat := [(0, .query (Fp61.ofNat 7)), (0, .query (Fp61.ofNat 7)),
      (1, .table (Fp61.ofNat 9) 1)]
    let γ := Fp61.ofNat 11
    balance (Fp61.ofNat 7) (onPort 0 (u ++ v)) = 1 ∧
    checkBoundary [Fp61.ofNat 7] [γ] (onPort 0 (u ++ v)) = false ∧
    fracSum BusInteraction.demand γ (onPort 0 (u ++ v)) ≠
      fracSum BusInteraction.supply γ (onPort 0 (u ++ v)) ∧
    ¬ (demandKeys (onPort 0 (u ++ v))).Perm (supplyKeys (onPort 0 (u ++ v))) ∧
    checkBoundary [Fp61.ofNat 9] [γ] (onPort 1 (u ++ v)) = true :=
  ⟨by decide, by decide,
   fun h => absurd ((cleared_eval_eq_zero_iff_fracSum [Fp61.ofNat 7] _ (by decide)
     (by decide)).2 h) (by decide),
   fun h => absurd h.length_eq (by decide), by decide⟩

end Dsig.Category
