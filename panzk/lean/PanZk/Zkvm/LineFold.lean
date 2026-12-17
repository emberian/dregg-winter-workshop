import Dsig.Spine.CarriedMatrixClaim
import PanZk.Zkvm.BinExtVole

/-!
# Folding the two public projections along an affine line

The receiver fixes *one* weight/correction map. At a fresh query, the
surrounding circuit must bind the weight and correction answers used in
the inner equation, together with the original coordinates and any lifted
powers. After merging, interpolate every coordinate independently. The
result need no longer be a native query or a valid power ladder.

All counts below are for fresh independent public coins on fixed
prefixes. The corresponding Fiat–Shamir framing, binding the actual
Rust evaluator to the degree calculation, and enforcing every merge in
the parent verifier are separate obligations.
-/
namespace PanZk.Zkvm.LineFold
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.BinExtVole

set_option autoImplicit false
abbrev E := BinExt320
variable {ι : Type} {d n : Nat}

def lerp (a b t : E) : E := a + t * (a+b)

@[simp] theorem lerp_zero (a b : E) : lerp a b 0 = a := by
  unfold lerp; grind

@[simp] theorem lerp_one (a b : E) : lerp a b 1 = b := by
  unfold lerp; grind

def line (x y : ι → E) (t : E) : ι → E := fun i => lerp (x i) (y i) t

@[simp] theorem line_zero (x y : ι → E) : line x y 0 = x := funext fun _ => lerp_zero _ _
@[simp] theorem line_one (x y : ι → E) : line x y 1 = y := funext fun _ => lerp_one _ _

def Bounded (d : Nat) (f : (ι → E) → E) : Prop :=
  ∀ x y, DegLe d (fun t => f (line x y t))

private theorem weaken {f : E → E} (h : DegLe d f) (le : d ≤ n) : DegLe n f := by
  obtain ⟨p,hp,hv⟩ := h
  exact ⟨p, Nat.le_trans hp (Nat.succ_le_succ le), hv⟩

/-- Degree rules for an evaluator expressed as an arithmetic circuit.
    A power input is a single coordinate even when it originated as a
    high Frobenius power on a fresh query. -/
theorem coord (i : ι) : Bounded 1 (fun x => x i) :=
  fun x y => DegLe.affine (x i) (x i + y i)

theorem const (a : E) : Bounded (ι := ι) 0 (fun _ => a) :=
  fun _ _ => DegLe.const 0 a

theorem Bounded.plus {f g : (ι → E) → E} (hf : Bounded d f) (hg : Bounded n g) :
    Bounded (max d n) (fun x => f x + g x) :=
  fun x y => (weaken (hf x y) (Nat.le_max_left _ _)).add (weaken (hg x y) (Nat.le_max_right _ _))

theorem Bounded.times {f g : (ι → E) → E} (hf : Bounded d f) (hg : Bounded n g) :
    Bounded (d+n) (fun x => f x * g x) :=
  fun x y => (hf x y).mul (hg x y)

/-- Use a binary exponent's selected taps as independent coordinates. -/
def taps (x : ι → E) : List ι → E
  | [] => 1
  | i :: is => x i * taps x is

theorem taps_degree (is : List ι) : Bounded is.length (fun x => taps x is) := by
  induction is with
  | nil => exact const 1
  | cons i is ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (coord i).times ih

structure Maps (ι : Type) where
  weight : (ι → E) → E
  correction : (ι → E) → E

structure Claim (ι : Type) where
  x : ι → E
  mix : E
  val : E

def Claim.Holds (c : Claim ι) (m : Maps ι) : Prop :=
  c.val = m.weight c.x + c.mix * m.correction c.x

def restrict (m : Maps ι) (a b : Claim ι) (t : E) :=
  m.weight (line a.x b.x t) + lerp a.mix b.mix t * m.correction (line a.x b.x t)

theorem restrict_degree (m : Maps ι) (a b : Claim ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction) :
    DegLe (n+2) (restrict m a b) := by
  have h : DegLe 1 (lerp a.mix b.mix) := DegLe.affine _ _
  exact (hw _ _).add (weaken (h.mul (hc a.x b.x)) (by omega))

/-- Power-basis polynomial in low-first order, evaluated by Horner. -/
def update (a b : Claim ι) (q : UniPoly E) (t : E) :=
  lerp a.val b.val t + t * (t+1) * q.eval t

def merge (a b : Claim ι) (q : UniPoly E) (t : E) : Claim ι :=
  ⟨line a.x b.x t, lerp a.mix b.mix t, update a b q t⟩

private theorem update_degree (a b : Claim ι) (q : UniPoly E) (size : q.coeffs.length = n+1) :
    DegLe (n+2) (update a b q) := by
  have ht : DegLe 1 (fun t : E => t) := by
    simpa only [LawfulCommRing.mul_one, LawfulCommRing.zero_add] using
      (DegLe.affine (CommRingOps.zero : E) CommRingOps.one)
  have hu := ht.add (DegLe.const 1 1)
  have hq : DegLe n q.eval := ⟨q,by omega,fun _ => rfl⟩
  have hl : DegLe 1 (lerp a.val b.val) := DegLe.affine _ _
  exact (weaken hl (by omega : 1 ≤ n+2)).add
    (weaken ((ht.mul hu).mul hq) (by omega))

private theorem pad (cs : List E) (k : Nat) (t : E) :
    UniPoly.evalCoeffs (cs ++ List.replicate k 0) t = UniPoly.evalCoeffs cs t := by
  induction cs with
  | nil =>
    simp only [List.nil_append]
    exact UniPoly.evalCoeffs_eq_zero_of_all_zero _ _ fun _ hc => (List.mem_replicate.mp hc).2
  | cons a cs ih => simp only [List.cons_append, UniPoly.evalCoeffs, ih]

private theorem remove_root (p : UniPoly E) (size : p.coeffs.length = n+1)
    (a : E) (root : p.eval a = 0) :
    ∃ q : UniPoly E, q.coeffs.length = n ∧ ∀ t, p.eval t = (t+a) * q.eval t := by
  obtain ⟨cs⟩ := p
  change cs.length = n+1 at size
  cases cs with
  | nil => simp at size
  | cons c cs =>
    let q : UniPoly E := ⟨(divByLinearAux a c cs).1⟩
    have h : (divByLinearAux a c cs).2 = CommRingOps.zero := by
      rw [divByLinearAux_rem]; exact root
    have H : mulLinFactor a q = ⟨c :: cs⟩ := by
      apply congrArg UniPoly.mk
      change mulLinFactorAux CommRingOps.zero a (divByLinearAux a c cs).1 = _
      rw [← h]
      exact divByLinearAux_spec a c cs
    refine ⟨q,?_,?_⟩
    · simp only [List.length_cons, Nat.succ.injEq] at size
      exact (divByLinearAux_len a c cs).trans size
    · intro t
      rw [← H, eval_mulLinFactor, LawfulCommRing.sub_eq_add_neg, binExt_neg_eq]
      rfl

/-- A degree D = n+2 bound suffices for an exact D−1 coefficient quotient,
    even if the actual line has smaller degree or the endpoints coincide. -/
theorem complete (m : Maps ι) (a b : Claim ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (ha : a.Holds m) (hb : b.Holds m) :
    ∃ q : UniPoly E, q.coeffs.length = n+1 ∧ ∀ t, (merge a b q t).Holds m := by
  have hl : DegLe 1 (lerp a.val b.val) := DegLe.affine _ _
  obtain ⟨p,hp,h⟩ := (restrict_degree m a b hw hc).add (weaken hl (by omega : 1 ≤ n+2))
  let padded : UniPoly E := ⟨p.coeffs ++ List.replicate (n+3-p.coeffs.length) 0⟩
  have hpad (t) : restrict m a b t + lerp a.val b.val t = padded.eval t :=
    (h t).trans (pad p.coeffs _ t).symm
  have hlen : padded.coeffs.length = n+3 := by
    simp only [padded, List.length_append, List.length_replicate]; omega
  have h0 : padded.eval 0 = 0 := by
    rw [← hpad]; simp only [restrict, lerp_zero, line_zero]
    unfold Claim.Holds at ha
    rw [← ha]; exact binExt_add_self _
  have h1 : padded.eval 1 = 0 := by
    rw [← hpad]; simp only [restrict, lerp_one, line_one]
    unfold Claim.Holds at hb
    rw [← hb]; exact binExt_add_self _
  obtain ⟨u, hu, hu'⟩ := remove_root padded hlen 0 h0
  have ur : u.eval 1 = 0 := by rw [hu'] at h1; grind
  obtain ⟨q,hq,hq'⟩ := remove_root u hu 1 ur
  refine ⟨q,hq,fun t => ?_⟩
  have eq := hpad t
  rw [hu', hq'] at eq
  change update a b q t = restrict m a b t
  unfold update
  grind

private theorem agree {f g : E → E} (hf : DegLe d f) (hg : DegLe d g)
    (bad : ∃ x, f x ≠ g x) (S : List E) (nd : S.Nodup) :
    (S.filter fun t => decide (f t = g t)).length ≤ d := by
  obtain ⟨p,hp,h⟩ := hf.sub hg
  have same : (fun t => decide (f t = g t)) =
      (fun t => decide (p.eval t = CommRingOps.zero)) := by
    funext t
    apply decide_eq_decide.mpr
    rw [← h, LawfulIntegralDomain.sub_eq_zero_iff]
  rw [same]
  apply schwartzZippel_roots_le_deg d p S nd hp
  obtain ⟨x,hx⟩ := bad
  apply Classical.byContradiction
  intro none
  have hz : p.eval x = CommRingOps.zero :=
    UniPoly.evalCoeffs_eq_zero_of_all_zero x p.coeffs fun c hc =>
      Classical.byContradiction fun hne => none ⟨c,hc,hne⟩
  rw [← h, LawfulIntegralDomain.sub_eq_zero_iff] at hz
  exact hx hz

theorem merge_bound (m : Maps ι) (a b : Claim ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (q : UniPoly E) (size : q.coeffs.length = n+1)
    (bad : ¬a.Holds m ∨ ¬b.Holds m) (S : List E) (nd : S.Nodup) :
    (S.filter fun t => decide (update a b q t = restrict m a b t)).length ≤ n+2 := by
  apply agree (update_degree a b q size) (restrict_degree m a b hw hc) _ S nd
  rcases bad with h|h
  · refine ⟨0,?_⟩
    simp only [update, restrict, lerp_zero, line_zero]
    unfold Claim.Holds at h; grind
  · refine ⟨1,?_⟩
    simp only [update, restrict, lerp_one, line_one]
    unfold Claim.Holds at h; grind

theorem leaf_bound (m : Maps ι) (x : ι → E) (w c : E)
    (bad : w ≠ m.weight x ∨ c ≠ m.correction x) (S : List E) (nd : S.Nodup) :
    (S.filter fun b => decide (w + b*c = m.weight x + b*m.correction x)).length ≤ 1 := by
  have a : DegLe 1 (fun b => w + b*c) := DegLe.affine _ _
  have b : DegLe 1 (fun b => m.weight x + b*m.correction x) := DegLe.affine _ _
  apply agree a b _ S nd
  by_cases h : w = m.weight x
  · exact ⟨1, by grind⟩
  · exact ⟨0, by grind⟩

#assert_std_axioms taps_degree restrict_degree complete merge_bound leaf_bound

/-! ## Adaptive accumulation

Each round is a projection of newly constrained answers or a merge of
two ordered claims. The strategy chooses *all* the data below, including
the quotient, before it sees that round's coin. -/

inductive Step (ι : Type) (n : Nat) where
  | leaf (x : ι → E) (weight correction : E)
  | fold (a b : Claim ι) (q : UniPoly E) (size : q.coeffs.length = n+1)

def Step.cost : Step ι n → Nat
  | .leaf .. => 1
  | .fold .. => n+2

def Step.inputs : Step ι n → List (Claim ι)
  | .leaf .. => []
  | .fold a b .. => [a,b]

def Step.valid (m : Maps ι) : Step ι n → Prop
  | .leaf x w c => w = m.weight x ∧ c = m.correction x
  | .fold a b .. => a.Holds m ∧ b.Holds m

def Step.out (t : E) : Step ι n → Claim ι
  | .leaf x w c => ⟨x,t,w+t*c⟩
  | .fold a b q _ => merge a b q t

theorem step_bound (S : List E) (nd : S.Nodup) (m : Maps ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (s : Step ι n) (bad : ¬s.valid m) :
    (S.filter fun t => decide ((s.out t).val =
      m.weight (s.out t).x + (s.out t).mix * m.correction (s.out t).x)).length ≤ s.cost := by
  cases s with
  | leaf x w c =>
    apply leaf_bound m x w c _ S nd
    unfold Step.valid at bad
    by_cases h : w = m.weight x
    · exact .inr (fun e => bad ⟨h,e⟩)
    · exact .inl h
  | fold a b q size =>
    apply merge_bound m a b hw hc q size _ S nd
    unfold Step.valid at bad
    by_cases h : a.Holds m
    · exact .inr (fun e => bad ⟨h,e⟩)
    · exact .inl h

abbrev Strategy (ι : Type) (n : Nat) := List E → Step ι n

/-- The frontier and ledger are ghost state. We may reuse evidence but
    cannot drop an obligation on the way to the final decision. -/
inductive Trace (budget : Nat → Nat) (play : Strategy ι n) :
    List E → List (Claim ι) → List (Step ι n) → Prop where
  | start : Trace budget play [] [] []
  | push {past frontier ledger} (t : E) (keep : List (Claim ι))
      (prev : Trace budget play past frontier ledger)
      (fits : (play past.reverse).cost ≤ budget past.length)
      (covers : ∀ x ∈ frontier, x ∈ (play past.reverse).inputs ∨ x ∈ keep) :
      Trace budget play (t::past) ((play past.reverse).out t :: keep) (play past.reverse :: ledger)

/-- A false input survives a locally legal round as a true output. -/
def Leak (budget : Nat → Nat) (play : Strategy ι n) (m : Maps ι) : List E → Prop
  | [] => False
  | t::past => Leak budget play m past ∨
      ((play past.reverse).cost ≤ budget past.length ∧
        ¬ (play past.reverse).valid m) ∧ ((play past.reverse).out t).Holds m

theorem recover {budget : Nat → Nat} {play : Strategy ι n} {m : Maps ι}
    {tape : List E} {frontier : List (Claim ι)} {ledger : List (Step ι n)}
    (tr : Trace budget play tape frontier ledger)
    (clean : ¬Leak budget play m tape)
    (final : ∀ x ∈ frontier, x.Holds m) :
    ∀ s ∈ ledger, s.valid m := by
  induction tr with
  | start => simp
  | @push past fr log t keep _ cost covers ih =>
    have valid : (play past.reverse).valid m := Classical.byContradiction fun bad =>
      clean (.inr ⟨⟨cost,bad⟩,final _ List.mem_cons_self⟩)
    have inputs : ∀ x ∈ (play past.reverse).inputs, x.Holds m := by
      revert valid
      cases play past.reverse with
      | leaf => simp [Step.inputs]
      | fold a b q len =>
        intro valid x hx
        simp only [Step.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl
        · exact valid.1
        · exact valid.2
    have before : ∀ x ∈ fr, x.Holds m := fun x hx =>
      (covers x hx).elim (inputs x) (fun h => final _ (List.mem_cons_of_mem _ h))
    intro s hs
    exact (List.mem_cons.mp hs).elim (fun e => e.symm ▸ valid)
      (ih (fun old => clean (.inl old)) before s)

private noncomputable def live (budget : Nat → Nat) (play : Strategy ι n) (m : Maps ι)
    (pref : List E) : Bool := by
  classical
  exact decide (Leak budget play m pref.reverse)

private theorem flip (S : List E) (nd : S.Nodup) (m : Maps ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (budget : Nat → Nat) (play : Strategy ι n) (p : List E)
    (clean : live budget play m p = false) :
    (S.filter fun t => live budget play m (p ++ [t])).length ≤ budget p.length := by
  classical
  have old : ¬ Leak budget play m p.reverse := by simpa [live] using clean
  have esc (t) (h : live budget play m (p ++ [t]) = true) :
      ((play p).cost ≤ budget p.length ∧ ¬(play p).valid m) ∧ ((play p).out t).Holds m := by
    simpa [live,Leak,old] using h
  by_cases ex : ∃ t, live budget play m (p ++ [t]) = true
  · obtain ⟨t,h⟩ := ex
    obtain ⟨⟨cost,bad⟩,_⟩ := esc t h
    refine Nat.le_trans ?_ (Nat.le_trans (step_bound S nd m hw hc (play p) bad) cost)
    apply Twist.length_filter_mono
    exact fun x _ hx => decide_eq_true (esc x hx).2
  · rw [List.filter_eq_nil_iff.mpr (fun t _ h => ex ⟨t,h⟩)]
    exact Nat.zero_le _

def FalseRoot (budget : Nat → Nat) (play : Strategy ι n) (m : Maps ι) (tape : List E) : Prop :=
  ∃ root ledger, Trace budget play tape.reverse [root] ledger ∧
    root.Holds m ∧ ∃ s ∈ ledger, ¬s.valid m

noncomputable def falseCount (S : List E) (budget : Nat → Nat) (play : Strategy ι n)
    (m : Maps ι) (rounds : Nat) : Nat := by
  classical
  exact ((Twist.tuples S rounds).filter fun xs => decide (FalseRoot budget play m xs)).length

/-- Divide by |S|^(rounds+1) when S is nonempty. A schedule with k
    leaves and k−1 joins pays k + (k−1)D, independent of topology. -/
theorem adaptive_bound (S : List E) (nd : S.Nodup) (m : Maps ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (budget : Nat → Nat) (play : Strategy ι n) (rounds : Nat) :
    falseCount S budget play m rounds * S.length ≤
      Twist.degSum budget 0 rounds * S.length ^ rounds := by
  classical
  let h := live budget play m
  have inc : falseCount S budget play m rounds ≤
      ((Twist.tuples S rounds).filter h).length := by
    unfold falseCount
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨r, log, tr, hr, x, hx, bad⟩ := of_decide_eq_true ha
    unfold h live
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (recover tr clean (by simpa using hr) x hx)
  have init : h [] = false := by simp [h,live,Leak]
  have b := Twist.rbr_count S h budget rounds
    (fun p _ c => flip S nd m hw hc budget play p c) rounds [] (by simp) init
  rw [Twist.countLive_eq_filter_length] at b
  simp only [List.nil_append,List.length_nil] at b
  exact Nat.le_trans (Nat.mul_le_mul_right S.length inc) b

#assert_std_axioms step_bound recover adaptive_bound

set_option exponentiation.threshold 321 in
/-- Full-field challenges. A fixed order permits different per-position
    budgets for a leaf or a merge, with adaptive messages. -/
theorem full_field_bound (m : Maps ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (budget : Nat → Nat) (play : Strategy ι n) (rounds : Nat) :
    falseCount BinExt320.elems budget play m rounds * 2^320 ≤
      Twist.degSum budget 0 rounds * (2^320)^rounds := by
  have h := adaptive_bound BinExt320.elems BinExt320.nodup_elems m hw hc budget play rounds
  rw [BinExt320.length_elems] at h
  exact h

/-! ## Correctness at fresh inputs versus degree after interpolation -/

/-- The exponent represented by selected binary taps. -/
def exponent : List Nat → Nat
  | [] => 0
  | i :: is => 2^i + exponent is

theorem taps_correct (x : E) (is : List Nat) :
    taps (sqIter x) is = x ^ exponent is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [taps, exponent, ih, sqIter_eq]
    exact (npow_add x (2^i) (exponent is)).symm

/-- Squaring the mixed coordinate again changes even the line through
    x=0 and x=1 at every other challenge. -/
theorem mixed_square (t : E) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    lerp (0*0) (1*1) t ≠ lerp 0 1 t * lerp 0 1 t := by
  intro h
  have hsq : t * 1 = t * t := by unfold lerp at h; grind
  exact h1 (Dsig.Piop.LawfulIntegralDomain.mul_left_cancel h0 hsq).symm

#assert_std_axioms full_field_bound taps_correct mixed_square
end PanZk.Zkvm.LineFold

namespace PanZk.Zkvm.LineFold
open Dsig.Piop Dsig.Category Dsig.BinField

set_option autoImplicit false
variable {ι : Type}

/-- Equations of the word-independent extension rows in
    `transition/prefix/line_gate.rs`. Inputs and the challenge have to be
    linked to the enclosing recorder. All indexing here is by abstract
    slots, before physical segment offsets are applied. -/
structure Rows (a b out : Claim ι) (weight correction t : E)
    (q : List E) (h : Nat → E) (s : E) : Prop where
  fresh : b.mix * correction = b.val + weight
  coords : ∀ j, t * (a.x j + b.x j) = a.x j + out.x j
  proj : t * (a.mix + b.mix) = a.mix + out.mix
  answer : t * (a.val + b.val) = a.val + s
  stop : h q.length = 0
  horner : ∀ i (hi : i < q.length), t * h (i+1) = h i + q[i]
  final : (t + sqIter t 1) * h 0 = out.val + s

private theorem horner_eval (q : List E) (t : E) (h : Nat → E)
    (stop : h q.length = 0)
    (rows : ∀ i (hi : i < q.length), t * h (i+1) = h i + q[i]) :
    h 0 = UniPoly.evalCoeffs q t := by
  induction q generalizing h with
  | nil => exact stop
  | cons c cs ih =>
    have recs : ∀ i (hi : i < cs.length),
        t * h (i+1+1) = h (i+1) + cs[i] := by
      intro i hi
      exact rows (i+1) (by simpa using hi)
    have tail : h 1 = UniPoly.evalCoeffs cs t := ih (fun i => h (i+1)) stop recs
    have first : t * h 1 = h 0 + c := rows 0 (by simp)
    change h 0 = c + t * UniPoly.evalCoeffs cs t
    rw [← tail]; grind

theorem Rows.correct {a b out : Claim ι} {w c t : E} {q : List E} {h : Nat → E} {s : E}
    (r : Rows a b out w c t q h s) :
    b.val = w + b.mix*c ∧ out = merge a b ⟨q⟩ t := by
  have fresh := r.fresh
  have cx : out.x = line a.x b.x t := by
    funext i
    have eq := r.coords i
    change out.x i = a.x i + t * (a.x i + b.x i)
    grind
  have cm : out.mix = lerp a.mix b.mix t := by
    have eq := r.proj
    unfold lerp; grind
  have cs : s = lerp a.val b.val t := by
    have eq := r.answer
    unfold lerp; grind
  have hv : out.val = update a b ⟨q⟩ t := by
    have eq : (t + t*t) * h 0 = out.val + s := r.final
    rw [horner_eval q t h r.stop r.horner, cs] at eq
    unfold update UniPoly.eval
    grind
  refine ⟨by grind,?_⟩
  exact congr (congr (congrArg Claim.mk cx) cm) hv

/-- A Newton tail represented by pairs of (node, coefficient). This
    describes the polynomial after the divided-difference stage. -/
def newton : List (E × E) → E → E
  | [], _ => 0
  | (z,c)::tail, t => c + (t+z) * newton tail t

/-- Conversion to monomials in ascending order. -/
def monomials : List (E × E) → UniPoly E
  | [] => ⟨[]⟩
  | (z,c)::tail => (⟨[c]⟩ : UniPoly E).add (mulLinFactor z (monomials tail))

theorem monomial_length (tail : List (E × E)) :
    (monomials tail).coeffs.length = tail.length := by
  induction tail with
  | nil => rfl
  | cons zc tail ih =>
    obtain ⟨z,c⟩ := zc
    have len : (mulLinFactor z (monomials tail)).coeffs.length = tail.length + 1 :=
      (mulLinFactorAux_length _ _ _).trans (congrArg Nat.succ ih)
    rw [monomials, List.length_cons, ← len]
    change (UniPoly.addCoeffs [c] (mulLinFactor z (monomials tail)).coeffs).length = _
    cases h : (mulLinFactor z (monomials tail)).coeffs with
    | nil => simp [h] at len
    | cons d ds => simp [UniPoly.addCoeffs]

theorem monomial_eval (tail : List (E × E)) (t : E) :
    (monomials tail).eval t = newton tail t := by
  induction tail with
  | nil => rfl
  | cons zc tail ih =>
    obtain ⟨z,c⟩ := zc
    rw [monomials, UniPoly.eval_add, eval_mulLinFactor, LawfulCommRing.sub_eq_add_neg,
      BinExtVole.binExt_neg_eq, ih, newton]
    have c0 : (⟨[c]⟩ : UniPoly E).eval t = c := by
      simp only [UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    rw [c0]; rfl

/-- `line_poly.rs` drops Newton nodes 0 and 1 before conversion. The
    remaining polynomial works for *any* submitted endpoint scalars:
    even false claims keep their exact affine error, rather than being
    silently repaired during quotient calculation. This assumes the
    Newton expansion of the actual restriction is correct. -/
theorem drop_two (m : Maps ι) (a b : Claim ι) (u v : E) (tail : List (E × E))
    (expansion : ∀ t, restrict m a b t = newton ((0,u)::(1,v)::tail) t) (t : E) :
    restrict m a b t + update a b (monomials tail) t =
      lerp (restrict m a b 0 + a.val) (restrict m a b 1 + b.val) t := by
  rw [expansion, expansion, expansion, update, monomial_eval]
  simp only [newton, lerp]
  grind

/-- A candidate Newton expansion need only match D+1 distinct points.
    They may all be in the binary subfield. This avoids any assumption
    on how the coefficients were obtained. -/
theorem samples_suffice (m : Maps ι) (a b : Claim ι) (terms : List (E × E))
    {n : Nat} (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (len : terms.length ≤ n+3)
    (S : List E) (nd : S.Nodup) (many : n+2 < S.length)
    (samples : ∀ t ∈ S, restrict m a b t = newton terms t) :
    ∀ t, restrict m a b t = newton terms t := by
  have nh : DegLe (n+2) (newton terms) :=
    ⟨monomials terms, by rw [monomial_length]; exact len, fun t => (monomial_eval terms t).symm⟩
  intro t
  apply Classical.byContradiction
  intro bad
  have bound := agree (restrict_degree m a b hw hc) nh ⟨t,bad⟩ S nd
  have same : (S.filter fun r => decide (restrict m a b r = newton terms r)) = S :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (samples x hx))
  rw [same] at bound
  exact Nat.not_le_of_lt many bound

/-- The sampled quotient and the physical row equations suffice for
    completeness, from the two endpoint claims to the new root. -/
theorem sampled_rows {n : Nat} (m : Maps ι)
    (hw : Bounded (n+2) m.weight) (hc : Bounded (n+1) m.correction)
    (a b out : Claim ι) (w c t : E) (h : Nat → E) (s u v : E)
    (tail : List (E × E)) (slots : tail.length = n+1)
    (S : List E) (nd : S.Nodup) (many : n+2 < S.length)
    (samples : ∀ r ∈ S, restrict m a b r = newton ((0,u)::(1,v)::tail) r)
    (rows : Rows a b out w c t (monomials tail).coeffs h s)
    (old : a.Holds m) (weight : w = m.weight b.x) (correction : c = m.correction b.x) :
    out.Holds m := by
  obtain ⟨fresh, ho⟩ := rows.correct
  have hx := samples_suffice m a b ((0,u)::(1,v)::tail) hw hc (by simp [slots]) S nd many samples
  have eq := drop_two m a b u v tail hx t
  have h₀ : restrict m a b 0 = a.val := by
    simp only [restrict, lerp_zero, line_zero]; exact old.symm
  have h₁ : restrict m a b 1 = b.val := by
    simp only [restrict, lerp_one, line_one]; rw [fresh, weight, correction]
  rw [h₀,h₁] at eq
  rw [ho]
  change update a b (monomials tail) t = restrict m a b t
  unfold lerp at eq
  grind

#assert_std_axioms sampled_rows samples_suffice
#assert_std_axioms Rows.correct monomial_length monomial_eval drop_two
end PanZk.Zkvm.LineFold
