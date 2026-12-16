import Std

/-!
# The two random challenges in the Catgrad hidden registration check

The public-coin algebra of `scripts/epoch27/catgrad_hidden.py`. A fixed
assignment to the weights and all cut product outputs and output bits must
explain every accepting opening. The second-round masks and the claimed
constant and linear coefficients can be *arbitrary functions* of the
first challenge. They must be fixed before the second challenge.

The theorem is conditional on the opening equations at the scalar level.
A perfectly hiding commitment does not imply this condition by itself.
No Fiat–Shamir, extraction from group commitments, Python refinement,
integer range, transcript privacy, or encrypted lookup theorem is assumed
or proved here. The inference semantics are those of a field.
-/

namespace Hfhss.BonsaiQuadratic
open Lean.Grind

variable {F : Type} [Field F]

/-- Low-degree coefficient first. Matches the reversed loop in Graph.relation. -/
def horner : List F → F → F
  | [], _ => 0
  | v :: vs, x => v + x * horner vs x

private def quot (a : F) : List F → List F
  | [] => []
  | h :: t => horner (h :: t) a :: quot a t

private theorem quot_len (a : F) (t : List F) : (quot a t).length = t.length := by
  induction t <;> simp_all [quot]

private theorem split (a x h : F) (t : List F) :
    horner (h :: t) x - horner (h :: t) a = (x - a) * horner (quot a t) x := by
  induction t generalizing h with
  | nil => simp only [horner, quot]; grind
  | cons b t ih =>
    have recStep := ih b
    simp only [horner, quot] at recStep ⊢
    grind

private theorem quot_zero (a : F) (t : List F) (hz : ∀ c ∈ quot a t, c = 0) :
    horner t a = 0 ∧ ∀ c ∈ t, c = 0 := by
  induction t with
  | nil => simp [horner]
  | cons b t ih =>
    have first := hz (horner (b :: t) a) (by simp [quot])
    obtain ⟨h, hs⟩ := ih (fun v hv => hz v (by simp [quot,hv]))
    refine ⟨first, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [horner, h] at first
      grind
    · exact hs _ hv

private theorem quot_nz (a h : F) (t : List F)
    (root : horner (h :: t) a = 0) (nz : ∃ c ∈ h :: t, c ≠ 0) :
    ∃ c ∈ quot a t, c ≠ 0 := by
  apply Classical.byContradiction
  intro ht
  obtain ⟨ha, hz⟩ := quot_zero a t (fun c hc =>
    Classical.byContradiction (fun hn => ht ⟨c,hc,hn⟩))
  obtain ⟨c,hc,ne⟩ := nz
  apply ne
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [horner, ha] at root
    grind
  · exact hz _ hc

/-- A list of distinct roots of any nonzero polynomial is strictly shorter
than its coefficient list. The polynomial can have trailing zeroes. -/
theorem roots (p xs : List F) (nz : ∃ c ∈ p, c ≠ 0) (nd : xs.Nodup)
    (all : ∀ x ∈ xs, horner p x = 0) : xs.length < p.length := by
  induction xs generalizing p with
  | nil =>
    obtain ⟨_,h,_⟩ := nz
    exact List.length_pos_of_mem h
  | cons a xs ih =>
    cases p with
    | nil => simp at nz
    | cons h t =>
      have ha := all a (by simp)
      have rest : ∀ x ∈ xs, horner (quot a t) x = 0 := by
        intro x hx
        have hh := split a x h t
        rw [ha, all x (by simp [hx])] at hh
        have m : (x-a) * horner (quot a t) x = 0 := by grind
        rcases Field.of_mul_eq_zero m with hn | he
        · have eq := AddCommGroup.sub_eq_zero_iff.mp hn
          exact False.elim ((List.nodup_cons.mp nd).1 (eq ▸ hx))
        · exact he
      have lt := ih _ (quot_nz a h t ha nz) (List.nodup_cons.mp nd).2 rest
      rw [quot_len] at lt
      exact Nat.succ_lt_succ lt

/-- Graph inputs other than the query bit, then both branches of product
values and output bits. -/
abbrev Index := Fin (128 + 2 * (64 + 8))

/-- Catgrad's affine wires after each product output has been cut.
The same index denotes the same value on every read. Both branches may
read the same weight indices. Constants scale with the homogenizer t. -/
inductive Port (F : Type) where
  | wire (i : Index)
  | constant (a : F)
  | add (a b : Port F)
  | sub (a b : Port F)
  | scale (r : F) (a : Port F)

abbrev Assignment (F : Type) := Index → F

def Port.eval (s : Assignment F) (t : F) : Port F → F
  | .wire i => s i
  | .constant a => t * a
  | .add a b => a.eval s t + b.eval s t
  | .sub a b => a.eval s t - b.eval s t
  | .scale r a => r * a.eval s t

def response (k s : Assignment F) (c : F) : Assignment F := fun i => k i + c * s i

theorem Port.linear (p : Port F) (k s : Assignment F) (c : F) :
    p.eval (response k s c) c = p.eval k 0 + c * p.eval s 1 := by
  induction p <;> simp only [eval, response] <;> grind

/-- The three forms of Graph.relation:
product (a,b,z), Boolean (d,d,d), and recomposition (1,y−Σ2ʲdⱼ,0). -/
structure Gate (F : Type) where
  a : Port F
  b : Port F
  z : Port F

def Gate.eval (s : Assignment F) (t : F) (g : Gate F) : F :=
  g.a.eval s t * g.b.eval s t - t * g.z.eval s t

def Gate.cross (k s : Assignment F) (g : Gate F) : F :=
  g.a.eval k 0 * g.b.eval s 1 + g.a.eval s 1 * g.b.eval k 0 - g.z.eval k 0

theorem Gate.expansion (g : Gate F) (k s : Assignment F) (c : F) :
    g.eval (response k s c) c =
    g.eval k 0 + c * g.cross k s + c * c * g.eval s 1 := by
  simp only [eval, cross, Port.linear]
  grind

/-- Folded residual including every branch and every byte check. -/
def relation (gs : List (Gate F)) (s : Assignment F) (t ρ : F) : F :=
  horner (gs.map (Gate.eval s t)) ρ

def linearPart (gs : List (Gate F)) (k s : Assignment F) (ρ : F) : F :=
  horner (gs.map (Gate.cross k s)) ρ

theorem expansion (gs : List (Gate F)) (k s : Assignment F) (c ρ : F) :
    relation gs (response k s c) c ρ =
    relation gs k 0 ρ + c * linearPart gs k s ρ + c * c * relation gs s 1 ρ := by
  induction gs with
  | nil => simp only [relation, linearPart, List.map_nil, horner]; grind
  | cons g gs ih =>
    simp only [relation, linearPart, List.map_cons, horner, Gate.expansion] at ih ⊢
    grind

/-- The prover may choose arbitrary masks, output masks and line coefficients
upon seeing ρ. All these choices must stay fixed as c varies. -/
structure FirstMove (F : Type) where
  mask : Assignment F
  outputMasks : Bool → F
  q₀ : F
  q₁ : F

/-- Necessary equations after binding the openings in checks(). We assume
one assignment s across all ρ. The two answer ports are ordered by the query bit. -/
def Pass (gs : List (Gate F)) (out : Bool → Port F) (table : Bool → F)
    (s : Assignment F) (m : FirstMove F) (ρ c : F) : Prop :=
  relation gs (response m.mask s c) c ρ = m.q₀ + c * m.q₁ ∧
  ∀ i, (out i).eval (response m.mask s c) c = m.outputMasks i + c * table i

def FalseClaim (gs : List (Gate F)) (out : Bool → Port F) (table : Bool → F)
    (s : Assignment F) : Prop :=
  (∃ g ∈ gs, g.eval s 1 ≠ 0) ∨ (∃ i, (out i).eval s 1 ≠ table i)

/-- Subtract the claimed line. Its two coefficients cannot affect the
leading coefficient, even if chosen dishonestly as functions of ρ. -/
private def defect (gs : List (Gate F)) (s : Assignment F) (m : FirstMove F) (ρ : F) :=
  [relation gs m.mask 0 ρ - m.q₀, linearPart gs m.mask s ρ - m.q₁, relation gs s 1 ρ]

variable {gs : List (Gate F)} {out : Bool → Port F} {table : Bool → F}
    {s : Assignment F} {m : FirstMove F} {ρ : F}

private theorem defect_zero {c : F} (ok : Pass gs out table s m ρ c) :
    horner (defect gs s m ρ) c = 0 := by
  have eq := ok.1
  rw [expansion] at eq
  simp only [defect, horner]
  grind

theorem three_challenges {a b c : F} (distinct : [a,b,c].Nodup)
    (ha : Pass gs out table s m ρ a) (hb : Pass gs out table s m ρ b)
    (hc : Pass gs out table s m ρ c) : relation gs s 1 ρ = 0 := by
  apply Classical.byContradiction
  intro nz
  have lt := roots (defect gs s m ρ) [a,b,c]
    ⟨relation gs s 1 ρ, by simp [defect], nz⟩ distinct (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact defect_zero ha
      · exact defect_zero hb
      · exact defect_zero hc)
  exact Nat.lt_irrefl 3 lt

theorem two_challenges_output {a b : F} (ne : a ≠ b)
    (ha : Pass gs out table s m ρ a) (hb : Pass gs out table s m ρ b) (i : Bool) :
    (out i).eval s 1 = table i := by
  have ta := ha.2 i
  have tb := hb.2 i
  rw [Port.linear] at ta tb
  have h : (a-b) * ((out i).eval s 1 - table i) = 0 := by grind
  rcases Field.of_mul_eq_zero h with h | h
  · exact False.elim (ne (AddCommGroup.sub_eq_zero_iff.mp h))
  · exact AddCommGroup.sub_eq_zero_iff.mp h

/-- The verifier may have additional checks. Only the two necessary
consequences of successful linear openings are used here. -/
def BoundOpenings (gs : List (Gate F)) (out : Bool → Port F) (table : Bool → F)
    (s : Assignment F) (move : F → FirstMove F) (accept : F → F → Bool) : Prop :=
  ∀ ρ c, accept ρ c = true → Pass gs out table s (move ρ) ρ c

def acceptedPairs (accept : F → F → Bool) (rs cs : List F) : List (F × F) :=
  rs.flatMap (fun x => (cs.filter (accept x)).map (fun y => (x,y)))

variable {move : F → FirstMove F} {accept : F → F → Bool}

omit [Field F] in
private theorem count (rs cs : List F) (bad : F → Bool) (k : Nat)
    (small : ∀ x, bad x = false → (cs.filter (accept x)).length ≤ k) :
    (acceptedPairs accept rs cs).length ≤
    (rs.filter bad).length * (cs.length-k) + rs.length*k := by
  induction rs with
  | nil => simp [acceptedPairs]
  | cons x xs ih =>
    have step : (acceptedPairs accept (x :: xs) cs).length =
        (cs.filter (accept x)).length + (acceptedPairs accept xs cs).length := by
      simp only [acceptedPairs, List.flatMap_cons, List.length_append, List.length_map]
    rw [step, List.filter_cons, List.length_cons, Nat.succ_mul]
    split
    · rw [List.length_cons, Nat.succ_mul]
      have := List.length_filter_le (accept x) cs
      omega
    · have := small x (by simp_all)
      omega

/-- A wrong claimed output, even if all nonlinear residuals vanish, permits
at most one accepting second challenge for each first challenge. -/
theorem wrong_table (rs cs : List F) (distinct : cs.Nodup)
    (bound : BoundOpenings gs out table s move accept)
    (bad : ∃ i, (out i).eval s 1 ≠ table i) :
    (acceptedPairs accept rs cs).length ≤ rs.length := by
  obtain ⟨i,ne⟩ := bad
  have small (x : F) (_ : false = false) : (cs.filter (accept x)).length ≤ 1 := by
    let m := move x
    let d := [(out i).eval m.mask 0 - m.outputMasks i, (out i).eval s 1 - table i]
    have last : (out i).eval s 1 - table i ≠ 0 :=
      fun eq => ne (AddCommGroup.sub_eq_zero_iff.mp eq)
    have lt := roots d (cs.filter (accept x)) ⟨_, by simp [d], last⟩
      (List.Nodup.sublist List.filter_sublist distinct) (by
        intro c hc
        have e := (bound x c (List.mem_filter.mp hc).2).2 i
        rw [Port.linear] at e
        simp only [d, m, horner]
        grind)
    exact Nat.le_of_lt_succ lt
  have nil : (rs.filter (fun _ => false)) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simpa [nil] using count rs cs (fun _ => false) 1 small

/-- The number of accepting pairs. The challenge alphabets can be *any*
lists without repetitions, in particular the nonzero scalars of the field.
No uniformity of the commitment openings themselves is required. -/
theorem pair_bound [DecidableEq F] (rs cs : List F) (dr : rs.Nodup) (dc : cs.Nodup)
    (bound : BoundOpenings gs out table s move accept)
    (bad : FalseClaim gs out table s) :
    (acceptedPairs accept rs cs).length ≤
    (gs.length - 1) * (cs.length - 2) + rs.length * 2 := by
  rcases bad with ⟨g, mem, ne⟩ | bad
  · let p := gs.map (Gate.eval s 1)
    let exceptional := fun x => decide (horner p x = 0)
    have ex : (rs.filter exceptional).length < p.length := by
      apply roots p _ ⟨g.eval s 1, List.mem_map.mpr ⟨g,mem,rfl⟩,ne⟩
        (List.Nodup.sublist List.filter_sublist dr)
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have le : (rs.filter exceptional).length ≤ gs.length - 1 := by
      simp only [p, List.length_map] at ex
      omega
    have small (x : F) (hx : exceptional x = false) : (cs.filter (accept x)).length ≤ 2 := by
      have nz : relation gs s 1 x ≠ 0 := of_decide_eq_false hx
      have lt := roots (defect gs s (move x) x) (cs.filter (accept x))
        ⟨relation gs s 1 x, by simp [defect], nz⟩
        (List.Nodup.sublist List.filter_sublist dc) (by
          intro c hc
          exact defect_zero (bound x c (List.mem_filter.mp hc).2))
      exact Nat.le_of_lt_succ lt
    exact Nat.le_trans (count rs cs exceptional 2 small)
      (Nat.add_le_add_right (Nat.mul_le_mul_right (cs.length - 2) le) _)
  · have := wrong_table rs cs dc bound bad
    omega

/-- Two branches with 64 products, eight bit checks and a recomposition
each. Choosing both challenges uniformly and independently from N distinct
nonzero scalars gives at most (145*(N−2)+2*N)/N² for N ≥ 2. -/
theorem catgrad_64 [DecidableEq F] (qs : List F) (distinct : qs.Nodup)
    (size : gs.length = 2*(64+8+1))
    (bound : BoundOpenings gs out table s move accept)
    (bad : FalseClaim gs out table s) :
    (acceptedPairs accept qs qs).length ≤ 147*qs.length := by
  have le := pair_bound qs qs distinct distinct bound bad
  rw [size] at le
  omega

section Commitments

variable {G : Type}

def affine (a b c : F) := a + c * b

def two (a b : F × F) (c : F) : F × F := (affine a.1 b.1 c, affine a.2 b.2 c)

def answer (out : Bool → Port F) (s : Assignment F) (c : F) :=
  fun i => (out i).eval s c

/-- Required homomorphisms for the three kinds of vector commitment.
`both` is the pair of commitments to W and Z. `join A B c` denotes A+c·B.
No injectivity hypothesis is made on any of the commitments. -/
structure Commitments (F G : Type) [Field F] where
  both : Assignment F → F × F → G × G
  pair : (Bool → F) → F → G
  scalar : F → F → G
  join : G → G → F → G
  homBoth : ∀ k s a b c,
    both (response k s c) (two a b c) =
      (join (both k a).1 (both s b).1 c, join (both k a).2 (both s b).2 c)
  homPair : ∀ k s a b c,
    pair (fun i => affine (k i) (s i) c) (affine a b c) = join (pair k a) (pair s b) c
  homScalar : ∀ k s a b c,
    scalar (affine k s c) (affine a b c) = join (scalar k a) (scalar s b) c

/-- Scalar openings of the commitments fixed before ρ. -/
structure Registration (F : Type) where
  s : Assignment F
  table : Bool → F
  blinds : F × F
  tableBlind : F

/-- Scalar openings of the messages fixed between ρ and c. -/
structure Mask (F : Type) extends FirstMove F where
  blinds : F × F
  tableBlind : F
  e : F
  f : F

/-- The final response is arbitrary, including the four blinders. -/
structure Reply (F : Type) where
  words : Assignment F
  blinds : F × F
  tableBlind : F
  checkBlind : F

/-- Same three opening checks as in catgrad_hidden.checks, with the W and
Z equations combined into one equality of pairs. The posted group elements
are represented here by openings. Producing those openings is a separate
cryptographic obligation. -/
def Checks (K : Commitments F G) (gs : List (Gate F)) (out : Bool → Port F)
    (r : Registration F) (u : Mask F) (msg : Reply F) (ρ c : F) : Prop :=
  K.both msg.words msg.blinds =
    (K.join (K.both u.mask u.blinds).1 (K.both r.s r.blinds).1 c,
     K.join (K.both u.mask u.blinds).2 (K.both r.s r.blinds).2 c) ∧
  K.pair (answer out msg.words c) msg.tableBlind =
    K.join (K.pair u.outputMasks u.tableBlind) (K.pair r.table r.tableBlind) c ∧
  K.scalar (relation gs msg.words c ρ) msg.checkBlind =
    K.join (K.scalar u.q₀ u.e) (K.scalar u.q₁ u.f) c

/-- Two concrete openings of a single group element with different messages.
The labels in the collision are the actual responses versus the affine
combinations of the fixed openings. Merely quantifying over arbitrary
openings would make the binding alternative vacuous for Pedersen. -/
def Clash {V R T : Type} (com : V → R → T) (x : V) (a : R) (y : V) (b : R) :=
  com x a = com y b ∧ x ≠ y

def Collision (K : Commitments F G) (gs : List (Gate F)) (out : Bool → Port F)
    (r : Registration F) (u : Mask F) (msg : Reply F) (ρ c : F) : Prop :=
  Clash K.both msg.words msg.blinds (response u.mask r.s c) (two u.blinds r.blinds c) ∨
  Clash K.pair (answer out msg.words c) msg.tableBlind
    (fun i => affine (u.outputMasks i) (r.table i) c) (affine u.tableBlind r.tableBlind c) ∨
  Clash K.scalar (relation gs msg.words c ρ) msg.checkBlind (affine u.q₀ u.q₁ c) (affine u.e u.f c)

theorem pass_or_collision {K : Commitments F G} {r : Registration F}
    {u : Mask F} {msg : Reply F} {c : F}
    (ok : Checks K gs out r u msg ρ c) :
    Pass gs out r.table r.s u.toFirstMove ρ c ∨ Collision K gs out r u msg ρ c := by
  obtain ⟨h, hy, hq⟩ := ok
  rw [← K.homBoth] at h
  rw [← K.homPair] at hy
  rw [← K.homScalar] at hq
  by_cases hw : msg.words = response u.mask r.s c
  · by_cases ht : answer out msg.words c = fun i => affine (u.outputMasks i) (r.table i) c
    · by_cases hv : relation gs msg.words c ρ = affine u.q₀ u.q₁ c
      · rw [hw] at ht hv
        exact Or.inl ⟨hv,congrFun ht⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hq,hv⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy,ht⟩))
  · exact Or.inr (Or.inl ⟨h,hw⟩)

/-- False fixed assignment, one registration opening, arbitrary masks and
openings chosen after ρ, arbitrary replies chosen after c. If the count
exceeds the polynomial bound, some accepting transcript supplies a clash
with the corresponding extracted openings. No per-challenge choice of
registration opening is allowed. -/
theorem bound_or_collision [DecidableEq F] (qs : List F) (distinct : qs.Nodup)
    (K : Commitments F G) (r : Registration F) (u : F → Mask F)
    (msg : F → F → Reply F) (size : gs.length = 2*(64+8+1))
    (checks : ∀ ρ c, accept ρ c = true → Checks K gs out r (u ρ) (msg ρ c) ρ c)
    (bad : FalseClaim gs out r.table r.s) :
    (acceptedPairs accept qs qs).length ≤ 147*qs.length ∨
      ∃ ρ ∈ qs, ∃ c ∈ qs, accept ρ c = true ∧
        Collision K gs out r (u ρ) (msg ρ c) ρ c := by
  by_cases small : (acceptedPairs accept qs qs).length ≤ 147*qs.length
  · exact Or.inl small
  right
  apply Classical.byContradiction
  intro none
  let restricted := fun x y => if x ∈ qs ∧ y ∈ qs then accept x y else false
  have sub : BoundOpenings gs out r.table r.s (fun x => (u x).toFirstMove) restricted := by
    intro x y h
    simp only [restricted] at h
    split at h
    · rename_i here
      exact (pass_or_collision (checks x y h)).resolve_right
        (fun clash => none ⟨x, here.1, y, here.2, h, clash⟩)
    · contradiction
  apply small
  have eq : acceptedPairs restricted qs qs = acceptedPairs accept qs qs := by
    simp only [acceptedPairs, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    have step : qs.filter (restricted x) = qs.filter (accept x) := by
      apply List.filter_congr
      intro y hy
      simp [restricted, hx, hy]
    simp only [step]
  rw [← eq]
  exact catgrad_64 qs distinct size sub bad

end Commitments

section Controls

/-- Recover every masked scalar from responses at two distinct challenges
after the affine opening equations have been established. Reusing a
first move to produce such responses breaks witness privacy. -/
theorem recover {a b : F} (ne : a ≠ b) (k s : Assignment F) :
    (fun i => (response k s a i - response k s b i) / (a-b)) = s := by
  funext i
  rw [Field.div_eq_mul_inv]
  have nz : a-b ≠ 0 := fun h => ne (AddCommGroup.sub_eq_zero_iff.mp h)
  have hi := Field.mul_inv_cancel nz
  simp only [response]
  grind

/-- Recover the honest linear coefficient using exactly the three
evaluations at k, s, k+s used by prove(). -/
theorem cross_from_values (gs : List (Gate F)) (k s : Assignment F) (ρ : F) :
    relation gs (response k s 1) 1 ρ - relation gs k 0 ρ - relation gs s 1 ρ =
      linearPart gs k s ρ := by
  rw [expansion]
  grind

theorem honest (gs : List (Gate F)) (out : Bool → Port F) (s k : Assignment F)
    (good : ∀ g ∈ gs, g.eval s 1 = 0) (ρ c : F) :
    Pass gs out (answer out s 1) s
      ⟨k, answer out k 0, relation gs k 0 ρ, linearPart gs k s ρ⟩ ρ c := by
  have zero : relation gs s 1 ρ = 0 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have h := ih (fun w hw => good w (List.mem_cons_of_mem _ hw))
      change g.eval s 1 + ρ * relation gs s 1 ρ = 0
      rw [h, good g (by simp)]
      grind
  constructor
  · dsimp only
    rw [expansion, zero]
    grind
  · intro i
    exact Port.linear (out i) k s c

/-- The malicious two-challenge control. The chosen line agrees precisely
on a,b if the folded discrepancy is nonzero. With a=1 and b=2 these
offsets are −2q₂ and +3q₂ as in three_point_control(). -/
theorem two_point_line (gs : List (Gate F)) (out : Bool → Port F) (s k : Assignment F)
    (a b c ρ : F) (bad : relation gs s 1 ρ ≠ 0) :
    Pass gs out (answer out s 1) s
      ⟨k, answer out k 0, relation gs k 0 ρ - a*b*relation gs s 1 ρ,
       linearPart gs k s ρ + (a+b)*relation gs s 1 ρ⟩ ρ c ↔ c = a ∨ c = b := by
  constructor
  · intro h
    have eq := h.1
    dsimp only at eq
    rw [expansion] at eq
    have hzero : (c-a)*(c-b)*relation gs s 1 ρ = 0 := by grind
    have hab := (Field.of_mul_eq_zero hzero).resolve_right bad
    exact (Field.of_mul_eq_zero hab).imp AddCommGroup.sub_eq_zero_iff.mp
      AddCommGroup.sub_eq_zero_iff.mp
  · intro hit
    constructor
    · dsimp only
      rw [expansion]
      rcases hit with rfl | rfl <;> grind
    · intro i
      exact Port.linear (out i) k s c

end Controls

namespace Chain

/-! Specialize the relation to the 64-block graph in
`scripts/epoch27/catgrad/chain.json`. Word order in `response` is
128 weights, 64 products and 8 bits for input zero, then 64 products and
8 bits for input one. The same weight coordinates occur in both branches.
The formalization specifies that recurrence directly, without parsing JSON. -/

abbrev Layer := Fin 64

def left (i : Layer) : Index := ⟨2*i.val, by omega⟩
def right (i : Layer) : Index := ⟨2*i.val+1, by omega⟩
def product (b : Bool) (i : Layer) : Index :=
  ⟨128 + (if b then 72 else 0) + i.val, by split <;> omega⟩
def digit (b : Bool) (i : Fin 8) : Index :=
  ⟨192 + (if b then 72 else 0) + i.val, by split <;> omega⟩

/-- Direct uncut reference evaluation. -/
def run (s : Assignment F) : List Layer → F → F
  | [], h => h
  | i :: is, h => run s is (h + (h + s (left i)) * (h + s (right i)))

def initial (b : Bool) : F := if b then 1 else 0

def cut (b : Bool) : List Layer → Port F → List (Gate F) × Port F
  | [], h => ([], h)
  | i :: is, h =>
    let z := Port.wire (product b i)
    let next := cut b is (.add h z)
    (⟨.add h (.wire (left i)), .add h (.wire (right i)), z⟩ :: next.1, next.2)

omit [Field F] in
theorem cut_length (b : Bool) (is : List Layer) (h : Port F) :
    (cut b is h).1.length = is.length := by
  induction is generalizing h <;> simp_all [cut]

theorem cut_correct (b : Bool) (is : List Layer) (h : Port F) (s : Assignment F)
    (valid : ∀ g ∈ (cut b is h).1, g.eval s 1 = 0) :
    (cut b is h).2.eval s 1 = run s is (h.eval s 1) := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    simp only [cut, List.mem_cons] at valid
    have first := valid _ (Or.inl rfl)
    simp only [Gate.eval, Port.eval] at first
    have step : s (product b i) =
        (h.eval s 1 + s (left i)) * (h.eval s 1 + s (right i)) := by grind
    rw [cut]
    dsimp only
    rw [ih _ (fun g hg => valid g (Or.inr hg))]
    simp only [run, Port.eval, step]

def body (b : Bool) : List (Gate F) × Port F :=
  cut b (List.finRange 64) (.constant (initial b))

def digits (b : Bool) := (List.finRange 8).map (digit b)

def byte : List Index → Port F
  | [] => .constant 0
  | i :: is => .add (.wire i) (.scale (1+1) (byte is))

def bitGate (i : Index) : Gate F := ⟨.wire i, .wire i, .wire i⟩

def output (b : Bool) : Port F := (body b).2

def branch (b : Bool) : List (Gate F) :=
  (body b).1 ++ (digits b).map bitGate ++
    [⟨.constant 1, .sub (output b) (byte (digits b)), .constant 0⟩]

def constraints : List (Gate F) := branch false ++ branch true

theorem size : (constraints (F:=F)).length = 2*(64+8+1) := by
  simp only [constraints, branch, List.length_append, body, cut_length, digits,
    List.length_map, List.length_finRange, List.length_cons, List.length_nil]

theorem byte_eval (is : List Index) (s : Assignment F) :
    (byte is).eval s 1 = horner (is.map s) (1+1) := by
  induction is with
  | nil => simp only [byte, Port.eval, List.map_nil, horner]; grind
  | cons i is ih => simp only [byte, Port.eval, List.map_cons, horner, ih]

/-- Each table value equals the uncut 64-layer evaluation, with a binary
decomposition in the field. Interpreting this as a unique ordinary byte
also requires that embedding 0 through 255 into F be injective. -/
def Valid (s : Assignment F) (table : Bool → F) : Prop :=
  ∀ b, table b = run s (List.finRange 64) (initial b) ∧
       (∀ i ∈ digits b, s i = 0 ∨ s i = 1) ∧
       table b = horner ((digits b).map s) (1+1)

theorem realizes {s : Assignment F} {table : Bool → F}
    (h : ¬FalseClaim constraints output table s) : Valid s table := by
  intro b
  have ht : (output b).eval s 1 = table b := by
    apply Classical.byContradiction
    exact fun he => h (Or.inr ⟨b,he⟩)
  have valid : ∀ g ∈ branch b, g.eval s 1 = 0 := by
    intro g hg
    have mem : g ∈ constraints := by
      cases b
      · exact List.mem_append_left _ hg
      · exact List.mem_append_right _ hg
    apply Classical.byContradiction
    exact fun he => h (Or.inl ⟨g,mem,he⟩)
  refine ⟨?_, ?_, ?_⟩
  · have eq := cut_correct b (List.finRange 64) (.constant (initial b)) s
      (fun g hg => valid g (List.mem_append_left _ (List.mem_append_left _ hg)))
    rw [← ht]
    simpa only [output, body, Port.eval, Semiring.one_mul] using eq
  · intro i hi
    have eq := valid (bitGate i)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    simp only [Gate.eval, bitGate, Port.eval] at eq
    have p : s i * (s i - 1) = 0 := by grind
    exact (Field.of_mul_eq_zero p).imp_right AddCommGroup.sub_eq_zero_iff.mp
  · have eq := valid ⟨.constant 1, .sub (output b) (byte (digits b)), .constant 0⟩
      (List.mem_append_right _ (by simp))
    simp only [Gate.eval, Port.eval, byte_eval] at eq
    grind

attribute [local instance] Semiring.natCast

private theorem range_bits (vs : List F) (bits : ∀ x ∈ vs, x = 0 ∨ x = 1) :
    ∃ n : Nat, n < 2^vs.length ∧ horner vs (1+1) = (n : F) := by
  induction vs with
  | nil =>
    exact ⟨0, Nat.zero_lt_succ _, Semiring.natCast_zero.symm⟩
  | cons v vs ih =>
    obtain ⟨n,lt,h⟩ := ih (fun x hx => bits x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, Nat.pow_succ, horner, h]
    rcases bits v (by simp) with e|e
    · exact ⟨2*n, by omega, by grind⟩
    · exact ⟨2*n+1, by omega, by grind⟩

/-- Both entries are the actual evaluations and represent unique bytes. -/
def Correct (s : Assignment F) (table : Bool → F) : Prop :=
  ∀ b, table b = run s (List.finRange 64) (initial b) ∧
    ∃ v : Fin 256, table b = (v.val : F) ∧ ∀ u : Fin 256, table b = (u.val : F) → u = v

theorem bytes_correct {p : Nat} [IsCharP F p] (large : 256 ≤ p)
    (valid : Valid s table) : Correct s table := by
  intro b
  obtain ⟨value, bits, recode⟩ := valid b
  obtain ⟨n,lt,eq⟩ := range_bits ((digits b).map s) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact bits j hj)
  simp only [List.length_map, digits, List.length_finRange] at lt
  have nlt : n < 256 := lt
  refine ⟨value, ⟨n,nlt⟩, recode.trans eq, ?_⟩
  intro u hu
  apply Fin.ext
  have e := IsCharP.ofNat_eq_iff_of_lt (α:=F) p
    (Nat.lt_of_lt_of_le u.isLt large) (Nat.lt_of_lt_of_le nlt large)
  simp only [Semiring.ofNat_eq_natCast] at e
  exact e.mp (hu.symm.trans (recode.trans eq))

/-- End-to-end *algebraic registration* theorem for the 64 residual blocks.
No consistency assumption on the final responses is needed. The fixed
values and blinders in r must open the initial weight, product and table
commitments. The values and blinders in u ρ must open the five messages
fixed before the second challenge. Obtaining these openings and using
Fiat–Shamir are outside this theorem. -/
theorem registration {G : Type} [DecidableEq F] {p : Nat} [IsCharP F p] (large : 256 ≤ p)
    (qs : List F) (distinct : qs.Nodup) (K : Commitments F G)
    (r : Registration F) (u : F → Mask F) (msg : F → F → Reply F)
    (checks : ∀ ρ c, accept ρ c = true → Checks K constraints output r (u ρ) (msg ρ c) ρ c)
    (bad : ¬ Correct r.s r.table) :
    (acceptedPairs accept qs qs).length ≤ 147*qs.length ∨
      ∃ ρ ∈ qs, ∃ c ∈ qs, accept ρ c = true ∧
        Collision K constraints output r (u ρ) (msg ρ c) ρ c := by
  apply bound_or_collision qs distinct K r u msg size checks
  exact Classical.byContradiction (fun good => bad (bytes_correct large (realizes good)))

/-- Ristretto255 scalar modulus from hidden_linear.Q. This is a numerical
specialization assuming field operations of this characteristic. -/
def order : Nat := 2^252 + 27742317777372353535851937790883648493

/-- For the actual challenge-space size the conditional bad fraction is
strictly less than 2⁻²⁴⁴. This is only the polynomial term of one interactive
attempt. It is not a security level of the group or the hashed transcript. -/
theorem scalar_bound {G : Type} [DecidableEq F] [IsCharP F order]
    (qs : List F) (distinct : qs.Nodup) (count : qs.length = order - 1)
    (K : Commitments F G) (r : Registration F) (u : F → Mask F) (msg : F → F → Reply F)
    (checks : ∀ ρ c, accept ρ c = true → Checks K constraints output r (u ρ) (msg ρ c) ρ c)
    (bad : ¬ Correct r.s r.table) :
    2^244 * (acceptedPairs accept qs qs).length < qs.length * qs.length ∨
      ∃ ρ ∈ qs, ∃ c ∈ qs, accept ρ c = true ∧
        Collision K constraints output r (u ρ) (msg ρ c) ρ c := by
  have large : 256 ≤ order := by decide
  rcases registration large qs distinct K r u msg checks bad with h | h
  · left
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^244) h)
    rw [count]
    decide
  · exact Or.inr h

end Chain

#print axioms roots
#print axioms expansion
#print axioms three_challenges
#print axioms two_challenges_output
#print axioms wrong_table
#print axioms pair_bound
#print axioms bound_or_collision
#print axioms recover
#print axioms honest
#print axioms two_point_line
#print axioms Chain.realizes
#print axioms Chain.bytes_correct
#print axioms Chain.registration
#print axioms Chain.scalar_bound

end Hfhss.BonsaiQuadratic
