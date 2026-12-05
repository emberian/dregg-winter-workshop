/-
# `Dsig.Piop.TwistNodes` — sum-check rounds sent as values at nodes

The Rust verifier receives a degree-`deg` round as `[s(n₀), s(n₂), …, s(n_deg)]`
(`dsig_field::sumcheck::decode_round_evals`), restores `s(n₁) = claim - s(n₀)`, and takes the
next claim to be the Lagrange interpolant of the `deg + 1` values at the challenge
(`dsig_field::poly::interpolate_at`, here `interpAt`; the Rust evaluates the same formula with
prefix and suffix products and one batched inversion; that evaluation is
`Dsig.Piop.Twist.interpRust_eq_interpAt` in `TwistInterp.lean`, and the sum-check bound over it
is `sumcheck_sound_terms_rust`).  The nodes are
`domain_node(i)`; for `GF(2^64)` that is the element with bit pattern `i`, so `n₀ = 0` and
`n₁ = 1`.  The Twist crate's own `next_claim` restores `s(n₁)` as `claim + s(n₀)`, which is
the same element in characteristic 2.

1. `lagrangePoly_length`, `lagrangePoly_eval_node`, `lagrangePoly_eval`: the interpolant through
   `n ≥ 1` distinct nodes is a `UniPoly` with at most `n` coefficients that takes the given
   values at the nodes, and `interpAt` is its evaluation.  `eval_eq_interpAt` is uniqueness.
2. `nodeRound_sound` and `nodeRound_complete`: a node-value message decodes to a polynomial that
   the coefficient-form check of `scRun` accepts with the same next claim, and every polynomial
   that check accepts is sent by some node-value message with the same next claim.
3. `scRunNodes_eq_scRun` and `sumcheck_sound_terms_nodes`: the node-value verifier against any
   node-value prover strategy is the coefficient-form verifier against a derived strategy, so
   `sumcheck_sound_terms` holds verbatim for it.
-/
import Dsig.Piop.TwistMultilinear

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. Lagrange interpolation -/

section Lagrange

variable {F : Type} [LawfulField F]

/-- `Π_{j < n, j ≠ i} f j`. -/
def prodSkip (f : Nat → F) (i : Nat) : Nat → F
  | 0 => one
  | n + 1 => mul (prodSkip f i n) (if n = i then one else f n)

/-- `Π_{j < n, j ≠ i} (X - node j)` as a polynomial. -/
def polySkip (node : Nat → F) (i : Nat) : Nat → UniPoly F
  | 0 => ⟨[one]⟩
  | n + 1 => if n = i then polySkip node i n else mulLinFactor (node n) (polySkip node i n)

theorem polySkip_eval (node : Nat → F) (i : Nat) (r : F) :
    ∀ n, (polySkip node i n).eval r = prodSkip (fun j => sub r (node j)) i n
  | 0 => by
    show add one (mul r zero) = one
    rw [LawfulCommRing.mul_zero, add_zero]
  | n + 1 => by
    by_cases h : n = i
    · show (if n = i then polySkip node i n else _).eval r
        = mul (prodSkip _ i n) (if n = i then one else _)
      rw [ite_eq_left h, ite_eq_left h, mul_one, polySkip_eval node i r n]
    · show (if n = i then _ else mulLinFactor (node n) (polySkip node i n)).eval r
        = mul (prodSkip _ i n) (if n = i then one else sub r (node n))
      rw [ite_eq_right h, ite_eq_right h, eval_mulLinFactor, polySkip_eval node i r n, mul_comm]

theorem polySkip_length (node : Nat → F) (i : Nat) :
    ∀ n, (polySkip node i n).coeffs.length = n + 1 - (if i < n then 1 else 0)
  | 0 => rfl
  | n + 1 => by
    have ih := polySkip_length node i n
    by_cases h : n = i
    · show (if n = i then polySkip node i n else _).coeffs.length = _
      rw [ite_eq_left h, ih]
      subst h
      rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
      omega
    · show (if n = i then _ else mulLinFactor (node n) (polySkip node i n)).coeffs.length = _
      rw [ite_eq_right h, mulLinFactor_length, ih]
      by_cases hi : i < n
      · rw [ite_eq_left hi, ite_eq_left (Nat.lt_succ_of_lt hi)]
        omega
      · rw [ite_eq_right hi, ite_eq_right (by omega)]
        omega

/-- The Lagrange interpolant through `(node i, ys i)`, `i < n`. -/
def lagrangePoly (node ys : Nat → F) (n : Nat) : UniPoly F :=
  sumPoly (fun i => (polySkip node i n).scale
    (mul (ys i) (LawfulField.inv (prodSkip (fun j => sub (node i) (node j)) i n)))) n

/-- `interpolate_at`: `Σ_{i<n} ys i · Π_{j≠i} (r - node j) / Π_{j≠i} (node i - node j)`. -/
def interpAt (node ys : Nat → F) (n : Nat) (r : F) : F :=
  sumTo (fun i => mul (ys i) (mul (prodSkip (fun j => sub r (node j)) i n)
    (LawfulField.inv (prodSkip (fun j => sub (node i) (node j)) i n)))) n

theorem sumPoly_length_lt (p : Nat → UniPoly F) (D : Nat) :
    ∀ n, (∀ x, x < n → (p x).coeffs.length ≤ D + 1) → (sumPoly p n).coeffs.length ≤ D + 1
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have h1 := sumPoly_length_lt p D n (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 := h n (Nat.lt_succ_self n)
    have hadd := UniPoly.addCoeffs_length_le (sumPoly p n).coeffs (p n).coeffs
    show (UniPoly.addCoeffs (sumPoly p n).coeffs (p n).coeffs).length ≤ D + 1
    omega

theorem lagrangePoly_length (node ys : Nat → F) (n : Nat) (hn : 0 < n) :
    (lagrangePoly node ys n).coeffs.length ≤ n := by
  have h := sumPoly_length_lt (fun i => (polySkip node i n).scale
    (mul (ys i) (LawfulField.inv (prodSkip (fun j => sub (node i) (node j)) i n)))) (n - 1) n
    (fun i hi => by
      show ((polySkip node i n).coeffs.map _).length ≤ n - 1 + 1
      rw [List.length_map, polySkip_length, ite_eq_left hi]
      omega)
  unfold lagrangePoly
  omega

theorem lagrangePoly_eval (node ys : Nat → F) (n : Nat) (r : F) :
    (lagrangePoly node ys n).eval r = interpAt node ys n r := by
  unfold lagrangePoly interpAt
  rw [sumPoly_eval]
  apply sumTo_congr
  intro i _
  rw [UniPoly.eval_scale, polySkip_eval, mul_assoc, mul_comm (LawfulField.inv _)]

/-- The nodes `node 0, …, node (n-1)` are distinct. -/
def NodesDistinct (node : Nat → F) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → node i = node j → i = j

theorem prodSkip_eq_zero {f : Nat → F} {i k : Nat} (hk : k ≠ i) (hfk : f k = zero) :
    ∀ n, k < n → prodSkip f i n = zero
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    show mul (prodSkip f i n) (if n = i then one else f n) = zero
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_right hk, hfk, LawfulCommRing.mul_zero]
    · rw [prodSkip_eq_zero hk hfk n (by omega), LawfulCommRing.zero_mul]

theorem prodSkip_ne_zero {f : Nat → F} {i : Nat} :
    ∀ n, (∀ j, j < n → j ≠ i → f j ≠ zero) → prodSkip f i n ≠ zero
  | 0, _ => fun h => LawfulIntegralDomain.zero_ne_one h.symm
  | n + 1, h => by
    show mul (prodSkip f i n) (if n = i then one else f n) ≠ zero
    apply LawfulIntegralDomain.mul_ne_zero
      (prodSkip_ne_zero n (fun j hj hji => h j (Nat.lt_succ_of_lt hj) hji))
    by_cases hn : n = i
    · rw [ite_eq_left hn]
      exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
    · rw [ite_eq_right hn]
      exact h n (Nat.lt_succ_self n) hn

theorem sumTo_single {f : Nat → F} {k : Nat} :
    ∀ n, k < n → (∀ i, i < n → i ≠ k → f i = zero) → sumTo f n = f k
  | 0, h, _ => absurd h (Nat.not_lt_zero k)
  | n + 1, h, hz => by
    show add (sumTo f n) (f n) = f k
    by_cases hkn : k = n
    · subst hkn
      rw [sumTo_eq_zero k (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · rw [sumTo_single n (by omega) (fun i hi hik => hz i (Nat.lt_succ_of_lt hi) hik),
        hz n (Nat.lt_succ_self n) (fun e => hkn e.symm), add_zero]

/-- The interpolant takes the given values at the nodes. -/
theorem interpAt_node (node ys : Nat → F) (n : Nat) (hd : NodesDistinct node n) (k : Nat)
    (hk : k < n) : interpAt node ys n (node k) = ys k := by
  unfold interpAt
  rw [sumTo_single n hk (fun i hi hik => by
    rw [prodSkip_eq_zero (fun e => hik e.symm) (LawfulCommRing.sub_self (node k)) n hk,
      LawfulCommRing.zero_mul, LawfulCommRing.mul_zero])]
  have hne : prodSkip (fun j => sub (node k) (node j)) k n ≠ zero :=
    prodSkip_ne_zero n (fun j hj hjk hz =>
      hjk (hd j k hj hk (LawfulCommRing.eq_of_sub_eq_zero hz).symm))
  rw [LawfulField.mul_inv_cancel _ hne, mul_one]

theorem lagrangePoly_eval_node (node ys : Nat → F) (n : Nat) (hd : NodesDistinct node n)
    (k : Nat) (hk : k < n) : (lagrangePoly node ys n).eval (node k) = ys k := by
  rw [lagrangePoly_eval, interpAt_node node ys n hd k hk]

variable [DecidableEq F]

/-- **Uniqueness**: a polynomial with at most `n` coefficients that takes the values `ys` at `n`
distinct nodes evaluates everywhere as the interpolant. -/
theorem eval_eq_interpAt (node ys : Nat → F) (n : Nat) (hn : 0 < n) (hd : NodesDistinct node n)
    (s : UniPoly F) (hs : s.coeffs.length ≤ n) (hv : ∀ k, k < n → s.eval (node k) = ys k)
    (r : F) : s.eval r = interpAt node ys n r := by
  let L := lagrangePoly node ys n
  let q := s.sub L
  have hq : q.coeffs.length ≤ (n - 1) + 1 := by
    have := UniPoly.subCoeffs_length_le s.coeffs L.coeffs
    have hL : L.coeffs.length ≤ n := lagrangePoly_length node ys n hn
    show (UniPoly.subCoeffs s.coeffs L.coeffs).length ≤ n - 1 + 1
    omega
  let S := (List.range n).map node
  have hS : S.Nodup := nodup_map_of_lt_inj node (List.range n) (pairwise_lt_range n)
    (fun i hi j hj hij he => Nat.ne_of_lt hij
      (hd i j (List.mem_range.mp hi) (List.mem_range.mp hj) he))
  have hroots : S.filter (fun x => decide (q.eval x = zero)) = S := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp hk
    apply decide_eq_true
    show (s.sub L).eval (node k) = zero
    rw [UniPoly.eval_sub, hv k hk', lagrangePoly_eval_node node ys n hd k hk',
      LawfulCommRing.sub_self]
  have hall := all_zero_of_roots_gt_deg (n - 1) q S hS hq (by
    rw [hroots]
    simp only [S, List.length_map, List.length_range]
    omega)
  have hz : q.eval r = zero := UniPoly.evalCoeffs_eq_zero_of_all_zero r _ hall
  rw [← lagrangePoly_eval]
  apply LawfulCommRing.eq_of_sub_eq_zero
  rw [← UniPoly.eval_sub]
  exact hz

end Lagrange

/-! ## 2. One round -/

section Round

variable {F : Type} [LawfulField F]

/-- `decode_round_evals`: `[msg₀, claim - msg₀, msg₁, msg₂, …]`. -/
def decodeRound (c : F) (msg : List F) : Nat → F :=
  fun i => if i = 0 then msg.getD 0 zero
    else if i = 1 then sub c (msg.getD 0 zero) else msg.getD (i - 1) zero

/-- `reduce_round`: the next claim from a node-value message. -/
def nodeNext (node : Nat → F) (c : F) (msg : List F) (r : F) : F :=
  interpAt node (decodeRound c msg) (msg.length + 1) r

/-- The message that sends `s` at nodes `0, 2, 3, …, deg`. -/
def encodeRound (node : Nat → F) (s : UniPoly F) (deg : Nat) : List F :=
  s.eval (node 0) :: (List.range (deg - 1)).map (fun i => s.eval (node (i + 2)))

/-- **A node-value message is a polynomial the coefficient check accepts.**  For a non-empty
message, the interpolant of the decoded values has at most `|msg| + 1` coefficients, passes
`s(0) + s(1) = claim`, and its value at `r` is the node verifier's next claim. -/
theorem nodeRound_sound (node : Nat → F) (h0 : node 0 = zero) (h1 : node 1 = one)
    (c : F) (msg : List F) (hm : 0 < msg.length) (hd : NodesDistinct node (msg.length + 1)) :
    (lagrangePoly node (decodeRound c msg) (msg.length + 1)).coeffs.length ≤ msg.length + 1
      ∧ add ((lagrangePoly node (decodeRound c msg) (msg.length + 1)).eval zero)
          ((lagrangePoly node (decodeRound c msg) (msg.length + 1)).eval one) = c
      ∧ ∀ r, (lagrangePoly node (decodeRound c msg) (msg.length + 1)).eval r
          = nodeNext node c msg r := by
  refine ⟨lagrangePoly_length _ _ _ (Nat.succ_pos _), ?_, fun r => lagrangePoly_eval _ _ _ r⟩
  rw [← h0, ← h1, lagrangePoly_eval_node node _ _ hd 0 (Nat.succ_pos _),
    lagrangePoly_eval_node node _ _ hd 1 (by omega)]
  show add (msg.getD 0 zero) (if (1 : Nat) = 0 then _ else if (1 : Nat) = 1
    then sub c (msg.getD 0 zero) else _) = c
  rw [ite_eq_right (by decide), ite_eq_left rfl, add_sub_cancel_left]

theorem encodeRound_length (node : Nat → F) (s : UniPoly F) (deg : Nat) (hdeg : 0 < deg) :
    (encodeRound node s deg).length = deg := by
  simp only [encodeRound, List.length_cons, List.length_map, List.length_range]
  omega

theorem decode_encodeRound (node : Nat → F) (h0 : node 0 = zero) (h1 : node 1 = one)
    (s : UniPoly F) (deg : Nat) (c : F) (hc : add (s.eval zero) (s.eval one) = c) :
    ∀ k, k < deg + 1 → decodeRound c (encodeRound node s deg) k = s.eval (node k) := by
  intro k hk
  unfold decodeRound
  by_cases hk0 : k = 0
  · subst hk0
    rfl
  · rw [ite_eq_right hk0]
    by_cases hk1 : k = 1
    · subst hk1
      rw [ite_eq_left rfl, h1]
      show sub c (s.eval (node 0)) = s.eval one
      rw [h0]
      apply LawfulCommRing.add_left_cancel (a := s.eval zero)
      rw [add_sub_cancel_left, hc]
    · rw [ite_eq_right hk1]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hm : m < deg - 1 := by omega
      show (s.eval (node 0) :: (List.range (deg - 1)).map (fun i => s.eval (node (i + 2)))).getD
        (m + 2 - 1) zero = s.eval (node (m + 2))
      rw [show m + 2 - 1 = m + 1 by omega]
      simp [List.getD_eq_getElem?_getD, hm]

variable [DecidableEq F]

/-- **Every polynomial the coefficient check accepts is a node-value message.**  If `s` has at
most `deg + 1` coefficients and passes `s(0) + s(1) = claim`, then the message of its values at
nodes `0, 2, …, deg` has length `deg` and the node verifier's next claim is `s(r)`. -/
theorem nodeRound_complete (node : Nat → F) (h0 : node 0 = zero) (h1 : node 1 = one)
    (deg : Nat) (hdeg : 0 < deg) (hd : NodesDistinct node (deg + 1)) (c : F) (s : UniPoly F)
    (hs : s.coeffs.length ≤ deg + 1) (hc : add (s.eval zero) (s.eval one) = c) (r : F) :
    (encodeRound node s deg).length = deg ∧ nodeNext node c (encodeRound node s deg) r = s.eval r := by
  have hlen := encodeRound_length node s deg hdeg
  refine ⟨hlen, ?_⟩
  unfold nodeNext
  rw [hlen]
  exact (eval_eq_interpAt node _ (deg + 1) (Nat.succ_pos _) hd s hs
    (fun k hk => (decode_encodeRound node h0 h1 s deg c hc k hk).symm) r).symm

end Round

/-! ## 3. Whole runs -/

section Runs

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- The node-value sum-check verifier: in each round the message must have exactly
`degAt round` entries with `degAt round > 0`, and the next claim is `reduce_round`. -/
def scRunNodes (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat) :
    List F → F → List F → Option F
  | _, c, [] => some c
  | pref, c, r :: rs =>
    if (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    then scRunNodes node Q degAt (pref ++ [r]) (nodeNext node c (Q pref) r) rs
    else none

def nodeStep (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat) (pref : List F) (r : F) :
    Option F → Option F
  | none => none
  | some c =>
    if (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    then some (nodeNext node c (Q pref) r)
    else none

omit [DecidableEq F] in
theorem scRunNodes_snoc (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat) (r : F) :
    ∀ (rs pref : List F) (c : F),
      scRunNodes node Q degAt pref c (rs ++ [r])
        = nodeStep node Q degAt (pref ++ rs) r (scRunNodes node Q degAt pref c rs)
  | [], pref, c => by
    simp only [List.nil_append, List.append_nil, scRunNodes, nodeStep]
  | a :: rs, pref, c => by
    simp only [List.cons_append, scRunNodes]
    by_cases h : (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    · rw [ite_eq_left h, ite_eq_left h,
        scRunNodes_snoc node Q degAt r rs (pref ++ [a]), List.append_assoc, List.singleton_append]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

/-- The coefficient-form strategy of a node-value strategy `Q`: the interpolant of the decoded
message along the claims the node verifier computes, and a polynomial with too many
coefficients wherever the node verifier has rejected. -/
def coeffStrategy (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat) (claim : F)
    (pref : List F) : UniPoly F :=
  match scRunNodes node Q degAt [] claim pref with
  | some c =>
    if (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    then lagrangePoly node (decodeRound c (Q pref)) ((Q pref).length + 1)
    else ⟨List.replicate (degAt pref.length + 2) zero⟩
  | none => ⟨List.replicate (degAt pref.length + 2) zero⟩

/-- **The node-value verifier is the coefficient-form verifier** against `coeffStrategy`. -/
theorem scRunNodes_eq_scRun (node : Nat → F) (h0 : node 0 = zero) (h1 : node 1 = one)
    (Q : List F → List F) (degAt : Nat → Nat) (hd : ∀ m, NodesDistinct node (degAt m + 1))
    (claim : F) :
    ∀ (rs pref : List F) (c : F), scRunNodes node Q degAt [] claim pref = some c →
      scRunNodes node Q degAt pref c rs = scRun (coeffStrategy node Q degAt claim) degAt pref c rs
  | [], _, _, _ => rfl
  | r :: rs, pref, c, hpref => by
    simp only [scRunNodes, scRun]
    by_cases hshape : (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    · have hP : coeffStrategy node Q degAt claim pref
          = lagrangePoly node (decodeRound c (Q pref)) ((Q pref).length + 1) := by
        unfold coeffStrategy
        rw [hpref]
        exact ite_eq_left hshape
      have hd' : NodesDistinct node ((Q pref).length + 1) := by
        rw [hshape.1]; exact hd pref.length
      obtain ⟨hlen, hsum, hev⟩ := nodeRound_sound node h0 h1 c (Q pref) hshape.2 hd'
      have hchk : (coeffStrategy node Q degAt claim pref).coeffs.length ≤ degAt pref.length + 1
          ∧ add ((coeffStrategy node Q degAt claim pref).eval zero)
              ((coeffStrategy node Q degAt claim pref).eval one) = c := by
        rw [hP, ← hshape.1]
        exact ⟨hlen, hsum⟩
      rw [ite_eq_left hshape, ite_eq_left hchk, hP, hev r]
      apply scRunNodes_eq_scRun node h0 h1 Q degAt hd claim rs (pref ++ [r])
      rw [scRunNodes_snoc, List.nil_append, hpref]
      exact ite_eq_left hshape
    · have hP : coeffStrategy node Q degAt claim pref
          = ⟨List.replicate (degAt pref.length + 2) zero⟩ := by
        unfold coeffStrategy
        rw [hpref]
        exact ite_eq_right hshape
      have hchk : ¬ ((coeffStrategy node Q degAt claim pref).coeffs.length ≤ degAt pref.length + 1
          ∧ add ((coeffStrategy node Q degAt claim pref).eval zero)
              ((coeffStrategy node Q degAt claim pref).eval one) = c) := by
        rw [hP]
        intro h
        have := h.1
        simp only [List.length_replicate] at this
        omega
      rw [ite_eq_right hshape, ite_eq_right hchk]

/-- **Sum-check soundness for node-value messages.**  `sumcheck_sound_terms` for the verifier
that receives each round as values at the nodes `0, 2, …, deg` (`n₀ = 0`, `n₁ = 1`, distinct
nodes), against any node-value prover strategy `Q`. -/
theorem sumcheck_sound_terms_nodes (S : List F) (hS : S.Nodup) (node : Nat → F)
    (h0 : node 0 = zero) (h1 : node 1 = one) (N : Nat) (ts : List (Term F))
    (hvalid : TermsValid ts) (D : Nat → Nat) (hdist : ∀ m, NodesDistinct node (D m + 1))
    (hD : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D i)
    (Q : List F → List F) (claim : F) (hfalse : claim ≠ cubeSum ts N) :
    ((tuples S N).filter
        (fun rs => decide (scRunNodes node Q D [] claim rs = some (evalMle ts rs)))).length
        * S.length
      ≤ degSum D 0 N * S.length ^ N := by
  have h := sumcheck_sound_terms S hS N ts hvalid D hD (coeffStrategy node Q D claim) claim hfalse
  have hcongr : (tuples S N).filter
        (fun rs => decide (scRunNodes node Q D [] claim rs = some (evalMle ts rs)))
      = (tuples S N).filter
        (fun rs => decide (scRun (coeffStrategy node Q D claim) D [] claim rs
          = some (evalMle ts rs))) := by
    apply List.filter_congr
    intro rs _
    rw [scRunNodes_eq_scRun node h0 h1 Q D hdist claim rs [] claim rfl]
  rw [hcongr]
  exact h

end Runs

end Dsig.Piop.Twist
