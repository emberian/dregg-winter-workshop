-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.KeccakGkrSound

/-!
# `Dsig.Piop.KeccakGkrVerify`: the verifier of `KeccakGkrSound`, in a form that runs

`KeccakGkrSound.verifyGkr` reads a claim's weights as functions, and the weights a layer hands on (`wnextK`) are sums over all
2,048 rows at each of 2,048 places: some hundred million products a layer. `verifyT` is the same verifier over tables. It holds
the `eq` table of the last row point and never forms the weights: every use of them is a sum against some `v`, and by
`sideT_adjoint` that sum is one over the rows (`Row.dot`).

`verifyT_eq`: on as many challenges as the protocol draws, `verifyT` is `verifyGkr`, for every prover. So `keccakGkr_sound` is a
statement about `verifyT`, which `KeccakGkrReplay` runs on proofs that `dsig-keccak-gkr` made.
-/

namespace Dsig.Piop.KeccakGkrVerify

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.BinaryGkrDovetail
open Dsig.Piop.KeccakGkrRound Dsig.Piop.KeccakGkrSound

/-! ## Tables -/

section Tables

variable {F : Type} [LawfulCommRing F]

/-- Entry `i` of a table, zero past its end. -/
def look (a : Array F) (i : Nat) : F := a.getD i zero

/-- The first `n` values of `f`. -/
def tab (n : Nat) (f : Nat → F) : Array F := ((List.range n).map f).toArray

theorem look_tab (n : Nat) (f : Nat → F) (i : Nat) (h : i < n) : look (tab n f) i = f i := by
  simp [look, tab, Array.getD, h]

/-- The table of `eq(rs, ·)`, by doubling. -/
def eqL : List F → List F
  | [] => [one]
  | r :: rs => (eqL rs).flatMap fun t => [sub t (mul r t), mul r t]

theorem getD_pairs (r : F) : ∀ (l : List F) (j : Nat),
    (l.flatMap fun t => [sub t (mul r t), mul r t]).getD j zero
      = mul (if j % 2 = 0 then sub one r else r) (l.getD (j / 2) zero)
  | [], j => by simp [mul_zero]
  | t :: l, 0 => by
    show sub t (mul r t) = mul (sub one r) t
    field_alg
  | t :: l, 1 => rfl
  | t :: l, j + 2 => by
    have h := getD_pairs r l j
    rw [show (j + 2) % 2 = j % 2 by omega, show (j + 2) / 2 = j / 2 + 1 by omega]
    simpa using h

theorem getD_eqL : ∀ (rs : List F) (j : Nat), (eqL rs).getD j zero = eqTab rs j
  | [], 0 => rfl
  | [], j + 1 => rfl
  | r :: rs, j => by
    show ((eqL rs).flatMap fun t => [sub t (mul r t), mul r t]).getD j zero = _
    rw [getD_pairs, getD_eqL rs]
    rfl

def eqA (rs : List F) : Array F := (eqL rs).toArray

theorem look_eqA (rs : List F) : look (eqA rs) = eqTab rs := by
  funext j
  rw [← getD_eqL]
  simp [look, eqA, Array.getD, List.getD]
  split <;> simp_all

end Tables

/-! ## A claim's row weights -/

section Rows

variable {F : Type} [LawfulIntegralDomain F]

/-- The row weights of a claim, by the `eq` table of the row point they are of. -/
inductive Row (F : Type) where
  | top (t : Array F)
  | folded (t : Array F) (β : F)

/-- Side `k` of `v` against the row table. -/
def side (t : Array F) (v : Nat → F) (k : Nat) : F :=
  sumTo (fun row => mul (look t row) (sideLin k v row)) (2 ^ 11)

/-- `Σ_j w_j v_j` over the 2,048 places. -/
def Row.dot : Row F → (Nat → F) → F
  | .top t, v => sumTo (fun j => if j < 1600 then mul (look t j) (v j) else zero) (2 ^ 11)
  | .folded t β, v => add (side t v 0) (mul β (add (side t v 1) (mul β (side t v 2))))

/-- The weights that the tables stand for. -/
inductive Row.Is : Row F → (Nat → F) → Prop
  | top (rd : List F) : Row.Is (.top (eqA rd)) (topW rd)
  | folded (rd : List F) (β : F) : Row.Is (.folded (eqA rd) β) (wnextK rd β)

theorem side_eq (rd : List F) (v : Nat → F) (k : Nat) :
    side (eqA rd) v k = sumTo (fun j => mul (sideT k (eqTab rd) j) (v j)) (2 ^ 11) := by
  unfold side
  rw [look_eqA, sideT_adjoint]

theorem horner_dot (a b c v : Nat → F) (β : F) (n : Nat) :
    add (sumTo (fun j => mul (a j) (v j)) n) (mul β (add (sumTo (fun j => mul (b j) (v j)) n)
        (mul β (sumTo (fun j => mul (c j) (v j)) n))))
      = sumTo (fun j => mul (add (a j) (mul β (add (b j) (mul β (c j))))) (v j)) n := by
  rw [← sumTo_horner]
  exact sumTo_congr _ fun j _ => by field_alg

theorem Row.Is.dot {r : Row F} {w : Nat → F} (h : r.Is w) (v : Nat → F) :
    r.dot v = sumTo (fun j => mul (w j) (v j)) (2 ^ 11) := by
  cases h with
  | top rd =>
    show sumTo _ _ = _
    refine sumTo_congr _ fun j _ => ?_
    rw [look_eqA]
    unfold topW
    split
    · rfl
    · rw [zero_mul]
  | folded rd β =>
    show add (side _ v 0) (mul β (add (side _ v 1) (mul β (side _ v 2)))) = _
    rw [side_eq, side_eq, side_eq]
    exact horner_dot _ _ _ v β _

theorem Row.Is.shift {r : Row F} {w : Nat → F} (h : r.Is w) (rc : Nat → F) : r.dot rc = shiftOf 11 w rc := h.dot rc

theorem Row.Is.mle {r : Row F} {w : Nat → F} (h : r.Is w) (u : List F) (hu : u.length = 11) :
    r.dot (look (eqA u)) = mle w u := by
  rw [h.dot, look_eqA, mle_eq_sum, hu]
  exact sumTo_congr _ fun j _ => mul_comm _ _

end Rows

/-! ## The verifier -/

section Verifier

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- A layer claim over tables. -/
structure ClaimT (F : Type) where
  mu : Array F
  pt : List F
  row : Row F
  v : F

/-- `c` is the claim `d`, whose place weights are read at the `2^p` places of a pack only. -/
structure ClaimT.Is (p : Nat) (c : ClaimT F) (d : Claim F) : Prop where
  mu : ∀ i, i < 2 ^ p → look c.mu i = d.mu i
  pt : c.pt = d.pt
  row : c.row.Is d.w
  v : c.v = d.v

/-- `layerV` over tables. -/
def layerT (p Y : Nat) (rc : UInt64) (pv : KeccakGkrRound.Prover F) (pre : List F) (c : ClaimT F) (q : List F) :
    Option (ClaimT F) :=
  let U := pv.product pre
  if U.length = 47 ∧ sumTo (fun k => mul (U.getD k zero) (proj (2 ^ p) (look c.mu) k)) 47
      = add c.v (mul (sumTo (look c.mu) (2 ^ p)) (c.row.dot (rcTab rc))) then
    let s := q.getD 0 zero
    let ρ := (q.drop 1).take (Y + 11)
    let β := q.getD (Y + 12) zero
    let t := pv.vals (pre ++ [s] ++ ρ)
    let mu := tab (2 ^ p) (placeW s)
    let κ := sumTo (look mu) (2 ^ p)
    let u := eqA (ρ.drop Y)
    if rRun Y c.pt pv.pack pv.pos (pre ++ [s]) [] ((⟨U⟩ : UniPoly F).eval s) ρ
        = mul (c.row.dot (look u)) (add (mul κ t.1) (mul (add κ t.2.1) t.2.2)) then
      some ⟨mu, ρ.take Y, .folded u β, add t.1 (mul β (add t.2.1 (mul β t.2.2)))⟩
    else none
  else none

/-- Both refuse, or both accept and hand on the same claim. -/
def Same (p : Nat) : Option (ClaimT F) → Option (Claim F) → Prop
  | none, none => True
  | some c, some d => c.Is p d
  | _, _ => False

omit [DecidableEq F] in
theorem proj_congr (P : Nat) (f g : Nat → F) (h : ∀ i, i < P → f i = g i) (k : Nat) : proj P f k = proj P g k := by
  unfold proj
  exact sumTo_congr _ fun i hi => by rw [h i hi]

theorem layerT_same (p Y : Nat) (rc : UInt64) (pv : KeccakGkrRound.Prover F) (pre : List F) (c : ClaimT F) (d : Claim F) (h : c.Is p d)
    (q : List F) (hq : q.length = Y + 13) : Same p (layerT p Y rc pv pre c q) (layerV p Y rc pv pre d q) := by
  have hu : (((q.drop 1).take (Y + 11)).drop Y).length = 11 := by simp; omega
  have hκ : sumTo (look (tab (2 ^ p) (placeW (q.getD 0 zero)))) (2 ^ p) = kap (2 ^ p) (q.getD 0 zero) :=
    sumTo_congr _ fun i hi => look_tab _ _ i hi
  have hok : ((pv.product pre).length = 47 ∧
      sumTo (fun k => mul ((pv.product pre).getD k zero) (proj (2 ^ p) (look c.mu) k)) 47
        = add c.v (mul (sumTo (look c.mu) (2 ^ p)) (c.row.dot (rcTab rc)))) = productOk p rc (pv.product pre) d := by
    unfold productOk
    rw [sumTo_congr 47 fun k _ => by rw [proj_congr _ _ _ h.mu k], sumTo_congr _ h.mu, h.v, h.row.shift]
  unfold layerT layerV
  simp only [hok, hκ, h.row.mle _ hu, h.pt]
  split
  · split
    · exact ⟨fun i hi => look_tab _ _ i hi, rfl, .folded _ _, rfl⟩
    · trivial
  · trivial

/-- `gkrRunP` over tables. -/
def runT (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) :
    Nat → Nat → List F → ClaimT F → List F → Option (ClaimT F)
  | _, 0, _, c, _ => some c
  | k, L + 1, pre, c, q =>
    match layerT p Y (rcs.getD k 0) pv pre c (q.take (Y + 13)) with
    | none => none
    | some c' => runT p Y rcs pv (k + 1) L (pre ++ q.take (Y + 13)) c' (q.drop (Y + 13))

theorem runT_same (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) : ∀ (L k : Nat) (pre : List F) (c : ClaimT F) (d : Claim F)
    (q : List F), c.Is p d → q.length = L * (Y + 13) →
    Same p (runT p Y rcs pv k L pre c q) (gkrRunP p Y rcs pv k L pre d q)
  | 0, _, _, _, _, _, h, _ => h
  | L + 1, k, pre, c, d, q, h, hq => by
    rw [Nat.succ_mul] at hq
    have hs := layerT_same p Y (rcs.getD k 0) pv pre c d h (q.take (Y + 13)) (by simp; omega)
    unfold runT gkrRunP
    revert hs
    cases layerT p Y (rcs.getD k 0) pv pre c (q.take (Y + 13)) <;>
      cases layerV p Y (rcs.getD k 0) pv pre d (q.take (Y + 13)) <;> intro hs
    · trivial
    · exact hs.elim
    · exact hs.elim
    · exact runT_same p Y rcs pv L (k + 1) _ _ _ _ hs (by simp; omega)

/-- `inputV` over tables. -/
def inputT (pv : KeccakGkrRound.Prover F) (pre : List F) (c : ClaimT F) (ρ : List F) : Option (List F × F) :=
  let b := pv.below (pre ++ ρ)
  let e := eqA (ρ.drop 11)
  if iRun pv.inp pre [] c.v ρ = mul (mul (c.row.dot (look (eqA (ρ.take 11))))
      (sumTo (fun j => mul (look e j) (look c.mu j)) (2 ^ (ρ.drop 11).length))) b then
    some (ρ ++ c.pt, b)
  else none

theorem inputT_eq (p : Nat) (pv : KeccakGkrRound.Prover F) (pre : List F) (c : ClaimT F) (d : Claim F) (h : c.Is p d) (ρ : List F)
    (hρ : ρ.length = 11 + p) : inputT pv pre c ρ = inputV pv pre d ρ := by
  have hl : (ρ.drop 11).length = p := by simp; omega
  have hm : sumTo (fun j => mul (look (eqA (ρ.drop 11)) j) (look c.mu j)) (2 ^ (ρ.drop 11).length) = mle d.mu (ρ.drop 11) := by
    rw [mle_eq_sum, look_eqA]
    exact sumTo_congr _ fun j hj => by rw [h.mu j (by rwa [hl] at hj)]
  unfold inputT inputV
  simp only [hm, h.row.mle (ρ.take 11) (by simp; omega), h.pt, h.v]

/-- `topClaimP` over tables. -/
def topT (p : Nat) (pv : KeccakGkrRound.Prover F) (r0 : List F) : ClaimT F :=
  ⟨eqA ((r0.drop 11).take p), r0.drop (11 + p), .top (eqA (r0.take 11)), pv.top r0⟩

omit [DecidableEq F] in
theorem topT_is (p : Nat) (pv : KeccakGkrRound.Prover F) (r0 : List F) : (topT p pv r0).Is p (topClaimP p pv r0) :=
  ⟨fun _ _ => by show look (eqA _) _ = _; rw [look_eqA]; rfl, rfl, .top _, rfl⟩

/-- **The verifier over tables**: `KeccakGkrSound.verifyGkr`. -/
def verifyT (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (q : List F) : Option (List F × F × List F × F) :=
  let r0 := q.take (11 + p + Y)
  match runT p Y rcs pv 0 rcs.length r0 (topT p pv r0) ((q.drop (11 + p + Y)).take (rcs.length * (Y + 13))) with
  | none => none
  | some c =>
    match inputT pv (q.take (11 + p + Y + rcs.length * (Y + 13))) c
        ((q.drop (11 + p + Y + rcs.length * (Y + 13))).take (11 + p)) with
    | none => none
    | some r => some (r0, pv.top r0, r.1, r.2)

/-- **`verifyT` is the verifier that `keccakGkr_sound` is about.** -/
theorem verifyT_eq (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (q : List F) (hq : q.length = gkrLen p Y rcs.length) :
    verifyT p Y rcs pv q = verifyGkr p Y rcs pv q := by
  unfold gkrLen at hq
  have hs := runT_same p Y rcs pv rcs.length 0 (q.take (11 + p + Y)) _ _
    ((q.drop (11 + p + Y)).take (rcs.length * (Y + 13))) (topT_is p pv (q.take (11 + p + Y))) (by simp; omega)
  unfold verifyT verifyGkr
  dsimp only
  revert hs
  cases runT p Y rcs pv 0 rcs.length (q.take (11 + p + Y)) (topT p pv (q.take (11 + p + Y)))
      ((q.drop (11 + p + Y)).take (rcs.length * (Y + 13))) <;>
    cases gkrRunP p Y rcs pv 0 rcs.length (q.take (11 + p + Y)) (topClaimP p pv (q.take (11 + p + Y)))
      ((q.drop (11 + p + Y)).take (rcs.length * (Y + 13))) <;> intro hs
  · rfl
  · exact hs.elim
  · exact hs.elim
  · dsimp only
    rw [inputT_eq p pv _ _ _ hs _ (by simp; omega)]
    generalize inputV pv _ _ _ = r
    cases r <;> rfl

end Verifier

#assert_std_axioms look_eqA Row.Is.dot layerT_same runT_same inputT_eq verifyT_eq

end Dsig.Piop.KeccakGkrVerify
