import Dsig.Hypergraph.TrainingStep
import Dsig.Hypergraph.Fixtures
import Dsig.Category.HypergraphOptic

/-! # `Dsig.Hypergraph.Bonsai`: the rotated Hadamard and the LoRA-on-Bonsai circuits

Lean generators for the circuits Rust built with `ternary_bonsai::construct_hadamard_hypergraph`
and `reverse_ad_grad::LoraBonsaiBlock::hypergraph`.

* `hadamardNet k signs`: inputs `x` (`2^k` wires), outputs `s^{-1/2} H_k (signs ⊙ x)` with
  `s = 2^k`: a sign flip (`Scale(-1)` on the negative signs), the Sylvester butterflies (per pair
  `Add(u, v)`, `Scale(-1, v)`, `Add(u, -v)`) and a final `Scale(inv_sqrt)`.
  `hadamardNet_eval` proves it evaluates to `rotL k signs x`; `hadL_eq_hadamard` identifies the
  butterfly network `hadL` with `Dsig.Category.hadamard`, Sylvester's recursion, for which
  `HypergraphOptic` proves `Hᵀ = H` and `H H = 2^k I`.
* `loraNet`: inputs `A (rank x cols) ++ B (rows x rank) ++ x (cols)`, outputs
  `y = z` or `z ⊙ z` with `z = W (R x) + B (A (R x))`, `R` the rotated Hadamard on each block of
  `2^k` inputs and `W` a public dense matrix (`MatVec`). `loraNet_eval` proves it.
* `bonsaiLayer rows cols seed` is `TernaryGroupMatrix::sample_bonsai_layer` draw for draw, as the
  dense matrix of `dense_ternary` and the signs.

The edge order differs from Rust (butterflies recursively by halves, not stage by stage), so wire
ids differ; the values are the same.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

/-! ## Specifications -/

def negOne : Fp61 := Fp61.neg Fp61.one

/-- `a - b` as the circuit computes it, `a + (-1) b`. -/
def fsub (a b : Fp61) : Fp61 := Fp61.add a (Fp61.mul negOne b)

/-- The butterfly network on a list: `H_{k+1} x = (a + b, a - b)` for `a, b` the transforms of the
two halves. -/
def hadL : Nat → List Fp61 → List Fp61
  | 0, x => x
  | k + 1, x =>
    let a := hadL k (x.take (2 ^ k))
    let b := hadL k (x.drop (2 ^ k))
    List.zipWith Fp61.add a b ++ List.zipWith fsub a b

def sgn (s : Bool) (a : Fp61) : Fp61 := if s then a else Fp61.mul negOne a

/-- `1 / 2^(k/2)`: `1 / sqrt(2^k)` only for even `k`, the blocks Rust `inv_sqrt_block_fp` accepts
(it asserts `k` even); `modelChecks` requires every emitted block to have even `k`. -/
def invSqrt (k : Nat) : Fp61 := Fp61.inv (Fp61.ofNat (2 ^ (k / 2)))

/-- The rotated Hadamard of one block: `s^{-1/2} H_k (signs ⊙ x)`. -/
def rotL (k : Nat) (signs : List Bool) (x : List Fp61) : List Fp61 :=
  (hadL k (List.zipWith sgn signs x)).map (Fp61.mul (invSqrt k))

/-- `m` blocks of `2^k`, each rotated with its own signs. -/
def rotBlocksL (k : Nat) : Nat → List Bool → List Fp61 → List Fp61
  | 0, _, _ => []
  | m + 1, s, x => rotL k (s.take (2 ^ k)) (x.take (2 ^ k)) ++ rotBlocksL k m (s.drop (2 ^ k)) (x.drop (2 ^ k))

/-- `M x` for a row-major `r × c` matrix `M`. -/
def mvL (r c : Nat) (M x : List Fp61) : List Fp61 :=
  (List.range r).map fun i => rsum c fun j => Fp61.mul (M.getD (i * c + j) Fp61.zero) (x.getD j Fp61.zero)

/-! ## Builders -/

def signIns (st : CSt) : List Bool → List Nat → CSt × List Nat
  | s :: ss, x :: xs =>
    if s then
      let r := signIns st ss xs
      (r.1, x :: r.2)
    else
      let r1 := st.edge1 (.scale negOne) [] [x]
      let r := signIns r1.1 ss xs
      (r.1, r1.2 :: r.2)
  | _, _ => (st, [])

def scaleAll (st : CSt) (c : Fp61) : List Nat → CSt × List Nat
  | x :: xs =>
    let r1 := st.edge1 (.scale c) [] [x]
    let r := scaleAll r1.1 c xs
    (r.1, r1.2 :: r.2)
  | [] => (st, [])

def butterflies (st : CSt) : List Nat → List Nat → CSt × List Nat × List Nat
  | u :: us, v :: vs =>
    let r1 := st.edge1 .add [] [u, v]
    let r2 := r1.1.edge1 (.scale negOne) [] [v]
    let r3 := r2.1.edge1 .add [] [u, r2.2]
    let r := butterflies r3.1 us vs
    (r.1, r1.2 :: r.2.1, r3.2 :: r.2.2)
  | _, _ => (st, [], [])

def hadB : Nat → CSt → List Nat → CSt × List Nat
  | 0, st, xs => (st, xs)
  | k + 1, st, xs =>
    let lo := hadB k st (xs.take (2 ^ k))
    let hi := hadB k lo.1 (xs.drop (2 ^ k))
    let bf := butterflies hi.1 lo.2 hi.2
    (bf.1, bf.2.1 ++ bf.2.2)

def rotB (k : Nat) (st : CSt) (signs : List Bool) (xs : List Nat) : CSt × List Nat :=
  let s1 := signIns st signs xs
  let s2 := hadB k s1.1 s1.2
  scaleAll s2.1 (invSqrt k) s2.2

def rotBlocks (k : Nat) : Nat → CSt → List Bool → List Nat → CSt × List Nat
  | 0, st, _, _ => (st, [])
  | m + 1, st, signs, xs =>
    let r1 := rotB k st (signs.take (2 ^ k)) (xs.take (2 ^ k))
    let r := rotBlocks k m r1.1 (signs.drop (2 ^ k)) (xs.drop (2 ^ k))
    (r.1, r1.2 ++ r.2)

def pairwise (st : CSt) (op : Op) : List Nat → List Nat → CSt × List Nat
  | u :: us, v :: vs =>
    let r1 := st.edge1 op [] [u, v]
    let r := pairwise r1.1 op us vs
    (r.1, r1.2 :: r.2)
  | _, _ => (st, [])

/-- The netlist with inputs `0 .. n0 - 1` and the edges of `st`. -/
def finish (n0 : Nat) (st : CSt) (outs : List Nat) : Net :=
  ⟨List.replicate st.nw .field, st.redges.reverse, List.range n0, outs⟩

/-- `construct_hadamard_hypergraph(signs, 2^k)`. -/
def hadamardNet (k : Nat) (signs : List Bool) : Net :=
  let r := rotB k ⟨2 ^ k, []⟩ signs (List.range (2 ^ k))
  finish (2 ^ k) r.1 r.2

/-- `LoraBonsaiBlock { base, rank, block: 2^k, square }.hypergraph()` for the dense base `W`
(`rows × cols`) and Hadamard signs `signs` (`cols`). -/
def loraNet (rows cols rank k : Nat) (W : List Fp61) (signs : List Bool) (square : Bool) : Net :=
  let nA := rank * cols
  let nB := rows * rank
  let s1 := rotBlocks k (cols / 2 ^ k) ⟨nA + nB + cols, []⟩ signs (List.range' (nA + nB) cols)
  let s2 := s1.1.edge (.matVec rows cols 0) W s1.2 rows
  let s3 := s2.1.edge (.varMatVec rank cols false) [] (List.range nA ++ s1.2) rank
  let s4 := s3.1.edge (.varMatVec rows rank false) [] (List.range' nA nB ++ s3.2) rows
  let s5 := pairwise s4.1 .add s2.2 s4.2
  let s6 := if square then pairwise s5.1 .mul s5.2 s5.2 else s5
  finish (nA + nB + cols) s6.1 s6.2

/-! ## What each builder computes -/

section Specs

variable {n0 : Nat} {u0 : Assign}

/-- From `st` and `u`, the builder's result `r` evaluates (to some `u'`), its output wires carry
`vals` and are allocated. -/
def Runs (n0 : Nat) (u0 : Assign) (st : CSt) (u : Assign) (r : CSt × List Nat) (vals : List Fp61) : Prop :=
  ∃ u', CStep n0 u0 st r.1 u u' ∧ r.2.map u' = vals ∧ ∀ w ∈ r.2, w < r.1.nw

theorem Runs.refl {st : CSt} {u : Assign} (h : CSim n0 u0 st u) : Runs n0 u0 st u (st, []) [] :=
  ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, fun _ h => by simp at h⟩

theorem bnd_tail {st : CSt} {x : Nat} {xs : List Nat} (hx : ∀ w ∈ x :: xs, w < st.nw) {n : Nat}
    (hn : st.nw ≤ n) : ∀ w ∈ xs, w < n :=
  fun w hw => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ hw)) hn

theorem signIns_spec : ∀ (ss : List Bool) (xs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ xs, w < st.nw) → Runs n0 u0 st u (signIns st ss xs) (List.zipWith sgn ss (xs.map u))
  | s :: ss, x :: xs, st, u, h, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    cases s with
    | true =>
      simp only [signIns, if_true]
      obtain ⟨u', g, v, l⟩ := signIns_spec ss xs h (bnd_tail hx (Nat.le_refl _))
      refine ⟨u', g, ?_, fun w hw => ?_⟩
      · simp only [List.map_cons, List.zipWith_cons_cons, v, g.agree x hx0, sgn, if_true]
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Nat.lt_of_lt_of_le hx0 g.le
        · exact l w hw
    | false =>
      simp only [signIns, Bool.false_eq_true, if_false]
      obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h (.scale negOne) [] [x] rfl rfl rfl
      generalize st.edge1 (.scale negOne) [] [x] = R1 at *
      obtain ⟨u2, g2, v2, l2⟩ := signIns_spec ss xs g1.sim (bnd_tail hx g1.le)
      refine ⟨u2, g1.trans g2, ?_, fun w hw => ?_⟩
      · simp only [List.map_cons, List.zipWith_cons_cons]
        rw [v2, map_agree xs _ _ st.nw (bnd_tail hx (Nat.le_refl _)) g1.agree, e1, g2.agree _ l1, v1,
          portVal_scale]
        simp [sgn]
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [e1]; exact Nat.lt_of_lt_of_le l1 g2.le
        · exact l2 w hw
  | [], _, st, u, h, _ => by simpa [signIns] using Runs.refl h
  | _ :: _, [], st, u, h, _ => by simpa [signIns] using Runs.refl h

theorem scaleAll_spec (c : Fp61) : ∀ (xs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ xs, w < st.nw) → Runs n0 u0 st u (scaleAll st c xs) ((xs.map u).map (Fp61.mul c))
  | x :: xs, st, u, h, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    simp only [scaleAll]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h (.scale c) [] [x] rfl rfl rfl
    generalize st.edge1 (.scale c) [] [x] = R1 at *
    obtain ⟨u2, g2, v2, l2⟩ := scaleAll_spec c xs g1.sim (bnd_tail hx g1.le)
    refine ⟨u2, g1.trans g2, ?_, fun w hw => ?_⟩
    · simp only [List.map_cons]
      rw [v2, map_agree xs _ _ st.nw (bnd_tail hx (Nat.le_refl _)) g1.agree, e1, g2.agree _ l1, v1,
        portVal_scale]
      simp
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [e1]; exact Nat.lt_of_lt_of_le l1 g2.le
      · exact l2 w hw
  | [], st, u, h, _ => by simpa [scaleAll] using Runs.refl h

theorem pairwise_spec (op : Op) (f : Fp61 → Fp61 → Fp61) (hlk : op.lookupLen? = none)
    (har : op.arity = (2, 1)) (hf : ∀ (a b : Fp61) (ins : List Fp61), ins = [a, b] → portVal (op.terms []) ins 0 = f a b) :
    ∀ (us vs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ us, w < st.nw) → (∀ w ∈ vs, w < st.nw) →
    Runs n0 u0 st u (pairwise st op us vs) (List.zipWith f (us.map u) (vs.map u))
  | x :: us, y :: vs, st, u, h, hx, hy => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hy0 := hy y (List.mem_cons_self ..)
    simp only [pairwise]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h op [] [x, y] hlk (by simp [har]) (by simp [har])
    generalize st.edge1 op [] [x, y] = R1 at *
    obtain ⟨u2, g2, v2, l2⟩ := pairwise_spec op f hlk har hf us vs g1.sim (bnd_tail hx g1.le) (bnd_tail hy g1.le)
    refine ⟨u2, g1.trans g2, ?_, fun w hw => ?_⟩
    · simp only [List.map_cons, List.zipWith_cons_cons]
      rw [v2, map_agree us _ _ st.nw (bnd_tail hx (Nat.le_refl _)) g1.agree,
        map_agree vs _ _ st.nw (bnd_tail hy (Nat.le_refl _)) g1.agree, e1, g2.agree _ l1, v1,
        hf (u x) (u y) _ (by simp)]
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [e1]; exact Nat.lt_of_lt_of_le l1 g2.le
      · exact l2 w hw
  | [], _, st, u, h, _, _ => by simpa [pairwise] using Runs.refl h
  | _ :: _, [], st, u, h, _, _ => by simpa [pairwise] using Runs.refl h

theorem butterflies_spec : ∀ (us vs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ us, w < st.nw) → (∀ w ∈ vs, w < st.nw) →
    ∃ u', CStep n0 u0 st (butterflies st us vs).1 u u' ∧
      (butterflies st us vs).2.1.map u' = List.zipWith Fp61.add (us.map u) (vs.map u) ∧
      (butterflies st us vs).2.2.map u' = List.zipWith fsub (us.map u) (vs.map u) ∧
      (∀ w ∈ (butterflies st us vs).2.1, w < (butterflies st us vs).1.nw) ∧
      (∀ w ∈ (butterflies st us vs).2.2, w < (butterflies st us vs).1.nw)
  | x :: us, y :: vs, st, u, h, hx, hy => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hy0 := hy y (List.mem_cons_self ..)
    simp only [butterflies]
    obtain ⟨u1, g1, e1, l1, v1⟩ := edge1_step h .add [] [x, y] rfl rfl rfl
    generalize st.edge1 .add [] [x, y] = R1 at *
    obtain ⟨u2, g2, e2, l2, v2⟩ := edge1_step g1.sim (.scale negOne) [] [y] rfl rfl rfl
    generalize R1.1.edge1 (.scale negOne) [] [y] = R2 at *
    obtain ⟨u3, g3, e3, l3, v3⟩ := edge1_step g2.sim .add [] [x, R2.2] rfl rfl rfl
    generalize R2.1.edge1 .add [] [x, R2.2] = R3 at *
    have g13 := g1.trans (g2.trans g3)
    obtain ⟨u4, g4, va, vb, la, lb⟩ := butterflies_spec us vs g3.sim (bnd_tail hx g13.le) (bnd_tail hy g13.le)
    have hxk : u2 x = u x := (g1.trans g2).agree x hx0
    have hyk : u1 y = u y := g1.agree y hy0
    refine ⟨u4, g13.trans g4, ?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
    · simp only [List.map_cons, List.zipWith_cons_cons]
      rw [va, map_agree us _ _ st.nw (bnd_tail hx (Nat.le_refl _)) g13.agree,
        map_agree vs _ _ st.nw (bnd_tail hy (Nat.le_refl _)) g13.agree, e1,
        g4.agree _ (by have := g2.le; have := g3.le; omega),
        g3.agree _ (by have := g2.le; omega), g2.agree _ l1, v1, portVal_add]
      simp
    · simp only [List.map_cons, List.zipWith_cons_cons]
      rw [vb, map_agree us _ _ st.nw (bnd_tail hx (Nat.le_refl _)) g13.agree,
        map_agree vs _ _ st.nw (bnd_tail hy (Nat.le_refl _)) g13.agree, e3, g4.agree _ l3, v3,
        portVal_add]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [hxk, e2, v2, portVal_scale]
      simp [fsub, hyk]
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [e1]; have := g2.le; have := g3.le; have := g4.le; omega
      · exact la w hw
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [e3]; exact Nat.lt_of_lt_of_le l3 g4.le
      · exact lb w hw
  | [], _, st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, by simp [butterflies], by simp [butterflies],
      fun _ hw => by simp [butterflies] at hw, fun _ hw => by simp [butterflies] at hw⟩
  | _ :: _, [], st, u, h, _, _ => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, by simp [butterflies], by simp [butterflies],
      fun _ hw => by simp [butterflies] at hw, fun _ hw => by simp [butterflies] at hw⟩

theorem hadB_spec : ∀ (k : Nat) (xs : List Nat) {st : CSt} {u : Assign}, CSim n0 u0 st u →
    (∀ w ∈ xs, w < st.nw) → Runs n0 u0 st u (hadB k st xs) (hadL k (xs.map u))
  | 0, xs, st, u, h, hx => ⟨u, ⟨h, fun _ _ => rfl, Nat.le_refl _⟩, rfl, hx⟩
  | k + 1, xs, st, u, h, hx => by
    simp only [hadB, hadL]
    obtain ⟨u1, g1, v1, l1⟩ := hadB_spec k (xs.take (2 ^ k)) h (fun w hw => hx w (List.mem_of_mem_take hw))
    generalize hadB k st (xs.take (2 ^ k)) = R1 at *
    obtain ⟨u2, g2, v2, l2⟩ := hadB_spec k (xs.drop (2 ^ k)) g1.sim
      (fun w hw => Nat.lt_of_lt_of_le (hx w (List.mem_of_mem_drop hw)) g1.le)
    generalize hadB k R1.1 (xs.drop (2 ^ k)) = R2 at *
    obtain ⟨u3, g3, va, vb, la, lb⟩ := butterflies_spec R1.2 R2.2 g2.sim
      (fun w hw => Nat.lt_of_lt_of_le (l1 w hw) g2.le) l2
    refine ⟨u3, g1.trans (g2.trans g3), ?_, fun w hw => ?_⟩
    · simp only [List.map_append]
      rw [va, vb, map_agree R1.2 _ _ R1.1.nw l1 g2.agree, v1, v2,
        map_agree (xs.drop (2 ^ k)) _ _ st.nw (fun w hw => hx w (List.mem_of_mem_drop hw)) g1.agree,
        List.map_take, List.map_drop]
    · rcases List.mem_append.mp hw with hw | hw
      · exact la w hw
      · exact lb w hw

theorem rotB_spec (k : Nat) (signs : List Bool) (xs : List Nat) {st : CSt} {u : Assign} (h : CSim n0 u0 st u)
    (hx : ∀ w ∈ xs, w < st.nw) : Runs n0 u0 st u (rotB k st signs xs) (rotL k signs (xs.map u)) := by
  obtain ⟨u1, g1, v1, l1⟩ := signIns_spec signs xs h hx
  obtain ⟨u2, g2, v2, l2⟩ := hadB_spec k _ g1.sim l1
  obtain ⟨u3, g3, v3, l3⟩ := scaleAll_spec (invSqrt k) _ g2.sim l2
  refine ⟨u3, g1.trans (g2.trans g3), ?_, l3⟩
  simp only [rotB]
  rw [v3, v2, v1]
  rfl

theorem rotBlocks_spec (k : Nat) : ∀ (m : Nat) (signs : List Bool) (xs : List Nat) {st : CSt} {u : Assign},
    CSim n0 u0 st u → (∀ w ∈ xs, w < st.nw) →
    Runs n0 u0 st u (rotBlocks k m st signs xs) (rotBlocksL k m signs (xs.map u))
  | 0, _, _, st, u, h, _ => Runs.refl h
  | m + 1, signs, xs, st, u, h, hx => by
    simp only [rotBlocks, rotBlocksL]
    obtain ⟨u1, g1, v1, l1⟩ := rotB_spec k (signs.take (2 ^ k)) (xs.take (2 ^ k)) h
      (fun w hw => hx w (List.mem_of_mem_take hw))
    generalize rotB k st (signs.take (2 ^ k)) (xs.take (2 ^ k)) = R1 at *
    obtain ⟨u2, g2, v2, l2⟩ := rotBlocks_spec k m (signs.drop (2 ^ k)) (xs.drop (2 ^ k)) g1.sim
      (fun w hw => Nat.lt_of_lt_of_le (hx w (List.mem_of_mem_drop hw)) g1.le)
    refine ⟨u2, g1.trans g2, ?_, fun w hw => ?_⟩
    · simp only [List.map_append]
      rw [v2, map_agree R1.2 _ _ R1.1.nw l1 g2.agree, v1,
        map_agree (xs.drop (2 ^ k)) _ _ st.nw (fun w hw => hx w (List.mem_of_mem_drop hw)) g1.agree,
        List.map_take, List.map_drop]
    · rcases List.mem_append.mp hw with hw | hw
      · exact Nat.lt_of_lt_of_le (l1 w hw) g2.le
      · exact l2 w hw

/-- One edge with `m` targets. -/
theorem edgeM_spec {st : CSt} {u : Assign} (h : CSim n0 u0 st u) (op : Op) (pl : List Fp61) (srcs : List Nat)
    (m : Nat) (hlk : op.lookupLen? = none) (hs : srcs.length = op.arity.1) (ht : op.arity.2 = m) :
    Runs n0 u0 st u (st.edge op pl srcs m) ((List.range m).map (portVal (op.terms pl) (srcs.map u))) := by
  have ho : outVals ⟨op, pl, srcs, List.range' st.nw m⟩ (srcs.map u) =
      some ((List.range m).map (portVal (op.terms pl) (srcs.map u))) := by
    simp [outVals, hlk, hs, ht]
  refine ⟨_, ⟨h.edge op pl srcs m ho, fun w hw => writeAll_range'_lt _ _ _ _ hw,
    by simp only [CSt.edge]; omega⟩, ?_, fun w hw => ?_⟩
  · show (List.range' st.nw m).map (writeAll u (List.range' st.nw m) _) = _
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range'] at h1
    rw [List.getElem_map, List.getElem_range', Nat.one_mul, writeAll_range'_at _ _ _ _ (by simp) h1,
      getD_of_lt _ _ (by simp; exact h1)]
  · simp only [CSt.edge, List.mem_range'] at hw ⊢; omega

end Specs

/-! ## Lengths -/

theorem hadL_length : ∀ (k : Nat) (x : List Fp61), x.length = 2 ^ k → (hadL k x).length = 2 ^ k
  | 0, _, h => h
  | k + 1, x, h => by
    have h1 : (x.take (2 ^ k)).length = 2 ^ k := by simp [h, Nat.pow_succ]; omega
    have h2 : (x.drop (2 ^ k)).length = 2 ^ k := by simp [h, Nat.pow_succ]; omega
    simp only [hadL, List.length_append, List.length_zipWith, hadL_length k _ h1, hadL_length k _ h2,
      Nat.min_self, Nat.pow_succ]
    omega

theorem rotL_length (k : Nat) (signs : List Bool) (x : List Fp61) (hs : signs.length = 2 ^ k)
    (hx : x.length = 2 ^ k) : (rotL k signs x).length = 2 ^ k := by
  simp only [rotL, List.length_map]
  exact hadL_length k _ (by simp [hs, hx])

theorem rotBlocksL_length (k : Nat) : ∀ (m : Nat) (signs : List Bool) (x : List Fp61),
    signs.length = m * 2 ^ k → x.length = m * 2 ^ k → (rotBlocksL k m signs x).length = m * 2 ^ k
  | 0, _, _, _, _ => by simp [rotBlocksL]
  | m + 1, signs, x, hs, hx => by
    simp only [rotBlocksL, List.length_append]
    rw [rotL_length k _ _ (by simp [hs, Nat.succ_mul]) (by simp [hx, Nat.succ_mul]),
      rotBlocksL_length k m _ _ (by simp [hs, Nat.succ_mul]) (by simp [hx, Nat.succ_mul]), Nat.succ_mul]
    omega

/-! ## The netlists evaluate to their specifications -/

theorem init_sim (n0 : Nat) (u0 : Assign) : CSim n0 u0 ⟨n0, []⟩ u0 := ⟨rfl, fun _ h => by simp at h, Nat.le_refl _⟩

theorem finish_eval {n0 : Nat} (x : List Fp61) (hx : x.length = n0) {st : CSt} {u : Assign} (outs : List Nat)
    (h : CStep n0 (writeAll (fun _ => Fp61.zero) (List.range n0) x) ⟨n0, []⟩ st
      (writeAll (fun _ => Fp61.zero) (List.range n0) x) u) :
    (finish n0 st outs).evalWires x = some u := by
  show (if x.length = (List.range n0).length then
    evalEdges st.redges.reverse (writeAll (fun _ => Fp61.zero) (List.range n0) x) else none) = some u
  rw [ite_of_pos (by simp [hx])]
  exact h.sim.eval

/-- The initial assignment carries `x` on `[a, a + b)`. -/
theorem range'_map_writeAll (x : List Fp61) (a b : Nat) (hab : a + b ≤ x.length) :
    (List.range' a b).map (writeAll (fun _ => Fp61.zero) (List.range x.length) x) = (x.drop a).take b := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  have := writeAll_getD (fun _ => Fp61.zero) (List.range x.length) x List.nodup_range (by simp) (k := a + i)
    (by simp; omega)
  rw [getD_of_lt _ _ (by simp; omega), List.getElem_range, getD_of_lt _ _ (by omega)] at this
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_take, List.getElem_drop]
  exact this

/-- **The rotated Hadamard.** `hadamardNet k signs` evaluates on every `x` of length `2^k` and
outputs `s^{-1/2} H_k (signs ⊙ x)`. -/
theorem hadamardNet_eval (k : Nat) (signs : List Bool) (x : List Fp61) (hx : x.length = 2 ^ k) :
    ∃ v, (hadamardNet k signs).evalWires x = some v ∧ (hadamardNet k signs).outputs.map v = rotL k signs x := by
  have hin : (List.range (2 ^ k)).map (writeAll (fun _ => Fp61.zero) (List.range (2 ^ k)) x) = x := by
    have := range'_map_writeAll x 0 (2 ^ k) (by omega)
    rw [hx, ← List.range_eq_range', List.drop_zero, ← hx, List.take_length, hx] at this
    exact this
  obtain ⟨u, g, vals, _⟩ := rotB_spec k signs (List.range (2 ^ k)) (init_sim (2 ^ k) (writeAll (fun _ => Fp61.zero) (List.range (2 ^ k)) x))
    (fun w hw => by simpa using hw)
  refine ⟨u, finish_eval x hx _ g, ?_⟩
  show (rotB k ⟨2 ^ k, []⟩ signs (List.range (2 ^ k))).2.map u = _
  rw [vals, hin]

/-- What `loraNet` computes on `A ++ B ++ x`. -/
def loraL (rows cols rank k : Nat) (W : List Fp61) (signs : List Bool) (square : Bool)
    (A B x : List Fp61) : List Fp61 :=
  let xr := rotBlocksL k (cols / 2 ^ k) signs x
  let z := List.zipWith Fp61.add (mvL rows cols W xr) (mvL rows rank B (mvL rank cols A xr))
  if square then List.zipWith Fp61.mul z z else z

theorem portVal_add2 (a b : Fp61) (ins : List Fp61) (h : ins = [a, b]) : portVal (Op.add.terms []) ins 0 = Fp61.add a b := by
  subst h; simp [portVal_add]

theorem portVal_mul2 (a b : Fp61) (ins : List Fp61) (h : ins = [a, b]) : portVal (Op.mul.terms []) ins 0 = Fp61.mul a b := by
  subst h; simp [portVal_mul]

theorem matVec_vals (r c : Nat) (W xs : List Fp61) :
    (List.range r).map (portVal ((Op.matVec r c 0).terms W) xs) = mvL r c W xs :=
  List.map_congr_left fun i hi => portVal_matVec r c 0 W xs (List.mem_range.mp hi)

theorem varMatVec_vals (r c : Nat) (M xs : List Fp61) (hM : M.length = r * c) :
    (List.range r).map (portVal ((Op.varMatVec r c false).terms []) (M ++ xs)) = mvL r c M xs := by
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  rw [portVal_varMatVec r c [] _ hi]
  apply rsum_congr
  intro j hj
  rw [getD_append_left' _ _ _ (by rw [hM]; exact idx_lt hi hj), getD_append_right' _ _ _ j hM]

/-- **The LoRA block.** On `A ++ B ++ x` (lengths `rank * cols`, `rows * rank`, `cols`, with
`2^k ∣ cols` and one sign per input), `loraNet` evaluates and outputs `loraL`: `z = W (R x) +
B (A (R x))` with `R` the rotated Hadamard on each block of `2^k`, and `z ⊙ z` if `square`. -/
theorem loraNet_eval (rows cols rank k : Nat) (W : List Fp61) (signs : List Bool) (square : Bool)
    (A B x : List Fp61) (hdiv : 2 ^ k ∣ cols) (hs : signs.length = cols)
    (hA : A.length = rank * cols) (hB : B.length = rows * rank) (hx : x.length = cols) :
    ∃ v, (loraNet rows cols rank k W signs square).evalWires (A ++ B ++ x) = some v ∧
      (loraNet rows cols rank k W signs square).outputs.map v = loraL rows cols rank k W signs square A B x := by
  have hm : cols / 2 ^ k * 2 ^ k = cols := Nat.div_mul_cancel hdiv
  have hl : (A ++ B ++ x).length = rank * cols + rows * rank + cols := by simp [hA, hB, hx]; omega
  have hu0 : ∀ a b, a + b ≤ rank * cols + rows * rank + cols →
      (List.range' a b).map (writeAll (fun _ => Fp61.zero) (List.range (rank * cols + rows * rank + cols)) (A ++ B ++ x)) =
        ((A ++ B ++ x).drop a).take b := by
    intro a b hab
    have := range'_map_writeAll (A ++ B ++ x) a b (by omega)
    rw [hl] at this; exact this
  generalize hu0d : writeAll (fun _ => Fp61.zero) (List.range (rank * cols + rows * rank + cols)) (A ++ B ++ x) = u0 at hu0
  have hxin : (List.range' (rank * cols + rows * rank) cols).map u0 = x := by
    rw [hu0 _ _ (Nat.le_refl _), List.drop_left' (by simp [hA, hB]), ← hx, List.take_length]
  have hAin : (List.range (rank * cols)).map u0 = A := by
    rw [List.range_eq_range', hu0 _ _ (by omega), List.drop_zero, List.append_assoc, List.take_left' hA]
  have hBin : (List.range' (rank * cols) (rows * rank)).map u0 = B := by
    rw [hu0 _ _ (by omega), List.append_assoc, List.drop_left' hA, List.take_left' hB]
  have h0 := init_sim (rank * cols + rows * rank + cols) u0
  simp only [loraNet]
  -- the rotation
  obtain ⟨u1, g1, v1, l1⟩ := rotBlocks_spec k (cols / 2 ^ k) signs (List.range' (rank * cols + rows * rank) cols) h0
    (fun w hw => by
      simp only [List.mem_range'] at hw; obtain ⟨i, hi, rfl⟩ := hw
      show _ < rank * cols + rows * rank + cols; omega)
  generalize rotBlocks k (cols / 2 ^ k) ⟨rank * cols + rows * rank + cols, []⟩ signs
    (List.range' (rank * cols + rows * rank) cols) = S1 at *
  rw [hxin] at v1
  have hl1 : S1.2.length = cols := by
    have := congrArg List.length v1
    rw [List.length_map, rotBlocksL_length k _ _ _ (by rw [hs, hm]) (by rw [hx, hm]), hm] at this
    exact this
  -- the base `W (R x)`
  obtain ⟨u2, g2, v2, l2⟩ := edgeM_spec g1.sim (.matVec rows cols 0) W S1.2 rows rfl (by simp [Op.arity, hl1]) rfl
  generalize S1.1.edge (.matVec rows cols 0) W S1.2 rows = S2 at *
  rw [v1, matVec_vals] at v2
  -- `h = A (R x)`
  obtain ⟨u3, g3, v3, l3⟩ := edgeM_spec g2.sim (.varMatVec rank cols false) [] (List.range (rank * cols) ++ S1.2) rank
    rfl (by simp [Op.arity, hl1]) rfl
  have e3 : (List.range (rank * cols) ++ S1.2).map u2 = A ++ rotBlocksL k (cols / 2 ^ k) signs x := by
    rw [List.map_append, ← hAin, ← v1, map_agree S1.2 _ _ S1.1.nw l1 g2.agree]
    congr 1
    exact List.map_congr_left fun w hw => g2.sim.inputs (by simp at hw; omega)
  generalize S2.1.edge (.varMatVec rank cols false) [] (List.range (rank * cols) ++ S1.2) rank = S3 at *
  rw [e3, varMatVec_vals _ _ _ _ hA] at v3
  have hl3 : S3.2.length = rank := by have := congrArg List.length v3; simpa [mvL] using this
  -- `B h`
  obtain ⟨u4, g4, v4, l4⟩ := edgeM_spec g3.sim (.varMatVec rows rank false) [] (List.range' (rank * cols) (rows * rank) ++ S3.2) rows
    rfl (by simp [Op.arity, hl3]) rfl
  have e4 : (List.range' (rank * cols) (rows * rank) ++ S3.2).map u3 = B ++ mvL rank cols A (rotBlocksL k (cols / 2 ^ k) signs x) := by
    rw [List.map_append, ← hBin, ← v3]
    congr 1
    exact List.map_congr_left fun w hw => g3.sim.inputs (by simp [List.mem_range'] at hw; omega)
  generalize S3.1.edge (.varMatVec rows rank false) [] (List.range' (rank * cols) (rows * rank) ++ S3.2) rows = S4 at *
  rw [e4, varMatVec_vals _ _ _ _ hB] at v4
  -- `z`
  have l2' : ∀ w ∈ S2.2, w < S4.1.nw := fun w hw => by have := l2 w hw; have := g3.le; have := g4.le; omega
  obtain ⟨u5, g5, v5, l5⟩ := pairwise_spec .add Fp61.add rfl rfl portVal_add2 S2.2 S4.2 g4.sim l2' l4
  rw [map_agree S2.2 _ _ S2.1.nw l2 (fun w hw => by rw [g4.agree w (by have := g3.le; omega), g3.agree w hw]),
    v2, v4] at v5
  generalize pairwise S4.1 .add S2.2 S4.2 = S5 at *
  have g05 := g1.trans (g2.trans (g3.trans (g4.trans g5)))
  cases square with
  | false =>
    refine ⟨u5, finish_eval _ hl _ (hu0d ▸ g05), ?_⟩
    simp only [Bool.false_eq_true, ite_false, finish, loraL]
    rw [v5]
  | true =>
    obtain ⟨u6, g6, v6, _⟩ := pairwise_spec .mul Fp61.mul rfl rfl portVal_mul2 S5.2 S5.2 g5.sim l5 l5
    simp only [ite_true]
    refine ⟨u6, finish_eval _ hl _ (hu0d ▸ g05.trans g6), ?_⟩
    simp only [finish, loraL, ite_true]
    rw [v6, v5]

/-! ## The butterfly network is Sylvester's Hadamard -/

theorem fsub_eq_sub (a b : Fp61) : fsub a b = CommRingOps.sub a b := by
  rw [LawfulCommRing.sub_eq_add_neg]
  show CommRingOps.add a (CommRingOps.mul (CommRingOps.neg CommRingOps.one) b) = _
  rw [LawfulCommRing.neg_mul, LawfulCommRing.one_mul]

theorem zipWith_ofFn {n : Nat} (f : Fp61 → Fp61 → Fp61) (a b : Fin n → Fp61) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

open Dsig.Category in
/-- `hadL` on the list of a vector is the list of `Dsig.Category.hadamard` of it. -/
theorem hadL_eq_hadamard : ∀ (k : Nat) (x : Vec Fp61 (hadDim k)),
    hadL k (List.ofFn x) = List.ofFn (hadamard k x)
  | 0, _ => rfl
  | k + 1, x => by
    have hd : (List.ofFn (fstVec (m := hadDim k) (n := hadDim k) x)).length = 2 ^ k := by
      simp [hadDim_eq_two_pow]
    have hsplit : List.ofFn x = List.ofFn (fstVec (m := hadDim k) (n := hadDim k) x) ++
        List.ofFn (sndVec (m := hadDim k) (n := hadDim k) x) := List.ofFn_add
    simp only [hadL]
    rw [hsplit, List.take_left' hd, List.drop_left' hd, hadL_eq_hadamard k, hadL_eq_hadamard k,
      zipWith_ofFn, zipWith_ofFn]
    show _ = List.ofFn (hadStep (hadamard k) x)
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn; funext i
      simp [hadStep, appendVec]
      rfl
    · apply congrArg List.ofFn; funext i
      simp [hadStep, appendVec, fsub_eq_sub]
      intro h; omega

/-! ## The Bonsai sampler -/

/-- The dense row `i` of `TernaryGroupMatrix::sample_bonsai_layer(_, cols, seed)` (`dense_ternary`):
per 64 columns two draws `r0, r1` give `+1` where `nz & r1`, `-1` where `nz & !r1`, with
`nz = r0 | (r1 & (r1 >> 1))`; then one scale `(draw & 0xFFFF) + 1` per 128 columns. -/
def bonsaiRow (seed : UInt64) (cols i : Nat) : List Fp61 :=
  let st0 := seed ^^^ (i.toUInt64 * 0x9E3779B97F4A7C15)
  let wds := (List.range (cols / 64)).foldl (fun (acc : Array (UInt64 × UInt64) × UInt64) _ =>
    let (r0, st) := splitmix acc.2
    let (r1, st) := splitmix st
    let nz := r0 ||| (r1 &&& (r1 >>> 1))
    (acc.1.push (nz &&& r1, nz &&& ~~~r1), st)) (#[], st0)
  let scs := ((List.range (cols / 128)).foldl (fun (acc : Array Fp61 × UInt64) _ =>
    let (r, st) := splitmix acc.2
    (acc.1.push (Fp61.ofNat ((r &&& 0xFFFF).toNat + 1)), st)) (#[], wds.2)).1
  (List.range cols).map fun j =>
    let (pw, nw) := wds.1.getD (j / 64) (0, 0)
    let sc := scs.getD (j / 128) Fp61.zero
    let bit : UInt64 := 1 <<< (j % 64).toUInt64
    if pw &&& bit != 0 then sc else if nw &&& bit != 0 then Fp61.neg sc else Fp61.zero

/-- `dense_ternary(sample_bonsai_layer(rows, cols, seed))`, row-major. -/
def bonsaiDense (rows cols : Nat) (seed : UInt64) : List Fp61 :=
  (List.range rows).flatMap (bonsaiRow seed cols)

/-- Its Hadamard signs (`true` for `+1`): `+1` iff `seed + 131 j` is even. -/
def bonsaiSigns (cols : Nat) (seed : UInt64) : List Bool :=
  (List.range cols).map fun j => (seed + (j * 131).toUInt64) &&& 1 == 0

/-- `LoraBonsaiBlock { base: sample_bonsai_layer(rows, cols, seed), rank, block: 2^k, square }`. -/
def bonsaiLora (rows cols : Nat) (seed : UInt64) (rank k : Nat) (square : Bool) : Net :=
  loraNet rows cols rank k (bonsaiDense rows cols seed) (bonsaiSigns cols seed) square

/-- `n` signs drawn as `SplitMix64::new(seed)`, `+1` iff the draw is even. -/
def splitmixSigns (seed : UInt64) (n : Nat) : List Bool :=
  ((List.range n).foldl (fun (acc : Array Bool × UInt64) _ =>
    let (z, s) := splitmix acc.2
    (acc.1.push (z &&& 1 == 0), s)) (#[], seed)).1.toList

/-- The model circuits of the Rust tests (`model_circuits.dsig.cbor`):
* `hadamard_1024_s2026`: the rotated Hadamard-1024 of `ternary_bonsai`'s test, signs from
  `SplitMix64::new(2026)`;
* `lora_8x128_s77_r2_b64` (and `_sq`): `tests/reverse_ad_grad.rs`;
* `lora_8x128_s77_r1_b64_sq`: `tests/chained_training.rs`;
* `lora_256x1024_s3_r16_b1024_sq`: the default shape of `examples/bench_reverse_ad_grad.rs`,
  and `lora_64x256_s3_r4_b256_sq`, its small shape.

Each with the exponent `k` of its Hadamard blocks (`2^k` wide); every `k` is even
(`modelChecks`). -/
def modelNetsK (_u : Unit := ()) : List (String × Nat × Net) :=
  [("hadamard_1024_s2026", 10, hadamardNet 10 (splitmixSigns 2026 1024)),
   ("lora_8x128_s77_r2_b64", 6, bonsaiLora 8 128 77 2 6 false),
   ("lora_8x128_s77_r2_b64_sq", 6, bonsaiLora 8 128 77 2 6 true),
   ("lora_8x128_s77_r1_b64_sq", 6, bonsaiLora 8 128 77 1 6 true),
   ("lora_64x256_s3_r4_b256_sq", 8, bonsaiLora 64 256 3 4 8 true),
   ("lora_256x1024_s3_r16_b1024_sq", 10, bonsaiLora 256 1024 3 16 10 true)]

def modelNets (_u : Unit := ()) : List (String × Net) := modelNetsK.map fun (n, _, net) => (n, net)

end Dsig.Hypergraph
