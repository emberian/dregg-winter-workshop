import Dsig.Sidecar.Bits

/-!
# `Dsig.Sidecar.LtTree` — `x < c` for committed bits, computed in the circuit's layers

`cmpGadget bits k c` checks that the integer of the committed bits `bits` (least significant
first, at most `2^k` of them) is below the constant `c`, with no committed witness: per bit
`x_i` the pair

  `(lt_i, eq_i) = (c_i (1 - x_i), c_i x_i + (1 - c_i)(1 - x_i))`

is linear in the bit (`leaf`), pairs combine most significant first by
`(lt, eq) · (lt', eq') = (lt + eq lt', eq eq')` (`comb`, associative with unit `(0, 1)`), a
binary tree of depth `k` over the leaves (`pairUp`, `k` times; an odd one out of a level
passes up unchanged) gives `(x < c, x = c)` as `0/1`,
and the gadget asserts `lt = 1` (the root register equals slot `0`, the one). Each level of the
tree is one multiplication deep, so the compiler places the root `k - 1` heights above the bits.

`cmp_sound`: on bits, if the gadget holds then `bitsVal input bits < c`. The programs are built
by `leafOps`, `levelOps` and `treeOps`, with `*_eval` lemmas for every size, so the proof never
unfolds a concrete program.
-/

namespace Dsig.Sidecar.LtTree

open Dsig.Curves.FieldProg

set_option autoImplicit false

variable {q : Nat} [NeZero q]

/-! ## The pairs -/

/-- `(lt, eq)` of a more significant part `a` followed by a less significant part `b`. -/
def comb (a b : Fin q × Fin q) : Fin q × Fin q := (a.1 + a.2 * b.1, a.2 * b.2)

theorem comb_assoc (a b c : Fin q × Fin q) : comb (comb a b) c = comb a (comb b c) := by
  simp only [comb, Prod.mk.injEq]; constructor <;> grind

theorem comb_unit_left (a : Fin q × Fin q) : comb (0, 1) a = a := by
  simp only [comb]; exact Prod.ext (by grind) (by grind)

theorem comb_unit_right (a : Fin q × Fin q) : comb a (0, 1) = a := by
  simp only [comb]; exact Prod.ext (by grind) (by grind)

/-- The product of a list, most significant first. -/
def prodC : List (Fin q × Fin q) → Fin q × Fin q
  | [] => (0, 1)
  | a :: l => comb a (prodC l)

theorem prodC_append : ∀ (l1 l2 : List (Fin q × Fin q)), prodC (l1 ++ l2) = comb (prodC l1) (prodC l2)
  | [], l2 => (comb_unit_left _).symm
  | a :: l1, l2 => by simp only [List.cons_append, prodC, prodC_append l1 l2, comb_assoc]

/-- One level of the tree: adjacent pairs combined. -/
def pairUp : List (Fin q × Fin q) → List (Fin q × Fin q)
  | [] => []
  | [a] => [a]
  | a :: b :: l => comb a b :: pairUp l

theorem prodC_pairUp : ∀ l : List (Fin q × Fin q), prodC (pairUp l) = prodC l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [pairUp, prodC, prodC_pairUp l, comb_assoc]

theorem pairUp_length : ∀ l : List (Fin q × Fin q), (pairUp l).length = (l.length + 1) / 2
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: l => by simp only [pairUp, List.length_cons, pairUp_length l]; omega

/-- `k` levels. -/
def iter : Nat → List (Fin q × Fin q) → List (Fin q × Fin q)
  | 0, l => l
  | k + 1, l => iter k (pairUp l)

theorem prodC_iter : ∀ (k : Nat) (l : List (Fin q × Fin q)), prodC (iter k l) = prodC l
  | 0, _ => rfl
  | k + 1, l => by rw [iter, prodC_iter k, prodC_pairUp]

theorem iter_length : ∀ (k : Nat) (l : List (Fin q × Fin q)), 0 < l.length → l.length ≤ 2 ^ k →
    (iter k l).length = 1
  | 0, l, h0, h => by simp only [iter]; simp only [Nat.pow_zero] at h; omega
  | k + 1, l, h0, h => iter_length k _ (by rw [pairUp_length]; omega)
      (by rw [pairUp_length]; rw [Nat.pow_succ] at h; omega)

/-! ## The leaves and what the tree computes -/

/-- The pair of a bit value `x` against a bit `cb` of the constant. -/
def leaf (cb : Bool) (x : Fin q) : Fin q × Fin q := if cb then (1 - x, x) else (0, 1 - x)

/-- The leaves of the values `xs` (least significant first) against `c`, most significant first. -/
def leaves : Nat → List (Fin q) → List (Fin q × Fin q)
  | _, [] => []
  | c, x :: xs => leaves (c / 2) xs ++ [leaf (c % 2 == 1) x]

/-- The integer of a list of values, least significant first. -/
def natVal : List (Fin q) → Nat
  | [] => 0
  | x :: xs => x.val + 2 * natVal xs

theorem fin_of_le_one {x : Fin q} (h : x.val ≤ 1) : x = 0 ∨ x = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · left; exact Fin.ext (by simp [h])
  · right; apply Fin.ext; rw [h]
    have hq : 1 < q := by have := x.isLt; omega
    rw [show (1 : Fin q) = Fin.ofNat q 1 from rfl, Fin.val_ofNat, Nat.mod_eq_of_lt hq]

/-- **What the tree computes.** On values `0` or `1`, with `c < 2^|xs|`, the product of the
leaves is `(x < c, x = c)` as `0/1`. -/
theorem prodC_leaves (hq : 2 ≤ q) : ∀ (xs : List (Fin q)) (c : Nat), (∀ x ∈ xs, x.val ≤ 1) → c < 2 ^ xs.length →
    prodC (leaves c xs) = (if natVal xs < c then 1 else 0, if natVal xs = c then 1 else 0)
  | [], c, _, hc => by
    have : c = 0 := by simp at hc; omega
    subst this; simp [leaves, prodC, natVal]
  | x :: xs, c, hb, hc => by
    have ih := prodC_leaves hq xs (c / 2) (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      (by simp only [List.length_cons, Nat.pow_succ] at hc; omega)
    rw [leaves, prodC_append, ih]
    have hx : x.val ≤ 1 := hb x (List.mem_cons_self ..)
    simp only [prodC, comb_unit_right]
    have hX : natVal (x :: xs) = x.val + 2 * natVal xs := rfl
    rw [hX]
    have hc2 : c = c % 2 + 2 * (c / 2) := by omega
    rcases fin_of_le_one hx with rfl | rfl
    · have v0 : (0 : Fin q).val = 0 := by simp
      rw [v0]
      by_cases hb2 : c % 2 = 1
      · have e1 : (c % 2 == 1) = true := by simp [hb2]
        simp only [leaf, e1, ite_true, comb]
        by_cases h1 : natVal xs < c / 2
        · simp only [h1, ite_true, show 0 + 2 * natVal xs < c by omega, show ¬ (0 + 2 * natVal xs = c) by omega,
            ite_false, Prod.mk.injEq, show ¬ natVal xs = c / 2 by omega]
          constructor <;> grind
        · by_cases h2 : natVal xs = c / 2
          · simp only [h1, h2, ite_true, ite_false, show 0 + 2 * (c / 2) < c by omega,
              show ¬ (0 + 2 * (c / 2) = c) by omega, Prod.mk.injEq]
            constructor <;> grind
          · simp only [h1, h2, ite_false, show ¬ (0 + 2 * natVal xs < c) by omega,
              show ¬ (0 + 2 * natVal xs = c) by omega, Prod.mk.injEq]
            constructor <;> grind
      · have e1 : (c % 2 == 1) = false := by simp; omega
        simp only [leaf, e1, Bool.false_eq_true, ite_false, comb]
        by_cases h1 : natVal xs < c / 2
        · simp only [h1, ite_true, show 0 + 2 * natVal xs < c by omega, show ¬ (0 + 2 * natVal xs = c) by omega,
            ite_false, Prod.mk.injEq, show ¬ natVal xs = c / 2 by omega]
          constructor <;> grind
        · by_cases h2 : natVal xs = c / 2
          · simp only [h1, h2, ite_true, ite_false, show ¬ (0 + 2 * (c / 2) < c) by omega,
              show (0 + 2 * (c / 2) = c) by omega, Prod.mk.injEq]
            constructor <;> grind
          · simp only [h1, h2, ite_false, show ¬ (0 + 2 * natVal xs < c) by omega,
              show ¬ (0 + 2 * natVal xs = c) by omega, Prod.mk.injEq]
            constructor <;> grind
    · have v1 : (1 : Fin q).val = 1 := by
        rw [show (1 : Fin q) = Fin.ofNat q 1 from rfl, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [v1]
      by_cases hb2 : c % 2 = 1
      · have e1 : (c % 2 == 1) = true := by simp [hb2]
        simp only [leaf, e1, ite_true, comb]
        by_cases h1 : natVal xs < c / 2
        · simp only [h1, ite_true, show 1 + 2 * natVal xs < c by omega, show ¬ (1 + 2 * natVal xs = c) by omega,
            ite_false, Prod.mk.injEq, show ¬ natVal xs = c / 2 by omega]
          constructor <;> grind
        · by_cases h2 : natVal xs = c / 2
          · simp only [h1, h2, ite_true, ite_false, show ¬ (1 + 2 * (c / 2) < c) by omega,
              show (1 + 2 * (c / 2) = c) by omega, Prod.mk.injEq]
            constructor <;> grind
          · simp only [h1, h2, ite_false, show ¬ (1 + 2 * natVal xs < c) by omega,
              show ¬ (1 + 2 * natVal xs = c) by omega, Prod.mk.injEq]
            constructor <;> grind
      · have e1 : (c % 2 == 1) = false := by simp; omega
        simp only [leaf, e1, Bool.false_eq_true, ite_false, comb]
        by_cases h1 : natVal xs < c / 2
        · simp only [h1, ite_true, show 1 + 2 * natVal xs < c by omega, show ¬ (1 + 2 * natVal xs = c) by omega,
            ite_false, Prod.mk.injEq, show ¬ natVal xs = c / 2 by omega]
          constructor <;> grind
        · by_cases h2 : natVal xs = c / 2
          · simp only [h1, h2, ite_true, ite_false, show ¬ (1 + 2 * (c / 2) < c) by omega,
              show ¬ (1 + 2 * (c / 2) = c) by omega, Prod.mk.injEq]
            constructor <;> grind
          · simp only [h1, h2, ite_false, show ¬ (1 + 2 * natVal xs < c) by omega,
              show ¬ (1 + 2 * natVal xs = c) by omega, Prod.mk.injEq]
            constructor <;> grind

/-! ## The programs -/

theorem evalProg_getD_lt (w : Nat → BitVec 64) : ∀ (ops : List FOp) (vs : List (Fin q)) (i : Nat),
    i < vs.length → (evalProg w vs ops).getD i 0 = vs.getD i 0
  | [], _, _, _ => rfl
  | _ :: ops, vs, i, h => by
    rw [evalProg, evalProg_getD_lt w ops _ i (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc (vs : List (Fin q)) (x : Fin q) : (vs ++ [x]).getD vs.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- The pair registers' values. -/
def rdPairs (vs : List (Fin q)) (l : List (Nat × Nat)) : List (Fin q × Fin q) :=
  l.map fun pr => (vs.getD pr.1 0, vs.getD pr.2 0)

/-- Leaf instructions for bit registers `bs` (least significant first) against `c`, after `m`
registers, with `z` and `o` holding `0` and `1`: one `1 - x` each. Returns the instructions and
the pair registers, most significant first. -/
def leafOps (z o : Nat) : Nat → List Nat → Nat → List FOp × List (Nat × Nat)
  | _, [], _ => ([], [])
  | c, b :: bs, m =>
    let r := leafOps z o (c / 2) bs (m + 1)
    (.sub o b :: r.1, r.2 ++ [if c % 2 == 1 then (m, b) else (z, m)])

theorem leafOps_eval (w : Nat → BitVec 64) (z o : Nat) : ∀ (c : Nat) (bs : List Nat) (vs : List (Fin q)),
    z < vs.length → o < vs.length → vs.getD z 0 = 0 → vs.getD o 0 = 1 → (∀ b ∈ bs, b < vs.length) →
    (evalProg w vs (leafOps z o c bs vs.length).1).length = vs.length + bs.length ∧
      (∀ pr ∈ (leafOps z o c bs vs.length).2, pr.1 < vs.length + bs.length ∧ pr.2 < vs.length + bs.length) ∧
      rdPairs (evalProg w vs (leafOps z o c bs vs.length).1) (leafOps z o c bs vs.length).2 =
        leaves c (bs.map fun b => vs.getD b 0)
  | _, [], vs, _, _, _, _, _ => by simp [leafOps, evalProg, rdPairs, leaves]
  | c, b :: bs, vs, hz, ho, vz, vo, hb => by
    have hb0 : b < vs.length := hb b (List.mem_cons_self ..)
    generalize hV1 : vs ++ [vs.getD o 0 - vs.getD b 0] = V1
    have l1 : V1.length = vs.length + 1 := by rw [← hV1]; simp
    have keep : ∀ i, i < vs.length → V1.getD i 0 = vs.getD i 0 := fun i hi => by
      rw [← hV1]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have ih := leafOps_eval w z o (c / 2) bs V1 (by omega) (by omega) (by rw [keep z hz, vz])
      (by rw [keep o ho, vo]) (fun b' hb' => by have := hb b' (List.mem_cons_of_mem _ hb'); omega)
    rw [l1] at ih
    obtain ⟨i1, i2, i3⟩ := ih
    have he : evalProg w vs (leafOps z o c (b :: bs) vs.length).1 =
        evalProg w V1 (leafOps z o (c / 2) bs (vs.length + 1)).1 := by
      simp only [leafOps, evalProg, evalOp, hV1]
    have hp : (leafOps z o c (b :: bs) vs.length).2 = (leafOps z o (c / 2) bs (vs.length + 1)).2 ++
        [if c % 2 == 1 then (vs.length, b) else (z, vs.length)] := rfl
    rw [he, hp]
    generalize hF : evalProg w V1 (leafOps z o (c / 2) bs (vs.length + 1)).1 = F at i1 i3
    have kF : ∀ i, i < vs.length + 1 → F.getD i 0 = V1.getD i 0 := fun i hi => by
      rw [← hF]; exact evalProg_getD_lt w _ _ _ (by omega)
    have hmap : bs.map (fun b' => V1.getD b' 0) = bs.map (fun b' => vs.getD b' 0) :=
      List.map_congr_left fun b' hb' => keep b' (hb b' (List.mem_cons_of_mem _ hb'))
    refine ⟨by rw [i1]; simp; omega, ?_, ?_⟩
    · intro pr hpr
      rcases List.mem_append.1 hpr with h | h
      · have := i2 pr h; simp only [List.length_cons]; omega
      · simp only [List.mem_singleton] at h
        subst h
        split <;> simp only [List.length_cons] <;> constructor <;> omega
    · rw [rdPairs, List.map_append, ← rdPairs, i3, hmap, List.map_cons]
      simp only [List.map_cons, List.map_nil, leaves]
      congr 1
      have fm : F.getD vs.length 0 = vs.getD o 0 - vs.getD b 0 := by
        rw [kF _ (by omega), ← hV1, getD_snoc]
      have fb : F.getD b 0 = vs.getD b 0 := by rw [kF _ (by omega), keep b hb0]
      have fz : F.getD z 0 = vs.getD z 0 := by rw [kF _ (by omega), keep z hz]
      split
      · rename_i h
        simp only [List.map_cons, List.map_nil, leaf, h, ite_true, fm, fb, vo]
      · rename_i h
        simp only [List.map_cons, List.map_nil, leaf, h, Bool.false_eq_true, ite_false, fm, fz, vo, vz]

/-- One level of combining instructions after `m` registers: three per pair. -/
def levelOps : List (Nat × Nat) → Nat → List FOp × List (Nat × Nat)
  | [], _ => ([], [])
  | [a], _ => ([], [a])
  | a :: b :: l, m =>
    let r := levelOps l (m + 3)
    (.mul a.2 b.1 :: .add a.1 m :: .mul a.2 b.2 :: r.1, (m + 1, m + 2) :: r.2)

theorem levelOps_eval (w : Nat → BitVec 64) : ∀ (l : List (Nat × Nat)) (vs : List (Fin q)),
    (∀ pr ∈ l, pr.1 < vs.length ∧ pr.2 < vs.length) →
    (∀ pr ∈ (levelOps l vs.length).2, pr.1 < (evalProg w vs (levelOps l vs.length).1).length ∧
        pr.2 < (evalProg w vs (levelOps l vs.length).1).length) ∧
      rdPairs (evalProg w vs (levelOps l vs.length).1) (levelOps l vs.length).2 = pairUp (rdPairs vs l)
  | [], vs, _ => by simp [levelOps, evalProg, rdPairs, pairUp]
  | [a], vs, h => by simpa [levelOps, evalProg, rdPairs, pairUp] using h
  | a :: b :: l, vs, h => by
    have ha := h a (List.mem_cons_self ..)
    have hb := h b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    generalize hV1 : evalProg w vs [.mul a.2 b.1, .add a.1 vs.length, .mul a.2 b.2] = V1
    have hV1' : V1 = vs ++ [vs.getD a.2 0 * vs.getD b.1 0, vs.getD a.1 0 + vs.getD a.2 0 * vs.getD b.1 0,
        vs.getD a.2 0 * vs.getD b.2 0] := by
      have r1 : ∀ (t : List (Fin q)) i, i < vs.length → (vs ++ t).getD i 0 = vs.getD i 0 := fun t i hi => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [← hV1]
      simp only [evalProg, evalOp]
      generalize vs.getD a.2 0 * vs.getD b.1 0 = y1
      rw [r1 _ _ ha.1, getD_snoc]
      generalize vs.getD a.1 0 + y1 = y2
      have r2 : ∀ (t t' : List (Fin q)) i, i < vs.length → (vs ++ t ++ t').getD i 0 = vs.getD i 0 :=
        fun t t' i hi => by rw [List.append_assoc]; exact r1 _ _ hi
      rw [r2 _ _ _ ha.2, r2 _ _ _ hb.2]
      simp
    have l1 : V1.length = vs.length + 3 := by rw [hV1']; simp
    have keep : ∀ i, i < vs.length → V1.getD i 0 = vs.getD i 0 := fun i hi => by
      rw [hV1']; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have ih := levelOps_eval w l V1 (fun pr hpr => by
      have := h pr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpr)); omega)
    rw [l1] at ih
    obtain ⟨i1, i2⟩ := ih
    have he : evalProg w vs (levelOps (a :: b :: l) vs.length).1 = evalProg w V1 (levelOps l (vs.length + 3)).1 := by
      rw [← hV1, ← evalProg_append]; rfl
    have hp : (levelOps (a :: b :: l) vs.length).2 = (vs.length + 1, vs.length + 2) :: (levelOps l (vs.length + 3)).2 :=
      rfl
    rw [he, hp]
    generalize hF : evalProg w V1 (levelOps l (vs.length + 3)).1 = F at i1 i2
    have lF : vs.length + 3 ≤ F.length := by rw [← hF, evalProg_length, l1]; omega
    have kF : ∀ i, i < vs.length + 3 → F.getD i 0 = V1.getD i 0 := fun i hi => by
      rw [← hF]; exact evalProg_getD_lt w _ _ _ (by omega)
    refine ⟨?_, ?_⟩
    · intro pr hpr
      rcases List.mem_cons.1 hpr with rfl | h'
      · constructor <;> simp <;> omega
      · exact i1 pr h'
    · have hrest : rdPairs V1 l = rdPairs vs l := List.map_congr_left fun pr hpr => by
        have := h pr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpr))
        rw [keep _ this.1, keep _ this.2]
      simp only [rdPairs, List.map_cons, pairUp] at i2 ⊢
      rw [i2, ← rdPairs, ← rdPairs, hrest, kF _ (by omega), kF _ (by omega), hV1']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _),
        List.getElem?_append_right (Nat.le_succ_of_le (Nat.le_succ _))]
      simp [comb, show vs.length + 1 + 1 - vs.length = 2 by omega, show vs.length + 1 - vs.length = 1 by omega]

/-- `k` levels of combining instructions. -/
def treeOps : Nat → List (Nat × Nat) → Nat → List FOp × List (Nat × Nat)
  | 0, l, _ => ([], l)
  | k + 1, l, m =>
    let r := levelOps l m
    let t := treeOps k r.2 (m + r.1.length)
    (r.1 ++ t.1, t.2)

theorem treeOps_eval (w : Nat → BitVec 64) : ∀ (k : Nat) (l : List (Nat × Nat)) (vs : List (Fin q)),
    (∀ pr ∈ l, pr.1 < vs.length ∧ pr.2 < vs.length) →
    rdPairs (evalProg w vs (treeOps k l vs.length).1) (treeOps k l vs.length).2 = iter k (rdPairs vs l)
  | 0, l, vs, _ => by simp [treeOps, evalProg, iter]
  | k + 1, l, vs, h => by
    obtain ⟨i1, i2⟩ := levelOps_eval w l vs h
    generalize hV : evalProg w vs (levelOps l vs.length).1 = V at i1 i2
    have lV : V.length = vs.length + (levelOps l vs.length).1.length := by rw [← hV, evalProg_length]
    have ih := treeOps_eval w k (levelOps l vs.length).2 V i1
    rw [lV] at ih
    simp only [treeOps, iter, evalProg_append, hV, ih, i2]

/-! ## The gadget -/

/-- Registers `0 .. n - 1` are the bits; `n`, `n + 1` hold `0`, `1`; then the leaves and `k`
levels. Returns the instructions and the root's `lt` register. -/
def cmpProg (n k c : Nat) : List FOp × Nat :=
  let L := leafOps n (n + 1) c (List.range n) (n + 2)
  let T := treeOps k L.2 (n + 2 + n)
  ([.const 0, .const 1] ++ L.1 ++ T.1, (T.2.headD (0, 0)).1)

/-- **`bitsVal bits < c`**, for at most `2^k` committed bits, computed in the circuit's layers:
the root of the comparison tree equals slot `0`, the one. -/
def cmpGadget (bits : List Nat) (k c : Nat) : Gadget q :=
  .prog bits (cmpProg bits.length k c).1 [((cmpProg bits.length k c).2, 0)] []

omit [NeZero q] in
theorem natVal_map (input : Nat → Fin q) : ∀ bits : List Nat, natVal (bits.map input) = bitsVal input bits
  | [] => rfl
  | s :: ss => by simp only [List.map_cons, natVal, bitsVal, natVal_map input ss]

/-- **Soundness of the comparison gadget.** If the slots `bits`, at least one and at most `2^k`,
hold bits, `c < 2^|bits|`, slot `0` is one and the gadget holds, then the integer of the bits is
below `c`. -/
theorem cmp_sound {bit : Nat → Nat → Nat} {input : Nat → Fin q} {bits : List Nat} {k c : Nat}
    (hq : 2 ≤ q) (hpos : 0 < bits.length) (hlen : bits.length ≤ 2 ^ k) (hc : c < 2 ^ bits.length)
    (h0 : input 0 = 1)
    (hb : Bits input bits) (hsel : SelBool bit input (cmpProg bits.length k c).1)
    (h : (cmpGadget bits k c).Sem bit input) : bitsVal input bits < c := by
  have e := (h hsel).1 _ (List.mem_singleton_self _)
  simp only [h0] at e
  generalize hn : bits.length = n at hpos hlen hc e
  -- the constants
  generalize hV : bits.map input = V
  have lV : V.length = n := by rw [← hV, List.length_map, hn]
  have hV2 : evalProg (wOf bit input) V [.const 0, .const 1] = V ++ [0, 1] := by
    simp only [evalProg, evalOp, List.append_assoc, List.cons_append, List.nil_append]; rfl
  generalize hW : V ++ [(0 : Fin q), 1] = W at hV2
  have lW : W.length = n + 2 := by rw [← hW]; simp [lV]
  have wz : W.getD n 0 = 0 := by rw [← hW, ← lV]; simp [List.getD_eq_getElem?_getD]
  have wo : W.getD (n + 1) 0 = 1 := by rw [← hW, ← lV]; simp [List.getD_eq_getElem?_getD]
  have wb : ∀ i, i < n → W.getD i 0 = V.getD i 0 := fun i hi => by
    rw [← hW]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < V.length by omega)]
  -- the leaves
  obtain ⟨l1, l2, l3⟩ := leafOps_eval (wOf bit input) n (n + 1) c (List.range n) W (by omega) (by omega) wz wo
    (fun b hb => by simp at hb; omega)
  rw [lW] at l1 l2 l3
  generalize hX : evalProg (wOf bit input) W (leafOps n (n + 1) c (List.range n) (n + 2)).1 = X at l1 l3
  have hmap : (List.range n).map (fun b => W.getD b 0) = V := by
    apply List.ext_getElem (by simp [lV])
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, wb i h1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < V.length by omega)]
  rw [hmap] at l3
  -- the tree
  have t := treeOps_eval (wOf bit input) k (leafOps n (n + 1) c (List.range n) (n + 2)).2 X
    (fun pr hpr => by rw [l1]; have := l2 pr hpr; omega)
  rw [l1, l3, List.length_range] at t
  generalize hT : treeOps k (leafOps n (n + 1) c (List.range n) (n + 2)).2 (n + 2 + n) = T at t
  have hlv : (leaves c V).length = n := by
    have : ∀ (c : Nat) (xs : List (Fin q)), (leaves c xs).length = xs.length := by
      intro c xs; induction xs generalizing c with
      | nil => rfl
      | cons x xs ih => simp [leaves, ih]
    rw [this, lV]
  have h1 := iter_length k _ (by rw [hlv]; exact hpos) (by rw [hlv]; exact hlen)
  rw [← t] at h1
  simp only [rdPairs, List.length_map] at h1
  match hT2 : T.2, h1 with
  | [pr], _ =>
    have hprod := prodC_iter k (leaves c V)
    rw [← t, hT2] at hprod
    simp only [rdPairs, List.map_cons, List.map_nil, prodC, comb_unit_right] at hprod
    rw [prodC_leaves hq V c (fun x hx => by
        rw [← hV] at hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact hb s hs) (by rw [lV]; exact hc),
      ← hV, natVal_map] at hprod
    have hroot : (evalProg (wOf bit input) (bits.map input) (cmpProg n k c).1).getD (cmpProg n k c).2 0 =
        (evalProg (wOf bit input) X T.1).getD pr.1 0 := by
      simp only [cmpProg, hT, hT2, List.headD, evalProg_append, hV, hV2, hX]
    rw [hroot] at e
    have := congrArg Prod.fst hprod
    simp only at this
    rw [e] at this
    rcases Nat.lt_or_ge (bitsVal input bits) c with hlt | hge
    · exact hlt
    exfalso
    rw [if_neg (by omega)] at this
    have h10 := congrArg Fin.val this
    rw [show (1 : Fin q) = Fin.ofNat q 1 from rfl, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h10
    simp at h10

end Dsig.Sidecar.LtTree
