import Dsig.Emit.GuardrailDescriptor
import Dsig.Ir.ValidateFast
import Dsig.Ir.IntReflect
import Dsig.Tactics

/-! # What a row of the permutation table computes

`perm_row_poseidon`: on a table with `permColumns` whose S-box gates hold, the output expressions of a
row are the permutation of its 12 rate inputs (`poseidonHash`, and on residues `permuteNat`:
`poseidonHash_eq_permuteNat`).
-/

namespace Dsig.Emit.Guardrail.Sound

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.Guardrail
open CommRingOps (mul)

set_option autoImplicit false

/-- Four field limbs: a slashing secret, a digest, or a limbwise tag. -/
structure Limbs4 where
  l0 : Fp61
  l1 : Fp61
  l2 : Fp61
  l3 : Fp61
  deriving DecidableEq, Repr

/-- Twelve rate inputs to four limbs. -/
abbrev Hash := List Fp61 → Limbs4

theorem ofNat_val_self (x : Fp61) : Fp61.ofNat x.val = x := Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem ofNat_mul (x y : Nat) : Fp61.ofNat (x * y) = mul (Fp61.ofNat x) (Fp61.ofNat y) := by
  apply Fp61.ext
  change (x * y) % p61 = ((x % p61) * (y % p61)) % p61
  exact Nat.mul_mod x y p61

/-- Width-16 `Poseidon2` carrier over `Fp61`. -/
def fp61PermOps : PermOps Fp61 where
  zero := Fp61.zero
  add := Fp61.add
  scale c a := Fp61.mul (Fp61.ofNat c) a
  addConst a c := Fp61.add a (Fp61.ofNat c)
  sbox _ x := Fp61.mul (Fp61.mul x x) x

/-- Width-16 `Poseidon2` sponge compression over `Fp61`: 12 rate inputs, 4 zero capacity inputs,
truncated to the first 4 output limbs. -/
def poseidonHash : Hash := fun xs =>
  let out := permute fp61PermOps
    ((List.range 16).map fun i => if i < 12 then xs.getD i Fp61.zero else Fp61.zero)
  ⟨out.getD 0 Fp61.zero, out.getD 1 Fp61.zero, out.getD 2 Fp61.zero, out.getD 3 Fp61.zero⟩

/-- Four limbs viewed as a 4-element list. -/
def limbsToList (x : Limbs4) : List Fp61 := [x.l0, x.l1, x.l2, x.l3]

/-- Homomorphism of the affine operations of `PermOps` (`zero`, `add`, `scale`, `addConst`). -/
structure PermLinHom {α β : Type} (O₁ : PermOps α) (O₂ : PermOps β) (φ : α → β) : Prop where
  zero : φ O₁.zero = O₂.zero
  add : ∀ a b, φ (O₁.add a b) = O₂.add (φ a) (φ b)
  scale : ∀ c a, φ (O₁.scale c a) = O₂.scale c (φ a)
  addConst : ∀ a c, φ (O₁.addConst a c) = O₂.addConst (φ a) c

section PermHom
variable {α β : Type} {O₁ : PermOps α} {O₂ : PermOps β} {φ : α → β}

theorem PermLinHom.at_map (h : PermLinHom O₁ O₂ φ) :
    ∀ (s : List α) (i : Nat), at_ O₂ (s.map φ) i = φ (at_ O₁ s i)
  | [], _ => by simp [at_, h.zero]
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => h.at_map xs i

theorem PermLinHom.foldl_add_map (h : PermLinHom O₁ O₂ φ) :
    ∀ (s : List α) (acc : α), φ (s.foldl O₁.add acc) = (s.map φ).foldl O₂.add (φ acc)
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons]
    rw [h.foldl_add_map xs (O₁.add acc x), h.add]

theorem PermLinHom.mds4_map (h : PermLinHom O₁ O₂ φ) (x0 x1 x2 x3 : α) :
    (mds4 O₁ x0 x1 x2 x3).map φ = mds4 O₂ (φ x0) (φ x1) (φ x2) (φ x3) := by
  simp [mds4, h.add, h.scale]

theorem PermLinHom.matExternal_map (h : PermLinHom O₁ O₂ φ) (s : List α) :
    (matExternal O₁ s).map φ = matExternal O₂ (s.map φ) := by
  have hblocks :
      ((List.range 4).flatMap (fun b =>
        mds4 O₁ (at_ O₁ s (4 * b)) (at_ O₁ s (4 * b + 1))
          (at_ O₁ s (4 * b + 2)) (at_ O₁ s (4 * b + 3)))).map φ =
      (List.range 4).flatMap (fun b =>
        mds4 O₂ (at_ O₂ (s.map φ) (4 * b)) (at_ O₂ (s.map φ) (4 * b + 1))
          (at_ O₂ (s.map φ) (4 * b + 2)) (at_ O₂ (s.map φ) (4 * b + 3))) := by
    rw [List.map_flatMap]
    congr 1
    funext b
    rw [h.mds4_map, h.at_map, h.at_map, h.at_map, h.at_map]
  have hsums : ∀ b₁ : List α,
      ((List.range 4).map (fun j =>
        O₁.add (O₁.add (at_ O₁ b₁ j) (at_ O₁ b₁ (4 + j)))
          (O₁.add (at_ O₁ b₁ (8 + j)) (at_ O₁ b₁ (12 + j))))).map φ =
      (List.range 4).map (fun j =>
        O₂.add (O₂.add (at_ O₂ (b₁.map φ) j) (at_ O₂ (b₁.map φ) (4 + j)))
          (O₂.add (at_ O₂ (b₁.map φ) (8 + j)) (at_ O₂ (b₁.map φ) (12 + j)))) := by
    intro b₁
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    simp [h.add, h.at_map]
  have hfin : ∀ b₁ s₁ : List α,
      ((List.range 16).map (fun i => O₁.add (at_ O₁ b₁ i) (at_ O₁ s₁ (i % 4)))).map φ =
      (List.range 16).map (fun i =>
        O₂.add (at_ O₂ (b₁.map φ) i) (at_ O₂ (s₁.map φ) (i % 4))) := by
    intro b₁ s₁
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [h.add, h.at_map]
  unfold matExternal
  dsimp only
  rw [hfin, hsums, hblocks]

theorem PermLinHom.matInternal_map (h : PermLinHom O₁ O₂ φ) (s : List α) :
    (matInternal O₁ s).map φ = matInternal O₂ (s.map φ) := by
  unfold matInternal
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def]
  split
  · rw [h.add, h.foldl_add_map, h.zero, h.scale, h.at_map]
  · rw [h.add, h.foldl_add_map, h.zero, h.scale, h.at_map]

theorem PermLinHom.permute_map (h : PermLinHom O₁ O₂ φ)
    (hsbox : ∀ tag x, φ (O₁.sbox tag x) = O₂.sbox tag (φ x)) (s : List α) :
    (permute O₁ s).map φ = permute O₂ (s.map φ) := by
  have hfull : ∀ (tag : String) (rc : Nat → Nat → Nat) (rs : List Nat) (st : List α),
      (rs.foldl (fullRound O₁ tag rc) st).map φ =
        rs.foldl (fullRound O₂ tag rc) (st.map φ) := by
    intro tag rc rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      unfold fullRound
      rw [h.matExternal_map, List.map_map]
      apply congrArg (matExternal O₂)
      apply List.map_congr_left
      intro i _
      simp [hsbox, h.addConst, h.at_map]
  have hpart : ∀ (rs : List Nat) (st : List α),
      (rs.foldl (partialRound O₁) st).map φ =
        rs.foldl (partialRound O₂) (st.map φ) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      unfold partialRound
      rw [h.matInternal_map, List.map_map]
      apply congrArg (matInternal O₂)
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      split
      · rw [hsbox, h.addConst, h.at_map]
      · rw [h.at_map]
  unfold permute
  rw [hfull, hpart, hfull, h.matExternal_map]

end PermHom

theorem permute_length {α : Type} (O : PermOps α) (s : List α) : (permute O s).length = 16 := by
  have hmat : ∀ xs : List α, (matExternal O xs).length = 16 := fun xs => by simp [matExternal]
  unfold permute fullHalf
  change (fullRound O "g" rcExtTerm _ 3).length = 16
  exact hmat _

theorem fp61_val_hom : PermLinHom fp61PermOps natOps Fp61.val where
  zero := rfl
  add _ _ := rfl
  scale c a := Nat.mod_mul_mod c a.val p61
  addConst a c := Nat.add_mod_mod a.val c p61

/-- `permute` over `Fp61` computes the exact residues of `permuteNat`. -/
theorem permute_fp61_val (s : List Fp61) :
    (permute fp61PermOps s).map Fp61.val = permuteNat (s.map Fp61.val) :=
  fp61_val_hom.permute_map (fun _ _ => rfl) s

theorem map_ofNat_val : ∀ xs : List Fp61, (xs.map Fp61.val).map Fp61.ofNat = xs
  | [] => rfl
  | x :: xs => by simp [ofNat_val_self, map_ofNat_val xs]

theorem map_val_ofNat_lt : ∀ (ns : List Nat), (∀ n ∈ ns, n < p61) →
    (ns.map Fp61.ofNat).map Fp61.val = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [List.map_cons]
    rw [show (Fp61.ofNat n).val = n from Nat.mod_eq_of_lt (h n List.mem_cons_self),
      map_val_ofNat_lt ns (fun m hm => h m (List.mem_cons_of_mem _ hm))]

/-- Compatibility of `fp61PermOps` with `permuteNat` on canonical residues `< p61`. -/
theorem permute_fp61_eq_permuteNat (ns : List Nat) (h : ∀ n ∈ ns, n < p61) :
    permute fp61PermOps (ns.map Fp61.ofNat) = (permuteNat ns).map Fp61.ofNat := by
  calc
    permute fp61PermOps (ns.map Fp61.ofNat) =
        ((permute fp61PermOps (ns.map Fp61.ofNat)).map Fp61.val).map Fp61.ofNat :=
      (map_ofNat_val _).symm
    _ = (permuteNat ns).map Fp61.ofNat := by
      rw [permute_fp61_val, map_val_ofNat_lt ns h]

/-- Compatibility of `poseidonHash` with `permuteNat` on inputs `< p61`. -/
theorem poseidonHash_eq_permuteNat (ns : List Nat) (h : ∀ n ∈ ns, n < p61) :
    poseidonHash (ns.map Fp61.ofNat) =
      let out := permuteNat ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0)
      ⟨Fp61.ofNat (out.getD 0 0), Fp61.ofNat (out.getD 1 0),
       Fp61.ofNat (out.getD 2 0), Fp61.ofNat (out.getD 3 0)⟩ := by
  unfold poseidonHash
  have hget : ∀ i : Nat, (ns.map Fp61.ofNat).getD i Fp61.zero = Fp61.ofNat (ns.getD i 0) := by
    intro i
    by_cases hi : i < ns.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    · have hge : ns.length ≤ i := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [hge]), List.getElem?_eq_none hge]; rfl
  have hins : ((List.range 16).map fun i =>
      if i < 12 then (ns.map Fp61.ofNat).getD i Fp61.zero else Fp61.zero) =
      ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0).map Fp61.ofNat := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split
    · exact hget i
    · rfl
  have hlt16 : ∀ x ∈ ((List.range 16).map fun i => if i < 12 then ns.getD i 0 else 0), x < p61 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    split
    · by_cases hi : i < ns.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact h ns[i] (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        decide
    · decide
  rw [hins, permute_fp61_eq_permuteNat _ hlt16]
  have hgetOut : ∀ (ys : List Nat) (k : Nat),
      (ys.map Fp61.ofNat).getD k Fp61.zero = Fp61.ofNat (ys.getD k 0) := by
    intro ys k
    by_cases hk : k < ys.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
  simp only [hgetOut]

/-- Field evaluation of an affine form `Lin`. -/
def evalLin (envF : String → Fp61) (l : Lin) : Fp61 :=
  Fp61.ofNat (l.eval fun n => (envF n).val)

def termsVal (envF : String → Fp61) : List (String × Nat) → Fp61
  | [] => Fp61.zero
  | (m, d) :: rest => Fp61.add (Fp61.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest)

theorem ofNat_mod_p61 (x : Nat) : Fp61.ofNat (x % p61) = Fp61.ofNat x :=
  Fp61.ext (Nat.mod_mod x p61)

theorem foldl_eval_eq (envF : String → Fp61) :
    ∀ (ts : List (String × Nat)) (init : Nat),
      Fp61.ofNat (ts.foldl (fun acc t => (acc + t.2 * (envF t.1).val) % p61) init) =
        Fp61.add (Fp61.ofNat init) (termsVal envF ts)
  | [], init => by
    show Fp61.ofNat init = CommRingOps.add (Fp61.ofNat init) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | (m, d) :: rest, init => by
    simp only [List.foldl_cons, termsVal]
    rw [foldl_eval_eq envF rest, ofNat_mod_p61, Fp61.ofNat_add, ofNat_mul, ofNat_val_self]
    exact LawfulCommRing.add_assoc (R := Fp61) (Fp61.ofNat init)
      (Fp61.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest)

theorem evalLin_eq (envF : String → Fp61) (l : Lin) :
    evalLin envF l = Fp61.add (Fp61.ofNat l.const) (termsVal envF l.terms) := by
  unfold evalLin Lin.eval
  rw [foldl_eval_eq, ofNat_mod_p61]

theorem termsVal_addTerm (envF : String → Fp61) (n : String) (c : Nat) :
    ∀ ts : List (String × Nat),
      termsVal envF (Lin.addTerm ts n c) =
        Fp61.add (termsVal envF ts) (Fp61.mul (Fp61.ofNat c) (envF n))
  | [] => by
    simp only [Lin.addTerm, termsVal, ofNat_mod_p61]
    change CommRingOps.add _ CommRingOps.zero = CommRingOps.add CommRingOps.zero _
    rw [LawfulCommRing.add_zero, LawfulCommRing.zero_add]
  | (m, d) :: rest => by
    simp only [Lin.addTerm]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, termsVal, ofNat_mod_p61, Fp61.ofNat_add_ring]
      change CommRingOps.add (CommRingOps.mul (CommRingOps.add (Fp61.ofNat d) (Fp61.ofNat c)) (envF m))
          (termsVal envF rest) =
        CommRingOps.add (CommRingOps.add (CommRingOps.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest))
          (CommRingOps.mul (Fp61.ofNat c) (envF m))
      rw [LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul (Fp61.ofNat c) (envF m)) (termsVal envF rest),
        ← LawfulCommRing.add_assoc]
    · simp only [hmn, ↓reduceIte, termsVal, termsVal_addTerm envF n c rest]
      exact (LawfulCommRing.add_assoc (R := Fp61) _ _ _).symm

theorem termsVal_foldl_addTerm (envF : String → Fp61) :
    ∀ (bs as : List (String × Nat)),
      termsVal envF (bs.foldl (fun ts t => Lin.addTerm ts t.1 t.2) as) =
        Fp61.add (termsVal envF as) (termsVal envF bs)
  | [], as => by
    show termsVal envF as = CommRingOps.add (termsVal envF as) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | (n, c) :: bs, as => by
    simp only [List.foldl_cons, termsVal]
    rw [termsVal_foldl_addTerm envF bs, termsVal_addTerm]
    exact LawfulCommRing.add_assoc (R := Fp61) _ _ _

theorem termsVal_scale (envF : String → Fp61) (c : Nat) :
    ∀ ts : List (String × Nat),
      termsVal envF (ts.map fun t => (t.1, (c * t.2) % p61)) =
        Fp61.mul (Fp61.ofNat c) (termsVal envF ts)
  | [] => by
    show CommRingOps.zero = CommRingOps.mul (Fp61.ofNat c) CommRingOps.zero
    rw [LawfulCommRing.mul_zero]
  | (m, d) :: rest => by
    simp only [List.map_cons, termsVal, ofNat_mod_p61, ofNat_mul, termsVal_scale envF c rest]
    change CommRingOps.add (CommRingOps.mul (CommRingOps.mul (Fp61.ofNat c) (Fp61.ofNat d)) (envF m))
        (CommRingOps.mul (Fp61.ofNat c) (termsVal envF rest)) =
      CommRingOps.mul (Fp61.ofNat c)
        (CommRingOps.add (CommRingOps.mul (Fp61.ofNat d) (envF m)) (termsVal envF rest))
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

theorem evalLin_hom (envF : String → Fp61) : PermLinHom linOps fp61PermOps (evalLin envF) where
  zero := rfl
  add a b := by
    show evalLin envF (Lin.add a b) = CommRingOps.add (evalLin envF a) (evalLin envF b)
    rw [evalLin_eq, evalLin_eq, evalLin_eq]
    unfold Lin.add
    simp only [ofNat_mod_p61, Fp61.ofNat_add_ring, termsVal_foldl_addTerm]
    exact LawfulCommRing.add_add_add_comm (R := Fp61) _ _ _ _
  scale c a := by
    show evalLin envF (Lin.scale c a) = CommRingOps.mul (Fp61.ofNat c) (evalLin envF a)
    rw [evalLin_eq, evalLin_eq]
    unfold Lin.scale
    simp only [ofNat_mod_p61, ofNat_mul, termsVal_scale]
    exact (LawfulCommRing.left_distrib (R := Fp61) _ _ _).symm
  addConst a c := by
    show evalLin envF (Lin.addConst a c) = CommRingOps.add (evalLin envF a) (Fp61.ofNat c)
    rw [evalLin_eq, evalLin_eq]
    unfold Lin.addConst
    simp only [ofNat_mod_p61, Fp61.ofNat_add_ring]
    change CommRingOps.add (CommRingOps.add (Fp61.ofNat a.const) (Fp61.ofNat c)) (termsVal envF a.terms) =
      CommRingOps.add (CommRingOps.add (Fp61.ofNat a.const) (termsVal envF a.terms)) (Fp61.ofNat c)
    rw [LawfulCommRing.add_assoc, LawfulCommRing.add_comm (Fp61.ofNat c) (termsVal envF a.terms),
      ← LawfulCommRing.add_assoc]

theorem evalLin_ofCol (envF : String → Fp61) (n : String) :
    evalLin envF (Lin.ofCol n) = envF n := by
  rw [evalLin_eq]
  simp only [Lin.ofCol, termsVal]
  change CommRingOps.add CommRingOps.zero
      (CommRingOps.add (CommRingOps.mul CommRingOps.one (envF n)) CommRingOps.zero) = envF n
  rw [LawfulCommRing.zero_add, LawfulCommRing.add_zero, LawfulCommRing.one_mul]

theorem evalEmitAdd_append (envF : String → Fp61) :
    ∀ xs ys : List EmitExpr,
      evalEmitAdd envF (xs ++ ys) = CommRingOps.add (evalEmitAdd envF xs) (evalEmitAdd envF ys)
  | [], ys => by simp only [List.nil_append, evalEmitAdd]; exact (LawfulCommRing.zero_add _).symm
  | x :: xs, ys => by
    simp only [List.cons_append, evalEmitAdd, evalEmitAdd_append envF xs ys]
    exact (LawfulCommRing.add_assoc _ _ _).symm

theorem evalEmitAdd_filter_terms (envF : String → Fp61) :
    ∀ ts : List (String × Nat),
      evalEmitAdd envF ((ts.filter fun t => t.2 ≠ 0).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]) =
        termsVal envF ts
  | [] => rfl
  | (m, d) :: rest => by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons_of_neg, Bool.false_eq_true,
        not_false_eq_true, termsVal, evalEmitAdd_filter_terms envF rest]
      change _ = CommRingOps.add (CommRingOps.mul CommRingOps.zero (envF m)) _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    · simp only [ne_eq, hd0, not_false_eq_true, decide_true, List.filter_cons_of_pos,
        List.map_cons, evalEmitAdd, termsVal, evalEmitAdd_filter_terms envF rest]
      congr 1
      by_cases hd1 : d = 1
      · subst hd1
        simp only [↓reduceIte, evalEmitExpr]
        exact (LawfulCommRing.one_mul (envF m)).symm
      · simp only [hd1, ↓reduceIte, evalEmitExpr, evalEmitMul]
        change CommRingOps.mul (Fp61.ofNat d) (CommRingOps.mul (envF m) CommRingOps.one) =
          CommRingOps.mul (Fp61.ofNat d) (envF m)
        rw [LawfulCommRing.mul_one]

/-- `evalEmitExpr` on `l.toExpr` agrees identically with `evalLin`. -/
theorem evalEmitExpr_toExpr (envF : String → Fp61) (l : Lin) :
    evalEmitExpr envF l.toExpr = evalLin envF l := by
  have hmatch : ∀ es : List EmitExpr,
      evalEmitExpr envF (match es with | [] => .const 0 | [e] => e | es => .add es) =
        evalEmitAdd envF es := by
    intro es
    cases es with
    | nil => rfl
    | cons e rest =>
      cases rest with
      | nil => exact (LawfulCommRing.add_zero (evalEmitExpr envF e)).symm
      | cons _ _ => rfl
  let ts0 := (l.terms.filter fun t => t.2 ≠ 0).map
    (fun t => if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1])
  let ts1 := if l.const = 0 then ts0 else ts0 ++ [EmitExpr.const l.const]
  have hexpr : evalEmitExpr envF l.toExpr = evalEmitAdd envF ts1 := hmatch ts1
  rw [hexpr, evalLin_eq]
  have hts : evalEmitAdd envF ts0 = termsVal envF l.terms := evalEmitAdd_filter_terms envF l.terms
  dsimp only [ts1]
  by_cases hc : l.const = 0
  · simp only [hc, ↓reduceIte, hts]
    exact (LawfulCommRing.zero_add _).symm
  · simp only [hc, ↓reduceIte, evalEmitAdd_append, hts, evalEmitAdd, evalEmitExpr]
    change CommRingOps.add (termsVal envF l.terms)
        (CommRingOps.add (Fp61.ofNat l.const) CommRingOps.zero) =
      CommRingOps.add (Fp61.ofNat l.const) (termsVal envF l.terms)
    rw [LawfulCommRing.add_zero, LawfulCommRing.add_comm]

def SboxEnvOk (envF : String → Fp61) (sched : List (String × Lin)) : Prop :=
  ∀ nx ∈ sched, envF nx.1 = fp61PermOps.sbox nx.1 (evalLin envF nx.2)

theorem sboxFullStep_spec (envF : String → Fp61) (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (acc : List Lin × List (String × Lin)),
      (∃ suf, (rs.foldl (sboxFullStep tag rc) acc).2 = acc.2 ++ suf) ∧
      (rs.foldl (sboxFullStep tag rc) acc).1 = rs.foldl (fullRound linOps tag rc) acc.1 ∧
      (SboxEnvOk envF (rs.foldl (sboxFullStep tag rc) acc).2 →
        ((rs.foldl (sboxFullStep tag rc) acc).1).map (evalLin envF) =
          rs.foldl (fullRound fp61PermOps tag rc) (acc.1.map (evalLin envF)))
  | [], acc => ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ => rfl⟩
  | r :: rs, acc => by
    simp only [List.foldl_cons]
    obtain ⟨⟨suf, hsuf⟩, hst1, hev⟩ := sboxFullStep_spec envF tag rc rs (sboxFullStep tag rc acc r)
    have hstep1 : (sboxFullStep tag rc acc r).1 = fullRound linOps tag rc acc.1 r := by
      unfold sboxFullStep fullRound linOps
      apply congrArg (matExternal _)
      rw [List.map_map]
      rfl
    refine ⟨⟨((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
        ((List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i)) ++ suf, ?_⟩,
      by rw [hst1, hstep1], fun hok => ?_⟩
    · rw [hsuf]; simp [sboxFullStep, List.append_assoc]
    · rw [hev hok]
      congr 1
      have hsub : SboxEnvOk envF
          (((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
            ((List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i))) := by
        intro nx hnx
        refine hok nx ?_
        rw [hsuf]
        exact List.mem_append_left _ (List.mem_append_right _ hnx)
      unfold sboxFullStep fullRound
      rw [(evalLin_hom envF).matExternal_map, List.map_map, List.map_map]
      apply congrArg (matExternal fp61PermOps)
      apply List.map_congr_left
      intro i hi
      have hi16 : i < 16 := List.mem_range.mp hi
      simp only [Function.comp_def, evalLin_ofCol]
      have hmem : (s!"{tag}{r}_{i}", Lin.addConst (acc.1.getD i Lin.zero) (rc r i)) ∈
          (((List.range 16).map fun j => s!"{tag}{r}_{j}").zip
            ((List.range 16).map fun j => Lin.addConst (acc.1.getD j Lin.zero) (rc r j))) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi16], by simp⟩
      rw [hsub _ hmem]
      show fp61PermOps.sbox _ (evalLin envF (linOps.addConst (at_ linOps acc.1 i) (rc r i))) = _
      rw [(evalLin_hom envF).addConst, (evalLin_hom envF).at_map]

theorem sboxPartialStep_spec (envF : String → Fp61) :
    ∀ (rs : List Nat) (acc : List Lin × List (String × Lin)),
      (∃ suf, (rs.foldl sboxPartialStep acc).2 = acc.2 ++ suf) ∧
      (rs.foldl sboxPartialStep acc).1 = rs.foldl (partialRound linOps) acc.1 ∧
      (SboxEnvOk envF (rs.foldl sboxPartialStep acc).2 →
        ((rs.foldl sboxPartialStep acc).1).map (evalLin envF) =
          rs.foldl (partialRound fp61PermOps) (acc.1.map (evalLin envF)))
  | [], acc => ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ => rfl⟩
  | r :: rs, acc => by
    simp only [List.foldl_cons]
    obtain ⟨⟨suf, hsuf⟩, hst1, hev⟩ := sboxPartialStep_spec envF rs (sboxPartialStep acc r)
    have hstep1 : (sboxPartialStep acc r).1 = partialRound linOps acc.1 r :=
      congrArg (matInternal linOps) rfl
    refine ⟨⟨[(s!"p{r}", Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r))] ++ suf, ?_⟩,
      by rw [hst1, hstep1], fun hok => ?_⟩
    · rw [hsuf]; simp [sboxPartialStep, List.append_assoc]
    · rw [hev hok]
      congr 1
      have h0 : envF s!"p{r}" =
          fp61PermOps.sbox s!"p{r}" (evalLin envF (Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r))) := by
        refine hok (s!"p{r}", Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r)) ?_
        rw [hsuf]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      unfold sboxPartialStep partialRound
      rw [(evalLin_hom envF).matInternal_map, List.map_map]
      apply congrArg (matInternal fp61PermOps)
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      split
      · rw [evalLin_ofCol, h0]
        show fp61PermOps.sbox _ (evalLin envF (linOps.addConst (at_ linOps acc.1 0) (rcInternal r))) = _
        rw [(evalLin_hom envF).addConst, (evalLin_hom envF).at_map]
      · exact ((evalLin_hom envF).at_map acc.1 i).symm

theorem ringPow_three_eq_sbox (tag : String) (y : Fp61) :
    ringPow y 3 = fp61PermOps.sbox tag y := by
  show CommRingOps.mul y (CommRingOps.mul y (CommRingOps.mul y CommRingOps.one)) =
    CommRingOps.mul (CommRingOps.mul y y) y
  rw [LawfulCommRing.mul_one, LawfulCommRing.mul_assoc]

theorem permute_linOps_eval (envF : String → Fp61) (hok : SboxEnvOk envF sboxSchedule) :
    (permute linOps symbolicInput).map (evalLin envF) =
      permute fp61PermOps (symbolicInput.map (evalLin envF)) := by
  obtain ⟨_, hst1, hev1⟩ := sboxFullStep_spec envF "f" rcExtInit (List.range fullHalf)
    (matExternal linOps symbolicInput, [])
  obtain ⟨⟨suf2, hsuf2⟩, hst2, hev2⟩ := sboxPartialStep_spec envF (List.range partialRounds)
    ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) (matExternal linOps symbolicInput, []))
  obtain ⟨⟨suf3, hsuf3⟩, hst3, hev3⟩ := sboxFullStep_spec envF "g" rcExtTerm (List.range fullHalf)
    ((List.range partialRounds).foldl sboxPartialStep
      ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) (matExternal linOps symbolicInput, [])))
  have hok3 : SboxEnvOk envF
      ((List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm)
        ((List.range partialRounds).foldl sboxPartialStep
          ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit)
            (matExternal linOps symbolicInput, [])))).2 := hok
  have hok2 := fun nx hnx => hok3 nx (by rw [hsuf3]; exact List.mem_append_left _ hnx)
  have hok1 := fun nx hnx => hok2 nx (by rw [hsuf2]; exact List.mem_append_left _ hnx)
  have hperm_eq : permute linOps symbolicInput =
      ((List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm)
        ((List.range partialRounds).foldl sboxPartialStep
          ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit)
            (matExternal linOps symbolicInput, [])))).1 := by
    rw [hst3, hst2, hst1]; rfl
  rw [hperm_eq, hev3 hok3, hev2 hok2, hev1 hok1]
  dsimp only
  rw [(evalLin_hom envF).matExternal_map]
  rfl

theorem outputExprs_eval_of_sboxEnvOk (envF : String → Fp61) (hok : SboxEnvOk envF sboxSchedule) :
    evalEmitTuple envF outputExprs =
      limbsToList (poseidonHash ((List.range 12).map fun i => envF s!"in_{i}")) := by
  have hsym : symbolicInput.map (evalLin envF) =
      (List.range 16).map fun i =>
        if i < 12 then ((List.range 12).map fun j => envF s!"in_{j}").getD i Fp61.zero else Fp61.zero := by
    unfold symbolicInput poseidonRate inputName
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    split
    · rename_i hi12
      rw [evalLin_ofCol, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi12, Option.map_some, Option.getD_some]
    · rfl
  unfold evalEmitTuple outputExprs outputForms poseidonHash limbsToList
  rw [List.map_map]
  have hto : (evalEmitExpr envF ∘ Lin.toExpr) = evalLin envF := funext (evalEmitExpr_toExpr envF)
  rw [hto, List.map_take, permute_linOps_eval envF hok, hsym]
  generalize hOut : permute fp61PermOps
    ((List.range 16).map fun i =>
      if i < 12 then ((List.range 12).map fun j => envF s!"in_{j}").getD i Fp61.zero else Fp61.zero) = out
  have hlen : out.length = 16 := by rw [← hOut]; exact permute_length _ _
  rcases out with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  rfl

theorem find?_append_none {α : Type} {p : α → Bool} {xs ys : List α}
    (h : xs.find? p = none) : (xs ++ ys).find? p = ys.find? p := by
  rw [List.find?_append, h]; rfl

theorem find?_append_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

theorem permColumns_find_idx (logRows ioRows depth : Nat) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == "idx") =
      some (.preprocessedIndex "idx") := rfl

theorem permColumns_find_sel_io (logRows ioRows depth : Nat) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == "sel_io") =
      some (rangeSelector "sel_io" logRows 0 ioRows) := rfl

theorem find?_name_eq_none {c : String} {colsL : List EmitColumn}
    (h : (colsL.map EmitColumn.name).all (fun n => !(n == c)) = true) :
    colsL.find? (fun x => x.name == c) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have hn := List.all_eq_true.mp h x.name (List.mem_map_of_mem hx)
  simpa using hn

theorem permColumns_find_in (logRows ioRows depth : Nat) {i : Nat} (hi : i < 12) :
    (permColumns logRows ioRows depth).find? (fun c => c.name == s!"in_{i}") =
      some (.committed s!"in_{i}") := by
  unfold permColumns
  have hpfx : ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
      (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).find?
      (fun c => c.name == s!"in_{i}") = none := by
    apply find?_name_eq_none
    have hnames : (([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])).map
        EmitColumn.name) =
        if depth = 0 then ["idx", "sel_io"] else ["idx", "sel_io", "is_merkle"] := by
      by_cases hd : depth = 0 <;> simp [hd, rangeSelector, EmitColumn.name]
    rw [hnames]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hd : depth = 0 <;> simp only [hd, ↓reduceIte] <;> decide
  have hin : ((names "in" poseidonRate).map EmitColumn.committed).find?
      (fun c => c.name == s!"in_{i}") = some (.committed s!"in_{i}") := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [List.append_assoc] at hpfx ⊢
  rw [show [EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
      ((if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1))) =
      ([EmitColumn.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
        (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)])) ++
        ((names "in" poseidonRate).map EmitColumn.committed ++
          ((if depth = 0 then []
            else (names "cur" digestLimbs ++ (names "sib" digestLimbs ++ ["dir"])).map EmitColumn.committed) ++
            sboxSchedule.map fun nx => EmitColumn.committed nx.1)) by simp]
  rw [find?_append_none hpfx, find?_append_some hin]

theorem evalEmitColAt_perm_in {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth)
    (r : Nat) {i : Nat} (hi : i < 12) :
    evalEmitColAt (d := d) pub w permT r s!"in_{i}" = w permT.name s!"in_{i}" r := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_in logRows ioRows depth hi]

theorem evalEmitColAt_perm_idx {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth) (r : Nat) :
    evalEmitColAt (d := d) pub w permT r "idx" = Fp61.ofNat r := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_idx]

theorem evalEmitColAt_perm_sel_io {d : CanonicalDescriptor} (pub w : TableAssignment)
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hcols : permT.columns = permColumns logRows ioRows depth)
    {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitColAt (d := d) pub w permT r "sel_io" =
      Fp61.ofNat (if r < ioRows then 1 else 0) := by
  unfold evalEmitColAt
  rw [hcols, permColumns_find_sel_io]
  simp [rangeSelector, List.getElem?_map, List.getElem?_range hr]

/-- **Poseidon2 `perm` table soundness.** On any table `"perm"` with `permColumns logRows ioRows depth`
whose `sboxGates "perm"` hold, on every row `r < 2 ^ logRows`, the 4 `outputExprs` evaluate to
`poseidonHash` of row `r`'s 12 `in_0 .. in_11` committed columns. -/
theorem perm_row_poseidon {d : CanonicalDescriptor} {pub w : TableAssignment}
    {permT : EmitTable} {logRows ioRows depth : Nat}
    (hfind : d.tables.find? (fun t => t.name == "perm") = some permT)
    (hname : permT.name = "perm") (hlog : permT.logRows = logRows)
    (hcols : permT.columns = permColumns logRows ioRows depth)
    (hsbox : ∀ g ∈ sboxGates "perm", polyGateSat d pub w g = true)
    {r : Nat} (hr : r < 2 ^ logRows) :
    evalEmitTuple (evalEmitColAt (d := d) pub w permT r) outputExprs =
      limbsToList (poseidonHash ((List.range 12).map fun i => w "perm" s!"in_{i}" r)) := by
  have hrShift : r < 1 <<< permT.logRows := by
    rw [hlog, Nat.shiftLeft_eq, Nat.one_mul]; exact hr
  let envF := evalEmitColAt (d := d) pub w permT r
  have hok : SboxEnvOk envF sboxSchedule := by
    intro nx hnx
    have hg : { name := s!"sbox_{nx.1}", table := "perm", expr := .sub (.col nx.1) (.pow nx.2.toExpr 3) } ∈
        sboxGates "perm" := List.mem_map.mpr ⟨nx, hnx, rfl⟩
    have hsat := hsbox _ hg
    unfold polyGateSat at hsat
    rw [hfind] at hsat
    have hrow : evalEmitExpr envF (.sub (.col nx.1) (.pow nx.2.toExpr 3)) = Fp61.ofNat 0 :=
      eq_of_beq (List.all_eq_true.mp hsat r (List.mem_range.mpr hrShift))
    simp only [evalEmitExpr, evalEmitExpr_toExpr] at hrow
    rw [LawfulCommRing.eq_of_sub_eq_zero hrow, ringPow_three_eq_sbox]
  rw [outputExprs_eval_of_sboxEnvOk envF hok]
  congr 2
  apply List.map_congr_left
  intro i hi
  dsimp only [envF]
  rw [evalEmitColAt_perm_in (d := d) pub w hcols r (List.mem_range.mp hi), hname]

theorem append12_inj {a₁ a₂ b₁ b₂ : List Fp61} (h₁ : a₁.length = 12) (h₂ : a₂.length = 12)
    (h : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : (a₁ ++ b₁).take 12 = (a₂ ++ b₂).take 12 := by rw [h]
  rw [List.take_left' h₁, List.take_left' h₂] at ha
  subst ha
  exact ⟨rfl, List.append_cancel_left h⟩

theorem evalEmitTuple_append (e : String → Fp61) (xs ys : List EmitExpr) :
    evalEmitTuple e (xs ++ ys) = evalEmitTuple e xs ++ evalEmitTuple e ys :=
  List.map_append

end Dsig.Emit.Guardrail.Sound
