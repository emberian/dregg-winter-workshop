import Dsig.DarkCoord.ClearingR1csEmit
import Dsig.Emit.GuardrailDescriptor

/-! # `Dsig.DarkCoord.R1csBuilder` — an R1CS tape builder, Poseidon2 rows and the seal

A tape builder `TB` over the `R1csTape` format of `Dsig.DarkCoord.ClearingR1csEmit` (the format
`crates/dsig-dark-coord/src/proof.rs` proves over), and on top of it the width-16 `Poseidon2`
permutation as rows: every S-box `y = x³` is two multiplication rows `x · x = sq`, `sq · x = y`,
and the linear layers are folded into the affine forms. The linear layers and round structure are
not restated: the generator calls `Guardrail.matExternal` / `Guardrail.matInternal` (the same
definitions `Guardrail.permute` is made of) at the carrier `R1csLin`.

Proved here:
* `permuteR_sound`: if every row of the builder holds, the 16 output forms evaluate to
  `Guardrail.permuteNat` of the 16 input values.
* `sealR_sound`: the seal (header permutation, sponge absorption of the body in chunks of 12,
  six output limbs equal to the digest forms) forces the digest values to the first six lanes of
  `sealStateNat` of the header, body length and body values. `sealWordsR` / `sealWordsNat` are the
  same over `(lo, hi)` word limbs with the body length counted in words, as
  `poseidon2::hash_u64s` does; `sealWordsR_digest` states it for a six-limb digest.
  `sealWordsNat` is bound to `hash_u64s` by known answers
  (`tape_loader::tests::emitted_circuits_are_pinned_and_seal_matches_lean`).
* falsifiers in `falsifier_permuteR_rejects_wrong_output`, `falsifier_permuteR_rejects_wrong_sbox`. The seal's
  falsifiers are on the Rust side, where a concrete seal is cheap: the known answers above and a
  forged public digest that the loaded balance circuit rejects
  (`dark_dispatch::tests::balance_rejects_a_port_digest_its_opening_does_not_seal_to`).

Soundness only reads the rows; the multiplication steps (`muls`) and depths are the witness
completion schedule and carry no soundness weight.
-/

namespace Dsig.DarkCoord.R1csBuilder

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Affine forms with merged terms -/

/-- Add `c · w_i` to a term list, merging into an existing entry for wire `i`. -/
def insertTerm : List (Nat × Fp61) → Nat → Fp61 → List (Nat × Fp61)
  | [], i, c => [(i, c)]
  | (j, d) :: rest, i, c =>
    if j = i then (j, CommRingOps.add d c) :: rest else (j, d) :: insertTerm rest i c

theorem evalR1csTerms_insertTerm (w : Nat → Fp61) :
    ∀ (ts : List (Nat × Fp61)) (i : Nat) (c : Fp61),
      evalR1csTerms w (insertTerm ts i c) =
        CommRingOps.add (evalR1csTerms w ts) (CommRingOps.mul c (w i))
  | [], i, c => by
    simp only [insertTerm, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero,
      LawfulCommRing.zero_add]
  | (j, d) :: rest, i, c => by
    unfold insertTerm
    split
    · rename_i hji
      subst hji
      simp only [evalR1csTerms]
      rw [LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul c (w j)), ← LawfulCommRing.add_assoc]
    · simp only [evalR1csTerms, evalR1csTerms_insertTerm w rest i c, LawfulCommRing.add_assoc]

theorem evalR1csTerms_foldInsert (w : Nat → Fp61) :
    ∀ (ys xs : List (Nat × Fp61)),
      evalR1csTerms w (ys.foldl (fun ts t => insertTerm ts t.1 t.2) xs) =
        CommRingOps.add (evalR1csTerms w xs) (evalR1csTerms w ys)
  | [], xs => by
    simp only [List.foldl, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero]
  | (i, c) :: ys, xs => by
    simp only [List.foldl, evalR1csTerms_foldInsert w ys, evalR1csTerms_insertTerm, evalR1csTerms,
      LawfulCommRing.add_assoc]

/-- Sum of two forms, terms merged by wire. -/
def linAdd (x y : R1csLin) : R1csLin :=
  ⟨CommRingOps.add x.c0 y.c0, y.terms.foldl (fun ts t => insertTerm ts t.1 t.2) x.terms⟩

/-- `k · x`. -/
def linScale (k : Fp61) (x : R1csLin) : R1csLin :=
  ⟨CommRingOps.mul k x.c0, x.terms.map fun t => (t.1, CommRingOps.mul k t.2)⟩

/-- `x + k`. -/
def linAddConst (x : R1csLin) (k : Fp61) : R1csLin :=
  ⟨CommRingOps.add x.c0 k, x.terms⟩

/-- `x - y`, terms merged. -/
def linSub (x y : R1csLin) : R1csLin :=
  linAdd x (linScale (CommRingOps.neg CommRingOps.one) y)

theorem evalR1csLin_linAdd (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linAdd x y) w = CommRingOps.add (evalR1csLin x w) (evalR1csLin y w) := by
  simp only [linAdd, evalR1csLin, evalR1csTerms_foldInsert]
  exact LawfulCommRing.add_add_add_comm _ _ _ _

theorem evalR1csTerms_scale (w : Nat → Fp61) (k : Fp61) :
    ∀ ts : List (Nat × Fp61),
      evalR1csTerms w (ts.map fun t => (t.1, CommRingOps.mul k t.2)) =
        CommRingOps.mul k (evalR1csTerms w ts)
  | [] => by
    simp only [List.map, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.mul_zero]
  | (i, c) :: ts => by
    simp only [List.map, evalR1csTerms, evalR1csTerms_scale w k ts, LawfulCommRing.left_distrib,
      LawfulCommRing.mul_assoc]

theorem evalR1csLin_linScale (k : Fp61) (x : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linScale k x) w = CommRingOps.mul k (evalR1csLin x w) := by
  simp only [linScale, evalR1csLin, evalR1csTerms_scale, LawfulCommRing.left_distrib]

theorem evalR1csLin_linAddConst (x : R1csLin) (k : Fp61) (w : Nat → Fp61) :
    evalR1csLin (linAddConst x k) w = CommRingOps.add (evalR1csLin x w) k := by
  simp only [linAddConst, evalR1csLin]
  rw [LawfulCommRing.add_assoc, LawfulCommRing.add_comm k, ← LawfulCommRing.add_assoc]

theorem evalR1csLin_linSub (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linSub x y) w = CommRingOps.sub (evalR1csLin x w) (evalR1csLin y w) := by
  rw [linSub, evalR1csLin_linAdd, evalR1csLin_linScale, LawfulCommRing.neg_mul,
    LawfulCommRing.one_mul, ← LawfulCommRing.sub_eq_add_neg]

/-! ## 2. Carriers of the permutation and homomorphisms between them -/

/-- `R1csLin` as a carrier of the linear layers. The S-box field is never used by the generator
    (S-boxes are rows, `sboxLayer`); it is the identity so that a misuse is visibly wrong. -/
def linOps : Guardrail.PermOps R1csLin where
  zero := R1csLin.zero
  add := linAdd
  scale c x := linScale (Fp61.ofNat c) x
  addConst x c := linAddConst x (Fp61.ofNat c)
  sbox _ x := x

/-- `Fp61` as a carrier: the permutation over field elements. -/
def fpOps : Guardrail.PermOps Fp61 where
  zero := Fp61.ofNat 0
  add := CommRingOps.add
  scale c x := CommRingOps.mul (Fp61.ofNat c) x
  addConst x c := CommRingOps.add x (Fp61.ofNat c)
  sbox _ x := CommRingOps.mul (CommRingOps.mul x x) x

section Hom
variable {α β : Type} (O : Guardrail.PermOps α) (O' : Guardrail.PermOps β) (f : α → β)

/-- `f` commutes with the linear operations of the two carriers. -/
structure LinHom : Prop where
  zero : f O.zero = O'.zero
  add : ∀ a b, f (O.add a b) = O'.add (f a) (f b)
  scale : ∀ c a, f (O.scale c a) = O'.scale c (f a)
  addConst : ∀ a c, f (O.addConst a c) = O'.addConst (f a) c

variable {O O' f}

theorem at_map_of_zero (hz : f O.zero = O'.zero) (s : List α) (i : Nat) :
    Guardrail.at_ O' (s.map f) i = f (Guardrail.at_ O s i) := by
  unfold Guardrail.at_
  rw [← hz, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

theorem at_map (h : LinHom O O' f) (s : List α) (i : Nat) :
    Guardrail.at_ O' (s.map f) i = f (Guardrail.at_ O s i) :=
  at_map_of_zero h.zero s i

theorem mds4_map (h : LinHom O O' f) (a b c d : α) :
    (Guardrail.mds4 O a b c d).map f = Guardrail.mds4 O' (f a) (f b) (f c) (f d) := by
  simp only [Guardrail.mds4, List.map, h.add, h.scale]

theorem matExternal_map (h : LinHom O O' f) (s : List α) :
    (Guardrail.matExternal O s).map f = Guardrail.matExternal O' (s.map f) := by
  simp only [Guardrail.matExternal, List.map_map]
  have hB : ((List.range 4).flatMap fun b =>
      Guardrail.mds4 O' (Guardrail.at_ O' (s.map f) (4 * b)) (Guardrail.at_ O' (s.map f) (4 * b + 1))
        (Guardrail.at_ O' (s.map f) (4 * b + 2)) (Guardrail.at_ O' (s.map f) (4 * b + 3))) =
      ((List.range 4).flatMap fun b =>
        Guardrail.mds4 O (Guardrail.at_ O s (4 * b)) (Guardrail.at_ O s (4 * b + 1))
          (Guardrail.at_ O s (4 * b + 2)) (Guardrail.at_ O s (4 * b + 3))).map f := by
    rw [List.map_flatMap]
    simp only [at_map h, mds4_map h]
  rw [hB]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, h.add, at_map h]
  congr 1
  rw [← at_map h]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, h.add]

theorem foldl_add_map (h : LinHom O O' f) :
    ∀ (s : List α) (z : α), f (s.foldl O.add z) = (s.map f).foldl O'.add (f z)
  | [], _ => rfl
  | x :: xs, z => by
    simp only [List.foldl, List.map]
    rw [foldl_add_map h xs, h.add]

theorem matInternal_map (h : LinHom O O' f) (s : List α) :
    (Guardrail.matInternal O s).map f = Guardrail.matInternal O' (s.map f) := by
  simp only [Guardrail.matInternal, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [h.add, h.scale, at_map h, foldl_add_map h, h.zero]

theorem fullRound_map (h : LinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (tag : String) (rc : Nat → Nat → Nat) (s : List α) (r : Nat) :
    (Guardrail.fullRound O tag rc s r).map f = Guardrail.fullRound O' tag rc (s.map f) r := by
  unfold Guardrail.fullRound
  rw [matExternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, hs, h.addConst, at_map h]

theorem partialRound_map (h : LinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) (r : Nat) :
    (Guardrail.partialRound O s r).map f = Guardrail.partialRound O' (s.map f) r := by
  unfold Guardrail.partialRound
  rw [matInternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [hs, h.addConst, at_map h]

theorem foldl_map_comm {γ : Type} (g : List α → γ → List α) (g' : List β → γ → List β)
    (hg : ∀ s r, (g s r).map f = g' (s.map f) r) :
    ∀ (rs : List γ) (s : List α), (rs.foldl g s).map f = rs.foldl g' (s.map f)
  | [], _ => rfl
  | r :: rs, s => by
    simp only [List.foldl]
    rw [foldl_map_comm g g' hg rs, hg]

theorem permute_map (h : LinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) : (Guardrail.permute O s).map f = Guardrail.permute O' (s.map f) := by
  unfold Guardrail.permute
  simp only
  rw [foldl_map_comm _ _ (fun s r => fullRound_map h hs "g" Guardrail.rcExtTerm s r),
    foldl_map_comm _ _ (fun s r => partialRound_map h hs s r),
    foldl_map_comm _ _ (fun s r => fullRound_map h hs "f" Guardrail.rcExtInit s r),
    matExternal_map h]

end Hom

/-- `Fp61.val` maps the field carrier onto the residue carrier `Guardrail.natOps`. -/
theorem val_linHom : LinHom fpOps Guardrail.natOps Fp61.val where
  zero := rfl
  add _ _ := rfl
  scale c a := by
    show (Fp61.mul (Fp61.ofNat c) a).val = (c * a.val) % p61
    rw [Fp61.mul_val]
    exact Nat.mod_mul_mod c a.val p61
  addConst a c := by
    show (Fp61.add a (Fp61.ofNat c)).val = (a.val + c) % p61
    rw [Fp61.add_val]
    exact Nat.add_mod_mod a.val c p61

theorem val_sbox (n : String) (a : Fp61) :
    (fpOps.sbox n a).val = Guardrail.natOps.sbox n a.val := rfl

/-- The permutation over field elements is the permutation over canonical residues. -/
theorem permute_fp_val (s : List Fp61) :
    (Guardrail.permute fpOps s).map Fp61.val = Guardrail.permuteNat (s.map Fp61.val) :=
  permute_map val_linHom val_sbox s

/-- Evaluation under `w` maps the form carrier onto the field carrier. -/
theorem eval_linHom (w : Nat → Fp61) : LinHom linOps fpOps (fun l => evalR1csLin l w) where
  zero := evalR1csLin_zero w
  add a b := evalR1csLin_linAdd a b w
  scale _ a := evalR1csLin_linScale _ a w
  addConst a _ := evalR1csLin_linAddConst a _ w

/-! ## 3. The tape builder -/

/-- A tape under construction. Lists are kept newest-first; `finish` reverses them. -/
structure TB where
  numWires : Nat
  baseRev : List Nat
  depth : Array Nat
  mulsRev : List R1csMulStep
  rowsRev : List R1csQuadRow

def TB.empty : TB := ⟨0, [], #[], [], []⟩

/-- Every row built so far holds under `w`. -/
def Holds (w : Nat → Fp61) (b : TB) : Prop :=
  ∀ r ∈ b.rowsRev, evalR1csQuadRow r w = true

/-- `b'` keeps every row of `b`. -/
def Keeps (b b' : TB) : Prop := ∀ r ∈ b.rowsRev, r ∈ b'.rowsRev

theorem Keeps.refl (b : TB) : Keeps b b := fun _ h => h

theorem Keeps.trans {b₁ b₂ b₃ : TB} (h₁ : Keeps b₁ b₂) (h₂ : Keeps b₂ b₃) : Keeps b₁ b₃ :=
  fun r hr => h₂ r (h₁ r hr)

theorem Holds.of_keeps {w : Nat → Fp61} {b b' : TB} (hk : Keeps b b') (h : Holds w b') :
    Holds w b := fun r hr => h r (hk r hr)

/-- A fresh base (witness-supplied) wire. -/
def allocBase (b : TB) : Nat × TB :=
  (b.numWires, { b with numWires := b.numWires + 1, baseRev := b.numWires :: b.baseRev,
                        depth := b.depth.push 0 })

def pushRow (r : R1csQuadRow) (b : TB) : TB := { b with rowsRev := r :: b.rowsRev }

/-- Multiplicative depth of a form: the deepest wire it reads. -/
def linDepth (b : TB) (l : R1csLin) : Nat :=
  l.terms.foldl (fun m t => max m (b.depth.getD t.1 0)) 0

/-- A derived wire `w_dst = x · y`: a multiplication step for witness completion and the row
    `x · y = w_dst`. -/
def mulW (x y : R1csLin) (b : TB) : R1csLin × TB :=
  let d := max (linDepth b x) (linDepth b y) + 1
  let dst := b.numWires
  (R1csLin.wire dst,
   { numWires := dst + 1, baseRev := b.baseRev, depth := b.depth.push d,
     mulsRev := ⟨dst, x, y, d⟩ :: b.mulsRev,
     rowsRev := ⟨x, y, R1csLin.wire dst⟩ :: b.rowsRev })

/-- A boolean base wire: `w · (1 - w) = 0`. -/
def allocBit (b : TB) : R1csLin × TB :=
  let r := allocBase b
  (R1csLin.wire r.1, pushRow (mkR1csBoolRow r.1) r.2)

def linEq (x y : R1csLin) (b : TB) : TB := pushRow (mkR1csLinEq x y) b

def eqZero (x y : R1csLin) (b : TB) : TB := pushRow (mkR1csEqZero x y) b

/-- The finished tape. `numTicks`/`numOrders` are the format's two shape fields. -/
def finish (b : TB) (numTicks numOrders : Nat) : R1csTape :=
  { numTicks := numTicks, numOrders := numOrders, baseIds := b.baseRev.reverse,
    numWires := b.numWires, wireDepth := b.depth.toList, muls := b.mulsRev.reverse,
    rows := b.rowsRev.reverse }

theorem holds_of_finish {b : TB} {k n : Nat} {w : Nat → Fp61}
    (h : evalR1csTape (finish b k n) w = true) : Holds w b := by
  intro r hr
  unfold evalR1csTape finish at h
  exact List.all_eq_true.mp h r (List.mem_reverse.mpr hr)

theorem keeps_allocBase (b : TB) : Keeps b (allocBase b).2 := fun _ h => h

theorem keeps_pushRow (r : R1csQuadRow) (b : TB) : Keeps b (pushRow r b) :=
  fun _ h => List.mem_cons_of_mem _ h

theorem holds_pushRow {w : Nat → Fp61} {r : R1csQuadRow} {b : TB} (h : Holds w (pushRow r b)) :
    evalR1csQuadRow r w = true := h r List.mem_cons_self

theorem keeps_mulW (x y : R1csLin) (b : TB) : Keeps b (mulW x y b).2 :=
  fun _ h => List.mem_cons_of_mem _ h

theorem mulW_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (mulW x y b).2) :
    evalR1csLin (mulW x y b).1 w = CommRingOps.mul (evalR1csLin x w) (evalR1csLin y w) := by
  have hr := h _ List.mem_cons_self
  unfold evalR1csQuadRow at hr
  exact (beq_iff_eq.mp hr).symm

theorem keeps_allocBit (b : TB) : Keeps b (allocBit b).2 :=
  (keeps_allocBase b).trans (keeps_pushRow _ _)

theorem allocBit_sound {w : Nat → Fp61} {b : TB} (h : Holds w (allocBit b).2) :
    evalR1csLin (allocBit b).1 w = Fp61.ofNat 0 ∨ evalR1csLin (allocBit b).1 w = Fp61.ofNat 1 := by
  simp only [allocBit, evalR1csLin_wire]
  exact evalR1csQuadRow_bool (holds_pushRow h)

theorem keeps_linEq (x y : R1csLin) (b : TB) : Keeps b (linEq x y b) := keeps_pushRow _ _

theorem linEq_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (linEq x y b)) :
    evalR1csLin x w = evalR1csLin y w := evalR1csQuadRow_linEq (holds_pushRow h)

theorem keeps_eqZero (x y : R1csLin) (b : TB) : Keeps b (eqZero x y b) := keeps_pushRow _ _

theorem eqZero_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (eqZero x y b)) :
    evalR1csLin x w = Fp61.ofNat 0 ∨ evalR1csLin y w = Fp61.ofNat 0 :=
  evalR1csQuadRow_eqZero (holds_pushRow h)

/-- Run a step over a list, threading the builder. -/
def foldSteps {γ : Type} (step : List R1csLin → γ → TB → List R1csLin × TB) :
    List γ → List R1csLin → TB → List R1csLin × TB
  | [], s, b => (s, b)
  | r :: rs, s, b =>
    let x := step s r b
    foldSteps step rs x.1 x.2

theorem foldSteps_sound {γ : Type} {w : Nat → Fp61}
    (step : List R1csLin → γ → TB → List R1csLin × TB) (g : List Fp61 → γ → List Fp61)
    (hk : ∀ s r b, Keeps b (step s r b).2)
    (hs : ∀ s r b, Holds w (step s r b).2 →
      (step s r b).1.map (fun l => evalR1csLin l w) = g (s.map fun l => evalR1csLin l w) r) :
    ∀ (rs : List γ) (s : List R1csLin) (b : TB),
      Keeps b (foldSteps step rs s b).2 ∧
      (Holds w (foldSteps step rs s b).2 →
        (foldSteps step rs s b).1.map (fun l => evalR1csLin l w) =
          rs.foldl g (s.map fun l => evalR1csLin l w))
  | [], s, b => ⟨Keeps.refl b, fun _ => rfl⟩
  | r :: rs, s, b => by
    obtain ⟨ihK, ihS⟩ := foldSteps_sound step g hk hs rs (step s r b).1 (step s r b).2
    refine ⟨(hk s r b).trans ihK, fun hH => ?_⟩
    simp only [foldSteps, List.foldl]
    rw [ihS hH, hs s r b (Holds.of_keeps ihK hH)]

/-! ## 4. `Poseidon2` as rows -/

/-- S-boxes over a list of forms: two multiplication rows each. -/
def sboxLayer : List R1csLin → TB → List R1csLin × TB
  | [], b => ([], b)
  | x :: xs, b =>
    let sq := mulW x x b
    let cu := mulW sq.1 x sq.2
    let rest := sboxLayer xs cu.2
    (cu.1 :: rest.1, rest.2)

theorem sboxLayer_sound {w : Nat → Fp61} (n : String) :
    ∀ (xs : List R1csLin) (b : TB),
      Keeps b (sboxLayer xs b).2 ∧
      (Holds w (sboxLayer xs b).2 →
        (sboxLayer xs b).1.map (fun l => evalR1csLin l w) =
          xs.map fun x => fpOps.sbox n (evalR1csLin x w))
  | [], b => ⟨Keeps.refl b, fun _ => rfl⟩
  | x :: xs, b => by
    obtain ⟨ihK, ihS⟩ := sboxLayer_sound n xs (mulW (mulW x x b).1 x (mulW x x b).2).2
    have hK1 := keeps_mulW x x b
    have hK2 := keeps_mulW (mulW x x b).1 x (mulW x x b).2
    refine ⟨hK1.trans (hK2.trans ihK), fun hH => ?_⟩
    have hH2 := Holds.of_keeps ihK hH
    have hH1 := Holds.of_keeps hK2 hH2
    simp only [sboxLayer, List.map]
    rw [ihS hH, mulW_sound hH2, mulW_sound hH1]
    rfl

/-- One full round: add constants, S-box every lane, external layer. -/
def fullRoundR (rc : Nat → Nat → Nat) (s : List R1csLin) (r : Nat) (b : TB) :
    List R1csLin × TB :=
  let xs := (List.range 16).map fun i => linOps.addConst (Guardrail.at_ linOps s i) (rc r i)
  let res := sboxLayer xs b
  (Guardrail.matExternal linOps res.1, res.2)

/-- One partial round: S-box lane 0, internal layer. -/
def partialRoundR (s : List R1csLin) (r : Nat) (b : TB) : List R1csLin × TB :=
  let x := linOps.addConst (Guardrail.at_ linOps s 0) (Guardrail.rcInternal r)
  let res := sboxLayer [x] b
  let y := res.1.headD R1csLin.zero
  (Guardrail.matInternal linOps
    ((List.range 16).map fun i => if i = 0 then y else Guardrail.at_ linOps s i), res.2)

theorem fullRoundR_sound {w : Nat → Fp61} (tag : String) (rc : Nat → Nat → Nat)
    (s : List R1csLin) (r : Nat) (b : TB) :
    Keeps b (fullRoundR rc s r b).2 ∧
    (Holds w (fullRoundR rc s r b).2 →
      (fullRoundR rc s r b).1.map (fun l => evalR1csLin l w) =
        Guardrail.fullRound fpOps tag rc (s.map fun l => evalR1csLin l w) r) := by
  have hL := sboxLayer_sound (w := w) s!"{tag}{r}_" ((List.range 16).map fun i =>
    linOps.addConst (Guardrail.at_ linOps s i) (rc r i)) b
  refine ⟨hL.1, fun hH => ?_⟩
  simp only [fullRoundR, Guardrail.fullRound]
  rw [matExternal_map (eval_linHom w), hL.2 hH, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, (eval_linHom w).addConst, at_map (eval_linHom w)]
  rfl

theorem partialRoundR_sound {w : Nat → Fp61} (s : List R1csLin) (r : Nat) (b : TB) :
    Keeps b (partialRoundR s r b).2 ∧
    (Holds w (partialRoundR s r b).2 →
      (partialRoundR s r b).1.map (fun l => evalR1csLin l w) =
        Guardrail.partialRound fpOps (s.map fun l => evalR1csLin l w) r) := by
  have hL := sboxLayer_sound (w := w) s!"p{r}"
    [linOps.addConst (Guardrail.at_ linOps s 0) (Guardrail.rcInternal r)] b
  refine ⟨hL.1, fun hH => ?_⟩
  have hY := hL.2 hH
  simp only [List.map] at hY
  simp only [partialRoundR, Guardrail.partialRound]
  rw [matInternal_map (eval_linHom w), List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split
  · cases hres : (sboxLayer [linOps.addConst (Guardrail.at_ linOps s 0) (Guardrail.rcInternal r)] b).1 with
    | nil => rw [hres] at hY; cases hY
    | cons y ys =>
      rw [hres] at hY
      simp only [List.map, List.cons.injEq] at hY
      simp only [List.headD, hY.1, (eval_linHom w).addConst, at_map (eval_linHom w)]
  · exact (at_map (eval_linHom w) s i).symm

/-- The permutation as rows. -/
def permuteR (s : List R1csLin) (b : TB) : List R1csLin × TB :=
  let s0 := Guardrail.matExternal linOps s
  let a := foldSteps (fullRoundR Guardrail.rcExtInit) (List.range Guardrail.fullHalf) s0 b
  let c := foldSteps partialRoundR (List.range Guardrail.partialRounds) a.1 a.2
  foldSteps (fullRoundR Guardrail.rcExtTerm) (List.range Guardrail.fullHalf) c.1 c.2

theorem permuteR_eval {w : Nat → Fp61} (s : List R1csLin) (b : TB) :
    Keeps b (permuteR s b).2 ∧
    (Holds w (permuteR s b).2 →
      (permuteR s b).1.map (fun l => evalR1csLin l w) =
        Guardrail.permute fpOps (s.map fun l => evalR1csLin l w)) := by
  have hF := foldSteps_sound (w := w) (fullRoundR Guardrail.rcExtInit)
    (Guardrail.fullRound fpOps "f" Guardrail.rcExtInit)
    (fun s r b => (fullRoundR_sound (w := w) "f" _ s r b).1)
    (fun s r b => (fullRoundR_sound (w := w) "f" _ s r b).2)
  have hP := foldSteps_sound (w := w) partialRoundR (Guardrail.partialRound fpOps)
    (fun s r b => (partialRoundR_sound (w := w) s r b).1)
    (fun s r b => (partialRoundR_sound (w := w) s r b).2)
  have hG := foldSteps_sound (w := w) (fullRoundR Guardrail.rcExtTerm)
    (Guardrail.fullRound fpOps "g" Guardrail.rcExtTerm)
    (fun s r b => (fullRoundR_sound (w := w) "g" _ s r b).1)
    (fun s r b => (fullRoundR_sound (w := w) "g" _ s r b).2)
  let s0 := Guardrail.matExternal linOps s
  let a := foldSteps (fullRoundR Guardrail.rcExtInit) (List.range Guardrail.fullHalf) s0 b
  let c := foldSteps partialRoundR (List.range Guardrail.partialRounds) a.1 a.2
  obtain ⟨hK1, hS1⟩ := hF (List.range Guardrail.fullHalf) s0 b
  obtain ⟨hK2, hS2⟩ := hP (List.range Guardrail.partialRounds) a.1 a.2
  obtain ⟨hK3, hS3⟩ := hG (List.range Guardrail.fullHalf) c.1 c.2
  refine ⟨hK1.trans (hK2.trans hK3), fun hH => ?_⟩
  have hH2 := Holds.of_keeps hK3 hH
  have hH1 := Holds.of_keeps hK2 hH2
  show (foldSteps (fullRoundR Guardrail.rcExtTerm) (List.range Guardrail.fullHalf) c.1 c.2).1.map _ = _
  rw [hS3 hH, hS2 hH2, hS1 hH1, matExternal_map (eval_linHom w)]
  rfl

/-- **`Poseidon2` rows are sound**: if every row holds, the output forms evaluate to the
    permutation of the input values. -/
theorem permuteR_sound {w : Nat → Fp61} (s : List R1csLin) (b : TB)
    (h : Holds w (permuteR s b).2) :
    ((permuteR s b).1.map fun l => evalR1csLin l w).map Fp61.val =
      Guardrail.permuteNat ((s.map fun l => evalR1csLin l w).map Fp61.val) := by
  rw [(permuteR_eval s b).2 h]
  exact permute_fp_val _

/-! ## 5. The seal: header permutation, sponge, digest limbs -/

/-- Chunks of 12 with fuel (structural, so the kernel reduces it). -/
def chunks12Fuel {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => (x :: xs).take 12 :: chunks12Fuel k ((x :: xs).drop 12)

/-- Chunks of 12 (the sponge rate), the last one possibly shorter. -/
def chunks12 {α : Type} (l : List α) : List (List α) := chunks12Fuel l.length l

theorem chunks12Fuel_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), chunks12Fuel k (l.map f) = (chunks12Fuel k l).map (List.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
    rw [List.map_cons, chunks12Fuel, chunks12Fuel, List.map_cons, ← List.map_cons, ← List.map_take,
      ← List.map_drop, chunks12Fuel_map f k]

theorem chunks12_map {α β : Type} (f : α → β) (l : List α) :
    chunks12 (l.map f) = (chunks12 l).map (List.map f) := by
  unfold chunks12
  rw [List.length_map, chunks12Fuel_map]

section Generic
variable {α : Type} (O : Guardrail.PermOps α)

/-- Absorb a chunk into the first lanes: `s_i + c_i` for `i < |c|`. -/
def absorb (s c : List α) : List α :=
  (List.range 16).map fun i =>
    if i < c.length then O.add (Guardrail.at_ O s i) (Guardrail.at_ O c i) else Guardrail.at_ O s i

/-- The header state before its permutation: header limbs in lanes `0..7`, the body length in
    lane `8`, the domain constant `0x4441524B5032` in lane `15`: the state that
    `poseidon2::header_state` then permutes. -/
def headerLanes (hdr : List α) (bodyLen : α) (domain : α) : List α :=
  (List.range 16).map fun i =>
    if i < 8 then Guardrail.at_ O hdr i
    else if i = 8 then bodyLen else if i = 15 then domain else O.zero

end Generic

def sealDomain : Nat := 0x4441524B5032

theorem absorb_map {α β : Type} {O : Guardrail.PermOps α} {O' : Guardrail.PermOps β} {f : α → β}
    (h : LinHom O O' f) (s c : List α) :
    (absorb O s c).map f = absorb O' (s.map f) (c.map f) := by
  simp only [absorb, List.map_map, List.length_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [h.add, at_map h]

/-- The sealed state over residues: `hash_u64s` before packing. `hdr` are the eight `u32` limbs
    of `(tag, epoch[0], epoch[1], slot)`, `body` the `u32` limbs of the body words. -/
def sealStateNat (hdr : List Nat) (bodyLen : Nat) (body : List Nat) : List Nat :=
  (chunks12 body).foldl (fun s c => Guardrail.permuteNat (absorb Guardrail.natOps s c))
    (Guardrail.permuteNat (headerLanes Guardrail.natOps hdr (bodyLen % p61) sealDomain))

/-- Sponge rows: absorb each chunk and permute. -/
def spongeR (s : List R1csLin) (body : List R1csLin) (b : TB) : List R1csLin × TB :=
  foldSteps (fun s c b => permuteR (absorb linOps s c) b) (chunks12 body) s b

/-- The seal rows: permute the header state, absorb the body, and equate the first six lanes
    with the digest forms. -/
def sealR (hdr : List R1csLin) (bodyLen : Nat) (body digest : List R1csLin) (b : TB) : TB :=
  let pre := permuteR (headerLanes linOps hdr (R1csLin.constNat bodyLen)
    (R1csLin.constNat sealDomain)) b
  let st := spongeR pre.1 body pre.2
  (List.range 6).foldl (fun b l => linEq (Guardrail.at_ linOps st.1 l) (Guardrail.at_ linOps digest l) b)
    st.2

theorem keeps_linEqs (st digest : List R1csLin) :
    ∀ (ls : List Nat) (b : TB),
      Keeps b (ls.foldl (fun b l =>
        linEq (Guardrail.at_ linOps st l) (Guardrail.at_ linOps digest l) b) b)
  | [], b => Keeps.refl b
  | _ :: ls, b => (keeps_linEq _ _ b).trans (keeps_linEqs st digest ls _)

theorem linEqs_sound {w : Nat → Fp61} (st digest : List R1csLin) :
    ∀ (ls : List Nat) (b : TB),
      Holds w (ls.foldl (fun b l =>
        linEq (Guardrail.at_ linOps st l) (Guardrail.at_ linOps digest l) b) b) →
      ∀ l ∈ ls, evalR1csLin (Guardrail.at_ linOps st l) w =
        evalR1csLin (Guardrail.at_ linOps digest l) w
  | [], _, _ => fun _ h => nomatch h
  | l :: ls, b, hH => by
    intro k hk
    have hRest := linEqs_sound st digest ls _ hH
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact linEq_sound (Holds.of_keeps (keeps_linEqs st digest ls _) hH)
    · exact hRest k hk'

theorem headerLanes_map {α β : Type} {O : Guardrail.PermOps α} {O' : Guardrail.PermOps β}
    {f : α → β} (h : LinHom O O' f) (hdr : List α) (bl d : α) :
    (headerLanes O hdr bl d).map f = headerLanes O' (hdr.map f) (f bl) (f d) := by
  simp only [headerLanes, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split
  · exact (at_map h hdr i).symm
  · split
    · rfl
    · split
      · rfl
      · exact h.zero

theorem keeps_spongeR (s body : List R1csLin) (b : TB) : Keeps b (spongeR s body b).2 :=
  (foldSteps_sound (w := fun _ => Fp61.ofNat 0)
    (fun s c b => permuteR (absorb linOps s c) b)
    (fun s c => Guardrail.permute fpOps (absorb fpOps s (c.map fun l => evalR1csLin l fun _ => Fp61.ofNat 0)))
    (fun s c b => (permuteR_eval (w := fun _ => Fp61.ofNat 0) (absorb linOps s c) b).1)
    (fun s c b hH => by
      rw [(permuteR_eval (absorb linOps s c) b).2 hH, absorb_map (eval_linHom _)])
    (chunks12 body) s b).1

theorem keeps_sealR (hdr : List R1csLin) (bodyLen : Nat) (body digest : List R1csLin) (b : TB) :
    Keeps b (sealR hdr bodyLen body digest b) :=
  (permuteR_eval (w := fun _ => Fp61.ofNat 0) _ b).1.trans
    ((keeps_spongeR _ body _).trans (keeps_linEqs _ _ _ _))

/-- **The seal rows are sound**: if every row holds, the six digest forms evaluate to the first
    six lanes of `sealStateNat` of the header, body length and body values. -/
theorem sealR_sound {w : Nat → Fp61} (hdr : List R1csLin) (bodyLen : Nat)
    (body digest : List R1csLin) (b : TB) (h : Holds w (sealR hdr bodyLen body digest b)) :
    ∀ l < 6, (evalR1csLin (Guardrail.at_ linOps digest l) w).val =
      Guardrail.at_ Guardrail.natOps
        (sealStateNat (hdr.map fun x => (evalR1csLin x w).val) bodyLen
          (body.map fun x => (evalR1csLin x w).val)) l := by
  intro l hl
  let ev := fun x : R1csLin => evalR1csLin x w
  let pre := permuteR (headerLanes linOps hdr (R1csLin.constNat bodyLen)
    (R1csLin.constNat sealDomain)) b
  let st := spongeR pre.1 body pre.2
  have hS := foldSteps_sound (w := w)
    (fun s c b => permuteR (absorb linOps s c) b)
    (fun s c => Guardrail.permute fpOps (absorb fpOps s (c.map ev)))
    (fun s c b => (permuteR_eval (w := w) (absorb linOps s c) b).1)
    (fun s c b hH => by
      rw [(permuteR_eval (absorb linOps s c) b).2 hH, absorb_map (eval_linHom w)])
    (chunks12 body) pre.1 pre.2
  have hE : Holds w st.2 := Holds.of_keeps (keeps_linEqs _ _ _ _) h
  have hP : Holds w pre.2 := Holds.of_keeps hS.1 hE
  have hEq := linEqs_sound st.1 digest (List.range 6) st.2 h l (List.mem_range.mpr hl)
  have hSt : st.1.map ev = (chunks12 (body.map ev)).foldl
      (fun s c => Guardrail.permute fpOps (absorb fpOps s c)) (pre.1.map ev) := by
    exact (hS.2 hE).trans (by rw [chunks12_map, List.foldl_map])
  have hPre : pre.1.map ev = Guardrail.permute fpOps
      (headerLanes fpOps (hdr.map ev) (Fp61.ofNat bodyLen) (Fp61.ofNat sealDomain)) := by
    rw [(permuteR_eval _ b).2 hP, headerLanes_map (eval_linHom w), evalR1csLin_constNat,
      evalR1csLin_constNat]
  have hFold : ∀ (cs : List (List Fp61)) (s : List Fp61),
      (cs.foldl (fun s c => Guardrail.permute fpOps (absorb fpOps s c)) s).map Fp61.val =
        (cs.map (List.map Fp61.val)).foldl
          (fun s c => Guardrail.permuteNat (absorb Guardrail.natOps s c)) (s.map Fp61.val) := by
    intro cs
    induction cs with
    | nil => intro s; rfl
    | cons c cs ih =>
      intro s
      simp only [List.foldl, List.map]
      rw [ih, permute_fp_val, absorb_map val_linHom]
  have hDom : (Fp61.ofNat sealDomain).val = sealDomain := by decide
  have hVal : st.1.map (fun x => (ev x).val) =
      sealStateNat (hdr.map fun x => (ev x).val) bodyLen (body.map fun x => (ev x).val) := by
    calc st.1.map (fun x => (ev x).val) = (st.1.map ev).map Fp61.val := by
          rw [List.map_map]; rfl
      _ = _ := by rw [hSt, hFold, hPre, permute_fp_val, headerLanes_map val_linHom, ← chunks12_map,
          List.map_map, List.map_map, hDom]; rfl
  have hAt := at_map_of_zero (O := linOps) (O' := Guardrail.natOps) (f := fun x => (ev x).val)
    (by show (evalR1csLin R1csLin.zero w).val = 0; rw [evalR1csLin_zero]; rfl) st.1 l
  rw [← hEq, ← hAt, hVal]

/-! ## 6. Falsifiers -/

/-- `n` fresh base wires. -/
def allocBases : Nat → TB → List R1csLin × TB
  | 0, b => ([], b)
  | n + 1, b =>
    let r := allocBase b
    let rest := allocBases n r.2
    (R1csLin.wire r.1 :: rest.1, rest.2)

/-- The permutation alone: base wires `0..15` in, sixteen output forms out. -/
def permDemo : List R1csLin × TB :=
  let ins := allocBases 16 TB.empty
  permuteR ins.1 ins.2

def permDemoTape : R1csTape := finish permDemo.2 0 0

def permDemoHonest : Nat → Fp61 :=
  completeR1csWitness permDemoTape (Guardrail.permuteKatInput.map Fp61.ofNat)

set_option maxRecDepth 200000 in
/-- The honest completion on the shared known-answer input satisfies every row, its outputs are
    the known answer, and moving the first S-box output (wire `17`, the cube of lane 0 of the
    first full round) by one breaks a row. -/
theorem falsifier_permuteR_rejects_wrong_sbox :
    evalR1csTape permDemoTape permDemoHonest = true ∧
    (permDemo.1.map fun l => (evalR1csLin l permDemoHonest).val) = Guardrail.permuteKatOutput ∧
    evalR1csTape permDemoTape
      (assignWire permDemoHonest 17 (CommRingOps.add (permDemoHonest 17) (Fp61.ofNat 1))) = false := by
  decide +kernel

theorem allocBases_demo_inputs :
    (allocBases 16 TB.empty).1 = (List.range 16).map R1csLin.wire := by decide

/-- Any assignment that puts the known-answer input on wires `0..15` and claims any other output
    fails some row (soundness and the known answer `Guardrail.permuteNat_kat`). -/
theorem falsifier_permuteR_rejects_wrong_output (w : Nat → Fp61)
    (hIn : ∀ i < 16, w i = Fp61.ofNat (Guardrail.permuteKatInput.getD i 0))
    (hOut : (permDemo.1.map fun l => (evalR1csLin l w).val) ≠ Guardrail.permuteKatOutput) :
    evalR1csTape permDemoTape w = false := by
  cases hEv : evalR1csTape permDemoTape w
  · rfl
  · exfalso
    apply hOut
    have hS := permuteR_sound (allocBases 16 TB.empty).1 (allocBases 16 TB.empty).2
      (holds_of_finish hEv)
    rw [List.map_map, List.map_map] at hS
    show ((permuteR (allocBases 16 TB.empty).1 (allocBases 16 TB.empty).2).1.map _) = _
    refine hS.trans ?_
    rw [allocBases_demo_inputs, List.map_map]
    have hV : (List.range 16).map ((Fp61.val ∘ fun l => evalR1csLin l w) ∘ R1csLin.wire) =
        (List.range 16).map fun i => Guardrail.permuteKatInput.getD i 0 % p61 := by
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp, evalR1csLin_wire, hIn i (List.mem_range.mp hi), Fp61.ofNat]
    rw [hV, show ((List.range 16).map fun i => Guardrail.permuteKatInput.getD i 0 % p61) =
      Guardrail.permuteKatInput by decide]
    exact Guardrail.permuteNat_kat

/-- `u64` words as `(lo, hi)` limb pairs, flattened in the order `poseidon2::hash_u64s` absorbs
    them. -/
def pairsFlat {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: rest => a :: b :: pairsFlat rest

theorem pairsFlat_map {α β : Type} (f : α → β) :
    ∀ l : List (α × α), pairsFlat (l.map fun p => (f p.1, f p.2)) = (pairsFlat l).map f
  | [] => rfl
  | (a, b) :: rest => by simp only [List.map, pairsFlat, pairsFlat_map f rest]

/-- `poseidon2::hash_u64s` before packing, on words given as limb pairs: the header is four
    words `(tag, epoch[0], epoch[1], slot)`, the committed body length is the number of body
    words. On `u32` limbs of `u64` words this is the Rust sponge; on arbitrary residues it is the
    same field sponge. -/
def sealWordsNat (hdr body : List (Nat × Nat)) : List Nat :=
  sealStateNat (pairsFlat hdr) body.length (pairsFlat body)

/-- The seal over word limb pairs. Unlike `Tape::enforce_seal`, which takes the permuted header
    state as constants, the header permutation is rows here: the header limbs may then be public
    wires (the epoch), so one tape serves every statement of a shape. -/
def sealWordsR (hdr body : List (R1csLin × R1csLin)) (digest : List R1csLin) (b : TB) : TB :=
  sealR (pairsFlat hdr) body.length (pairsFlat body) digest b

theorem keeps_sealWordsR (hdr body : List (R1csLin × R1csLin)) (digest : List R1csLin) (b : TB) :
    Keeps b (sealWordsR hdr body digest b) := keeps_sealR _ _ _ _ b

/-- **The word seal is sound**: if every row holds, each digest limb `l < 6` evaluates to lane `l`
    of `sealWordsNat` of the header and body limb values. -/
theorem sealWordsR_sound {w : Nat → Fp61} (hdr body : List (R1csLin × R1csLin))
    (digest : List R1csLin) (b : TB) (h : Holds w (sealWordsR hdr body digest b)) :
    ∀ l < 6, (evalR1csLin (Guardrail.at_ linOps digest l) w).val =
      Guardrail.at_ Guardrail.natOps
        (sealWordsNat (hdr.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val))
          (body.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val))) l := by
  intro l hl
  rw [sealR_sound _ _ _ _ b h l hl, sealWordsNat, List.length_map,
    pairsFlat_map (fun x => (evalR1csLin x w).val), pairsFlat_map (fun x => (evalR1csLin x w).val)]

/-- The six digest forms, as a list, are the first six lanes of `sealWordsNat`. -/
theorem sealWordsR_digest {w : Nat → Fp61} (hdr body : List (R1csLin × R1csLin))
    (digest : List R1csLin) (hd : digest.length = 6) (b : TB)
    (h : Holds w (sealWordsR hdr body digest b)) :
    digest.map (fun x => (evalR1csLin x w).val) =
      (List.range 6).map (Guardrail.at_ Guardrail.natOps
        (sealWordsNat (hdr.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val))
          (body.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val)))) := by
  apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hd])
  intro l h1 _
  have hl : l < 6 := by rw [List.length_map, hd] at h1; exact h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← sealWordsR_sound hdr body digest b h l hl]
  congr 2
  simp only [Guardrail.at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l < digest.length),
    Option.getD_some]

/-- The contrapositive of `sealR_sound` on a finished tape: an assignment whose digest limb
    `l < 6` differs from the sealed state fails a row. -/
theorem sealR_rejects_wrong_digest (hdr : List R1csLin) (bodyLen : Nat)
    (body digest : List R1csLin) (b : TB) (k n : Nat) (w : Nat → Fp61) (l : Nat) (hl : l < 6)
    (hBad : (evalR1csLin (Guardrail.at_ linOps digest l) w).val ≠
      Guardrail.at_ Guardrail.natOps
        (sealStateNat (hdr.map fun x => (evalR1csLin x w).val) bodyLen
          (body.map fun x => (evalR1csLin x w).val)) l) :
    evalR1csTape (finish (sealR hdr bodyLen body digest b) k n) w = false := by
  cases hEv : evalR1csTape (finish (sealR hdr bodyLen body digest b) k n) w
  · rfl
  · exact absurd (sealR_sound hdr bodyLen body digest b (holds_of_finish hEv) l hl) hBad

/-! ## 7. The seal from a given header state

When the statement fixes the header words, the permuted header state is a statement value: the
circuit takes it as sixteen parameter wires (`R1csSubst.instTape` fixes them to the state the
verifier computes) instead of permuting the header in rows. -/

/-- The sponge on values from state `s`. -/
def spongeNat (s : List Nat) (body : List Nat) : List Nat :=
  (chunks12 body).foldl (fun s c => Guardrail.permuteNat (absorb Guardrail.natOps s c)) s

/-- The permuted header state of a seal over word limb pairs. -/
def headerStateNat (hdr : List (Nat × Nat)) (bodyLen : Nat) : List Nat :=
  Guardrail.permuteNat (headerLanes Guardrail.natOps (pairsFlat hdr) (bodyLen % p61) sealDomain)

/-- The permuted header state consists of canonical residues when the header limbs do. -/
theorem headerStateNat_lt (hdr : List (Nat × Nat)) (bodyLen : Nat)
    (h : ∀ x ∈ pairsFlat hdr, x < p61) : ∀ x ∈ headerStateNat hdr bodyLen, x < p61 := by
  let L := (pairsFlat hdr).map Fp61.ofNat
  have hL : L.map Fp61.val = pairsFlat hdr := by
    simp only [L, List.map_map]
    conv => rhs; rw [← List.map_id (pairsFlat hdr)]
    apply List.map_congr_left
    intro x hx
    exact Nat.mod_eq_of_lt (h x hx)
  have hDom : (Fp61.ofNat sealDomain).val = sealDomain := by decide
  have hE : headerStateNat hdr bodyLen = (Guardrail.permute fpOps
      (headerLanes fpOps L (Fp61.ofNat bodyLen) (Fp61.ofNat sealDomain))).map Fp61.val := by
    rw [permute_fp_val, headerLanes_map val_linHom, hL, hDom]
    rfl
  intro x hx
  rw [hE] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.isLt

theorem sealWordsNat_eq_sponge (hdr body : List (Nat × Nat)) :
    sealWordsNat hdr body = spongeNat (headerStateNat hdr body.length) (pairsFlat body) := rfl

/-- Absorb `body` into the state forms `pre` and equate the first six lanes with `digest`. -/
def sealFromR (pre body digest : List R1csLin) (b : TB) : TB :=
  let st := spongeR pre body b
  (List.range 6).foldl (fun b l => linEq (Guardrail.at_ linOps st.1 l) (Guardrail.at_ linOps digest l) b)
    st.2

theorem keeps_sealFromR (pre body digest : List R1csLin) (b : TB) :
    Keeps b (sealFromR pre body digest b) :=
  (keeps_spongeR _ body _).trans (keeps_linEqs _ _ _ _)

/-- **The seal from a state is sound**: the six digest forms evaluate to the first six lanes of
    the sponge, from the state values, over the body values. -/
theorem sealFromR_sound {w : Nat → Fp61} (pre body digest : List R1csLin) (b : TB)
    (h : Holds w (sealFromR pre body digest b)) :
    ∀ l < 6, (evalR1csLin (Guardrail.at_ linOps digest l) w).val =
      Guardrail.at_ Guardrail.natOps
        (spongeNat (pre.map fun x => (evalR1csLin x w).val) (body.map fun x => (evalR1csLin x w).val)) l := by
  intro l hl
  let ev := fun x : R1csLin => evalR1csLin x w
  let st := spongeR pre body b
  have hS := foldSteps_sound (w := w)
    (fun s c b => permuteR (absorb linOps s c) b)
    (fun s c => Guardrail.permute fpOps (absorb fpOps s (c.map ev)))
    (fun s c b => (permuteR_eval (w := w) (absorb linOps s c) b).1)
    (fun s c b hH => by
      rw [(permuteR_eval (absorb linOps s c) b).2 hH, absorb_map (eval_linHom w)])
    (chunks12 body) pre b
  have hE : Holds w st.2 := Holds.of_keeps (keeps_linEqs _ _ _ _) h
  have hEq := linEqs_sound st.1 digest (List.range 6) st.2 h l (List.mem_range.mpr hl)
  have hSt : st.1.map ev = (chunks12 (body.map ev)).foldl
      (fun s c => Guardrail.permute fpOps (absorb fpOps s c)) (pre.map ev) := by
    exact (hS.2 hE).trans (by rw [chunks12_map, List.foldl_map])
  have hFold : ∀ (cs : List (List Fp61)) (s : List Fp61),
      (cs.foldl (fun s c => Guardrail.permute fpOps (absorb fpOps s c)) s).map Fp61.val =
        (cs.map (List.map Fp61.val)).foldl
          (fun s c => Guardrail.permuteNat (absorb Guardrail.natOps s c)) (s.map Fp61.val) := by
    intro cs
    induction cs with
    | nil => intro s; rfl
    | cons c cs ih =>
      intro s
      simp only [List.foldl, List.map]
      rw [ih, permute_fp_val, absorb_map val_linHom]
  have hVal : st.1.map (fun x => (ev x).val) =
      spongeNat (pre.map fun x => (ev x).val) (body.map fun x => (ev x).val) := by
    calc st.1.map (fun x => (ev x).val) = (st.1.map ev).map Fp61.val := by
          rw [List.map_map]; rfl
      _ = _ := by
        rw [hSt, hFold, ← chunks12_map, List.map_map, List.map_map]; rfl
  have hAt := at_map_of_zero (O := linOps) (O' := Guardrail.natOps) (f := fun x => (ev x).val)
    (by show (evalR1csLin R1csLin.zero w).val = 0; rw [evalR1csLin_zero]; rfl) st.1 l
  rw [← hEq, ← hAt, hVal]

/-- The word seal from a header-state parameter: if the state forms evaluate to the permuted
    header state of `hdr` and the body's length, the digest forms are `sealWordsNat hdr` of the
    body limbs. -/
theorem sealFromR_words {w : Nat → Fp61} (pre : List R1csLin) (hdr : List (Nat × Nat))
    (body : List (R1csLin × R1csLin)) (digest : List R1csLin) (b : TB)
    (hPre : pre.map (fun x => (evalR1csLin x w).val) = headerStateNat hdr body.length)
    (h : Holds w (sealFromR pre (pairsFlat body) digest b)) :
    ∀ l < 6, (evalR1csLin (Guardrail.at_ linOps digest l) w).val =
      Guardrail.at_ Guardrail.natOps
        (sealWordsNat hdr (body.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val))) l := by
  intro l hl
  rw [sealFromR_sound pre (pairsFlat body) digest b h l hl, hPre, sealWordsNat_eq_sponge,
    List.length_map, pairsFlat_map (fun x => (evalR1csLin x w).val)]

end Dsig.DarkCoord.R1csBuilder
