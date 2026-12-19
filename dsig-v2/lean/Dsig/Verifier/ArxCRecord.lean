import Dsig.Tactics.StdAxioms
import Dsig.Verifier.ArxC

/-! # The compiled hash receiver carried through a map of instances

`Dsig.Verifier.ArxC.receive` reads the statement's words and `UInt64` arguments for its control
flow and never a field value (its `Ops` has no `isZero`). So it commutes with any map of
instances that commutes with the operations: for a fixed statement it is a straight-line program
in the operations, with the transcript's received values and challenges as inputs and its
`assertZero` values as outputs beside its results.

* `Hom φ ψ`: a map of handles and of tokens that commutes with every operation of `ArxC.Ops`
  (the scratch list, `recv`, `draw`, `assertZero`, the table and vector kernels `eqPush`, `dot`,
  `vadd`, `msum` included) and reads the same words.
* `loop_hom`: a map carried through `ArxC.loop` whose step it commutes with.
* One `*_hom` per definition of `ArxC`, up to `keyCst_hom`, `keyW_hom` (the key part) and
  `receive_hom` (each proved one `let` at a time: `extract_lets`, then the hom lemma of each
  operation).

`Dsig.Verifier.FlatFS` (the flat verifier's logging instance) and a recording instance state
their runs of `receive` through `receive_hom`.
-/

namespace Dsig.Verifier.ArxCRecord

open Dsig.Verifier.ArxC

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- A map between two instances that commutes with every operation the receiver uses and reads
    the same words. -/
structure Hom {H₁ T₁ H₂ T₂ : Type} [ArxC.Ops H₁ T₁] [ArxC.Ops H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop where
  mul : ∀ a b, φ (ArxC.Ops.mul a b) = ArxC.Ops.mul (φ a) (φ b)
  add : ∀ a b, φ (ArxC.Ops.add a b) = ArxC.Ops.add (φ a) (φ b)
  sub : ∀ a b, φ (ArxC.Ops.sub a b) = ArxC.Ops.sub (φ a) (φ b)
  zero : φ (ArxC.Ops.zero (H := H₁)) = ArxC.Ops.zero
  one : φ (ArxC.Ops.one (H := H₁)) = ArxC.Ops.one
  inv : ∀ a, φ (ArxC.Ops.inv a) = ArxC.Ops.inv (φ a)
  node : ∀ i, φ (ArxC.Ops.node (T := T₁) i) = ArxC.Ops.node (T := T₂) i
  skipPt : ∀ j, φ (ArxC.Ops.skipPt (T := T₁) j) = ArxC.Ops.skipPt (T := T₂) j
  pinPt : ∀ i, φ (ArxC.Ops.pinPt (T := T₁) i) = ArxC.Ops.pinPt (T := T₂) i
  eqIdx : ∀ t b n i, φ (ArxC.Ops.eqIdx (H := H₁) t b n i) = ArxC.Ops.eqIdx (H := H₂) (ψ t) b n i
  word : ∀ i, ArxC.Ops.word H₁ i = ArxC.Ops.word H₂ i
  push : ∀ t h, ψ (ArxC.Ops.push t h) = ArxC.Ops.push (ψ t) (φ h)
  get : ∀ t i, φ (ArxC.Ops.get t i) = ArxC.Ops.get (ψ t) i
  len : ∀ t, ArxC.Ops.len (H := H₂) (ψ t) = ArxC.Ops.len (H := H₁) t
  recv : ∀ t tag k, ψ (ArxC.Ops.recv (H := H₁) t tag k) = ArxC.Ops.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (ArxC.Ops.draw (H := H₁) t) = ArxC.Ops.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (ArxC.Ops.assertZero t h) = ArxC.Ops.assertZero (ψ t) (φ h)
  eqPush : ∀ t b n, ψ (ArxC.Ops.eqPush (H := H₁) t b n) = ArxC.Ops.eqPush (H := H₂) (ψ t) b n
  dot : ∀ t x y n, φ (ArxC.Ops.dot t x y n) = ArxC.Ops.dot (ψ t) x y n
  vadd : ∀ t x y z n, ψ (ArxC.Ops.vadd (H := H₁) t x y z n) = ArxC.Ops.vadd (H := H₂) (ψ t) x y z n
  msum : ∀ t x m n, φ (ArxC.Ops.msum t x m n) = ArxC.Ops.msum (ψ t) x m n

theorem loop_unfold {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc = if i < n then loop n f (i + 1) (f acc i) else acc := by
  conv => lhs; rw [loop]
  by_cases h : i < n <;> simp [h]

/-- **A map carried through a loop** whose step it commutes with. -/
theorem loop_hom {α β : Type} (g : α → β) (n : UInt64) (f₁ : α → UInt64 → α) (f₂ : β → UInt64 → β)
    (hf : ∀ a i, g (f₁ a i) = f₂ (g a) i) (i : UInt64) (acc : α) :
    g (loop n f₁ i acc) = loop n f₂ i (g acc) := by
  induction i, acc using loop.induct n f₁ with
  | case1 i acc hi ih =>
    rw [loop_unfold n f₁ i acc, loop_unfold n f₂ i (g acc)]
    simp only [hi, ↓reduceIte, ih, hf]
  | case2 i acc hi =>
    rw [loop_unfold n f₁ i acc, loop_unfold n f₂ i (g acc)]
    simp only [hi, ↓reduceIte]

/-- `loop_hom` with the image of the start named. -/
theorem loop_map {α β : Type} (g : α → β) (n : UInt64) (f₁ : α → UInt64 → α) (f₂ : β → UInt64 → β)
    (hf : ∀ a i, g (f₁ a i) = f₂ (g a) i) (i : UInt64) (acc : α) (acc' : β) (ha : g acc = acc') :
    g (loop n f₁ i acc) = loop n f₂ i acc' := by
  rw [loop_hom g n f₁ f₂ hf, ha]

section hom

variable {H₁ T₁ H₂ T₂ : Type} [ArxC.Ops H₁ T₁] [ArxC.Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

/- `words_hom`: every reading of the statement's words unfolded to `Ops.word`, then the words of
the two instances identified (`Hom.word`), the decidability instances of the conditions included. -/
set_option hygiene false in
macro "words_hom" : tactic => `(tactic| (
  (try delta opFast segSrc segBrk termSrc termBrk regAt regFast wordAt wordFast rowVars splitOk opOk regOk)
  (try delta constOp sarW shApply maskW slotPos committed ArxC.split hvOf advised termCode termReg termsAt)
  (try delta c0 constAt outReg outsAt opC opB opA tagOf opsAt lpOf nTerms kvOf sbOf saOf nAdv parts nOut)
  (try delta nOps nIn wOf rd lagBW lagPW)
  (try (
    have hw : (ArxC.Ops.word H₁ : UInt64 → UInt64) = ArxC.Ops.word H₂ := funext hφ.word
    generalize (ArxC.Ops.word H₁ : UInt64 → UInt64) = w at hw ⊢
    subst hw
    rfl))))

/-! ## Handles, the scratch list and the kernels -/

theorem zero_hom : φ (ArxC.zero (H := H₁)) = ArxC.zero := hφ.zero
theorem one_hom : φ (ArxC.one (H := H₁)) = ArxC.one := hφ.one

theorem top_hom (t : T₁) : φ (top (H := H₁) t) = top (H := H₂) (ψ t) := by
  unfold top; rw [hφ.get, hφ.len]

theorem sum_hom (n : UInt64) (f : UInt64 → H₁) : φ (sum n f) = sum n fun i => φ (f i) := by
  unfold sum
  exact loop_map φ n _ _ (fun a i => hφ.add a (f i)) 0 _ _ (zero_hom hφ)

theorem prod_hom (n : UInt64) (f : UInt64 → H₁) : φ (prod n f) = prod n fun i => φ (f i) := by
  unfold prod
  exact loop_map φ n _ _ (fun a i => hφ.mul a (f i)) 0 _ _ (one_hom hφ)

theorem pushAll_hom (t : T₁) (n : UInt64) (f : T₁ → UInt64 → H₁) (f' : T₂ → UInt64 → H₂)
    (hf : ∀ t i, φ (f t i) = f' (ψ t) i) : ψ (pushAll t n f) = pushAll (ψ t) n f' := by
  unfold pushAll
  exact loop_hom ψ n _ _ (fun a i => by rw [hφ.push, hf]) 0 t

/-- The pushes and loops of fixed shape the receiver makes, in a form `simp` rewrites with. -/
theorem pushGet_hom (t : T₁) (n b : UInt64) :
    ψ (pushAll (H := H₁) t n fun t' i => ArxC.Ops.get t' (b + i)) =
      pushAll (H := H₂) (ψ t) n fun t' i => ArxC.Ops.get t' (b + i) :=
  pushAll_hom hφ _ _ _ _ fun _ _ => hφ.get _ _

theorem pushZero_hom (t : T₁) (n : UInt64) :
    ψ (pushAll (H := H₁) t n fun _ _ => ArxC.zero) = pushAll (H := H₂) (ψ t) n fun _ _ => ArxC.zero :=
  pushAll_hom hφ _ _ _ _ fun _ _ => zero_hom hφ

theorem pushPin_hom (t : T₁) (n : UInt64) :
    ψ (pushAll (H := H₁) t n fun _ i => ArxC.Ops.pinPt (T := T₁) i) =
      pushAll (H := H₂) (ψ t) n fun _ i => ArxC.Ops.pinPt (T := T₂) i :=
  pushAll_hom hφ _ _ _ _ fun _ _ => hφ.pinPt _

theorem loopDraw_hom (t : T₁) (n i : UInt64) :
    ψ (loop n (fun (t' : T₁) _ => ArxC.Ops.draw (H := H₁) t') i t) =
      loop n (fun (t' : T₂) _ => ArxC.Ops.draw (H := H₂) t') i (ψ t) :=
  loop_hom ψ n _ _ (fun a _ => hφ.draw a) i t

theorem loopRecv_hom (t : T₁) (n i tag k : UInt64) :
    ψ (loop n (fun (t' : T₁) _ => ArxC.Ops.recv (H := H₁) t' tag k) i t) =
      loop n (fun (t' : T₂) _ => ArxC.Ops.recv (H := H₂) t' tag k) i (ψ t) :=
  loop_hom ψ n _ _ (fun a _ => hφ.recv a tag k) i t

theorem pow_hom (h : H₁) (k : UInt64) : φ (pow h k) = pow (φ h) k := by
  unfold pow; rw [prod_hom hφ]

/-! ## `eq` -/

theorem eqTerm_hom (t : T₁) (xb yb k : UInt64) : φ (eqTerm t xb yb k) = eqTerm (H := H₂) (ψ t) xb yb k := by
  unfold eqTerm; simp only [hφ.add, hφ.sub, hφ.mul, hφ.get, one_hom hφ]

theorem eqFrom_hom (t : T₁) (xb yb k : UInt64) (acc : H₁) :
    φ (eqFrom t xb yb k acc) = eqFrom (ψ t) xb yb k (φ acc) := by
  conv => lhs; rw [eqFrom]
  conv => rhs; rw [eqFrom]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte, eqFrom_hom t xb yb (k - 1), hφ.mul, eqTerm_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

theorem eqVec_hom (t : T₁) (xb yb n : UInt64) : φ (eqVec t xb yb n) = eqVec (H := H₂) (ψ t) xb yb n := by
  unfold eqVec; rw [eqFrom_hom hφ, one_hom hφ]

theorem onePlus_hom (t : T₁) (xb lo hi : UInt64) :
    φ (onePlus (H := H₁) t xb lo hi) = onePlus (H := H₂) (ψ t) xb lo hi := by
  unfold onePlus; simp only [prod_hom hφ, hφ.add, one_hom hφ, hφ.get]

/-! ## The skip domain's Lagrange weights and the rounds -/

theorem lagTab_hom (t : T₁) (lam : UInt64) : ψ (lagTab (H := H₁) t lam) = lagTab (H := H₂) (ψ t) lam := by
  unfold lagTab
  extract_lets L t1 t2 t3 t4 c128 c256 t5 L' t1' t2' t3' t4' c128' c256' t5'
  have hL : L' = L := hφ.len t
  have h1 : ψ t1 = t1' := by
    simp only [t1, t1']
    exact pushAll_hom hφ _ _ _ _ fun t i => by simp only [hφ.add, hφ.get, hφ.skipPt]
  have h2 : ψ t2 = t2' := by
    simp only [t2, t2', hL]; rw [← h1]
    exact pushAll_hom hφ _ _ _ _ fun t j => by simp only [apply_ite φ, one_hom hφ, hφ.mul, hφ.get]
  have h3 : ψ t3 = t3' := by
    simp only [t3, t3', hL]; rw [← h2]
    exact pushAll_hom hφ _ _ _ _ fun t j => by simp only [apply_ite φ, one_hom hφ, hφ.mul, hφ.get]
  have h4 : ψ t4 = t4' := by
    simp only [t4, t4', hL]; rw [← h3]
    exact pushAll_hom hφ _ _ _ _ fun t j => by simp only [apply_ite φ, one_hom hφ, hφ.mul, hφ.get]
  have hc128 : φ c128 = c128' := by simp only [c128, c128', hφ.inv, prod_hom hφ, hφ.skipPt]
  have hc256 : φ c256 = c256' := by simp only [c256, c256', hφ.inv, prod_hom hφ, hφ.skipPt]
  have h5 : ψ t5 = t5' := by
    simp only [t5, t5', hL]; rw [← h4]
    exact pushAll_hom hφ _ _ _ _ fun t j => by simp only [hφ.mul, hφ.get, hc128]
  simp only [hL]; rw [← h5]
  exact pushAll_hom hφ _ _ _ _ fun t j => by simp only [hφ.mul, hφ.get, hc256]

theorem pskip_hom (f : UInt64 → H₁) (i n : UInt64) : φ (pskip f i n) = pskip (fun k => φ (f k)) i n := by
  unfold pskip
  exact loop_map φ n _ _ (fun a k => by rw [hφ.mul, apply_ite φ, one_hom hφ]) 0 _ _ (one_hom hφ)

theorem denTab_hom (t : T₁) : ψ (denTab (H := H₁) t) = denTab (H := H₂) (ψ t) := by
  unfold denTab
  exact pushAll_hom hφ _ _ _ _ fun t e => by simp only [hφ.inv, pskip_hom hφ, hφ.sub, hφ.node]

theorem decoded_hom (claim m0 m1 m2 : H₁) (i : UInt64) :
    φ (decoded claim m0 m1 m2 i) = decoded (φ claim) (φ m0) (φ m1) (φ m2) i := by
  unfold decoded; simp only [apply_ite φ, hφ.sub]

theorem nodeNext_hom (t : T₁) (dn n : UInt64) (claim m0 m1 m2 r : H₁) :
    φ (nodeNext t dn n claim m0 m1 m2 r) = nodeNext (ψ t) dn n (φ claim) (φ m0) (φ m1) (φ m2) (φ r) := by
  unfold nodeNext
  simp only [sum_hom hφ, hφ.mul, decoded_hom hφ, pskip_hom hφ, hφ.sub, hφ.node, hφ.get]

theorem cubicRounds_hom (t : T₁) (dn : UInt64) (claim : H₁) (vars tag : UInt64) :
    ψ (cubicRounds t dn claim vars tag) = cubicRounds (ψ t) dn (φ claim) vars tag := by
  unfold cubicRounds
  refine loop_map ψ vars _ _ (fun a i => ?_) 0 _ _ (hφ.push _ _)
  simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, nodeNext_hom hφ, hφ.get, top_hom hφ]

theorem quadRounds_hom (t : T₁) (dn : UInt64) (claim : H₁) (vars tag : UInt64) :
    ψ (quadRounds t dn claim vars tag) = quadRounds (ψ t) dn (φ claim) vars tag := by
  unfold quadRounds
  refine loop_map ψ vars _ _ (fun a i => ?_) 0 _ _ (hφ.push _ _)
  simp only [← hφ.len, hφ.push, hφ.draw, hφ.recv, nodeNext_hom hφ, hφ.get, top_hom hφ, zero_hom hφ]

theorem pointOf_hom (t : T₁) (rb w vars : UInt64) :
    ψ (pointOf (H := H₁) t rb w vars) = pointOf (H := H₂) (ψ t) rb w vars := by
  unfold pointOf; exact pushAll_hom hφ _ _ _ _ (fun t i => hφ.get _ _)

/-! ## The slot weights -/

theorem xAt_hom (t : T₁) (tb lo nv pos : UInt64) :
    φ (xAt (H := H₁) t tb lo nv pos) = xAt (H := H₂) (ψ t) tb lo nv pos := by
  unfold xAt; simp only [apply_ite φ, hφ.get, zero_hom hφ]

theorem rbit_hom (t : T₁) (tb lo nv RB r b : UInt64) :
    φ (rbit (H := H₁) t tb lo nv RB r b) = rbit (H := H₂) (ψ t) tb lo nv RB r b := by
  unfold rbit; simp only [apply_ite φ, xAt_hom hφ, hφ.get]; words_hom

theorem sbit_hom (t : T₁) (tb lo nv RB r code b : UInt64) :
    φ (sbit (H := H₁) t tb lo nv RB r code b) = sbit (H := H₂) (ψ t) tb lo nv RB r code b := by
  unfold sbit; simp only [apply_ite φ, rbit_hom hφ, zero_hom hφ]; words_hom

theorem abit_hom (t : T₁) (tb lo nv a b : UInt64) :
    φ (abit (H := H₁) t tb lo nv a b) = abit (H := H₂) (ψ t) tb lo nv a b := by
  unfold abit; simp only [xAt_hom hφ]; words_hom

theorem carry_hom (t : T₁) (tb lo nv a b : UInt64) :
    φ (carry (H := H₁) t tb lo nv a b) = carry (H := H₂) (ψ t) tb lo nv a b := by
  unfold carry; simp only [apply_ite φ, abit_hom hφ, zero_hom hφ]

theorem opBit_hom (t : T₁) (tb lo nv RB o a b : UInt64) :
    φ (opBit (H := H₁) t tb lo nv RB o a b) = opBit (H := H₂) (ψ t) tb lo nv RB o a b := by
  unfold opBit
  simp only [apply_ite φ, hφ.add, rbit_hom hφ, carry_hom hφ, sum_hom hφ, sbit_hom hφ, abit_hom hφ, zero_hom hφ]
  words_hom

theorem linSegs_hom_k (tb lo nv RB Z o : UInt64) : ∀ k s (t : T₁), (wOf H₁ - s).toNat = k →
    ψ (linSegs (H := H₁) t tb lo nv RB Z o s) = linSegs (H := H₂) (ψ t) tb lo nv RB Z o s := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s t hk
    conv => lhs; rw [linSegs]
    conv => rhs; rw [linSegs]
    have hw : wOf H₂ = wOf H₁ := (hφ.word 0).symm
    by_cases h : s < wOf H₁
    · have h' : s < wOf H₂ := hw ▸ h
      simp only [h, h', ↓reduceDIte]
      rw [ih _ (by rw [← hk]; exact seg_lt h) _ _ rfl, hφ.vadd]
      words_hom
    · have h' : ¬ s < wOf H₂ := hw ▸ h
      simp only [h, h', ↓reduceDIte]

theorem linSegs_hom (t : T₁) (tb lo nv RB Z o s : UInt64) :
    ψ (linSegs (H := H₁) t tb lo nv RB Z o s) = linSegs (H := H₂) (ψ t) tb lo nv RB Z o s :=
  linSegs_hom_k hφ tb lo nv RB Z o _ s t rfl

theorem opRegs_hom (t : T₁) (tb lo nv RB Z o a : UInt64) :
    ψ (opRegs (H := H₁) t tb lo nv RB Z o a) = opRegs (H := H₂) (ψ t) tb lo nv RB Z o a := by
  unfold opRegs; simp only [apply_ite ψ, hφ.vadd, linSegs_hom hφ]; words_hom

theorem regsFrom_hom_k (tb lo nv RB Z : UInt64) : ∀ k o a (t : T₁), (nOps H₁ - o).toNat = k →
    ψ (regsFrom (H := H₁) t tb lo nv RB Z o a) = regsFrom (H := H₂) (ψ t) tb lo nv RB Z o a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro o a t hk
    conv => lhs; rw [regsFrom]
    conv => rhs; rw [regsFrom]
    have hn : nOps H₂ = nOps H₁ := (hφ.word 2).symm
    by_cases h : o < nOps H₁
    · have h' : o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]
      rw [ih _ (by rw [← hk]; exact sub_succ_lt h) _ _ _ rfl, apply_ite ψ, opRegs_hom hφ,
        pushAll_hom hφ _ _ _ (fun t' b => opBit (H := H₂) t' tb lo nv RB o a b) (fun t' b => opBit_hom hφ _ _ _ _ _ _ _ _)]
      words_hom
    · have h' : ¬ o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]

theorem regsFrom_hom (t : T₁) (tb lo nv RB Z o a : UInt64) :
    ψ (regsFrom (H := H₁) t tb lo nv RB Z o a) = regsFrom (H := H₂) (ψ t) tb lo nv RB Z o a :=
  regsFrom_hom_k hφ tb lo nv RB Z _ o a t rfl

theorem tw_hom (t : T₁) (cw s j b : UInt64) : φ (tw (H := H₁) t cw s j b) = tw (H := H₂) (ψ t) cw s j b := by
  unfold tw; rw [hφ.get]; words_hom

theorem sideTabs_hom (t : T₁) (bw g eb he : UInt64) :
    ψ (sideTabs (H := H₁) t bw g eb he) = sideTabs (H := H₂) (ψ t) bw g eb he := by
  unfold sideTabs
  extract_lets w L t1 w' L' t1'
  have hw : w' = w := by simp only [w, w']; words_hom
  have hL : L' = L := hφ.len t
  have h1 : ψ t1 = t1' := by
    simp only [t1, t1', hw]
    exact pushAll_hom hφ _ _ _ _ fun t i => by simp only [sum_hom hφ, hφ.mul, hφ.eqIdx, hφ.get]; words_hom
  simp only [hw, hL]; rw [← h1]
  exact pushAll_hom hφ _ _ _ _ fun t i => by simp only [apply_ite φ, hφ.mul, hφ.add, one_hom hφ, hφ.get]

theorem opTerm_hom (t : T₁) (tb lo nv RB cw o a : UInt64) :
    φ (opTerm (H := H₁) t tb lo nv RB cw o a) = opTerm (H := H₂) (ψ t) tb lo nv RB cw o a := by
  unfold opTerm
  simp only [apply_ite φ, sum_hom hφ, hφ.add, hφ.mul, tw_hom hφ, rbit_hom hφ, abit_hom hφ, carry_hom hφ,
    zero_hom hφ]
  words_hom

theorem opTermV_hom (t : T₁) (tb lo nv RB Z cw o a : UInt64) :
    φ (opTermV (H := H₁) t tb lo nv RB Z cw o a) = opTermV (H := H₂) (ψ t) tb lo nv RB Z cw o a := by
  unfold opTermV; simp only [apply_ite φ, hφ.add, hφ.dot, zero_hom hφ]; words_hom

theorem opsSum_hom_k (t : T₁) (tb lo nv RB Z cw sk kv1 : UInt64) : ∀ k o a (acc : H₁), (nOps H₁ - o).toNat = k →
    φ (opsSum t tb lo nv RB Z cw sk kv1 o a acc) = opsSum (ψ t) tb lo nv RB Z cw sk kv1 o a (φ acc) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro o a acc hk
    conv => lhs; rw [opsSum]
    conv => rhs; rw [opsSum]
    have hn : nOps H₂ = nOps H₁ := (hφ.word 2).symm
    by_cases h : o < nOps H₁
    · have h' : o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]
      rw [ih _ (by rw [← hk]; exact sub_succ_lt h) _ _ _ rfl]
      simp only [apply_ite φ, hφ.add, hφ.mul, hφ.eqIdx, opTermV_hom hφ, opTerm_hom hφ]
      words_hom
    · have h' : ¬ o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]

theorem opsSum_hom (t : T₁) (tb lo nv RB Z cw sk kv1 o a : UInt64) (acc : H₁) :
    φ (opsSum t tb lo nv RB Z cw sk kv1 o a acc) = opsSum (ψ t) tb lo nv RB Z cw sk kv1 o a (φ acc) :=
  opsSum_hom_k hφ t tb lo nv RB Z cw sk kv1 _ o a acc rfl

theorem runSum_hom (t : T₁) (tb lo nv RB Z cw sk kv1 : UInt64) :
    φ (runSum t tb lo nv RB Z cw sk kv1) = runSum (ψ t) tb lo nv RB Z cw sk kv1 := by
  unfold runSum
  simp only [hφ.add, opsSum_hom hφ, zero_hom hφ, sum_hom hφ, hφ.mul, hφ.eqIdx, apply_ite φ, hφ.dot, tw_hom hφ,
    xAt_hom hφ, rbit_hom hφ]
  words_hom

theorem wdot_hom (t : T₁) (cw s j x : UInt64) : φ (wdot (H := H₁) t cw s j x) = wdot (H := H₂) (ψ t) cw s j x := by
  unfold wdot; rw [hφ.msum]; words_hom

theorem opConst_hom (t : T₁) (cw o a : UInt64) : φ (opConst (H := H₁) t cw o a) = opConst (H := H₂) (ψ t) cw o a := by
  unfold opConst; simp only [apply_ite φ, hφ.add, wdot_hom hφ, zero_hom hφ]; words_hom

theorem constsFrom_hom_k (t : T₁) (cw sk kv1 : UInt64) : ∀ k o a (acc : H₁), (nOps H₁ - o).toNat = k →
    φ (constsFrom t cw sk kv1 o a acc) = constsFrom (ψ t) cw sk kv1 o a (φ acc) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro o a acc hk
    conv => lhs; rw [constsFrom]
    conv => rhs; rw [constsFrom]
    have hn : nOps H₂ = nOps H₁ := (hφ.word 2).symm
    by_cases h : o < nOps H₁
    · have h' : o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]
      rw [ih _ (by rw [← hk]; exact sub_succ_lt h) _ _ _ rfl]
      simp only [apply_ite φ, hφ.add, hφ.mul, hφ.eqIdx, opConst_hom hφ]
      words_hom
    · have h' : ¬ o < nOps H₂ := hn ▸ h
      simp only [h, h', ↓reduceDIte]

theorem constsFrom_hom (t : T₁) (cw sk kv1 o a : UInt64) (acc : H₁) :
    φ (constsFrom t cw sk kv1 o a acc) = constsFrom (ψ t) cw sk kv1 o a (φ acc) :=
  constsFrom_hom_k hφ t cw sk kv1 _ o a acc rfl

theorem cstSum_hom (t : T₁) (cw sk kv1 : UInt64) : φ (cstSum t cw sk kv1) = cstSum (ψ t) cw sk kv1 := by
  unfold cstSum
  simp only [hφ.add, constsFrom_hom hφ, zero_hom hφ, sum_hom hφ, hφ.mul, hφ.eqIdx, wdot_hom hφ]
  words_hom

theorem finW_hom (t : T₁) (eqts : H₁) (al sb V m vm : UInt64) :
    φ (finW t eqts al sb V m vm) = finW (ψ t) (φ eqts) al sb V m vm := by
  unfold finW; simp only [hφ.mul, pow_hom hφ, hφ.get, onePlus_hom hφ]

/-! ## The receiver -/

/- `rstep x x'`: one `let` of a definition, unfolded at both instances, the map pushed inward
through the operations and the hom lemmas, the equations of the `let`s before it used. -/
set_option hygiene false in
macro "rstep " x:ident x':ident : tactic => `(tactic| (
  simp only [$x:ident, $x':ident, *, hφ.draw, hφ.recv, hφ.push, hφ.assertZero, hφ.get, hφ.add, hφ.sub,
    hφ.mul, hφ.eqPush, ← hφ.len, top_hom hφ, one_hom hφ, zero_hom hφ, sum_hom hφ, pow_hom hφ, eqVec_hom hφ,
    onePlus_hom hφ, finW_hom hφ, denTab_hom hφ, lagTab_hom hφ, cubicRounds_hom hφ, quadRounds_hom hφ,
    pointOf_hom hφ, sideTabs_hom hφ, regsFrom_hom hφ, runSum_hom hφ, cstSum_hom hφ, pushGet_hom hφ,
    pushZero_hom hφ, pushPin_hom hφ, loopDraw_hom hφ, loopRecv_hom hφ, apply_ite φ, apply_ite ψ]
  all_goals words_hom))

/- `rfin`: the body after the last `let`, as `rstep`. -/
set_option hygiene false in
macro "rfin" : tactic => `(tactic| (
  simp only [*, hφ.draw, hφ.recv, hφ.push, hφ.assertZero, hφ.get, hφ.add, hφ.sub,
    hφ.mul, hφ.eqPush, ← hφ.len, top_hom hφ, one_hom hφ, zero_hom hφ, sum_hom hφ, pow_hom hφ, eqVec_hom hφ,
    onePlus_hom hφ, finW_hom hφ, cstSum_hom hφ, pushGet_hom hφ, apply_ite φ, apply_ite ψ]
  all_goals words_hom))

/-- **The outer zerocheck commutes with the map.** -/
theorem outer_hom (t0 : T₁) : ψ (outer (H := H₁) t0) = outer (H := H₂) (ψ t0) := by
  unfold outer
  extract_lets M hv kv1 V d tau t1 t2 al t3 t4 lam t5 dn t5x lg t6 qlam rc t7 red1 sB t8 fB t9 eqts
    M' hv' kv1' V' d' tau' t1' t2' al' t3' t4' lam' t5' dn' t5x' lg' t6' qlam' rc' t7' red1' sB' t8' fB' t9' eqts'
  have h_M : M = M' := by rstep M M'
  have h_hv : hv = hv' := by rstep hv hv'
  have h_kv1 : kv1 = kv1' := by rstep kv1 kv1'
  have h_V : V = V' := by rstep V V'
  have h_d : d = d' := by rstep d d'
  have h_tau : tau = tau' := by rstep tau tau'
  have h_t1 : ψ t1 = t1' := by rstep t1 t1'
  have h_t2 : ψ t2 = t2' := by rstep t2 t2'
  have h_al : al = al' := by rstep al al'
  have h_t3 : ψ t3 = t3' := by rstep t3 t3'
  have h_t4 : ψ t4 = t4' := by rstep t4 t4'
  have h_lam : lam = lam' := by rstep lam lam'
  have h_t5 : ψ t5 = t5' := by rstep t5 t5'
  have h_dn : dn = dn' := by rstep dn dn'
  have h_t5x : ψ t5x = t5x' := by rstep t5x t5x'
  have h_lg : lg = lg' := by rstep lg lg'
  have h_t6 : ψ t6 = t6' := by rstep t6 t6'
  have h_qlam : φ qlam = qlam' := by rstep qlam qlam'
  have h_rc : rc = rc' := by rstep rc rc'
  have h_t7 : ψ t7 = t7' := by rstep t7 t7'
  have h_red1 : φ red1 = red1' := by rstep red1 red1'
  have h_sB : sB = sB' := by rstep sB sB'
  have h_t8 : ψ t8 = t8' := by rstep t8 t8'
  have h_fB : fB = fB' := by rstep fB fB'
  have h_t9 : ψ t9 = t9' := by rstep t9 t9'
  have h_eqts : φ eqts = eqts' := by rstep eqts eqts'
  rfin

/-- **The key part at the row point commutes with the map.** -/
theorem keyCst_hom (t : T₁) (bw g sB : UInt64) :
    ψ (keyCst (H := H₁) t bw g sB) = keyCst (H := H₂) (ψ t) bw g sB := by
  unfold keyCst
  extract_lets pc t1 pc' t1'
  have h_pc : pc = pc' := by rstep pc pc'
  have h_t1 : ψ t1 = t1' := by rstep t1 t1'
  rfin

/-- **The key part at the positions point commutes with the map.** -/
theorem keyW_hom (t : T₁) (bw g sB rho : UInt64) :
    ψ (keyW (H := H₁) t bw g sB rho) = keyW (H := H₂) (ψ t) bw g sB rho := by
  unfold keyW
  extract_lets w hv kv1 sa sbv sp Z tz ca t1a ea t1 ra t2 wA cb t3a eb t3 rb t4 z wB
    w' hv' kv1' sa' sbv' sp' Z' tz' ca' t1a' ea' t1' ra' t2' wA' cb' t3a' eb' t3' rb' t4' z' wB'
  have h_w : w = w' := by rstep w w'
  have h_hv : hv = hv' := by rstep hv hv'
  have h_kv1 : kv1 = kv1' := by rstep kv1 kv1'
  have h_sa : sa = sa' := by rstep sa sa'
  have h_sbv : sbv = sbv' := by rstep sbv sbv'
  have h_sp : sp = sp' := by rstep sp sp'
  have h_Z : Z = Z' := by rstep Z Z'
  have h_tz : ψ tz = tz' := by rstep tz tz'
  have h_ca : ca = ca' := by rstep ca ca'
  have h_t1a : ψ t1a = t1a' := by rstep t1a t1a'
  have h_ea : ea = ea' := by rstep ea ea'
  have h_t1 : ψ t1 = t1' := by rstep t1 t1'
  have h_ra : ra = ra' := by rstep ra ra'
  have h_t2 : ψ t2 = t2' := by rstep t2 t2'
  have h_wA : φ wA = wA' := by rstep wA wA'
  have h_cb : cb = cb' := by rstep cb cb'
  have h_t3a : ψ t3a = t3a' := by rstep t3a t3a'
  have h_eb : eb = eb' := by rstep eb eb'
  have h_t3 : ψ t3 = t3' := by rstep t3 t3'
  have h_rb : rb = rb' := by rstep rb rb'
  have h_t4 : ψ t4 = t4' := by rstep t4 t4'
  have h_z : φ z = z' := by rstep z z'
  have h_wB : φ wB = wB' := by rstep wB wB'
  rfin

/-- **The receiver commutes with the map**: one equation per `let` of `receive` (`extract_lets`),
each closed by the hom lemma of its operation and the equations before it. -/
theorem receive_hom (t : T₁) : ψ (receive (H := H₁) t) = receive (H := H₂) (ψ t) := by
  unfold receive
  extract_lets M hv V sa sp per P tau dn lg sB fB t10 g t11 gam g3 bw t12 cst target rq t13 red2 rho t14 vB
    t15 t19 n19 wA wB t20 t21 t22
    M' hv' V' sa' sp' per' P' tau' dn' lg' sB' fB' t10' g' t11' gam' g3' bw' t12' cst' target' rq' t13' red2'
    rho' t14' vB' t15' t19' n19' wA' wB' t20' t21' t22'
  have h_M : M = M' := by rstep M M'
  have h_hv : hv = hv' := by rstep hv hv'
  have h_V : V = V' := by rstep V V'
  have h_sa : sa = sa' := by rstep sa sa'
  have h_sp : sp = sp' := by rstep sp sp'
  have h_per : per = per' := by rstep per per'
  have h_P : P = P' := by rstep P P'
  have h_tau : tau = tau' := by rstep tau tau'
  have h_dn : dn = dn' := by rstep dn dn'
  have h_lg : lg = lg' := by rstep lg lg'
  have h_sB : sB = sB' := by rstep sB sB'
  have h_fB : fB = fB' := by rstep fB fB'
  have h_t10 : ψ t10 = t10' := by simp only [t10, t10', outer_hom hφ]
  have h_g : g = g' := by rstep g g'
  have h_t11 : ψ t11 = t11' := by rstep t11 t11'
  have h_gam : φ gam = gam' := by rstep gam gam'
  have h_g3 : φ g3 = g3' := by rstep g3 g3'
  have h_bw : bw = bw' := by rstep bw bw'
  have h_t12 : ψ t12 = t12' := by simp only [t12, t12', keyCst_hom hφ, *]
  have h_cst : φ cst = cst' := by rstep cst cst'
  have h_target : φ target = target' := by rstep target target'
  have h_rq : rq = rq' := by rstep rq rq'
  have h_t13 : ψ t13 = t13' := by rstep t13 t13'
  have h_red2 : φ red2 = red2' := by rstep red2 red2'
  have h_rho : rho = rho' := by rstep rho rho'
  have h_t14 : ψ t14 = t14' := by rstep t14 t14'
  have h_vB : vB = vB' := by rstep vB vB'
  have h_t15 : ψ t15 = t15' := by rstep t15 t15'
  have h_t19 : ψ t19 = t19' := by simp only [t19, t19', keyW_hom hφ, *]
  have h_n19 : n19 = n19' := by rstep n19 n19'
  have h_wA : φ wA = wA' := by rstep wA wA'
  have h_wB : φ wB = wB' := by rstep wB wB'
  have h_t20 : ψ t20 = t20' := by rstep t20 t20'
  have h_t21 : ψ t21 = t21' := by rstep t21 t21'
  have h_t22 : ψ t22 = t22' := by rstep t22 t22'
  rfin

end hom

#assert_std_axioms loop_hom loop_map sum_hom prod_hom pushAll_hom lagTab_hom cubicRounds_hom quadRounds_hom
  linSegs_hom regsFrom_hom sideTabs_hom opTermV_hom opsSum_hom runSum_hom cstSum_hom outer_hom keyCst_hom
  keyW_hom receive_hom

end Dsig.Verifier.ArxCRecord
