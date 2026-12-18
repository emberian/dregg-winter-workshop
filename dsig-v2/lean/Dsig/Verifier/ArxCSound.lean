import Dsig.Verifier.ArxC
import Dsig.Compiler.ArxSkipSound
import Dsig.Piop.TwistNodes
import Dsig.Tactics.StdAxioms

/-! # The compiled `ArxCo` receiver's kernels against their definitions

`Dsig.Verifier.ArxC` is the scalar code of `ArxCo::verify_in`; its operations act on handles and
on tokens of a scratch list. Here they act on a field `F` (`Dsig.Piop.LawfulField`) itself and
on a state `St` (`Model`, `Tok`): the field operations and inverse, `node`, `skipPt` and `pinPt`
as the environment's constants, `eqIdx` as `Dsig.Piop.Twist.eqTab` of the scratch entries it
names, the scratch list with `push` appending and `get` reading an entry (zero past the end),
`recv` appending the first `k` values of the prover's next message (the `n`-th, after the
challenges drawn so far), `draw` appending the next challenge, and `assertZero` conjoining
`h = 0` to the state's verdict. That the Rust operations
compute these (`dsig-slab/src/arx/lean.rs` over `intmul_lean`'s arena: products, sums and
inverses of `GF(2^320)`, `Field::domain_node`, the skip domain's points, `eq` tables, the
transcript's absorb and draw in this order, a list that refuses a stale token) is the kernels'
contract outside the proof, discharged by that module and its test
`arx::lean::tests::the_compiled_receiver_returns_the_prover_s_claims`.

* `pskip_eq`: `pskip` is `Dsig.Piop.Twist.prodSkip`.
* `nodeNext_cubic`, `nodeNext_quad`: a compiled round's next claim, with `denTab`'s inverse
  denominators, is `Dsig.Piop.Twist.nodeNext`, the step of the node-value sum-check
  `scRunNodes`, which `Dsig.Piop.Twist.scRunNodes_eq_scRun` identifies with the coefficient
  sum-check `scRun` of `Dsig.Spine.IntMulSound.scRed` and `Dsig.Compiler.ArxSkipSound.rowsRed`.
* `denTab_getD`: the table's entries are those inverse denominators.
* `pre_suf`, `pre_shift`, `prod_eq`: the factorisation `lagTab` computes its weights by: the
  prefix product `P_j` times the suffix product from the top is `prodSkip D j hi`, and the
  product of `s_(u+1)` over `u < m` is `prodSkip s 0 (m + 1)`; so `lagTab`'s bit weight is
  `c₁₂₈ Π_{k < 128, k ≠ j} (z + s_k)` (`bwOf`), which `ArxSkipSound.lagW_bits` equates with
  `lagW 128 j z`, and its point weight is `pwOf`, `lagW 256 (128 + i) z` by `lagW_points`.
  That `lagTab` pushes exactly these entries is `Dsig.Verifier.ArxCLag.lagTab_eq`; the
  receiver's other steps are in `Dsig.Verifier.ArxCRun`.
-/

namespace Dsig.Verifier.ArxCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Loops and `UInt64` arithmetic -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    ArxC.loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using ArxC.loop.induct n f with
  | case1 i acc h ih =>
    rw [ArxC.loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [ArxC.loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

/-- A loop from zero is the fold over its indices. -/
theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    ArxC.loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

theorem u_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem u_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u_beq (k : Nat) (i : UInt64) (hk : k < 2 ^ 64) : (UInt64.ofNat k == i) = decide (k = i.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, u_ofNat hk]

/-! ## The model -/

variable {F : Type} [LawfulField F]

/-- The environment of an evaluation: the interpolation nodes, the skip domain's points and
pinned coordinates, the statement's words, the prover's strategy (`P pref n`: its `n`-th message,
counted from zero, when the challenges drawn so far are `pref`) and the challenges in the order
drawn. -/
structure Env (F : Type) where
  node : Nat → F
  skipPt : Nat → F
  pinPt : Nat → F
  w : UInt64 → UInt64
  P : List F → Nat → List F
  ch : List F

/-- The state of an evaluation: the scratch list, the number of challenges drawn, the number of
messages received, and whether every `assertZero` so far held. -/
structure St (F : Type) where
  s : List F
  d : Nat
  n : Nat
  ok : Bool

/-- The `n` entries of `s` from `b`, zero past the end. -/
def vec (s : List F) (b n : Nat) : List F := (List.range n).map fun k => s.getD (b + k) zero

/-- Field elements of the model: `F`, with the operations of `env`. -/
abbrev Model (_ : Env F) : Type := F

/-- Tokens of the model: states. -/
abbrev Tok (_ : Env F) : Type := St F

noncomputable instance model (env : Env F) : ArxC.Ops (Model env) (Tok env) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  sub a b := (sub a b : F)
  zero := (zero : F)
  one := (one : F)
  inv a := LawfulField.inv (a : F)
  node i := env.node i.toNat
  skipPt j := env.skipPt j.toNat
  pinPt i := env.pinPt i.toNat
  eqIdx t b n i := eqTab (vec t.s b.toNat n.toNat) i.toNat
  word := env.w
  push t h := { t with s := t.s ++ [h] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  recv t _ k :=
    ⟨t.s ++ (List.range k.toNat).map (fun i => (env.P (env.ch.take t.d) t.n).getD i zero), t.d, t.n + 1, t.ok⟩
  draw t := { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 }
  assertZero t h := { t with ok := t.ok && @decide ((h : F) = zero) (Classical.propDecidable _) }
  eqPush t b n := { t with s := t.s ++ (List.range (2 ^ n.toNat)).map (eqTab (vec t.s b.toNat n.toNat)) }
  dot t xb yb n := sumTo (fun i => mul (t.s.getD (xb.toNat + i) zero) (t.s.getD (yb.toNat + i) zero)) n.toNat
  vadd t xb yb zb n := { t with s := t.s ++ (List.range n.toNat).map (fun i =>
    add (add (t.s.getD (xb.toNat + i) zero) (t.s.getD (yb.toNat + i) zero)) (t.s.getD (zb.toNat + i) zero)) }
  msum t xb x n := sumTo (fun b => if x.toNat.testBit b then t.s.getD (xb.toNat + b) zero else zero) n.toNat

section model

variable {env : Env F}

@[simp] theorem mul_def (a b : Model env) : (ArxC.Ops.mul a b : Model env) = (mul (a : F) b : F) := rfl
@[simp] theorem add_def (a b : Model env) : (ArxC.Ops.add a b : Model env) = (add (a : F) b : F) := rfl
@[simp] theorem sub_def (a b : Model env) : (ArxC.Ops.sub a b : Model env) = (sub (a : F) b : F) := rfl
@[simp] theorem zero_def : (ArxC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (ArxC.one : Model env) = (one : F) := rfl
@[simp] theorem inv_def (a : Model env) : (ArxC.Ops.inv a : Model env) = LawfulField.inv (a : F) := rfl
@[simp] theorem node_def (i : UInt64) : (ArxC.Ops.node i : Model env) = env.node i.toNat := rfl
@[simp] theorem skipPt_def (j : UInt64) : (ArxC.Ops.skipPt j : Model env) = env.skipPt j.toNat := rfl
@[simp] theorem get_def (t : Tok env) (i : UInt64) :
    (ArxC.Ops.get t i : Model env) = t.s.getD i.toNat zero := rfl
@[simp] theorem push_def (t : Tok env) (h : Model env) :
    ArxC.Ops.push t h = ({ t with s := t.s ++ [(h : F)] } : St F) := rfl
@[simp] theorem len_def (t : Tok env) : ArxC.Ops.len (H := Model env) t = UInt64.ofNat t.s.length := rfl
theorem eqPush_def (t : Tok env) (b n : UInt64) :
    ArxC.Ops.eqPush (H := Model env) t b n =
      ({ t with s := t.s ++ (List.range (2 ^ n.toNat)).map (eqTab (vec t.s b.toNat n.toNat)) } : St F) := rfl
theorem dot_def (t : Tok env) (xb yb n : UInt64) :
    (ArxC.Ops.dot t xb yb n : Model env) =
      sumTo (fun i => mul (t.s.getD (xb.toNat + i) zero) (t.s.getD (yb.toNat + i) zero)) n.toNat := rfl
theorem vadd_def (t : Tok env) (xb yb zb n : UInt64) :
    ArxC.Ops.vadd (H := Model env) t xb yb zb n =
      ({ t with s := t.s ++ (List.range n.toNat).map (fun i =>
        add (add (t.s.getD (xb.toNat + i) zero) (t.s.getD (yb.toNat + i) zero)) (t.s.getD (zb.toNat + i) zero)) } : St F) := rfl
theorem msum_def (t : Tok env) (xb x n : UInt64) :
    (ArxC.Ops.msum t xb x n : Model env) =
      sumTo (fun b => if x.toNat.testBit b then t.s.getD (xb.toNat + b) zero else zero) n.toNat := rfl

end model

/-! ## Sums, products and pushes -/

section kernels

variable {env : Env F}

theorem sum_eq (n : UInt64) (f : UInt64 → Model env) :
    (ArxC.sum n f : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) n.toNat := by
  unfold ArxC.sum
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (ArxC.Ops.add a (f (UInt64.ofNat k)) : Model env))
      (ArxC.zero : Model env) = sumTo (fun k => (f (UInt64.ofNat k) : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

omit [LawfulField F] in
theorem prodSkip_congr {G : Type} [LawfulField G] {f g : Nat → G} (i : Nat) :
    ∀ n, (∀ k, k < n → f k = g k) → prodSkip f i n = prodSkip g i n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodSkip f i n) _ = mul (prodSkip g i n) _
    rw [prodSkip_congr i n fun k hk => h k (by omega), h n (by omega)]

/-- **`pskip` is `prodSkip`.** -/
theorem pskip_eq (f : UInt64 → Model env) (i n : UInt64) :
    (ArxC.pskip f i n : Model env) = prodSkip (fun k => (f (UInt64.ofNat k) : F)) i.toNat n.toNat := by
  unfold ArxC.pskip
  rw [loop_eq]
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  suffices h : ∀ m, m ≤ n.toNat → (List.range m).foldl
      (fun a k => (ArxC.Ops.mul a (if UInt64.ofNat k == i then ArxC.one else f (UInt64.ofNat k)) : Model env))
      (ArxC.one : Model env) = prodSkip (fun k => (f (UInt64.ofNat k) : F)) i.toNat m from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega), u_beq m i (by omega)]
    show mul _ _ = mul _ _
    congr 1
    by_cases h : m = i.toNat
    · simp only [h, decide_true, ite_true]; rfl
    · simp only [h, decide_false, ite_false]; rfl

/-- A loop of pushes whose `k`-th value, read after the first `k` pushes, is `v k` pushes the
`v k`. -/
theorem pushAll_eq (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) (v : Nat → F)
    (hf : ∀ k, k < n.toNat → (f { t with s := t.s ++ (List.range k).map v } (UInt64.ofNat k) : F) = v k) :
    ArxC.pushAll t n f = ({ t with s := t.s ++ (List.range n.toNat).map v } : St F) := by
  unfold ArxC.pushAll
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat → (List.range m).foldl (fun a k => ArxC.Ops.push a (f a (UInt64.ofNat k))) t =
      ({ t with s := t.s ++ (List.range m).map v } : St F) from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, push_def]
    rw [hf m (by omega)]
    simp [List.append_assoc]

theorem getD_mid (l l' : List F) (n : Nat) :
    (l ++ l').getD (l.length + n) zero = l'.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_left (l l' : List F) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n zero = l.getD n zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_range_map (v : Nat → F) (L k : Nat) (h : k < L) :
    ((List.range L).map v).getD k zero = v k := by
  simp [h]

/-! ## Rounds -/

/-- The inverse denominator of node `i` among the nodes `0 .. n - 1`. -/
noncomputable def denInv (node : Nat → F) (n i : Nat) : F :=
  LawfulField.inv (prodSkip (fun k => sub (node i) (node k)) i n)

/-- The value `denTab` pushes as its entry `e`. -/
noncomputable def denVal (node : Nat → F) (e : Nat) : F :=
  if e < 3 then denInv node 3 e else denInv node 4 (e - 3)

/-- **`denTab` pushes the inverse denominators**: entries `0 .. 2` of the nodes `0 .. 2`,
entries `3 .. 6` of the nodes `0 .. 3`. -/
theorem denTab_eq (t : Tok env) :
    ArxC.denTab (H := Model env) t = ({ t with s := t.s ++ (List.range 7).map (denVal env.node) } : St F) := by
  unfold ArxC.denTab
  refine pushAll_eq t 7 _ _ fun e he => ?_
  have he' : e < 7 := by simpa using he
  rw [inv_def, pskip_eq]
  unfold denVal denInv
  by_cases h3 : e < 3
  · have hu : (UInt64.ofNat e < 3) = True := by
      rw [eq_iff_iff, iff_true, UInt64.lt_iff_toNat_lt, u_ofNat (by omega)]; simpa using h3
    simp only [hu, ite_true, h3]
    congr 1
    show prodSkip _ _ (3 : UInt64).toNat = prodSkip _ _ 3
    simp only [node_def, sub_def, u_ofNat (show e < 2 ^ 64 by omega)]
    exact prodSkip_congr e 3 fun k hk => by rw [u_ofNat (by omega)]
  · have hu : (UInt64.ofNat e < 3) = False := by
      rw [eq_iff_iff, iff_false, UInt64.lt_iff_toNat_lt, u_ofNat (by omega)]; simpa using h3
    have hs : (UInt64.ofNat e - 3).toNat = e - 3 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat (by omega)]; simp; omega)),
        u_ofNat (by omega)]; rfl
    simp only [hu, ite_false, h3]
    congr 1
    show prodSkip _ _ (4 : UInt64).toNat = prodSkip _ _ 4
    simp only [node_def, sub_def, hs]
    exact prodSkip_congr _ 4 fun k hk => by rw [u_ofNat (by omega)]

/-- The entry `e < 7` of a list after `denTab`'s pushes at `dn`. -/
theorem denTab_getD (s : List F) (dn : Nat) (hdn : s.length = dn) (rest : List F) (e : Nat) (he : e < 7) :
    (s ++ (List.range 7).map (denVal env.node) ++ rest).getD (dn + e) zero = denVal env.node e := by
  rw [List.append_assoc, ← hdn, getD_mid, getD_left _ _ _ (by simpa using he), getD_range_map _ _ _ he]

/-- **A compiled degree-three round is `nodeNext`**: with the inverse denominators of the nodes
`0 .. 3` at `dn .. dn + 3`, the next claim is `Dsig.Piop.Twist.nodeNext` of the message
`[m0, m1, m2]` against `claim`. -/
theorem nodeNext_cubic (t : Tok env) (dn : UInt64) (claim m0 m1 m2 r : F)
    (hdn : dn.toNat + 4 < 2 ^ 64) (hd : ∀ i, i < 4 → t.s.getD (dn.toNat + i) zero = denInv env.node 4 i) :
    (ArxC.nodeNext (H := Model env) t dn 4 claim m0 m1 m2 r : F)
      = Twist.nodeNext env.node claim [m0, m1, m2] r := by
  unfold ArxC.nodeNext Twist.nodeNext interpAt
  rw [sum_eq]
  show sumTo _ 4 = sumTo _ 4
  refine sumTo_congr _ fun i hi => ?_
  have hi' : i < 2 ^ 64 := by omega
  simp only [mul_def, get_def]
  rw [pskip_eq, u_add (by rw [u_ofNat hi']; omega), u_ofNat hi', hd i hi]
  unfold denInv
  congr 1
  · unfold ArxC.decoded decodeRound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- **A compiled degree-two round is `nodeNext`**, with the inverse denominators of the nodes
`0 .. 2` at `dn .. dn + 2`. -/
theorem nodeNext_quad (t : Tok env) (dn : UInt64) (claim m0 m1 r : F)
    (hdn : dn.toNat + 3 < 2 ^ 64) (hd : ∀ i, i < 3 → t.s.getD (dn.toNat + i) zero = denInv env.node 3 i) :
    (ArxC.nodeNext (H := Model env) t dn 3 claim m0 m1 zero r : F)
      = Twist.nodeNext env.node claim [m0, m1] r := by
  unfold ArxC.nodeNext Twist.nodeNext interpAt
  rw [sum_eq]
  show sumTo _ 3 = sumTo _ 3
  refine sumTo_congr _ fun i hi => ?_
  have hi' : i < 2 ^ 64 := by omega
  simp only [mul_def, get_def]
  rw [pskip_eq, u_add (by rw [u_ofNat hi']; omega), u_ofNat hi', hd i hi]
  unfold denInv
  congr 1
  · unfold ArxC.decoded decodeRound
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

/-! ## The skip domain's Lagrange weights -/

/-- `Π_{k < j} D k`, the first factor innermost. -/
def pre (D : Nat → F) : Nat → F
  | 0 => one
  | j + 1 => mul (pre D j) (D j)

/-- `Π_{hi - u ≤ k < hi} D k`, the top factor innermost. -/
def suf (D : Nat → F) (hi : Nat) : Nat → F
  | 0 => one
  | u + 1 => mul (suf D hi u) (D (hi - (u + 1)))

theorem prodSkip_low (D : Nat → F) (j : Nat) : ∀ n, n ≤ j → prodSkip D j n = pre D n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodSkip D j n) (if n = j then one else D n) = mul (pre D n) (D n)
    rw [prodSkip_low D j n (by omega), ite_eq_right (by omega)]

theorem suf_succ (D : Nat → F) (hi : Nat) : ∀ u, suf D (hi + 1) (u + 1) = mul (D hi) (suf D hi u)
  | 0 => by
    show mul one (D (hi + 1 - 1)) = mul (D hi) one
    rw [Nat.add_sub_cancel, one_mul, mul_one]
  | u + 1 => by
    show mul (suf D (hi + 1) (u + 1)) (D (hi + 1 - (u + 2))) = mul (D hi) (mul (suf D hi u) (D (hi - (u + 1))))
    rw [suf_succ D hi u, show hi + 1 - (u + 2) = hi - (u + 1) by omega, mul_assoc]

theorem pre_suf_add (D : Nat → F) (j : Nat) : ∀ m,
    mul (pre D j) (suf D (j + 1 + m) m) = prodSkip D j (j + 1 + m)
  | 0 => by
    show mul (pre D j) one = mul (prodSkip D j j) (if j = j then one else D j)
    rw [prodSkip_low D j j (Nat.le_refl _), ite_eq_left rfl]
  | m + 1 => by
    show mul (pre D j) (suf D (j + 1 + m + 1) (m + 1)) = mul (prodSkip D j (j + 1 + m)) (if j + 1 + m = j then one else D (j + 1 + m))
    rw [ite_eq_right (by omega), ← pre_suf_add D j m, suf_succ, mul_assoc, mul_comm (D (j + 1 + m))]

/-- **Prefix times suffix is the product that skips `j`.** -/
theorem pre_suf (D : Nat → F) (j hi : Nat) (h : j + 1 ≤ hi) :
    mul (pre D j) (suf D hi (hi - 1 - j)) = prodSkip D j hi := by
  obtain ⟨m, rfl⟩ : ∃ m, hi = j + 1 + m := ⟨hi - 1 - j, by omega⟩
  rw [show j + 1 + m - 1 - j = m by omega]
  exact pre_suf_add D j m

/-- `Π_{0 < u < m + 1} s u` is `prodSkip s 0 (m + 1)`. -/
theorem pre_shift (s : Nat → F) : ∀ m, pre (fun k => s (k + 1)) m = prodSkip s 0 (m + 1)
  | 0 => by
    show one = mul one (if 0 = 0 then one else s 0)
    rw [ite_eq_left rfl, mul_one]
  | m + 1 => by
    show mul (pre (fun k => s (k + 1)) m) (s (m + 1)) = mul (prodSkip s 0 (m + 1)) (if m + 1 = 0 then one else s (m + 1))
    rw [pre_shift s m, ite_eq_right (by omega)]

theorem prod_eq (n : UInt64) (f : UInt64 → Model env) :
    (ArxC.prod n f : Model env) = pre (fun k => (f (UInt64.ofNat k) : F)) n.toNat := by
  unfold ArxC.prod
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (ArxC.Ops.mul a (f (UInt64.ofNat k)) : Model env))
      (ArxC.one : Model env) = pre (fun k => (f (UInt64.ofNat k) : F)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl

variable (env) in
/-- `z + s_k`. -/
def lagD (z : F) (k : Nat) : F := add z (env.skipPt k)

variable (env) in
/-- `(Π_{0 < u < n} s_u)⁻¹`. -/
noncomputable def cOf (n : Nat) : F := LawfulField.inv (prodSkip env.skipPt 0 n)

variable (env) in
/-- The bit weight `c₁₂₈ Π_{k < 128, k ≠ j} (z + s_k)`. -/
noncomputable def bwOf (z : F) (j : Nat) : F := mul (cOf env 128) (prodSkip (lagD env z) j 128)

variable (env) in
/-- The point weight of `Λ_i`: `c₂₅₆ Π_{k < 256, k ≠ 128 + i} (z + s_k)`. -/
noncomputable def pwOf (z : F) (i : Nat) : F := mul (cOf env 256) (prodSkip (lagD env z) (128 + i) 256)

end kernels

end Dsig.Verifier.ArxCSound
