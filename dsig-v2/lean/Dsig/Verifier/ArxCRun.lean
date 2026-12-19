import Dsig.Verifier.ArxCLag

/-! # The compiled `ArxCo` receiver's steps at the model

The pieces of `Dsig.Verifier.ArxC.receive` at the model instance of
`Dsig.Verifier.ArxCSound` (a field `F`, a prover strategy `P pref n` and the challenges `ch`),
each as the list it appends and the counters it moves:

* `pins_eq`, `draws_eq`, `recv_def`, `recvs_eq`: the pinned coordinates of `τ`, a run of draws
  (`env.ch` from the number drawn so far), one message and a run of messages (the first `k`
  values of the prover's next messages).
* `cubicRounds_eq`, `quadRounds_eq`: a run of compiled sum-check rounds pushes the claim, then per
  round the message's values at the nodes, the challenge and the next claim, which is
  `Dsig.Piop.Twist.nodeNext` (`ArxCSound.nodeNext_cubic`, `nodeNext_quad`) of the previous one;
  `cubic_last`, `quad_last` read the last claim, `cubic_run`, `quad_run` identify it with the
  node-value sum-check `Dsig.Piop.Twist.scRunNodes` along the drawn challenges, and so, through
  `Dsig.Piop.Twist.scRunNodes_eq_scRun`, with the coefficient sum-check `scRun` of
  `Dsig.Spine.IntMulSound.scRed` that `Dsig.Compiler.ArxSkipSound.rowsRed` runs.
* `pointOf_eq`: the challenges of those rounds, gathered.

The hypothesis every lemma carries, that the scratch list stays far below `2^64` entries, holds
in `receive` because the statement's words bound every count (`ArxC.wordsOk`).
-/

namespace Dsig.Verifier.ArxCRun

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound
open Dsig.Verifier.ArxCLag (getD_cur getD_old pre_congr lagList lagList_pw pwOf_eq)

set_option autoImplicit false

variable {F : Type} [LawfulField F] {env : Env F}

/-! ## The remaining operations -/

@[simp] theorem pinPt_def (i : UInt64) : (ArxC.Ops.pinPt i : Model env) = env.pinPt i.toNat := rfl

theorem recv_def (t : Tok env) (tag k : UInt64) :
    ArxC.Ops.recv (H := Model env) t tag k =
      (⟨t.s ++ (List.range k.toNat).map (fun i => (env.P (env.ch.take t.d) t.n).getD i zero), t.d, t.n + 1,
        t.ok⟩ : St F) := rfl

theorem draw_def (t : Tok env) :
    ArxC.Ops.draw (H := Model env) t = (⟨t.s ++ [env.ch.getD t.d zero], t.d + 1, t.n, t.ok⟩ : St F) := rfl

theorem assertZero_def (t : Tok env) (h : Model env) :
    ArxC.Ops.assertZero t h = (⟨t.s, t.d, t.n, t.ok && @decide ((h : F) = zero) (Classical.propDecidable _)⟩ : St F) :=
  rfl

/-- The last entry of a nonempty list is what `top` reads. -/
theorem top_eq (t : Tok env) (s : List F) (x : F) (h : t.s = s ++ [x]) (hl : t.s.length < 2 ^ 64) :
    (ArxC.top (H := Model env) t : F) = x := by
  unfold ArxC.top
  rw [get_def, len_def, h]
  have hl' : (s ++ [x]).length < 2 ^ 64 := h ▸ hl
  simp only [List.length_append, List.length_singleton] at hl' ⊢
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat hl']; simp)),
    u_ofNat hl']
  simp

/-! ## Reading blocks of a flattened list -/

theorem getD_flatMap (f : Nat → List F) (w : Nat) (hf : ∀ j, (f j).length = w) :
    ∀ (n j k : Nat), j < n → k < w → ((List.range n).flatMap f).getD (w * j + k) zero = (f j).getD k zero
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, k, hj, hk => by
    have hlen : ((List.range n).flatMap f).length = w * n := by
      clear hj hk
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append]
    by_cases h : j < n
    · rw [getD_left _ _ _ (by
        rw [hlen]
        have := Nat.mul_le_mul_left w (show j + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this
        omega)]
      exact getD_flatMap f w hf n j k h hk
    · obtain rfl : j = n := by omega
      rw [← hlen, getD_mid]
      simp

omit [LawfulField F] in
theorem flatMap_length (f : Nat → List F) (w : Nat) (hf : ∀ j, (f j).length = w) :
    ∀ n, ((List.range n).flatMap f).length = w * n
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_length f w hf n]; simp [hf, Nat.mul_succ]

/-! ## Pins, draws and messages -/

/-- The pinned coordinates: `pinPt i` for `i < d`. -/
theorem pins_eq (t : Tok env) (d : UInt64) :
    ArxC.pushAll (H := Model env) t d (fun _ i => ArxC.Ops.pinPt i)
      = ({ t with s := t.s ++ (List.range d.toNat).map env.pinPt } : St F) :=
  pushAll_eq t d _ env.pinPt fun k hk => by
    rw [pinPt_def, u_ofNat (Nat.lt_of_lt_of_le hk (Nat.le_of_lt d.toNat_lt))]

/-- A run of `k` draws appends the next `k` challenges. -/
theorem draws_eq (t : Tok env) (k : UInt64) :
    ArxC.loop k (fun (t' : Tok env) _ => ArxC.Ops.draw (H := Model env) t') 0 t
      = (⟨t.s ++ (List.range k.toNat).map (fun i => env.ch.getD (t.d + i) zero), t.d + k.toNat, t.n, t.ok⟩ : St F) := by
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a _ => ArxC.Ops.draw (H := Model env) a) t
      = (⟨t.s ++ (List.range m).map (fun i => env.ch.getD (t.d + i) zero), t.d + m, t.n, t.ok⟩ : St F) from h _
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [draw_def, List.append_assoc, Nat.add_assoc]

/-- The first three values of the prover's message `n + m` after `d` challenges. -/
def msg3 (env : Env F) (d n m : Nat) : List F :=
  (List.range 3).map fun i => (env.P (env.ch.take d) (n + m)).getD i zero

theorem msg3_length (d n m : Nat) : (msg3 env d n m).length = 3 := by simp [msg3]

/-- A run of `M` messages of three values, between two draws: one per part's finals. -/
theorem recvs_eq (t : Tok env) (M tag : UInt64) :
    ArxC.loop M (fun (t' : Tok env) _ => ArxC.Ops.recv (H := Model env) t' tag 3) 0 t
      = (⟨t.s ++ (List.range M.toNat).flatMap (msg3 env t.d t.n), t.d, t.n + M.toNat, t.ok⟩ : St F) := by
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a _ => ArxC.Ops.recv (H := Model env) a tag 3) t
      = (⟨t.s ++ (List.range m).flatMap (msg3 env t.d t.n), t.d, t.n + m, t.ok⟩ : St F) from h _
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [recv_def, List.range_succ, List.flatMap_append, List.append_assoc, msg3, Nat.add_assoc]

/-! ## Sum-check rounds -/

variable (env) in
/-- The first `K` values of the prover's message `n` after `d` challenges. -/
def msgK (K d n : Nat) : List F := (List.range K).map fun i => (env.P (env.ch.take d) n).getD i zero

variable (env) in
/-- The claims of a run of compiled rounds of `K` values each (`K = 3`: degree three, `K = 2`:
degree two) whose round `j` reads message `n + j` after `d + j` challenges and then draws
challenge `d + j`: `cl 0 = claim`, `cl (j + 1) = nodeNext (cl j) (message j) (challenge j)`. -/
def cl (K d n : Nat) (claim : F) : Nat → F
  | 0 => claim
  | j + 1 => Twist.nodeNext env.node (cl K d n claim j) (msgK env K (d + j) (n + j)) (env.ch.getD (d + j) zero)

variable (env) in
/-- What round `j` pushes: its message's values, its challenge, the next claim. -/
def blk (K d n : Nat) (claim : F) (j : Nat) : List F :=
  msgK env K (d + j) (n + j) ++ [env.ch.getD (d + j) zero, cl env K d n claim (j + 1)]

theorem blk_length (K d n : Nat) (claim : F) (j : Nat) : (blk env K d n claim j).length = K + 2 := by
  simp [blk, msgK]

theorem rounds_last (K d n : Nat) (claim : F) :
    ∀ m, ∃ pre : List F, claim :: (List.range m).flatMap (blk env K d n claim) = pre ++ [cl env K d n claim m]
  | 0 => ⟨[], by simp [cl]⟩
  | m + 1 => ⟨claim :: (List.range m).flatMap (blk env K d n claim) ++ msgK env K (d + m) (n + m)
      ++ [env.ch.getD (d + m) zero], by simp [List.range_succ, List.flatMap_append, blk]⟩

omit [LawfulField F] in
theorem cons_app (S A B : List F) (c : F) : S ++ c :: (A ++ B) = (S ++ c :: A) ++ B := by simp

/-- `L - c` of the compiled code, `L` a list's length. -/
theorem len_sub (N c : Nat) (hc : c ≤ N) (hN : N < 2 ^ 64) :
    (UInt64.ofNat N - UInt64.ofNat c).toNat = N - c := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_ofNat hN, u_ofNat (by omega)]; exact hc)),
    u_ofNat hN, u_ofNat (by omega)]

omit [LawfulField F] in
/-- A loop from zero that steps an invariant family `I` ends at `I n`. -/
theorem loop_inv {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) (I : Nat → α) (h0 : acc = I 0)
    (hs : ∀ m, m < n.toNat → f (I m) (UInt64.ofNat m) = I (m + 1)) : ArxC.loop n f 0 acc = I n.toNat := by
  rw [loop_eq]
  suffices h : ∀ m, m ≤ n.toNat → (List.range m).foldl (fun a k => f a (UInt64.ofNat k)) acc = I m from
    h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    exact hs m (by omega)

/-- The entries `L - 4 .. L - 1` of a list that ends in four given values. -/
theorem getD_last4 (X : List F) (a b c e : F) (hN : X.length + 4 < 2 ^ 64) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) :
    (X ++ [a, b, c, e]).getD (UInt64.ofNat (X.length + 4) - UInt64.ofNat k).toNat zero = [a, b, c, e].getD (4 - k) zero := by
  rw [len_sub _ _ (by omega) (by omega), show X.length + 4 - k = X.length + (4 - k) by omega, getD_mid]

/-- **A run of compiled degree-three rounds.** With the inverse denominators of the nodes
`0 .. 3` at `dn + 3 .. dn + 6` (`denTab`'s entries), `cubicRounds` pushes the claim and, per
round, the message's three values, the challenge and the next claim `cl`. -/
theorem cubicRounds_eq (t : Tok env) (dn : UInt64) (claim : F) (V tag : UInt64)
    (hdn : dn.toNat + 7 ≤ t.s.length)
    (hd : ∀ i, i < 4 → t.s.getD (dn.toNat + 3 + i) zero = denInv env.node 4 i)
    (hL : t.s.length + 1 + 5 * V.toNat < 2 ^ 64) :
    ArxC.cubicRounds (H := Model env) t dn claim V tag =
      (⟨t.s ++ claim :: (List.range V.toNat).flatMap (blk env 3 t.d t.n claim), t.d + V.toNat, t.n + V.toNat,
        t.ok⟩ : St F) := by
  unfold ArxC.cubicRounds
  refine loop_inv _ _ _ (fun m => (⟨t.s ++ claim :: (List.range m).flatMap (blk env 3 t.d t.n claim), t.d + m,
    t.n + m, t.ok⟩ : St F)) (by simp) fun m hm => ?_
  obtain ⟨pre, hpre⟩ := rounds_last (env := env) 3 t.d t.n claim m
  have hflat := flatMap_length (blk env 3 t.d t.n claim) 5 (fun j => blk_length 3 t.d t.n claim j) m
  have hm5 : 5 * m + 5 ≤ 5 * V.toNat := by omega
  have hXl : (t.s ++ claim :: (List.range m).flatMap (blk env 3 t.d t.n claim)).length = t.s.length + 1 + 5 * m := by
    simp only [List.length_append, List.length_cons, hflat]; omega
  have htop := top_eq (env := env) ⟨t.s ++ claim :: (List.range m).flatMap (blk env 3 t.d t.n claim), t.d + m,
    t.n + m, t.ok⟩ (t.s ++ pre) (cl env 3 t.d t.n claim m) (by simp [hpre]) (by rw [hXl]; omega)
  have hdn3 : (dn + 3).toNat = dn.toNat + 3 := u_add (by simp; omega)
  simp only []
  rw [htop]
  simp only [recv_def, draw_def, push_def, len_def, get_def, UInt64.reduceToNat]
  have hmsg : (List.range 3).map (fun i => (env.P (env.ch.take (t.d + m)) (t.n + m)).getD i zero)
      = msgK env 3 (t.d + m) (t.n + m) := rfl
  have hm3 : msgK env 3 (t.d + m) (t.n + m) = [(env.P (env.ch.take (t.d + m)) (t.n + m)).getD 0 zero,
      (env.P (env.ch.take (t.d + m)) (t.n + m)).getD 1 zero, (env.P (env.ch.take (t.d + m)) (t.n + m)).getD 2 zero] := rfl
  rw [hmsg]
  have hXd : ∀ i, i < 4 → (t.s ++ claim :: (List.range m).flatMap (blk env 3 t.d t.n claim)).getD (dn.toNat + 3 + i) zero
      = denInv env.node 4 i := fun i hi => by rw [getD_old _ _ _ (by omega)]; exact hd i hi
  simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, cons_app]
  rw [show blk env 3 t.d t.n claim m = msgK env 3 (t.d + m) (t.n + m) ++ [env.ch.getD (t.d + m) zero,
      Twist.nodeNext env.node (cl env 3 t.d t.n claim m) (msgK env 3 (t.d + m) (t.n + m)) (env.ch.getD (t.d + m) zero)]
      from rfl, hm3]
  revert hXd hXl
  generalize t.s ++ claim :: (List.range m).flatMap (blk env 3 t.d t.n claim) = X
  generalize (env.P (List.take (t.d + m) env.ch) (t.n + m)).getD 0 zero = a
  generalize (env.P (List.take (t.d + m) env.ch) (t.n + m)).getD 1 zero = b
  generalize (env.P (List.take (t.d + m) env.ch) (t.n + m)).getD 2 zero = c
  generalize env.ch.getD (t.d + m) zero = e
  intro hXl hXd
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl : (X ++ [a, b, c, e]).length = X.length + 4 := by simp
  have hN : X.length + 4 < 2 ^ 64 := by omega
  rw [hl, show (4 : UInt64) = UInt64.ofNat 4 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl,
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl,
    getD_last4 X a b c e hN 4 (by omega), getD_last4 X a b c e hN 3 (by omega),
    getD_last4 X a b c e hN 2 (by omega), getD_last4 X a b c e hN 1 (by omega),
    show UInt64.ofNat 3 = (3 : UInt64) from rfl, show UInt64.ofNat 4 = (4 : UInt64) from rfl]
  rw [nodeNext_cubic (env := env) ⟨X ++ [a, b, c, e], t.d + m + 1, t.n + m + 1, t.ok⟩ (dn + 3) _ _ _ _ _
    (by rw [hdn3]; omega) (fun i hi => by
      show (X ++ [a, b, c, e]).getD ((dn + 3).toNat + i) zero = _
      rw [hdn3, getD_old _ _ _ (by omega)]; exact hXd i hi)]
  simp only [St.mk.injEq, Nat.add_assoc, and_self, and_true]
  rfl

/-! ## Gathered points, powers and products -/

/-- **`pointOf` gathers the rounds' challenges**: entry `rb + 1 + w j + (w - 2)` for `j < vars`,
all already on the list. -/
theorem pointOf_eq (t : Tok env) (rb w vars : UInt64)
    (hin : rb.toNat + 1 + w.toNat * vars.toNat ≤ t.s.length) (hw : 2 ≤ w.toNat)
    (hL : t.s.length + vars.toNat < 2 ^ 64) :
    ArxC.pointOf (H := Model env) t rb w vars
      = ({ t with s := (t.s ++ (List.range vars.toNat).map
          (fun j => t.s.getD (rb.toNat + 1 + w.toNat * j + (w.toNat - 2)) zero)) } : St F) := by
  unfold ArxC.pointOf
  refine pushAll_eq t vars _ _ fun j hj => ?_
  have hwj : w.toNat * j + w.toNat ≤ w.toNat * vars.toNat := by
    have := Nat.mul_le_mul_left w.toNat (show j + 1 ≤ vars.toNat by omega)
    rw [Nat.mul_succ] at this; exact this
  have hidx : (rb + 1 + w * UInt64.ofNat j + (w - 2)).toNat = rb.toNat + 1 + w.toNat * j + (w.toNat - 2) := by
    have hw2 : (w - 2).toNat = w.toNat - 2 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using hw))
    have hmul : (w * UInt64.ofNat j).toNat = w.toNat * j := by
      rw [UInt64.toNat_mul, u_ofNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [u_add (by rw [hw2, u_add (by rw [hmul, u_add (by simp; omega)]; simp; omega), hmul,
        u_add (by simp; omega)]; simp; omega),
      hw2, u_add (by rw [hmul, u_add (by simp; omega)]; simp; omega), hmul, u_add (by simp; omega)]
    simp
  rw [get_def, hidx, getD_old _ _ _ (by omega)]

theorem pre_const_npow (h : F) : ∀ m, pre (fun _ => h) m = Dsig.BinField.npow h m
  | 0 => rfl
  | m + 1 => by
    show mul (pre (fun _ => h) m) h = mul h (Dsig.BinField.npow h m)
    rw [pre_const_npow h m, mul_comm]

/-- `pow h k` is `h^k`. -/
theorem pow_eq (h : Model env) (k : UInt64) : (ArxC.pow (H := Model env) h k : F) = Dsig.BinField.npow (h : F) k.toNat := by
  unfold ArxC.pow
  rw [prod_eq, pre_const_npow]

/-- `onePlus t xb lo hi` is `Π_{q < hi - lo} (1 + x_(lo + q))`. -/
theorem onePlus_eq (t : Tok env) (xb lo hi : UInt64) (hl : lo ≤ hi)
    (hb : xb.toNat + hi.toNat < 2 ^ 64) :
    (ArxC.onePlus (H := Model env) t xb lo hi : F)
      = pre (fun q => add one (t.s.getD (xb.toNat + lo.toNat + q) zero)) (hi.toNat - lo.toNat) := by
  unfold ArxC.onePlus
  rw [prod_eq, UInt64.toNat_sub_of_le _ _ hl]
  have hl' : lo.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.1 hl
  refine pre_congr _ fun q hq => ?_
  show add one (t.s.getD (xb + lo + UInt64.ofNat q).toNat zero) = _
  rw [u_add (by rw [u_add (by omega), u_ofNat (by omega)]; omega), u_add (by omega), u_ofNat (by omega)]

/-! ## `eq` -/

open Dsig.Piop.Twist (eqBit eqPoints) in
/-- The compiled `eqTerm`'s `1 - x - y + x y + x y` is `eqBit x y`. -/
theorem eqTerm_eq (x y : F) : add (add (sub (sub one x) y) (mul x y)) (mul x y) = eqBit x y := by
  unfold eqBit
  simp only [sub_eq_add_neg, left_distrib, right_distrib, one_mul, mul_one, neg_mul, mul_neg, neg_add, neg_neg]
  rw [← add_assoc (add one (neg x)) (neg y) (mul x y), add_comm (mul x y)]

open Dsig.Piop.Twist (eqBit eqPoints) in
theorem eqPoints_snoc : ∀ (l l' : List F) (a b : F), l.length = l'.length →
    eqPoints (l ++ [a]) (l' ++ [b]) = mul (eqPoints l l') (eqBit a b)
  | [], [], a, b, _ => by
    show mul (eqBit a b) one = mul one (eqBit a b)
    rw [mul_one, one_mul]
  | x :: l, y :: l', a, b, h => by
    show mul (eqBit x y) (eqPoints (l ++ [a]) (l' ++ [b])) = mul (mul (eqBit x y) (eqPoints l l')) (eqBit a b)
    rw [eqPoints_snoc l l' a b (by simpa using h), mul_assoc]
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)

open Dsig.Piop.Twist (eqBit eqPoints) in
/-- `eqFrom` multiplies `acc` by `eq` of the first `k` entries from `xb` and from `yb`. -/
theorem eqFrom_eq (t : Tok env) (xb yb : UInt64) (hb : xb.toNat + 2 ^ 32 < 2 ^ 64 ∧ yb.toNat + 2 ^ 32 < 2 ^ 64) :
    ∀ (n : Nat) (k : UInt64) (acc : Model env), k.toNat = n → n < 2 ^ 32 →
      (ArxC.eqFrom (H := Model env) t xb yb k acc : F)
        = mul (eqPoints (vec t.s xb.toNat n) (vec t.s yb.toNat n)) (acc : F)
  | 0, k, acc, hk, _ => by
    rw [ArxC.eqFrom, dite_eq_right_of_eq_false (eq_false (by
      intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega))]
    show (acc : F) = mul one acc
    rw [one_mul]
  | n + 1, k, acc, hk, hn => by
    have hpos : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp; omega)
    have hk1 : (k - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
    rw [ArxC.eqFrom, dite_eq_left_of_eq_true (eq_true hpos), eqFrom_eq t xb yb hb n (k - 1) _ hk1 (by omega)]
    unfold ArxC.eqTerm
    simp only [mul_def, add_def, sub_def, one_def, get_def]
    rw [eqTerm_eq, u_add (by rw [hk1]; omega), u_add (by rw [hk1]; omega), hk1]
    unfold vec
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      eqPoints_snoc _ _ _ _ (by simp), mul_assoc]

open Dsig.Piop.Twist (eqBit eqPoints) in
/-- **`eqVec` is `eq_eval`** of the `n` entries from `xb` and from `yb`. -/
theorem eqVec_eq (t : Tok env) (xb yb n : UInt64) (hn : n.toNat < 2 ^ 32)
    (hb : xb.toNat + 2 ^ 32 < 2 ^ 64 ∧ yb.toNat + 2 ^ 32 < 2 ^ 64) :
    (ArxC.eqVec (H := Model env) t xb yb n : F) = eqPoints (vec t.s xb.toNat n.toNat) (vec t.s yb.toNat n.toNat) := by
  unfold ArxC.eqVec
  rw [eqFrom_eq t xb yb hb n.toNat n _ rfl hn]
  exact mul_one _


/-! ## The outer zerocheck's first pushes -/

variable (env) in
/-- Challenge `i` in the order drawn. -/
def chAt (i : Nat) : F := env.ch.getD i zero

variable (env) in
/-- What `outer` pushes before its tables, from a state with nothing drawn or received: `τ`
(`d` pinned coordinates, then `V - d` challenges), `α`, the skip message's 128 values, `λ`. -/
def headList (d V : Nat) : List F :=
  (List.range d).map env.pinPt ++ (List.range (V - d)).map (chAt env) ++ [chAt env (V - d)]
    ++ msgK env 128 (V - d + 1) 0 ++ [chAt env (V - d + 1)]

theorem headList_length (d V : Nat) (h : d ≤ V) : (headList env d V).length = V + 130 := by
  simp [headList, msgK]; omega

/-- **`τ`, `α`, the skip message and `λ`.** -/
theorem head_eq (t0 : Tok env) (h0 : t0.d = 0 ∧ t0.n = 0) (d V : UInt64) (hdV : d ≤ V) :
    ArxC.Ops.draw (H := Model env) (ArxC.Ops.recv (H := Model env) (ArxC.Ops.draw (H := Model env)
      (ArxC.loop (V - d) (fun (t' : Tok env) _ => ArxC.Ops.draw (H := Model env) t') 0
        (ArxC.pushAll (H := Model env) t0 d fun _ i => ArxC.Ops.pinPt i))) 0 128)
      = (⟨t0.s ++ headList env d.toNat V.toNat, V.toNat - d.toNat + 2, 1, t0.ok⟩ : St F) := by
  have hsub : (V - d).toNat = V.toNat - d.toNat := UInt64.toNat_sub_of_le _ _ hdV
  rw [pins_eq, draws_eq]
  simp only [draw_def, recv_def, hsub, h0.1, h0.2, Nat.zero_add, UInt64.reduceToNat]
  simp only [St.mk.injEq, and_true]
  simp only [headList, chAt, msgK, List.append_assoc]
  rfl


/-! ## `Q(λ)` -/

section qlam

variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
open Dsig.Compiler.ArxSkipSound (qAt)

/-- **The compiled `Q(λ)` is `ArxSkipSound.qAt`**: on a list whose entries `al + 1 + i` are the
skip message's values and which ends in `lagTab`'s table at `z` (from `lg`), the sum
`Σ_{i<128} sent_i pw_i` the receiver forms is `qAt msg z`, the receiver's claim of
`ArxSkipSound.skipRun`, when the environment's skip points are `ArxSkip.skipPoint`. -/
theorem qlam_eq (env : Env E) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF)) (t : Tok env) (S : List E)
    (z : E) (msg : List E) (al lg : UInt64) (ht : t.s = S ++ lagList env z) (hlg : lg.toNat = S.length)
    (hS : S.length + 1027 < 2 ^ 64) (hal : al.toNat + 129 ≤ S.length)
    (hmsg : ∀ i, i < 128 → S.getD (al.toNat + 1 + i) zero = msg.getD i zero) :
    (ArxC.sum (H := Model env) 128 (fun i => ArxC.Ops.mul (ArxC.Ops.get t (al + 1 + i))
      (ArxC.Ops.get t (lg + ArxC.lagPW + i))) : E) = qAt msg z := by
  rw [sum_eq]
  unfold qAt
  refine sumTo_congr _ fun i hi => ?_
  have hi' : i < 128 := by simpa using hi
  simp only [mul_def, get_def]
  have h1 : (al + 1 + UInt64.ofNat i).toNat = al.toNat + 1 + i := by
    rw [u_add (by rw [u_add (by simp; omega), u_ofNat (by omega)]; simp; omega), u_add (by simp; omega),
      u_ofNat (by omega)]; simp
  have h2 : (lg + ArxC.lagPW + UInt64.ofNat i).toNat = S.length + 899 + i := by
    unfold ArxC.lagPW
    rw [u_add (by rw [u_add (by simp; omega), u_ofNat (by omega)]; simp; omega), u_add (by simp; omega),
      u_ofNat (by omega), hlg]; simp
  rw [h1, h2, ht, getD_old _ _ _ (by omega), hmsg i hi',
    show S ++ lagList env z = S ++ lagList env z ++ [] by simp, lagList_pw S [] z i hi', pwOf_eq env hs z i hi']

end qlam


/-! ## The tables and the row rounds -/

/-- **`denTab`, `lagTab` at `λ`, then the row rounds** from `Q(λ)`, at the denominators `denTab`
pushed (`dn` the length before it, as `outer` takes it). -/
theorem rows_eq (t5 : Tok env) (lam : UInt64) (qlam : F) (V : UInt64) (hlam : lam.toNat < t5.s.length)
    (hL : t5.s.length + 1035 + 5 * V.toNat < 2 ^ 64) :
    ArxC.cubicRounds (H := Model env) (ArxC.lagTab (H := Model env) (ArxC.denTab (H := Model env) t5) lam)
        (ArxC.Ops.len (H := Model env) t5) qlam V 1
      = (⟨t5.s ++ (List.range 7).map (denVal env.node) ++ lagList env (t5.s.getD lam.toNat zero)
          ++ qlam :: (List.range V.toNat).flatMap (blk env 3 t5.d t5.n qlam),
          t5.d + V.toNat, t5.n + V.toNat, t5.ok⟩ : St F) := by
  rw [denTab_eq]
  have hz : (t5.s ++ (List.range 7).map (denVal env.node)).getD lam.toNat zero = t5.s.getD lam.toNat zero :=
    getD_left _ _ _ hlam
  rw [Dsig.Verifier.ArxCLag.lagTab_eq _ lam (by simp; omega) (by simp; omega)]
  simp only [hz]
  have hl : (UInt64.ofNat t5.s.length).toNat = t5.s.length := u_ofNat (by omega)
  rw [len_def, cubicRounds_eq _ _ _ _ _ (by simp [hl, Dsig.Verifier.ArxCLag.lagList_length])
    (fun i hi => by
      show (t5.s ++ (List.range 7).map (denVal env.node) ++ lagList env (t5.s.getD lam.toNat zero)).getD
        ((UInt64.ofNat t5.s.length).toNat + 3 + i) zero = _
      rw [hl, show t5.s.length + 3 + i = t5.s.length + (3 + i) by omega,
        denTab_getD t5.s t5.s.length rfl _ (3 + i) (by omega)]
      unfold denVal
      rw [ite_eq_right (by omega), show 3 + i - 3 = i by omega])
    (by simp [Dsig.Verifier.ArxCLag.lagList_length]; omega)]


/-! ## The rounds as the node-value and the coefficient sum-check -/

variable (env) in
/-- The messages of a run of rounds as a strategy over the rounds' own challenges: after the
challenges `B` drawn before the run and `pref` of the run's own, the first `K` values of message
`n + pref.length`. -/
def roundQ (K n : Nat) (B : List F) (pref : List F) : List F :=
  (List.range K).map fun i => (env.P (B ++ pref) (n + pref.length)).getD i zero

/-- **The compiled rounds run the node-value sum-check**: when the challenges are `B ++ rs ++ R`
with `d = |B|`, the claims `cl` of the rounds along `rs` are `scRunNodes` of `roundQ`, from
round `j` on. -/
theorem cl_scRunNodes (K d n : Nat) (hK : 0 < K) (claim : F) (B rs R : List F) (hB : B.length = d)
    (hch : env.ch = B ++ rs ++ R) :
    ∀ j, j ≤ rs.length → scRunNodes env.node (roundQ env K n B) (fun _ => K) (rs.take j)
      (cl env K d n claim j) (rs.drop j) = some (cl env K d n claim rs.length)
  | j, hj => by
    by_cases hlt : j < rs.length
    · rw [List.drop_eq_getElem_cons hlt]
      simp only [scRunNodes]
      have hlen : (roundQ env K n B (rs.take j)).length = K := by simp [roundQ]
      rw [ite_eq_left ⟨hlen, by omega⟩]
      have htake : env.ch.take (d + j) = B ++ rs.take j := by
        rw [hch, ← hB, List.append_assoc, List.take_append, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega), show B.length + j - B.length = j by omega]
      have hQ : roundQ env K n B (rs.take j) = msgK env K (d + j) (n + j) := by
        unfold roundQ msgK
        rw [List.length_take, Nat.min_eq_left (by omega), htake]
      have hr : rs[j] = env.ch.getD (d + j) zero := by
        rw [hch, List.append_assoc, ← hB, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show B.length + j - B.length = j by omega, List.getElem?_append_left hlt]
        simp [hlt]
      have ih := cl_scRunNodes K d n hK claim B rs R hB hch (j + 1) hlt
      rw [hQ, hr, show rs.take j ++ [env.ch.getD (d + j) zero] = rs.take (j + 1) by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, ← hr]; rfl]
      exact ih
    · obtain rfl : j = rs.length := by omega
      rw [List.drop_length]
      rfl
  termination_by j => rs.length - j


/-- **The compiled rounds run the coefficient sum-check** `scRun` (of
`Dsig.Spine.IntMulSound.scRed`, `ArxSkipSound.rowsRed`) against the strategy `coeffStrategy` the
messages stand for: along `rs` it accepts, ending at the compiled last claim. Hypotheses: the
nodes are `0`, `1` and distinct (`Field::domain_node`, `ArxSkipSound`'s environment). -/
theorem cl_scRun [DecidableEq F] (K d n : Nat) (hK : 0 < K) (claim : F) (B rs R : List F) (hB : B.length = d)
    (hch : env.ch = B ++ rs ++ R) (h0 : env.node 0 = zero) (h1 : env.node 1 = one)
    (hd : NodesDistinct env.node (K + 1)) :
    scRun (coeffStrategy env.node (roundQ env K n B) (fun _ => K) claim) (fun _ => K) [] claim rs
      = some (cl env K d n claim rs.length) := by
  rw [← scRunNodes_eq_scRun env.node h0 h1 (roundQ env K n B) (fun _ => K) (fun _ => hd) claim rs [] claim rfl]
  have h := cl_scRunNodes K d n hK claim B rs R hB hch 0 (Nat.zero_le _)
  simp only [List.take_zero, List.drop_zero] at h
  exact h


#assert_std_axioms cl_scRun cl_scRunNodes rows_eq head_eq qlam_eq eqTerm_eq eqPoints_snoc eqFrom_eq eqVec_eq top_eq getD_flatMap pins_eq draws_eq recvs_eq loop_inv cubicRounds_eq pointOf_eq
  pow_eq onePlus_eq

end Dsig.Verifier.ArxCRun
